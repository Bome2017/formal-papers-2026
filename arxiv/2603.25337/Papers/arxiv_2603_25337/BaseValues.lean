module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Matsuoka, "On Representability of
   Multiple-Valued Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type
   System", arXiv:2603.25337, https://arxiv.org/abs/2603.25337. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2603_25337.Syntax
public import Papers.arxiv_2603_25337.TypingAndReduction
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Base Values, Exact Step Counting, and Unary Combinators (Section 3 & 3.1)

This module formalizes the base-value representation `v_0, ..., v_{r-1}` of type `T_r`,
the identity combinator `I`, exact linear `β₁`-step counting (`absCount`), the constant
combinator `const_i` (with the exact `2r + 2` step count and disproof of `2r + 1` at
`main.tex:458`), unary function combinators `g`, literals `C_i^p`, and the cyclic combinator
`cyc_i` (with counterexamples to the literal formula at `main.tex:263-267` and its repaired
monomorphic version) from `arXiv:2603.25337`.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Identity combinator `I` (`main.tex:223-226`) -/

/-- The identity combinator `fun I x = x` (`main.tex:225`). -/
@[expose] public def idComb : Term :=
  .abs (.bvar 0)

/-- `I` is pure lambda (pair-free). -/
public theorem isPureLambda_idComb : idComb.IsPureLambda := trivial

/-- `I` is locally closed. -/
public theorem lc_idComb : idComb.LC := Nat.zero_lt_one

/-- `I` has no free variables. -/
@[simp] public theorem fv_idComb : idComb.fv = ∅ := rfl

/-- `I` has polymorphic type `∀ 'a. 'a -> 'a` (monomorphically typed). -/
public theorem hasMonoType_idComb :
    HasMonoType [] idComb (.all (.arr (.bvar 0) (.bvar 0))) := by
  refine .allIntro ∅ fun a _ _ ↦ ?_
  refine .abs ∅ trivial fun x _ ↦ ?_
  simpa [idComb] using
    (HasTypeGen.id (mono := true) (x := x) (A := .fvar a) trivial)

/-- Monomorphic instantiation of `I` at a free type variable `'a`. -/
public theorem hasMonoType_idComb_fvar (a : ℕ) :
    HasMonoType [] idComb (.arr (.fvar a) (.fvar a)) := by
  simpa using HasTypeGen.allInst hasMonoType_idComb (B := .fvar a) trivial (fun _ ↦ ⟨a, rfl⟩)

/-- Polymorphic instantiation of `I` at any locally closed type `A`. -/
public theorem hasType_idComb_inst {A : Ty} (hA : A.LC) :
    HasType [] idComb (.arr A A) := by
  simpa using HasTypeGen.allInst hasMonoType_idComb.mono_to_poly hA (by simp)

/-- Applying `I` to any locally closed term reduces in one `β₁`-step (`main.tex:459`). -/
public theorem idComb_beta1_step {t : Term} (ht : t.LC) :
    StepBeta1 (.app idComb t) t := by
  simpa [idComb] using
    CongClosure.head (Beta1Head.beta1 (t := .bvar 0) (s := t) Nat.zero_lt_one ht)

/-- Applying `I` takes exactly `1` `β₁`-step (`main.tex:459`). -/
public theorem idComb_beta1_steps {t : Term} (ht : t.LC) :
    Relation.RelatesInSteps StepBeta1 (.app idComb t) t 1 :=
  Relation.RelatesInSteps.single (idComb_beta1_step ht)

/-- Characterization of `idComb` as a single abstraction over `bvar 0`. -/
public theorem idComb_eq_abs : idComb = .abs (.bvar 0) := rfl

/-! ### Composition chains and multi-binder opening/closing/typing helpers -/

/-- Nested function application `f_0 (f_1 (... (f_{k-1} x)...))`. -/
@[expose] public def composeChain : List Term → Term → Term
  | [], x => x
  | f :: fs, x => .app f (composeChain fs x)

/-- `composeChain` on the empty list. -/
@[simp] public theorem composeChain_nil (x : Term) : composeChain [] x = x := rfl
/-- `composeChain` on a cons list. -/
@[simp] public theorem composeChain_cons (f : Term) (fs : List Term) (x : Term) :
    composeChain (f :: fs) x = .app f (composeChain fs x) := rfl

/-- `composeChain` preserves `IsPureLambda`. -/
public theorem isPureLambda_composeChain {fs : List Term} {x : Term}
    (hfs : ∀ f ∈ fs, f.IsPureLambda) (hx : x.IsPureLambda) :
    (composeChain fs x).IsPureLambda := by
  induction fs with
  | nil => exact hx
  | cons f fs ih =>
    exact ⟨hfs f List.mem_cons_self, ih fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)⟩

/-- `composeChain` preserves `LCAt`. -/
public theorem lcAt_composeChain {fs : List Term} {x : Term} {n : ℕ}
    (hfs : ∀ f ∈ fs, f.LCAt n) (hx : x.LCAt n) :
    (composeChain fs x).LCAt n := by
  induction fs with
  | nil => exact hx
  | cons f fs ih =>
    exact ⟨hfs f List.mem_cons_self, ih fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)⟩

/-- `openTmRec` distributes over `composeChain`. -/
public theorem openTmRec_composeChain (k : ℕ) (u : Term) (fs : List Term) (x : Term) :
    (composeChain fs x).openTmRec k u =
      composeChain (fs.map (fun f ↦ f.openTmRec k u)) (x.openTmRec k u) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [ih]

/-- `closeTmRec` distributes over `composeChain`. -/
public theorem closeTmRec_composeChain (k y : ℕ) (fs : List Term) (x : Term) :
    (composeChain fs x).closeTmRec k y =
      composeChain (fs.map (fun f ↦ f.closeTmRec k y)) (x.closeTmRec k y) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [ih]

/-- `composeChain` distributes over list append. -/
public theorem composeChain_append (fs gs : List Term) (x : Term) :
    composeChain (fs ++ gs) x = composeChain fs (composeChain gs x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [composeChain, ih]

/-- `composeChain` is injective when the base argument is not an application. -/
public theorem composeChain_eq_of_not_app {fs₁ fs₂ : List Term} {x₁ x₂ : Term}
    (hx₁ : ∀ u v, x₁ ≠ .app u v) (hx₂ : ∀ u v, x₂ ≠ .app u v)
    (heq : composeChain fs₁ x₁ = composeChain fs₂ x₂) : fs₁ = fs₂ ∧ x₁ = x₂ := by
  induction fs₁ generalizing fs₂ with
  | nil =>
    cases fs₂ with
    | nil => exact ⟨rfl, heq⟩
    | cons f fs₂ => exact False.elim (hx₁ f (composeChain fs₂ x₂) heq)
  | cons f₁ fs₁ ih =>
    cases fs₂ with
    | nil => exact False.elim (hx₂ f₁ (composeChain fs₁ x₁) heq.symm)
    | cons f₂ fs₂ =>
      simp only [composeChain, Term.app.injEq] at heq
      rcases ih heq.2 with ⟨rfl, rfl⟩
      exact ⟨congrArg (· :: fs₁) heq.1, rfl⟩

/-- Reducing the inner argument of `composeChain` lifts multi-step `StepBeta1`. -/
public theorem ReflTransGen.beta1_composeChain_arg {fs : List Term} {x x' : Term}
    (hfs : ∀ f ∈ fs, f.LC) (hx : Relation.ReflTransGen StepBeta1 x x') :
    Relation.ReflTransGen StepBeta1 (composeChain fs x) (composeChain fs x') := by
  induction fs with
  | nil => exact hx
  | cons f fs ih =>
    exact ReflTransGen.cong_appR (hfs f List.mem_cons_self)
      (ih fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg))

/-- Reducing the inner argument of `composeChain` lifts step-counted `StepBeta1`. -/
public theorem RelatesInSteps.beta1_composeChain_arg {fs : List Term} {x x' : Term} {n : ℕ}
    (hfs : ∀ f ∈ fs, f.LC) (hx : Relation.RelatesInSteps StepBeta1 x x' n) :
    Relation.RelatesInSteps StepBeta1 (composeChain fs x) (composeChain fs x') n := by
  induction fs with
  | nil => exact hx
  | cons f fs ih =>
    exact RelatesInSteps.beta1_appR (hfs f List.mem_cons_self)
      (ih fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg))

/-- Reducing `composeChain` of `k` copies of `I` applied to `u` takes exactly `k` `β₁`-steps. -/
public theorem composeChain_replicate_id_steps (k : ℕ) {u : Term} (hu : u.LC) :
    Relation.RelatesInSteps StepBeta1 (composeChain (List.replicate k idComb) u) u k := by
  induction k with
  | zero => exact .refl u
  | succ k ih =>
    have hstep : StepBeta1 (.app idComb (composeChain (List.replicate k idComb) u))
        (composeChain (List.replicate k idComb) u) :=
      idComb_beta1_step (lcAt_composeChain (fun f hf ↦ by
        rw [List.mem_replicate] at hf; exact hf.2 ▸ lc_idComb) hu)
    simpa [List.replicate_succ, composeChain, Nat.add_comm] using
      Relation.RelatesInSteps.head _ _ _ k hstep ih

/-- `openTmRec` passes through `absN n`. -/
public theorem openTmRec_absN (n k : ℕ) (u t : Term) :
    (Term.absN n t).openTmRec k u = Term.absN n (t.openTmRec (k + n) u) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Term.absN_succ, Term.openTmRec_abs]
    rw [ih (k + 1), show k + 1 + n = k + (n + 1) by omega]

/-- `openTm` passes through `absN n`. -/
public theorem openTm_absN (n : ℕ) (u t : Term) :
    (Term.absN n t).openTm u = Term.absN n (t.openTmRec n u) := by
  rw [Term.openTm_eq_openTmRec, openTmRec_absN, Nat.zero_add]

/-- `closeTmRec` passes through `absN n`. -/
public theorem closeTmRec_absN (n k x : ℕ) (t : Term) :
    (Term.absN n t).closeTmRec k x = Term.absN n (t.closeTmRec (k + n) x) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Term.absN_succ, Term.closeTmRec_abs]
    rw [ih (k + 1), show k + 1 + n = k + (n + 1) by omega]

/-- `closeTm` passes through `absN n`. -/
public theorem closeTm_absN (n x : ℕ) (t : Term) :
    (Term.absN n t).closeTm x = Term.absN n (t.closeTmRec n x) := by
  rw [Term.closeTm_eq_closeTmRec, closeTmRec_absN, Nat.zero_add]

/-- `LCAt` for `absN n`. -/
public theorem lcAt_absN {n m : ℕ} {t : Term} (h : t.LCAt (m + n)) :
    (Term.absN n t).LCAt m := by
  induction n generalizing m with
  | zero => exact h
  | succ n ih =>
    exact ih (show t.LCAt ((m + 1) + n) by rwa [show (m + 1) + n = m + (n + 1) by omega])

/-- Free variables of `absN n t` equal `t.fv`. -/
@[simp] public theorem fv_absN (n : ℕ) (t : Term) : (Term.absN n t).fv = t.fv := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Iterated opening from outermost binder index `ss.length - 1` down to `0`. -/
@[expose] public def openListDesc : List Term → Term → Term
  | [], t => t
  | s :: ss, t => openListDesc ss (t.openTmRec ss.length s)

/-- `openListDesc` on the empty list. -/
@[simp] public theorem openListDesc_nil (t : Term) : openListDesc [] t = t := rfl
/-- `openListDesc` on a cons list. -/
@[simp] public theorem openListDesc_cons (s : Term) (ss : List Term) (t : Term) :
    openListDesc (s :: ss) t = openListDesc ss (t.openTmRec ss.length s) := rfl

/-- Iterated closing + abstraction matching `openListDesc`. -/
@[expose] public def closeListDesc : List ℕ → Term → Term
  | [], t => t
  | x :: xs, t => .abs ((closeListDesc xs t).closeTm x)

/-- `openListDesc` distributes over `app`. -/
@[simp] public theorem openListDesc_app (ss : List Term) (t₁ t₂ : Term) :
    openListDesc ss (.app t₁ t₂) = .app (openListDesc ss t₁) (openListDesc ss t₂) := by
  induction ss generalizing t₁ t₂ with
  | nil => rfl
  | cons s ss ih => exact ih _ _

/-- `openListDesc` distributes over `pair`. -/
@[simp] public theorem openListDesc_pair (ss : List Term) (t₁ t₂ : Term) :
    openListDesc ss (.pair t₁ t₂) = .pair (openListDesc ss t₁) (openListDesc ss t₂) := by
  induction ss generalizing t₁ t₂ with
  | nil => rfl
  | cons s ss ih => exact ih _ _

/-- `openListDesc` distributes over `composeChain`. -/
public theorem openListDesc_composeChain (ss fs : List Term) (x : Term) :
    openListDesc ss (composeChain fs x) =
      composeChain (fs.map (openListDesc ss)) (openListDesc ss x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [ih]

/-- `openListDesc` distributes over `appList`. -/
public theorem openListDesc_appList (ss : List Term) (t : Term) (args : List Term) :
    openListDesc ss (Term.appList t args) =
      Term.appList (openListDesc ss t) (args.map (openListDesc ss)) := by
  induction args generalizing t with
  | nil => rfl
  | cons a args ih =>
    simp only [Term.appList_cons, List.map_cons, ih, openListDesc_app]

/-- `openListDesc` leaves a locally closed term unchanged. -/
public theorem openListDesc_of_lc (ss : List Term) {t : Term} (ht : t.LC) :
    openListDesc ss t = t := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [openListDesc, Term.openTmRec_of_lc ht]
    exact ih

/-- `openListDesc` preserves `fvar`. -/
@[simp] public theorem openListDesc_fvar (ss : List Term) (x : ℕ) :
    openListDesc ss (.fvar x) = .fvar x :=
  openListDesc_of_lc ss trivial

/-- `openListDesc` on a bound variable `k < ss.length` extracts `ss[ss.length - 1 - k]`. -/
public theorem openListDesc_bvar_lt {ss : List Term} (hss : ∀ s ∈ ss, s.LC)
    {k : ℕ} (hk : k < ss.length) :
    openListDesc ss (.bvar k) = ss[ss.length - 1 - k]'(by omega) := by
  induction ss generalizing k with
  | nil => simp at hk
  | cons s ss ih =>
    simp only [openListDesc_cons, Term.openTmRec_bvar, List.length_cons]
    by_cases hkeq : k = ss.length
    · subst hkeq
      simp only [↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, List.getElem_cons_zero]
      exact openListDesc_of_lc ss (hss s List.mem_cons_self)
    · have hlt : k < ss.length := by
        simp only [List.length_cons] at hk
        omega
      simp only [hkeq, ↓reduceIte]
      rw [ih (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu)) hlt]
      have hidx : ss.length + 1 - 1 - k = (ss.length - 1 - k) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]

/-- `openListDesc` on a bound variable `k ≥ ss.length` leaves `.bvar k` unchanged. -/
public theorem openListDesc_bvar_ge {ss : List Term} {k : ℕ} (hk : ss.length ≤ k) :
    openListDesc ss (.bvar k) = .bvar k := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.length_cons] at hk
    have hne : k ≠ ss.length := by omega
    simp only [openListDesc_cons, Term.openTmRec_bvar, hne, ↓reduceIte]
    exact ih (by omega)

/-- `closeListDesc` lifts step-counted `StepBeta1` under arbitrarily many abstractions. -/
public theorem RelatesInSteps.beta1_closeListDesc (xs : List ℕ) {t t' : Term} {n : ℕ}
    (h : Relation.RelatesInSteps StepBeta1 t t' n) :
    Relation.RelatesInSteps StepBeta1 (closeListDesc xs t) (closeListDesc xs t') n := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact RelatesInSteps.beta1_abs_close x ih

/-- `closeListDesc` lifts multi-step `StepBeta1` under arbitrarily many abstractions. -/
public theorem ReflTransGen.beta1_closeListDesc (xs : List ℕ) {t t' : Term}
    (h : Relation.ReflTransGen StepBeta1 t t') :
    Relation.ReflTransGen StepBeta1 (closeListDesc xs t) (closeListDesc xs t') := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ReflTransGen.beta1_abs_close x ih

/-- `closeListDesc` lifts multi-step `StepBeta` under arbitrarily many abstractions. -/
public theorem ReflTransGen.beta_closeListDesc (xs : List ℕ) {t t' : Term}
    (h : Relation.ReflTransGen StepBeta t t') :
    Relation.ReflTransGen StepBeta (closeListDesc xs t) (closeListDesc xs t') := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ReflTransGen.beta_abs_close x ih

/-- `closeListDesc` is the exact inverse of `openListDesc` on distinct fresh variables. -/
public theorem closeListDesc_openListDesc {xs : List ℕ} {t : Term}
    (hnd : xs.Nodup) (hfv : ∀ x ∈ xs, x ∉ t.fv) :
    closeListDesc xs (openListDesc (xs.map Term.fvar) t) = Term.absN xs.length t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∉ t.fv := hfv x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∉ (t.openTmRec xs.length (.fvar x)).fv := by
      intro y hy hm
      have hsub := Term.fv_openTmRec_subset t (.fvar x) xs.length hm
      simp only [Term.fv_fvar, Finset.mem_union, Finset.mem_singleton] at hsub
      rcases hsub with hmem | rfl
      · exact hfv y (List.mem_cons_of_mem _ hy) hmem
      · exact hnd.1 hy
    simp only [closeListDesc, List.map_cons, openListDesc_cons, List.length_map]
    rw [ih hnd.2 hxs, closeTm_absN, Term.closeTmRec_openTmRec hx]
    rfl

/-- Step-counted `β₁`-reduction of `Term.appList (Term.absN n t) ss` to `openListDesc ss t`
in exactly `n` steps. -/
public theorem absN_appList_steps {n : ℕ} {t : Term} {ss : List Term}
    (hlen : ss.length = n) (ht : t.LCAt n) (hss : ∀ s ∈ ss, s.LC) :
    Relation.RelatesInSteps StepBeta1 (Term.appList (Term.absN n t) ss) (openListDesc ss t) n := by
  induction ss generalizing n t with
  | nil =>
    cases hlen
    exact .refl t
  | cons s ss ih =>
    cases hlen
    have hs : s.LC := hss s List.mem_cons_self
    have hss' : ∀ u ∈ ss, u.LC := fun u hu ↦ hss u (List.mem_cons_of_mem _ hu)
    have ht_abs : (Term.absN ss.length t).LCAt 1 :=
      lcAt_absN (by simpa [Nat.add_comm] using ht)
    have hstep1 : StepBeta1 (.app (Term.absN (ss.length + 1) t) s)
        (Term.absN ss.length (t.openTmRec ss.length s)) := by
      have hhead := CongClosure.head (Beta1Head.beta1 ht_abs hs)
      simpa only [Term.absN_succ, openTm_absN] using hhead
    have hstep_list : StepBeta1 (Term.appList (.app (Term.absN (ss.length + 1) t) s) ss)
        (Term.appList (Term.absN ss.length (t.openTmRec ss.length s)) ss) := by
      have hgen : ∀ (u v : Term) (args : List Term),
          StepBeta1 u v → (∀ a ∈ args, a.LC) →
          StepBeta1 (Term.appList u args) (Term.appList v args) := by
        intro u v args huv hargs
        induction args generalizing u v with
        | nil => exact huv
        | cons a args iha =>
          exact iha (.app u a) (.app v a) (.appL huv (hargs a List.mem_cons_self))
            (fun b hb ↦ hargs b (List.mem_cons_of_mem _ hb))
      exact hgen _ _ ss hstep1 hss'
    have hrest := ih rfl (Term.lcAt_openTmRec ht hs) hss'
    exact Relation.RelatesInSteps.head _ _ _ ss.length hstep_list hrest

/-- Right-associated arrow type `A_0 -> A_1 -> ... -> A_{k-1} -> B`. -/
@[expose] public def arrowList : List Ty → Ty → Ty
  | [], B => B
  | A :: As, B => .arr A (arrowList As B)

/-- `arrowList` on the empty list. -/
@[simp] public theorem arrowList_nil (B : Ty) : arrowList [] B = B := rfl
/-- `arrowList` on a cons list. -/
@[simp] public theorem arrowList_cons (A : Ty) (As : List Ty) (B : Ty) :
    arrowList (A :: As) B = .arr A (arrowList As B) := rfl

/-- `arrowList` of `n` copies of `A` equals `Ty.iterArr n A B`. -/
@[simp] public theorem arrowList_replicate (n : ℕ) (A B : Ty) :
    arrowList (List.replicate n A) B = Ty.iterArr n A B := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Multi-binder typing introduction rule for `Term.absN As.length body`. -/
public theorem hasTypeGen_absN {mono : Bool} (L : Finset ℕ) (As : List Ty) {Γ : Ctx}
    {body : Term} {B : Ty} (hAs : ∀ A ∈ As, A.LC)
    (hbody : ∀ xs : List ℕ, xs.length = As.length → xs.Nodup →
      (∀ x ∈ xs, x ∉ L) →
      HasTypeGen mono ((xs.zip As).reverse ++ Γ) (openListDesc (xs.map Term.fvar) body) B) :
    HasTypeGen mono Γ (Term.absN As.length body) (arrowList As B) := by
  induction As generalizing L Γ body with
  | nil =>
    simpa using hbody [] rfl List.nodup_nil (by simp)
  | cons A As ih =>
    simp only [List.length_cons, Term.absN_succ, arrowList_cons]
    refine HasTypeGen.abs L (hAs A List.mem_cons_self) fun x hxL ↦ ?_
    rw [openTm_absN]
    refine ih (insert x L) (fun C hC ↦ hAs C (List.mem_cons_of_mem _ hC)) ?_
    intro xs hlen hnd hxs
    have hx_not_xs : x ∉ xs := fun hm ↦ hxs x hm (Finset.mem_insert_self x L)
    have hxsL : ∀ y ∈ x :: xs, y ∉ L := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hxL
      · exact fun hL ↦ hxs y hmem (Finset.mem_insert_of_mem hL)
    have hder := hbody (x :: xs) (by simp [hlen]) (List.nodup_cons.mpr ⟨hx_not_xs, hnd⟩) hxsL
    simpa [List.zip_cons_cons, List.reverse_cons, List.append_assoc, hlen] using hder

/-- Typing a `composeChain` of distinct free variables of type `A -> A` applied to `u : A`. -/
public theorem hasTypeGen_composeChain_fvars {mono : Bool} {A : Ty} (hA : A.LC)
    {fs : List ℕ} (hnd : fs.Nodup) {Γ : Ctx} {u : Term}
    (hu : HasTypeGen mono Γ u A) (hdisj : ∀ f ∈ fs, f ∉ ctxDom Γ) :
    HasTypeGen mono (fs.map (fun f ↦ (f, Ty.arr A A)) ++ Γ)
      (composeChain (fs.map Term.fvar) u) A := by
  induction fs with
  | nil =>
    simp only [List.map_nil, List.nil_append, composeChain_nil]
    exact hu
  | cons f fs ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun g hg ↦ hdisj g (List.mem_cons_of_mem _ hg))
    have hf_disj : Disjoint (ctxDom [(f, Ty.arr A A)])
        (ctxDom (fs.map (fun g ↦ (g, Ty.arr A A)) ++ Γ)) := by
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_left, Finset.disjoint_empty_left,
        and_true, ctxDom_append, Finset.mem_union, not_or, ctxDom_map_pair, List.mem_toFinset]
      exact ⟨hnd.1, hdisj f List.mem_cons_self⟩
    exact HasTypeGen.app (Γ := [(f, .arr A A)]) (Δ := fs.map (fun g ↦ (g, .arr A A)) ++ Γ)
      (HasTypeGen.id (x := f) (A := .arr A A) ⟨hA, hA⟩) ih' hf_disj

/-- Typing a `composeChain` of closed functions `fs` (each of type `A -> A`) applied to `u : A`. -/
public theorem hasTypeGen_composeChain_closed {mono : Bool} {A : Ty} {fs : List Term}
    {Γ : Ctx} {u : Term} (hfs : ∀ f ∈ fs, HasTypeGen mono [] f (.arr A A))
    (hu : HasTypeGen mono Γ u A) :
    HasTypeGen mono Γ (composeChain fs u) A := by
  induction fs with
  | nil => exact hu
  | cons f fs ih =>
    exact HasTypeGen.app_closed_l (hfs f List.mem_cons_self)
      (ih fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg))

/-- Typing `Term.appList h args` when `h` has `Ty.iterArr args.length A B` and all `args` are
closed of type `A`. -/
public theorem hasTypeGen_appList_closed {mono : Bool} {Γ : Ctx} {h : Term} {args : List Term}
    {A B : Ty} (hh : HasTypeGen mono Γ h (Ty.iterArr args.length A B))
    (hargs : ∀ a ∈ args, HasTypeGen mono [] a A) :
    HasTypeGen mono Γ (Term.appList h args) B := by
  induction args generalizing h with
  | nil => exact hh
  | cons a args ih =>
    exact ih (HasTypeGen.app_closed_r hh (hargs a List.mem_cons_self))
      (fun b hb ↦ hargs b (List.mem_cons_of_mem _ hb))

/-! ### Permutation and base-value combinators `v_0, ..., v_{r-1}` (`main.tex:206-222`) -/

/-- Cyclic shift permutation `k ↦ (i + k) mod r` on `Fin r` (`main.tex:210-221`). -/
@[expose] public def cyclicPerm (r : ℕ) (i : Fin r) : Equiv.Perm (Fin r) where
  toFun k := ⟨(i.val + k.val) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  invFun k :=
    ⟨(r - i.val + k.val) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  left_inv k := by
    ext
    dsimp only
    have hi := i.isLt
    have hk := k.isLt
    have h1 : (r - i.val + (i.val + k.val) % r) % r = (r - i.val + (i.val + k.val)) % r := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : r - i.val + (i.val + k.val) = r + k.val := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext
    dsimp only
    have hi := i.isLt
    have hk := k.isLt
    have h1 : (i.val + (r - i.val + k.val) % r) % r = (i.val + (r - i.val + k.val)) % r := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : i.val + (r - i.val + k.val) = r + k.val := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hk]

/-- Addition modulo `r` on `Fin r`. -/
@[expose] public def finAddMod {r : ℕ} (a b : Fin r) : Fin r :=
  ⟨(a.val + b.val) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Body of the permutation combinator `f_{π(0)} (f_{π(1)} (... (f_{π(r-1)} x)...))`,
where binder `f_k` sits at de Bruijn index `k + 1` and `x` sits at `bvar 0`. -/
@[expose] public def permBody (r : ℕ) (π : Equiv.Perm (Fin r)) (x : Term) : Term :=
  composeChain ((List.finRange r).map fun k ↦ .bvar ((π k).val + 1)) x

/-- Closed permutation combinator `fun p f_{r-1} ... f_0 x = f_{π(0)} (... (f_{π(r-1)} x)...)`
of type `T_r` (`main.tex:208`). -/
@[expose] public def permComb (r : ℕ) (π : Equiv.Perm (Fin r)) : Term :=
  Term.absN (r + 1) (permBody r π (.bvar 0))

/-- Base value combinator `v_i` for `i : Fin r` (`main.tex:212-221`). -/
@[expose] public def valComb (r : ℕ) (i : Fin r) : Term :=
  permComb r (cyclicPerm r i)

/-- Argument list `[gs (r-1), gs (r-2), ..., gs 0]` in the descending order expected by `v_i`
(`main.tex:213-220`). -/
@[expose] public def descArgs {r : ℕ} (gs : Fin r → Term) : List Term :=
  (List.finRange r).reverse.map gs

/-- Length of `descArgs gs` is `r`. -/
@[simp] public theorem length_descArgs {r : ℕ} (gs : Fin r → Term) :
    (descArgs gs).length = r := by
  simp [descArgs]

/-- `openListDesc (descArgs gs ++ [u]) (.bvar 0) = u`. -/
@[simp] public theorem openListDesc_descArgs_zero {r : ℕ} (gs : Fin r → Term)
    (hgs : ∀ k, (gs k).LC) (u : Term) (hu : u.LC) :
    openListDesc (descArgs gs ++ [u]) (.bvar 0) = u := by
  have hmem : ∀ s ∈ descArgs gs ++ [u], s.LC := by
    intro s hs
    simp only [List.mem_append, descArgs, List.mem_map, List.mem_singleton] at hs
    rcases hs with ⟨k, _, rfl⟩ | rfl
    · exact hgs k
    · exact hu
  rw [openListDesc_bvar_lt hmem (by simp)]
  simp only [List.length_append, length_descArgs, List.length_singleton, Nat.add_sub_cancel,
    Nat.sub_zero]
  rw [List.getElem_append_right (by simp)]
  simp

/-- `openListDesc (descArgs gs ++ [u]) (.bvar (m.val + 1)) = gs m`. -/
@[simp] public theorem openListDesc_descArgs_succ {r : ℕ} (gs : Fin r → Term)
    (hgs : ∀ k, (gs k).LC) (u : Term) (hu : u.LC) (m : Fin r) :
    openListDesc (descArgs gs ++ [u]) (.bvar (m.val + 1)) = gs m := by
  have hmem : ∀ s ∈ descArgs gs ++ [u], s.LC := by
    intro s hs
    simp only [List.mem_append, descArgs, List.mem_map, List.mem_singleton] at hs
    rcases hs with ⟨k, _, rfl⟩ | rfl
    · exact hgs k
    · exact hu
  have hlt : m.val + 1 < (descArgs gs ++ [u]).length := by simp
  rw [openListDesc_bvar_lt hmem hlt]
  have hidx_lt : (descArgs gs ++ [u]).length - 1 - (m.val + 1) < (descArgs gs).length := by
    simp; omega
  rw [List.getElem_append_left hidx_lt]
  simp only [descArgs, List.getElem_map, List.getElem_reverse, List.length_finRange,
    List.getElem_finRange]
  congr 1
  ext
  simp only [Fin.val_cast, List.length_append, List.length_map, List.length_reverse,
    List.length_finRange, List.length_singleton]
  have hm := m.isLt
  omega

/-- `permComb r π` is pure lambda (pair-free). -/
public theorem isPureLambda_permComb (r : ℕ) (π : Equiv.Perm (Fin r)) :
    (permComb r π).IsPureLambda := by
  refine Term.isPureLambda_absN (isPureLambda_composeChain ?_ trivial)
  intro f hf
  simp only [List.mem_map] at hf
  rcases hf with ⟨k, _, rfl⟩
  trivial

/-- `valComb r i` is pure lambda (pair-free). -/
public theorem isPureLambda_valComb (r : ℕ) (i : Fin r) : (valComb r i).IsPureLambda :=
  isPureLambda_permComb r (cyclicPerm r i)

/-- `permBody r π x` is locally closed at depth `r + 1` whenever `x` is. -/
public theorem lcAt_permBody (r : ℕ) (π : Equiv.Perm (Fin r)) {x : Term} (hx : x.LCAt (r + 1)) :
    (permBody r π x).LCAt (r + 1) := by
  refine lcAt_composeChain ?_ hx
  intro f hf
  simp only [List.mem_map] at hf
  rcases hf with ⟨k, _, rfl⟩
  exact Nat.add_lt_add_right (π k).isLt 1

/-- `permComb r π` is locally closed. -/
public theorem lc_permComb (r : ℕ) (π : Equiv.Perm (Fin r)) : (permComb r π).LC :=
  lcAt_absN (by simpa using lcAt_permBody r π (x := .bvar 0) (Nat.zero_lt_succ r))

/-- `valComb r i` is locally closed. -/
public theorem lc_valComb (r : ℕ) (i : Fin r) : (valComb r i).LC :=
  lc_permComb r (cyclicPerm r i)

/-- `permBody r π x` has the same free variables as `x`. -/
@[simp] public theorem fv_permBody (r : ℕ) (π : Equiv.Perm (Fin r)) (x : Term) :
    (permBody r π x).fv = x.fv := by
  have hchain : ∀ (fs : List Term), (∀ f ∈ fs, f.fv = ∅) →
      (composeChain fs x).fv = x.fv := by
    intro fs hfs
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      simp [hfs f List.mem_cons_self, ih fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)]
  refine hchain _ ?_
  intro f hf
  simp only [List.mem_map] at hf
  rcases hf with ⟨k, _, rfl⟩
  rfl

/-- `permComb r π` has no free variables. -/
@[simp] public theorem fv_permComb (r : ℕ) (π : Equiv.Perm (Fin r)) : (permComb r π).fv = ∅ := by
  simp [permComb]

/-- `valComb r i` has no free variables. -/
@[simp] public theorem fv_valComb (r : ℕ) (i : Fin r) : (valComb r i).fv = ∅ :=
  fv_permComb r (cyclicPerm r i)

/-- Zipping a list with `List.replicate` of equal length pairs every element with `b`. -/
public theorem zip_replicate_eq {α β : Type*} (l : List α) (b : β) :
    l.zip (List.replicate l.length b) = l.map (fun a ↦ (a, b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

/-- Every permutation combinator `permComb r π` is monomorphically typed with `T_r`
(`main.tex:207-221`). -/
public theorem hasMonoType_permComb (r : ℕ) (π : Equiv.Perm (Fin r)) :
    HasMonoType [] (permComb r π) (Ty.baseType r) := by
  refine .allIntro ∅ fun a _ _ ↦ ?_
  rw [Ty.openTy_baseType_body]
  have hty_eq : Ty.iterArr r (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a)) =
      arrowList (List.replicate r (.arr (.fvar a) (.fvar a)) ++ [.fvar a]) (.fvar a) := by
    clear π
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [Ty.iterArr_succ, List.replicate_succ, List.cons_append, arrowList_cons, ih]
  rw [hty_eq]
  have hlen_ty : (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a]).length = r + 1 := by
    simp
  have hterm_eq : permComb r π =
      Term.absN (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a]).length
        (permBody r π (.bvar 0)) := by
    rw [hlen_ty]; rfl
  rw [hterm_eq]
  refine hasTypeGen_absN ∅ _ ?_ ?_
  · intro A hA
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hA
    rcases hA with ⟨_, rfl⟩ | rfl
    · exact ⟨trivial, trivial⟩
    · trivial
  · intro xs hlen hnd _
    rw [hlen_ty] at hlen
    have hsplit : ∃ (fs : List ℕ) (x : ℕ), fs.length = r ∧ xs = fs ++ [x] := by
      have hne : xs ≠ [] := by intro h; simp [h] at hlen
      refine ⟨xs.dropLast, xs.getLast hne, ?_, (List.dropLast_append_getLast hne).symm⟩
      simp [hlen]
    rcases hsplit with ⟨fs, x, hfs_len, rfl⟩
    rw [List.nodup_append] at hnd
    rcases hnd with ⟨hfs_nd, _, hfx_disj⟩
    have hx_not_fs : x ∉ fs := fun hm ↦ hfx_disj x hm x (List.mem_singleton_self x) rfl
    let gs : Fin r → Term := fun k ↦ .fvar (fs[r - 1 - k.val]'(by omega))
    have hdesc : descArgs gs = fs.map Term.fvar := by
      apply List.ext_getElem
      · simp [descArgs, hfs_len]
      · intro i hi₁ hi₂
        simp only [descArgs, List.getElem_map, List.getElem_reverse, List.length_finRange,
          List.getElem_finRange, gs]
        congr 2
        simp only [Fin.val_cast]
        simp only [length_descArgs] at hi₁
        omega
    have hopen : openListDesc ((fs ++ [x]).map Term.fvar) (permBody r π (.bvar 0)) =
        composeChain (((List.finRange r).map fun k ↦ fs[r - 1 - (π k).val]'(by omega)).map
          Term.fvar) (.fvar x) := by
      rw [List.map_append, List.map_singleton, ← hdesc]
      simp only [permBody, openListDesc_composeChain, List.map_map]
      rw [openListDesc_descArgs_zero gs (fun _ ↦ trivial) (.fvar x) trivial]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
      rw [openListDesc_descArgs_succ gs (fun _ ↦ trivial) (.fvar x) trivial]
    rw [hopen]
    let rev : Equiv.Perm (Fin r) :=
      { toFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
        invFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
        left_inv := fun k ↦ by ext; dsimp only; omega
        right_inv := fun k ↦ by ext; dsimp only; omega }
    let πfs : List ℕ := (List.finRange r).map fun k ↦ fs[r - 1 - (π k).val]'(by omega)
    have hperm_fin : ((List.finRange r).map (π.trans rev)).Perm (List.finRange r) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange r).map (π.trans rev).injective)
        (List.nodup_finRange r)]
      intro k
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨(π.trans rev).symm k, (π.trans rev).apply_symm_apply k⟩
    have hmap_fin : (List.finRange r).map (fun k : Fin r ↦ fs[k.val]'(by omega)) = fs := by
      apply List.ext_getElem (by simp [hfs_len])
      intro i hi₁ hi₂
      simp
    have hperm_fs : πfs.Perm fs := by
      have h1 := hperm_fin.map (fun k : Fin r ↦ fs[k.val]'(by omega))
      rw [hmap_fin, List.map_map] at h1
      exact h1
    have hnd_πfs : πfs.Nodup := hperm_fs.nodup_iff.mpr hfs_nd
    have hx_not_πfs : ∀ f ∈ πfs, f ∉ ctxDom [(x, Ty.fvar a)] := by
      intro f hf hm
      simp only [ctxDom_cons, ctxDom_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
      subst hm
      exact hx_not_fs (hperm_fs.subset hf)
    have hder := hasTypeGen_composeChain_fvars (mono := true) (A := .fvar a) trivial hnd_πfs
      (HasTypeGen.id (x := x) (A := .fvar a) trivial) hx_not_πfs
    have hzip : ((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])) =
        fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, .fvar a)] := by
      have hlen_rep : fs.length = (List.replicate r (Ty.arr (.fvar a) (.fvar a))).length := by
        simp [hfs_len]
      rw [List.zip_append hlen_rep, ← hfs_len, zip_replicate_eq]
      rfl
    have hctx_perm : (πfs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]).Perm
        (((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])).reverse ++
          []) := by
      rw [List.append_nil, hzip]
      exact ((hperm_fs.map _).append_right _).trans (List.reverse_perm _).symm
    exact hder.perm hctx_perm

/-- Every base value `v_i` (`0 ≤ i < r`) is monomorphically typed with `T_r`
(`main.tex:212-221`). -/
public theorem hasMonoType_valComb (r : ℕ) (i : Fin r) :
    HasMonoType [] (valComb r i) (Ty.baseType r) :=
  hasMonoType_permComb r (cyclicPerm r i)

/-- Every base value `v_i` has polymorphic type `T_r`. -/
public theorem hasType_valComb (r : ℕ) (i : Fin r) :
    HasType [] (valComb r i) (Ty.baseType r) :=
  (hasMonoType_valComb r i).mono_to_poly

/-- Exact `(r + 1)`-step `β₁`-evaluation of `permComb r π` applied to `descArgs gs` and `u`. -/
public theorem permComb_apply_steps (r : ℕ) (π : Equiv.Perm (Fin r))
    (gs : Fin r → Term) (hgs : ∀ k, (gs k).LC) (u : Term) (hu : u.LC) :
    Relation.RelatesInSteps StepBeta1
      (.app (Term.appList (permComb r π) (descArgs gs)) u)
      (composeChain ((List.finRange r).map fun k ↦ gs (π k)) u)
      (r + 1) := by
  have hmem : ∀ s ∈ descArgs gs ++ [u], s.LC := by
    intro s hs
    simp only [List.mem_append, descArgs, List.mem_map, List.mem_singleton] at hs
    rcases hs with ⟨k, _, rfl⟩ | rfl
    · exact hgs k
    · exact hu
  have hsteps := absN_appList_steps (n := r + 1) (t := permBody r π (.bvar 0))
    (ss := descArgs gs ++ [u]) (by simp) (lcAt_permBody r π (Nat.zero_lt_succ r)) hmem
  have hopen : openListDesc (descArgs gs ++ [u]) (permBody r π (.bvar 0)) =
      composeChain ((List.finRange r).map fun k ↦ gs (π k)) u := by
    simp only [permBody, openListDesc_composeChain, List.map_map]
    rw [openListDesc_descArgs_zero gs hgs u hu]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
    exact openListDesc_descArgs_succ gs hgs u hu _
  simpa [permComb, Term.appList_append, Term.appList_singleton, hopen] using hsteps

/-- Exact `(r + 1)`-step `β₁`-evaluation of `valComb r i` applied to `descArgs gs` and `u`. -/
public theorem valComb_apply_steps (r : ℕ) (i : Fin r)
    (gs : Fin r → Term) (hgs : ∀ k, (gs k).LC) (u : Term) (hu : u.LC) :
    Relation.RelatesInSteps StepBeta1
      (.app (Term.appList (valComb r i) (descArgs gs)) u)
      (composeChain ((List.finRange r).map fun k ↦ gs (finAddMod i k)) u)
      (r + 1) := by
  simpa [valComb, cyclicPerm, finAddMod] using
    permComb_apply_steps r (cyclicPerm r i) gs hgs u hu

/-- Applying `v_j` to `r` copies of `I` and `u` reduces to `u` in exactly `2 * r + 1` `β₁`-steps. -/
public theorem valComb_id_steps (r : ℕ) (j : Fin r) {u : Term} (hu : u.LC) :
    Relation.RelatesInSteps StepBeta1
      (.app (Term.appList (valComb r j) (List.replicate r idComb)) u) u (2 * r + 1) := by
  have hdesc : descArgs (fun _ : Fin r ↦ idComb) = List.replicate r idComb := by
    apply List.ext_getElem (by simp)
    intro k hk₁ hk₂
    simp [descArgs]
  have h1 := valComb_apply_steps r j (fun _ ↦ idComb) (fun _ ↦ lc_idComb) u hu
  rw [hdesc] at h1
  have hmap : (List.finRange r).map (fun _ : Fin r ↦ idComb) = List.replicate r idComb := by
    apply List.ext_getElem (by simp)
    intro k hk₁ hk₂
    simp
  rw [hmap] at h1
  have h2 := composeChain_replicate_id_steps r hu
  have htot := h1.trans h2
  have harith : (r + 1) + r = 2 * r + 1 := by omega
  rwa [harith] at htot

/-! ### Semantic API lemmas for `descArgs`, `finAddMod`, `cyclicPerm`, `permBody`, and `valComb` -/

/-- Value of `finAddMod a b` as a natural number modulo `r`. -/
public theorem finAddMod_val {r : ℕ} (a b : Fin r) :
    (finAddMod a b).val = (a.val + b.val) % r := rfl

/-- `finAddMod` is associative on `Fin r`. -/
public theorem finAddMod_assoc {r : ℕ} (a b c : Fin r) :
    finAddMod a (finAddMod b c) = finAddMod (finAddMod a b) c := by
  ext
  simp only [finAddMod_val]
  rw [Nat.add_mod a.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod _ c.val,
    Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Evaluating `cyclicPerm r i` at `m` yields `finAddMod i m`. -/
@[simp] public theorem cyclicPerm_apply (r : ℕ) (i m : Fin r) :
    cyclicPerm r i m = finAddMod i m := rfl

/-- Characterization of `valComb r i` as `permComb r (cyclicPerm r i)`. -/
public theorem valComb_eq_permComb (r : ℕ) (i : Fin r) :
    valComb r i = permComb r (cyclicPerm r i) := rfl

/-- Characterization of `permComb r π` as `Term.absN (r + 1) (permBody r π (.bvar 0))`. -/
public theorem permComb_eq_absN (r : ℕ) (π : Equiv.Perm (Fin r)) :
    permComb r π = Term.absN (r + 1) (permBody r π (.bvar 0)) := rfl

/-- Characterization of `permBody r π x` as a `composeChain`. -/
public theorem permBody_eq_composeChain (r : ℕ) (π : Equiv.Perm (Fin r)) (x : Term) :
    permBody r π x = composeChain ((List.finRange r).map fun k ↦ .bvar ((π k).val + 1)) x := rfl

/-- `openTmRec` acts on `permBody r π x` when all binder indices stay below `k`. -/
public theorem openTmRec_permBody_of_le (r : ℕ) (π : Equiv.Perm (Fin r)) (x u : Term) {k : ℕ}
    (hk : r + 1 ≤ k) :
    (permBody r π x).openTmRec k u = permBody r π (x.openTmRec k u) := by
  simp only [permBody, openTmRec_composeChain]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp only [List.getElem_map, List.getElem_finRange, Term.openTmRec_bvar]
  have hlt : (π ⟨i, by simpa using hi₁⟩).val + 1 < k := by
    have := (π ⟨i, by simpa using hi₁⟩).isLt; omega
  simp [Nat.ne_of_lt hlt]

/-- `openListDesc` distributes through `permBody`. -/
public theorem openListDesc_permBody (r : ℕ) (π : Equiv.Perm (Fin r)) (ss : List Term) (x : Term) :
    openListDesc ss (permBody r π x) =
      composeChain ((List.finRange r).map fun k ↦ openListDesc ss (.bvar ((π k).val + 1)))
        (openListDesc ss x) := by
  simp [permBody, openListDesc_composeChain, List.map_map, Function.comp_def]

/-- Characterization of membership in `descArgs gs`. -/
public theorem mem_descArgs_iff {r : ℕ} {gs : Fin r → Term} {s : Term} :
    s ∈ descArgs gs ↔ ∃ k : Fin r, gs k = s := by
  simp [descArgs]

/-- Mapping a function over `descArgs gs` pushes inside `descArgs`. -/
@[simp] public theorem map_descArgs {r : ℕ} (gs : Fin r → Term) (f : Term → Term) :
    (descArgs gs).map f = descArgs (fun k ↦ f (gs k)) := by
  simp [descArgs, List.map_map, Function.comp_def]

/-- `descArgs gs` is unchanged by `map (·.openTmRec k u)` when every `gs m` is locally closed. -/
public theorem map_openTmRec_descArgs_of_lc {r : ℕ} {gs : Fin r → Term}
    (hgs : ∀ m, (gs m).LC) (k : ℕ) (u : Term) :
    (descArgs gs).map (fun s ↦ s.openTmRec k u) = descArgs gs := by
  rw [map_descArgs]
  congr 1
  funext m
  exact Term.openTmRec_of_lc (hgs m) k

/-- `descArgs gs` is unchanged by `map (·.openTm u)` when every `gs m` is locally closed. -/
public theorem map_openTm_descArgs_of_lc {r : ℕ} {gs : Fin r → Term}
    (hgs : ∀ m, (gs m).LC) (u : Term) :
    (descArgs gs).map (fun s ↦ s.openTm u) = descArgs gs :=
  map_openTmRec_descArgs_of_lc hgs 0 u

/-- Every element of `descArgs gs` is `gs (r - 1 - idx)`. -/
public theorem getElem_descArgs {r : ℕ} (gs : Fin r → Term) {i : ℕ}
    (hi : i < (descArgs gs).length) :
    (descArgs gs)[i] = gs ⟨r - 1 - i, by rw [length_descArgs] at hi; omega⟩ := by
  simp [descArgs]

/-- `descArgs gs` equals `(List.finRange r).reverse.map gs`. -/
public theorem descArgs_eq_reverse_map {r : ℕ} (gs : Fin r → Term) :
    descArgs gs = (List.finRange r).reverse.map gs := rfl

end Papers.arxiv_2603_25337
