module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02091.LambdaBase
import Papers.arxiv_2602_02091.TermCoding

/-!
# Extended Alphabet Gadgets, Parametric Context `Γ_m`, and Syntactic Families `Q_m`, `R_m`

This module formalizes Section 3.1 of `arXiv:2602.02091` together with the shared environment and
substitution infrastructure used across Sections 3 and 5: Church projections `pi` ($\pi_i$), `case`
expressions (`def:case`), `delta` ($\delta_i$, `lem:delta`), closed normal forms of type $\kappa$,
the parametric typing environment `gammaCtx` ($\Gamma_m$, `def:Gamma`), the syntactic families
`InQ` ($\mathcal{Q}_m$) and `InR` ($\mathcal{R}_m$, `def:ring`), and the syntactic constraint
gadgets `termHStar` ($H_\star$), `termH0` ($H_0$), and `termHR` ($H_R$, `def:H`).

## Main definitions

* `Papers.arxiv_2602_02091.kappa`, `pi`, `caseTerm`, `delta`: Church projections and case
  expressions over $\{0, \ldots, K, \$, \bullet, \top, \bot\}$ (`def:case`).
* `Papers.arxiv_2602_02091.InQ`, `InR`: syntactic term families $\mathcal{Q}_m$ and
  $\mathcal{R}_m$ (`def:ring`).
* `Papers.arxiv_2602_02091.gammaCtx`, `sigmaType`, `shapeVars`: parametric typing environment
  $\Gamma_m$ (`def:Gamma`) and solution type $\sigma_{\mathfrak{R}}$.
* `Papers.arxiv_2602_02091.termHStar`, `termH0`, `termHR`: typed syntactic constraint gadgets
  (`def:H`).
* `Papers.arxiv_2602_02091.applyEnv`: iterated environment substitution.

## Main results

* `Papers.arxiv_2602_02091.caseTerm_pi_betaSteps`: reduction of `case` on $\pi_j$.
* `Papers.arxiv_2602_02091.delta_pi_top_betaSteps`, `delta_pi_ne_top_betaSteps`: Lemma
  `lem:delta`.
* `Papers.arxiv_2602_02091.closed_normal_kappa`, `closed_typed_kappa_reduces_pi`: closed terms
  of type $\kappa$ reduce to projections $\pi_i$.
* `Papers.arxiv_2602_02091.termHStar_app_betaSteps`, `termH0_app_betaSteps`,
  `termHR_app_betaSteps`: reduction behavior of $H_\star, H_0, H_R$.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Small General Helpers on `BetaStep`, `HasType`, `LC`, and `List.lookup` -/

theorem betaStep_lc_left {M N : LTerm} (h : BetaStep M N) : M.LC := by
  induction h with
  | base hb =>
    cases hb with
    | beta h1 h2 => exact LC.app h1 h2
  | appL hlc _ ih => exact LC.app hlc ih
  | appR hlc _ ih => exact LC.app ih hlc
  | abs L _ ih => exact LC.abs L _ ih

theorem betaStep_lc_right {M N : LTerm} (h : BetaStep M N) : N.LC := by
  induction h with
  | base hb =>
    cases hb with
    | @beta body arg h1 h2 =>
      cases h1 with
      | abs L _ hb' =>
        obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ body.fv)
        have hxL : x ∉ L := fun hc ↦ hx (Finset.mem_union_left _ hc)
        have hxfv : x ∉ body.fv := fun hc ↦ hx (Finset.mem_union_right _ hc)
        rw [subst_intro x arg body hxfv]
        exact subst_lc (hb' x hxL) h2
  | appL hlc _ ih => exact LC.app hlc ih
  | appR hlc _ ih => exact LC.app ih hlc
  | abs L _ ih => exact LC.abs L _ ih

theorem betaSteps_lc_left {M N : LTerm} (h : BetaSteps M N) (hN : N.LC) : M.LC := by
  induction h with
  | refl => exact hN
  | tail _ hstep ih => exact ih (betaStep_lc_left hstep)

theorem betaSteps_app_r {M N N' : LTerm} (hM : M.LC) (h : BetaSteps N N') :
    BetaSteps (.app M N) (.app M N') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (Xi.appL hM hstep)

theorem HasType.fv_empty {M : LTerm} {τ : STy} (h : HasType [] M τ) : M.fv = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ by
    simpa [Context.dom] using h.fv_subset hx

theorem nodupKeys_eq_of_mem {Γ : Ctx} (hΓ : Γ✓) {x : ℕ} {σ₁ σ₂ : STy}
    (h1 : ⟨x, σ₁⟩ ∈ Γ) (h2 : ⟨x, σ₂⟩ ∈ Γ) : σ₁ = σ₂ := by
  induction Γ with
  | nil => cases h1
  | cons p ps ih =>
    rw [Context.haswellformed_def, List.nodupKeys_cons] at hΓ
    simp only [List.mem_cons] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hEq : (⟨x, σ₁⟩ : (_ : ℕ) × STy) = ⟨x, σ₂⟩ := h1.trans h2.symm
      cases hEq; rfl
    · subst h1
      exact absurd ((@List.mem_keys ℕ (fun _ ↦ STy) x ps).mpr ⟨σ₂, h2⟩) hΓ.1
    · subst h2
      exact absurd ((@List.mem_keys ℕ (fun _ ↦ STy) x ps).mpr ⟨σ₁, h1⟩) hΓ.1
    · exact ih hΓ.2 h1 h2

theorem mem_of_lookup_eq_some {α β : Type*} [BEq α] [LawfulBEq α] {l : List (α × β)}
    {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp only [List.lookup_cons] at h
    cases hak : (a == k) with
    | true =>
      rw [hak] at h
      simp only [Option.some.injEq] at h
      have hEq : a = k := beq_iff_eq.mp hak
      subst hEq; subst h; exact List.mem_cons_self
    | false =>
      rw [hak] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem closeRec_fresh (k y : ℕ) (M : LTerm) (hy : y ∉ M.fv) : M⟦k ↜ y⟧ = M := by
  induction M generalizing k with
  | bvar n => simp [closeRec_bvar]
  | fvar z =>
    simp only [fv, Finset.mem_singleton] at hy
    simp [closeRec_fvar, hy]
  | abs b ih => simp [closeRec_abs, ih (k + 1) (by simpa [fv] using hy)]
  | app l r ihl ihr =>
    simp only [fv, Finset.mem_union, not_or] at hy
    simp [closeRec_app, ihl k hy.1, ihr k hy.2]

theorem subst_close_comm (k x y : ℕ) (v M : LTerm) (hne : x ≠ y) (hyv : y ∉ v.fv) :
    (M⟦k ↜ y⟧)[x := v] = (M[x := v])⟦k ↜ y⟧ := by
  induction M generalizing k with
  | bvar n => simp [closeRec_bvar, subst_bvar]
  | fvar z =>
    by_cases hzy : y = z
    · subst hzy
      simp [closeRec_fvar, subst_bvar, subst_fvar, hne]
    · by_cases hxz : x = z
      · subst hxz
        simp only [closeRec_fvar, hzy, ↓reduceIte, subst_fvar]
        exact (closeRec_fresh k y v hyv).symm
      · simp [closeRec_fvar, subst_fvar, hzy, hxz]
  | abs b ih => simp [closeRec_abs, subst_abs, ih (k + 1)]
  | app l r ihl ihr => simp [closeRec_app, subst_app, ihl k, ihr k]

/-- Commutation of disjoint substitutions `M[x := u][y := v] = M[y := v][x := u]`. -/
theorem subst_comm (M u v : LTerm) (x y : ℕ) (hne : x ≠ y)
    (hyu : y ∉ u.fv) (hxv : x ∉ v.fv) :
    M[x := u][y := v] = M[y := v][x := u] := by
  induction M with
  | bvar n => simp [subst_bvar]
  | fvar z =>
    by_cases hxz : x = z
    · subst hxz
      simp only [subst_fvar, ↓reduceIte, hne.symm]
      exact subst_fresh y u v hyu
    · by_cases hyz : y = z
      · subst hyz
        simp only [subst_fvar, hxz, ↓reduceIte]
        exact (subst_fresh x v u hxv).symm
      · simp [subst_fvar, hxz, hyz]
  | abs b ih => simp [subst_abs, ih]
  | app l r ihl ihr => simp [subst_app, ihl, ihr]

/-! ### Extended Alphabet, Projections `π_i`, `case`, and `δ_i` -/

/-- Special symbol `$` (word start marker) in `{0, ..., K, $, •, ⊤, ⊥}`. -/
@[expose] def symDollar (K : ℕ) : ℕ := K + 1

/-- Special symbol `•` (non-`0`/`1` case marker) in `{0, ..., K, $, •, ⊤, ⊥}`. -/
@[expose] def symBullet (K : ℕ) : ℕ := K + 2

/-- Special symbol `⊤` (constructible probe symbol) in `{0, ..., K, $, •, ⊤, ⊥}`. -/
@[expose] def symTop (K : ℕ) : ℕ := K + 3

/-- Special symbol `⊥` (error / non-constructible symbol) in `{0, ..., K, $, •, ⊤, ⊥}`. -/
@[expose] def symBot (K : ℕ) : ℕ := K + 4

/-- Strict ordering of the four special symbols in `(K, K + 5)`, uniquely fixing their values. -/
theorem sym_order (K : ℕ) :
    K < symDollar K ∧ symDollar K < symBullet K ∧ symBullet K < symTop K ∧
    symTop K < symBot K ∧ symBot K < K + 5 := by
  unfold symDollar symBullet symTop symBot; omega

/-- Type `κ := ι → ... → ι → ι` with `K + 5` argument positions. -/
@[expose] def kappa (K : ℕ) : STy := arrN (K + 5) iota iota

theorem kappa_eq_arrN (K : ℕ) : kappa K = arrN (K + 5) iota iota := rfl

/-- Church projection `π_i := λ s_0 ... s_{K+4}. s_i` for `i < K + 5`. -/
@[expose] def pi (K i : ℕ) : LTerm := absN (K + 5) (.bvar (K + 4 - i))

theorem pi_eq_absN (K i : ℕ) : pi K i = absN (K + 5) (.bvar (K + 4 - i)) := rfl

/-- Case expression `caseTerm K x branches d` (`def:case`), applying `x` to `K + 5` branches. -/
@[expose] def caseTerm (K : ℕ) (x : LTerm) (branches : List (ℕ × LTerm)) (d : LTerm) : LTerm :=
  multiApp x ((List.range (K + 5)).map fun a ↦ (branches.lookup a).getD d)

theorem caseTerm_eq_multiApp (K : ℕ) (x : LTerm) (branches : List (ℕ × LTerm)) (d : LTerm) :
    caseTerm K x branches d =
      multiApp x ((List.range (K + 5)).map fun a ↦ (branches.lookup a).getD d) := rfl

/-- Term `δ_i := λ x. λ s_0 ... s_{K+4}. [x, ⊤ ↦ s_i, _ ↦ s_⊥]`. -/
@[expose] def delta (K i : ℕ) : LTerm :=
  absN (K + 6) (caseTerm K (.bvar (K + 5)) [(symTop K, .bvar (K + 4 - i))] (.bvar 0))

/-! ### `openMany`, `absN`, and `multiApp` Infrastructure -/

/-- Simultaneously open the outermost `us.length` bound variables (highest index first),
matching iterated β-reduction of `multiApp (absN us.length M) us`. -/
@[expose] def openMany : List LTerm → LTerm → LTerm
  | [], M => M
  | u :: us, M => openMany us (M⟦us.length ↝ u⟧)

@[simp] theorem openMany_nil (M : LTerm) : openMany [] M = M := rfl
@[simp] theorem openMany_cons (u : LTerm) (us : List LTerm) (M : LTerm) :
    openMany (u :: us) M = openMany us (M⟦us.length ↝ u⟧) := rfl

theorem openRec_multiApp (k : ℕ) (u M : LTerm) (Ns : List LTerm) :
    (multiApp M Ns)⟦k ↝ u⟧ = multiApp (M⟦k ↝ u⟧) (Ns.map fun N ↦ N⟦k ↝ u⟧) := by
  induction Ns generalizing M with
  | nil => rfl
  | cons N Ns ih => simp [multiApp, ih, openRec_app]

theorem subst_multiApp (x : ℕ) (u M : LTerm) (Ns : List LTerm) :
    (multiApp M Ns)[x := u] = multiApp (M[x := u]) (Ns.map fun N ↦ N[x := u]) := by
  induction Ns generalizing M with
  | nil => rfl
  | cons N Ns ih => simp [multiApp, ih, subst_app]

theorem fv_subset_openRec (k : ℕ) (u M : LTerm) : M.fv ⊆ (M⟦k ↝ u⟧).fv := by
  induction M generalizing k with
  | bvar _ => simp [fv]
  | fvar _ => simp [openRec_fvar, fv]
  | abs b ih => simp only [openRec_abs, fv]; exact ih (k + 1)
  | app l r ihl ihr =>
    simp only [openRec_app, fv]
    exact Finset.union_subset_union (ihl k) (ihr k)

theorem lc_multiApp {M : LTerm} {Ns : List LTerm} (hM : M.LC) (hNs : ∀ N ∈ Ns, N.LC) :
    (multiApp M Ns).LC := by
  induction Ns generalizing M with
  | nil => exact hM
  | cons N Ns ih =>
    exact ih (LC.app hM (hNs N List.mem_cons_self))
      (fun A hA ↦ hNs A (List.mem_cons_of_mem _ hA))

theorem openMany_lc (us : List LTerm) {M : LTerm} (hM : M.LC) : openMany us M = M := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [openMany, open_lc us.length u M hM, ih]

theorem openMany_app (us : List LTerm) (M N : LTerm) :
    openMany us (.app M N) = .app (openMany us M) (openMany us N) := by
  induction us generalizing M N with
  | nil => rfl
  | cons u us ih => simp only [openMany, openRec_app, ih]

theorem openMany_multiApp (us : List LTerm) (M : LTerm) (Ns : List LTerm) :
    openMany us (multiApp M Ns) = multiApp (openMany us M) (Ns.map (openMany us)) := by
  induction Ns generalizing M with
  | nil => rfl
  | cons N Ns ih => simp only [multiApp, List.map_cons, ih, openMany_app]

theorem openMany_caseTerm (K : ℕ) (us : List LTerm) (x : LTerm)
    (bs : List (ℕ × LTerm)) (d : LTerm) :
    openMany us (caseTerm K x bs d) =
      caseTerm K (openMany us x) (bs.map fun p ↦ (p.1, openMany us p.2)) (openMany us d) := by
  unfold caseTerm
  rw [openMany_multiApp, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply]
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, List.lookup_cons]
    cases h : (a == k) <;> simp [ih]

theorem openMany_bvar (us : List LTerm) (hus : ∀ u ∈ us, u.LC) {i : ℕ} (hi : i < us.length) :
    openMany us (.bvar (us.length - 1 - i)) = us[i] := by
  induction us generalizing i with
  | nil => cases hi
  | cons u us ih =>
    simp only [List.length_cons, Nat.add_sub_cancel, openMany]
    cases i with
    | zero =>
      simp only [Nat.sub_zero, openRec_bvar, ↓reduceIte, List.getElem_cons_zero]
      exact openMany_lc us (hus u List.mem_cons_self)
    | succ j =>
      have hj : j < us.length := Nat.lt_of_succ_lt_succ hi
      have hne : us.length ≠ us.length - (j + 1) := by omega
      simp only [openRec_bvar, hne, ↓reduceIte, List.getElem_cons_succ]
      have hsub : us.length - (j + 1) = us.length - 1 - j := by omega
      rw [hsub]
      exact ih (fun v hv ↦ hus v (List.mem_cons_of_mem _ hv)) hj

theorem betaSteps_multiApp_absN {us : List LTerm} {M : LTerm}
    (hus : ∀ u ∈ us, u.LC) (hLC : (absN us.length M).LC) :
    BetaSteps (multiApp (absN us.length M) us) (openMany us M) := by
  induction us generalizing M with
  | nil => exact Relation.ReflTransGen.refl
  | cons u us ih =>
    simp only [List.length_cons, absN_succ, multiApp, openMany_cons] at hLC ⊢
    have hu : u.LC := hus u List.mem_cons_self
    have hstep1 : BetaStep (.app (.abs (absN us.length M)) u)
        (absN us.length (M⟦us.length ↝ u⟧)) := by
      have hb := Xi.base (Beta.beta hLC hu)
      rwa [open', openRec_absN, Nat.zero_add] at hb
    have hLC' : (absN us.length (M⟦us.length ↝ u⟧)).LC :=
      betaStep_lc_right hstep1
    have h1 : BetaSteps (multiApp (.app (.abs (absN us.length M)) u) us)
        (multiApp (absN us.length (M⟦us.length ↝ u⟧)) us) :=
      betaSteps_multiApp_l (Relation.ReflTransGen.single hstep1)
        (fun v hv ↦ hus v (List.mem_cons_of_mem _ hv))
    exact h1.trans (ih (fun v hv ↦ hus v (List.mem_cons_of_mem _ hv)) hLC')

theorem betaSteps_absN_intro {n : ℕ} {M₁ M₂ : LTerm} (L : Finset ℕ)
    (h : ∀ xs : List ℕ, xs.length = n → xs.Nodup → (∀ x ∈ xs, x ∉ L) →
      BetaSteps (openMany (xs.map fvar) M₁) (openMany (xs.map fvar) M₂)) :
    BetaSteps (absN n M₁) (absN n M₂) := by
  induction n generalizing M₁ M₂ L with
  | zero =>
    simpa using h [] rfl List.nodup_nil (fun _ hx ↦ by cases hx)
  | succ n ih =>
    simp only [absN_succ]
    refine FullBeta.redex_abs_cong L fun x hx ↦ ?_
    rw [open', open', openRec_absN, openRec_absN, Nat.zero_add]
    refine ih (insert x L) fun xs hlen hnd hfresh ↦ ?_
    have hx_not_xs : x ∉ xs := fun hm ↦
      hfresh x hm (Finset.mem_insert_self x L)
    have hxs_L : ∀ y ∈ x :: xs, y ∉ L := by
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact fun hc ↦ hfresh y hy (Finset.mem_insert_of_mem hc)
    have h1 := h (x :: xs) (by simp [hlen]) (List.nodup_cons.mpr ⟨hx_not_xs, hnd⟩) hxs_L
    simpa only [List.map_cons, openMany_cons, List.length_map, hlen] using h1

theorem HasType.absN_intro {Γ : Ctx} {M : LTerm} {σs : List STy} {τ : STy}
    (h : ∀ xs : List ℕ, xs.length = σs.length → xs.Nodup → (∀ x ∈ xs, x ∉ Γ.dom ∪ M.fv) →
      HasType (((xs.zip σs).reverse.map fun p ↦ ⟨p.1, p.2⟩) ++ Γ)
        (openMany (xs.map fvar) M) τ) :
    HasType Γ (absN σs.length M) (arrList σs τ) := by
  induction σs generalizing Γ M with
  | nil =>
    simpa using h [] rfl List.nodup_nil (fun _ hx ↦ by cases hx)
  | cons σ σs ih =>
    simp only [List.length_cons, absN_succ, arrList_cons]
    refine Typing.abs (Γ.dom ∪ M.fv) fun x hx ↦ ?_
    rw [open', openRec_absN, Nat.zero_add]
    refine ih (Γ := ⟨x, σ⟩ :: Γ) (M := M⟦σs.length ↝ fvar x⟧) fun xs hlen hnd hfresh ↦ ?_
    have hx_not_xs : x ∉ xs := fun hm ↦ by
      have h1 := hfresh x hm
      simp only [Finset.mem_union, Context.dom, List.keys_cons, List.toFinset_cons,
        Finset.mem_insert, not_or] at h1
      exact h1.1.1 trivial
    have hxs_fresh : ∀ y ∈ x :: xs, y ∉ Γ.dom ∪ M.fv := by
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · have h1 := hfresh y hy
        simp only [Finset.mem_union, Context.dom, List.keys_cons, List.toFinset_cons,
          Finset.mem_insert, not_or] at h1 ⊢
        exact ⟨h1.1.2, fun hfv ↦ h1.2 (fv_subset_openRec σs.length (fvar x) M hfv)⟩
    have hmain := h (x :: xs) (by simp [hlen]) (List.nodup_cons.mpr ⟨hx_not_xs, hnd⟩) hxs_fresh
    simpa only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.singleton_append, openMany_cons, List.length_map,
      hlen] using hmain

theorem arrList_replicate (n : ℕ) (σ τ : STy) : arrList (List.replicate n σ) τ = arrN n σ τ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem HasType.multiApp_const {Γ : Ctx} {M : LTerm} {Ns : List LTerm} {σ τ : STy}
    (hM : HasType Γ M (arrN Ns.length σ τ)) (hNs : ∀ N ∈ Ns, HasType Γ N σ) :
    HasType Γ (Term.multiApp M Ns) τ := by
  induction Ns generalizing M with
  | nil => exact hM
  | cons N Ns ih =>
    exact ih (Typing.app hM (hNs N List.mem_cons_self))
      (fun A hA ↦ hNs A (List.mem_cons_of_mem _ hA))

theorem ctx_wf_extend {Γ : Ctx} (hΓ : Γ✓) {xs : List ℕ} {σs : List STy}
    (hlen : xs.length = σs.length) (hnd : xs.Nodup) (hfresh : ∀ x ∈ xs, x ∉ Γ.dom) :
    (((xs.zip σs).reverse.map fun p ↦ (⟨p.1, p.2⟩ : (_ : ℕ) × STy)) ++ Γ)✓ := by
  induction xs generalizing σs Γ with
  | nil => simpa using hΓ
  | cons x xs ih =>
    cases σs with
    | nil => simp at hlen
    | cons σ σs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hx_xs, hnd_xs⟩ := List.nodup_cons.mp hnd
      have hΓ' : ((⟨x, σ⟩ :: Γ) : Ctx)✓ :=
        List.nodupKeys_cons.mpr ⟨by simpa [Context.dom] using hfresh x List.mem_cons_self, hΓ⟩
      have hfresh' : ∀ y ∈ xs, y ∉ Context.dom ((⟨x, σ⟩ :: Γ) : Ctx) := by
        intro y hy
        simp only [Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert, not_or]
        exact ⟨fun hEq ↦ hx_xs (hEq ▸ hy), hfresh y (List.mem_cons_of_mem _ hy)⟩
      simpa only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append] using ih hΓ' hlen hnd_xs hfresh'

theorem mem_ctx_extend {Γ : Ctx} {xs : List ℕ} {σs : List STy} {i : ℕ}
    (hi : i < xs.length) (hlen : xs.length = σs.length) :
    (⟨xs[i], σs[i]'(hlen ▸ hi)⟩ : (_ : ℕ) × STy) ∈
      ((xs.zip σs).reverse.map fun p ↦ (⟨p.1, p.2⟩ : (_ : ℕ) × STy)) ++ Γ := by
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨(xs[i], σs[i]'(hlen ▸ hi)), ?_, rfl⟩
  rw [List.mem_reverse]
  have hi' : i < (xs.zip σs).length := by simp [← hlen, hi]
  have hget : (xs.zip σs)[i] = (xs[i], σs[i]'(hlen ▸ hi)) := List.getElem_zip
  rw [← hget]
  exact List.getElem_mem hi'

/-! ### Typing, Normality, and Reduction of `π_i`, `caseTerm`, and `δ_i` -/

/-- `Γ ⊢ π_i : κ` for `i < K + 5` and `Γ✓`. -/
theorem pi_typing {K i : ℕ} (hi : i < K + 5) {Γ : Ctx} (hΓ : Γ✓) :
    HasType Γ (pi K i) (kappa K) := by
  unfold pi kappa
  rw [← arrList_replicate (K + 5) iota iota]
  have hmain := HasType.absN_intro (Γ := Γ) (M := .bvar (K + 4 - i))
    (σs := List.replicate (K + 5) iota) (τ := iota) fun xs hlen hnd hfresh ↦ by
      have hlen' : xs.length = K + 5 := hlen.trans List.length_replicate
      have hwf := ctx_wf_extend hΓ hlen hnd fun x hx hc ↦ hfresh x hx (Finset.mem_union_left _ hc)
      have hopen : openMany (xs.map fvar) (.bvar (K + 4 - i)) = fvar (xs[i]'(hlen' ▸ hi)) := by
        have h1 := openMany_bvar (xs.map fvar)
          (by intro u hu; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu; exact LC.fvar y)
          (i := i) (by simp [hlen', hi])
        have hsub : K + 5 - 1 - i = K + 4 - i := by omega
        simpa only [List.length_map, hlen', hsub, List.getElem_map] using h1
      rw [hopen]
      have hmem := mem_ctx_extend (Γ := Γ) (i := i) (hlen' ▸ hi) hlen
      simp only [List.getElem_replicate] at hmem
      exact Typing.var hwf hmem
  simpa only [List.length_replicate] using hmain

theorem pi_lc {K i : ℕ} (hi : i < K + 5) : (pi K i).LC :=
  (pi_typing hi List.nodupKeys_nil).lc

theorem pi_fv {K i : ℕ} : (pi K i).fv = ∅ := by
  simp [pi, fv_absN, fv]

theorem isNormal_absN_bvar (n k : ℕ) : IsNormal (absN n (.bvar k)) := by
  induction n generalizing k with
  | zero =>
    rintro ⟨N, hstep⟩
    cases hstep with
    | base hb => cases hb
  | succ n ih =>
    rintro ⟨N, hstep⟩
    cases hstep with
    | base hb => cases hb
    | abs L hbody =>
      obtain ⟨x, hx⟩ := HasFresh.fresh_exists L
      have hst := hbody x hx
      rw [open', openRec_absN, Nat.zero_add, openRec_bvar] at hst
      by_cases hkn : n = k
      · subst hkn
        simp only [↓reduceIte] at hst
        clear hbody hx L ih
        have hfvar : ∀ (m : ℕ) (T : LTerm), ¬ BetaStep (absN m (fvar x)) T := by
          intro m
          induction m with
          | zero =>
            intro T hs; cases hs with | base hb => cases hb
          | succ m ihm =>
            intro T hs
            cases hs with
            | base hb => cases hb
            | abs L' hb' =>
              obtain ⟨y, hy⟩ := HasFresh.fresh_exists L'
              have h2 := hb' y hy
              rw [open', openRec_absN, openRec_fvar] at h2
              exact ihm _ h2
        exact hfvar n _ hst
      · simp only [hkn, ↓reduceIte] at hst
        exact ih k ⟨_, hst⟩

theorem pi_normal (K i : ℕ) : IsNormal (pi K i) := isNormal_absN_bvar (K + 5) (K + 4 - i)

theorem pi_injective {K i j : ℕ} (hi : i < K + 5) (hj : j < K + 5)
    (heq : BetaEq (pi K i) (pi K j)) : i = j := by
  have hEq := betaEq_normal_eq (pi_normal K i) (pi_normal K j) heq
  have hstrip : ∀ n a b, absN n (.bvar a) = absN n (.bvar b) → a = b := by
    intro n a b h
    induction n with
    | zero => cases h; rfl
    | succ n ih =>
      simp only [absN_succ, Term.abs.injEq] at h
      exact ih h
  have hsub := hstrip (K + 5) (K + 4 - i) (K + 4 - j) hEq
  omega

theorem pi_multiApp_betaSteps {K i : ℕ} (hi : i < K + 5) {Ns : List LTerm}
    (hlen : Ns.length = K + 5) (hNs : ∀ N ∈ Ns, N.LC) :
    BetaSteps (multiApp (pi K i) Ns) (Ns[i]'(hlen ▸ hi)) := by
  unfold pi
  have h1 := betaSteps_multiApp_absN (us := Ns) (M := .bvar (K + 4 - i)) hNs (by
    rw [hlen]; exact pi_lc hi)
  rw [hlen] at h1
  have h2 := openMany_bvar Ns hNs (hlen ▸ hi)
  simp only [hlen] at h2
  rw [← h2]
  exact h1

/-- Lemma (`main.tex` L416): reduction of `caseTerm` on `π_j`. -/
theorem caseTerm_pi_betaSteps {K j : ℕ} (hj : j < K + 5)
    {branches : List (ℕ × LTerm)} {d : LTerm}
    (hd : d.LC) (hb : ∀ p ∈ branches, p.2.LC) :
    BetaSteps (caseTerm K (pi K j) branches d) ((branches.lookup j).getD d) := by
  unfold caseTerm
  have hlen : ((List.range (K + 5)).map fun a ↦ (branches.lookup a).getD d).length = K + 5 := by
    simp
  have hlc : ∀ N ∈ (List.range (K + 5)).map (fun a ↦ (branches.lookup a).getD d), N.LC := by
    intro N hN
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hN
    cases hlu : branches.lookup a with
    | none => simpa [hlu] using hd
    | some t =>
      have hmem : (a, t) ∈ branches := mem_of_lookup_eq_some hlu
      simpa [hlu] using hb (a, t) hmem
  have hred := pi_multiApp_betaSteps hj hlen hlc
  simpa only [List.getElem_map, List.getElem_range] using hred

theorem caseTerm_typing {K : ℕ} {Γ : Ctx} {x : LTerm} {branches : List (ℕ × LTerm)} {d : LTerm}
    (hx : HasType Γ x (kappa K)) (hd : HasType Γ d iota)
    (hb : ∀ p ∈ branches, HasType Γ p.2 iota) :
    HasType Γ (caseTerm K x branches d) iota := by
  unfold caseTerm
  apply HasType.multiApp_const
  · simpa [kappa] using hx
  · intro N hN
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hN
    cases hlu : branches.lookup a with
    | none => simpa [hlu] using hd
    | some t =>
      have hmem : (a, t) ∈ branches := mem_of_lookup_eq_some hlu
      simpa [hlu] using hb (a, t) hmem

theorem betaSteps_caseTerm_scrut {K : ℕ} {x x' : LTerm} {bs : List (ℕ × LTerm)} {d : LTerm}
    (hx : BetaSteps x x') (hd : d.LC) (hb : ∀ p ∈ bs, p.2.LC) :
    BetaSteps (caseTerm K x bs d) (caseTerm K x' bs d) := by
  unfold caseTerm
  refine betaSteps_multiApp_l hx fun N hN ↦ ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hN
  cases hlu : bs.lookup a with
  | none => simpa [hlu] using hd
  | some t => simpa [hlu] using hb (a, t) (mem_of_lookup_eq_some hlu)

theorem delta_typing {K i : ℕ} (hi : i < K + 5) {Γ : Ctx} (hΓ : Γ✓) :
    HasType Γ (delta K i) (kappa K ⤳ kappa K) := by
  unfold delta
  have hty_eq : kappa K ⤳ kappa K = arrList (kappa K :: List.replicate (K + 5) iota) iota := by
    simp [kappa, arrList_replicate]
  rw [hty_eq]
  have hmain := HasType.absN_intro (Γ := Γ)
    (M := caseTerm K (.bvar (K + 5)) [(symTop K, .bvar (K + 4 - i))] (.bvar 0))
    (σs := kappa K :: List.replicate (K + 5) iota) (τ := iota) fun xs hlen hnd hfresh ↦ by
      have hlen' : xs.length = K + 6 := hlen.trans (by simp)
      have hwf := ctx_wf_extend hΓ hlen hnd fun x hx hc ↦ hfresh x hx (Finset.mem_union_left _ hc)
      have hlc_xs : ∀ u ∈ xs.map fvar, u.LC := by
        intro u hu; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu; exact LC.fvar y
      rw [openMany_caseTerm]
      have hx0 : openMany (xs.map fvar) (.bvar (K + 5)) = fvar (xs[0]'(by omega)) := by
        have h1 := openMany_bvar (xs.map fvar) hlc_xs (i := 0) (by simp [hlen'])
        simpa [hlen'] using h1
      have hsi : openMany (xs.map fvar) (.bvar (K + 4 - i)) = fvar (xs[i + 1]'(by omega)) := by
        have h1 := openMany_bvar (xs.map fvar) hlc_xs (i := i + 1)
          (by simp only [List.length_map, hlen']; omega)
        have hsub : K + 6 - 1 - (i + 1) = K + 4 - i := by omega
        simpa [hlen', hsub] using h1
      have hsbot : openMany (xs.map fvar) (.bvar 0) = fvar (xs[K + 5]'(by omega)) := by
        have h1 := openMany_bvar (xs.map fvar) hlc_xs (i := K + 5) (by simp [hlen'])
        have hsub : K + 6 - 1 - (K + 5) = 0 := by omega
        simpa [hlen', hsub] using h1
      simp only [List.map_cons, List.map_nil, hx0, hsi, hsbot]
      apply caseTerm_typing
      · exact Typing.var hwf (mem_ctx_extend (Γ := Γ) (i := 0) (by omega) hlen)
      · have hm := mem_ctx_extend (Γ := Γ) (i := K + 5) (by omega) hlen
        simp only [List.getElem_cons_succ, List.getElem_replicate] at hm
        exact Typing.var hwf hm
      · intro p hp
        simp only [List.mem_singleton] at hp; subst hp
        have hm := mem_ctx_extend (Γ := Γ) (i := i + 1) (by omega) hlen
        simp only [List.getElem_cons_succ, List.getElem_replicate] at hm
        exact Typing.var hwf hm
  simpa only [List.length_cons, List.length_replicate] using hmain

theorem delta_lc {K i : ℕ} (hi : i < K + 5) : (delta K i).LC :=
  (delta_typing hi List.nodupKeys_nil).lc

theorem delta_fv {K i : ℕ} (hi : i < K + 5) : (delta K i).fv = ∅ :=
  (delta_typing hi List.nodupKeys_nil).fv_empty

theorem delta_app_pi_gen {K i j : ℕ} (hi : i < K + 5) (hj : j < K + 5) :
    BetaSteps (.app (delta K i) (pi K j))
      (if j = symTop K then pi K i else pi K (symBot K)) := by
  have h1 : BetaStep (.app (delta K i) (pi K j))
      (absN (K + 5) ((caseTerm K (.bvar (K + 5)) [(symTop K, .bvar (K + 4 - i))]
        (.bvar 0))⟦K + 5 ↝ pi K j⟧)) := by
    have hdlc : (absN (K + 6) (caseTerm K (.bvar (K + 5))
        [(symTop K, .bvar (K + 4 - i))] (.bvar 0))).LC := delta_lc hi
    have hb := Xi.base (Beta.beta hdlc (pi_lc hj))
    rw [open', openRec_absN, Nat.zero_add] at hb
    exact hb
  refine Relation.ReflTransGen.head h1 ?_
  have htarget : (if j = symTop K then pi K i else pi K (symBot K)) =
      absN (K + 5) (if j = symTop K then .bvar (K + 4 - i) else .bvar 0) := by
    split_ifs <;> simp [pi, symBot]
  rw [htarget]
  refine betaSteps_absN_intro (n := K + 5) ∅ fun xs hlen _ _ ↦ ?_
  have hlc_xs : ∀ u ∈ xs.map fvar, u.LC := by
    intro u hu; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu; exact LC.fvar y
  have hcomb : openMany (xs.map fvar)
      ((caseTerm K (.bvar (K + 5)) [(symTop K, .bvar (K + 4 - i))] (.bvar 0))⟦K + 5 ↝ pi K j⟧) =
      openMany (pi K j :: xs.map fvar)
        (caseTerm K (.bvar (K + 5)) [(symTop K, .bvar (K + 4 - i))] (.bvar 0)) := by
    simp [openMany, hlen]
  rw [hcomb, openMany_caseTerm]
  have hlc_all : ∀ u ∈ pi K j :: xs.map fvar, u.LC := by
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact pi_lc hj
    · exact hlc_xs u hu
  have hx : openMany (pi K j :: xs.map fvar) (.bvar (K + 5)) = pi K j := by
    have h := openMany_bvar (pi K j :: xs.map fvar) hlc_all (i := 0) (by simp [hlen])
    simpa [hlen] using h
  have hsi : openMany (pi K j :: xs.map fvar) (.bvar (K + 4 - i)) = fvar (xs[i]'(hlen ▸ hi)) := by
    have h := openMany_bvar (pi K j :: xs.map fvar) hlc_all (i := i + 1)
      (by simp only [List.length_cons, List.length_map, hlen]; omega)
    have hsub : K + 5 + 1 - 1 - (i + 1) = K + 4 - i := by omega
    simpa [hlen, hsub] using h
  have hsbot : openMany (pi K j :: xs.map fvar) (.bvar 0) = fvar (xs[K + 4]'(by omega)) := by
    have h := openMany_bvar (pi K j :: xs.map fvar) hlc_all (i := K + 5) (by simp [hlen])
    have hsub : K + 5 + 1 - 1 - (K + 5) = 0 := by omega
    simpa [hlen, hsub] using h
  simp only [List.map_cons, List.map_nil, hx, hsi, hsbot]
  have hred := caseTerm_pi_betaSteps (branches := [(symTop K, fvar (xs[i]'(hlen ▸ hi)))]) hj
    (LC.fvar (xs[K + 4]'(by omega))) (by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact LC.fvar _)
  split_ifs with hjt
  · have hrhs : openMany (xs.map fvar) (.bvar (K + 4 - i)) = fvar (xs[i]'(hlen ▸ hi)) := by
      have h := openMany_bvar (xs.map fvar) hlc_xs (i := i) (by simp [hlen, hi])
      simpa [hlen] using h
    rw [hrhs]
    simpa [hjt] using hred
  · have hrhs : openMany (xs.map fvar) (.bvar 0) = fvar (xs[K + 4]'(by omega)) := by
      have h := openMany_bvar (xs.map fvar) hlc_xs (i := K + 4) (by simp [hlen])
      have hsub : K + 5 - 1 - (K + 4) = 0 := by omega
      simpa [hlen, hsub] using h
    rw [hrhs]
    have hbeq : (j == symTop K) = false := beq_false_of_ne hjt
    simpa [List.lookup_cons, hbeq] using hred

/-- Lemma `lem:delta` (part 1): `δ_i π_⊤ ↠ π_i`. -/
theorem delta_pi_top_betaSteps {K i : ℕ} (hi : i < K + 5) :
    BetaSteps (.app (delta K i) (pi K (symTop K))) (pi K i) := by
  simpa using delta_app_pi_gen hi (show symTop K < K + 5 by unfold symTop; omega)

/-- Lemma `lem:delta` (part 2): for `j ≠ ⊤`, `δ_i π_j ↠ π_⊥`. -/
theorem delta_pi_ne_top_betaSteps {K i j : ℕ} (hi : i < K + 5) (hj : j < K + 5)
    (hne : j ≠ symTop K) :
    BetaSteps (.app (delta K i) (pi K j)) (pi K (symBot K)) := by
  simpa [hne] using delta_app_pi_gen hi hj

/-! ### Closed Normal Forms of Type `κ` -/

private lemma normal_arrN_iota_cases (n : ℕ) :
    ∀ (Γ : Ctx) (M : LTerm), (∀ p ∈ Γ, p.2 = iota) → HasType Γ M (arrN n iota iota) →
      IsNormal M →
      (∃ k < n, M = absN n (.bvar k)) ∨ (∃ x, ⟨x, iota⟩ ∈ Γ ∧ M = absN n (fvar x)) := by
  induction n with
  | zero =>
    intro Γ M hΓ hty hnorm
    rcases IsNormal.cases hty.lc hnorm with ⟨B, rfl, _⟩ | ⟨x, Ns, rfl, _⟩
    · obtain ⟨_, _, hEq, _⟩ := hty.abs_arrow_inv
      simp at hEq
    · obtain ⟨σs, hlen, hvar, _⟩ := hty.multiApp_inv
      cases hvar with
      | var _ hmem =>
        have hiota := hΓ ⟨x, arrList σs (arrN 0 iota iota)⟩ hmem
        cases σs with
        | nil =>
          cases Ns with
          | nil => exact Or.inr ⟨x, hmem, rfl⟩
          | cons _ _ => simp at hlen
        | cons _ _ => simp at hiota
  | succ n ih =>
    intro Γ M hΓ hty hnorm
    rcases IsNormal.cases hty.lc hnorm with ⟨B, rfl, hBn⟩ | ⟨x, Ns, rfl, _⟩
    · obtain ⟨y, hy⟩ := HasFresh.fresh_exists (Γ.dom ∪ B.fv)
      have hyΓ : y ∉ Γ.dom := fun hc ↦ hy (Finset.mem_union_left _ hc)
      have hyB : y ∉ B.fv := fun hc ↦ hy (Finset.mem_union_right _ hc)
      have hbodyTy : HasType (⟨y, iota⟩ :: Γ) (B ^ fvar y) (arrN n iota iota) :=
        hty.abs_open_fresh hyΓ
      have hbodyNorm : IsNormal (B ^ fvar y) := hBn y hyB
      have hΓ' : ∀ p ∈ (⟨y, iota⟩ :: Γ : Ctx), p.2 = iota := by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · rfl
        · exact hΓ p hp
      have hclose : B = (B ^ fvar y)⟦0 ↜ y⟧ := open_close y B 0 hyB
      rcases ih (⟨y, iota⟩ :: Γ) (B ^ fvar y) hΓ' hbodyTy hbodyNorm with
        ⟨k, hk, hEq⟩ | ⟨z, hz, hEq⟩
      · rw [hEq, closeRec_absN, Nat.zero_add, closeRec_bvar] at hclose
        exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, by rw [hclose]; rfl⟩
      · rw [hEq, closeRec_absN, Nat.zero_add, closeRec_fvar] at hclose
        by_cases hzy : y = z
        · subst hzy
          simp only [↓reduceIte] at hclose
          exact Or.inl ⟨n, Nat.lt_succ_self n, by rw [hclose]; rfl⟩
        · simp only [hzy, ↓reduceIte] at hclose
          simp only [List.mem_cons] at hz
          rcases hz with h1 | hz'
          · exact absurd (by cases h1; rfl) hzy
          · exact Or.inr ⟨z, hz', by rw [hclose]; rfl⟩
    · obtain ⟨σs, _, hvar, _⟩ := hty.multiApp_inv
      cases hvar with
      | var _ hmem =>
        have hiota := hΓ _ hmem
        cases σs <;> simp at hiota

/-- Every closed normal form of type `κ` is a projection `π_i` for some `i < K + 5`. -/
theorem closed_normal_kappa {K : ℕ} {M : LTerm} (hty : HasType [] M (kappa K))
    (hnorm : IsNormal M) : ∃ i < K + 5, M = pi K i := by
  rcases normal_arrN_iota_cases (K + 5) [] M (fun _ h ↦ by cases h) hty hnorm with
    ⟨k, hk, rfl⟩ | ⟨_, h, _⟩
  · refine ⟨K + 4 - k, by omega, ?_⟩
    unfold pi; congr 2; omega
  · cases h

/-- Every closed well-typed term of type `κ` reduces to some projection `π_i` (`i < K + 5`). -/
theorem closed_typed_kappa_reduces_pi {K : ℕ} {M : LTerm} (hty : HasType [] M (kappa K)) :
    ∃ i < K + 5, BetaSteps M (pi K i) := by
  obtain ⟨N, hred, hnorm, htyN⟩ := hty.exists_normal
  obtain ⟨i, hi, rfl⟩ := closed_normal_kappa htyN hnorm
  exact ⟨i, hi, hred⟩

/-! ### Variable Layout, Environment `Γ_m`, and Sets `Q_m`, `R_m` (`def:ring`, `def:Gamma`) -/

/-- Free variable `u` used in `S_F(z_1) := u`. -/
@[expose] def varU : ℕ := 0

/-- Variable `z_1`. -/
@[expose] def varZ1 : ℕ := 1

/-- Variable `z_0`. -/
@[expose] def varZ0 : ℕ := 2

/-- Variable `z_*`. -/
@[expose] def varZStar : ℕ := 3

/-- Rule variable `r_i` (`0 ≤ i < L`, corresponding to `r_{i+1}` in the paper). -/
@[expose] def varR (i : ℕ) : ℕ := 4 + 2 * i

/-- Position variable `p_j` (`0 ≤ j < m`, corresponding to `p_{j+1}` in the paper). -/
@[expose] def varP (j : ℕ) : ℕ := 5 + 2 * j

theorem varBase_lt_four : varU < 4 ∧ varZ1 < 4 ∧ varZ0 < 4 ∧ varZStar < 4 := by
  unfold varU varZ1 varZ0 varZStar; omega

theorem varR_spec (i : ℕ) : 4 ≤ varR i ∧ varR i % 2 = 0 ∧ (varR i - 4) / 2 = i := by
  unfold varR; omega

theorem varP_spec (j : ℕ) : 5 ≤ varP j ∧ varP j % 2 = 1 ∧ (varP j - 5) / 2 = j := by
  unfold varP; omega

@[simp] theorem varU_ne_varZ1 : varU ≠ varZ1 := by unfold varU varZ1; omega
@[simp] theorem varU_ne_varZ0 : varU ≠ varZ0 := by unfold varU varZ0; omega
@[simp] theorem varU_ne_varZStar : varU ≠ varZStar := by unfold varU varZStar; omega
@[simp] theorem varZ1_ne_varU : varZ1 ≠ varU := by unfold varZ1 varU; omega
@[simp] theorem varZ0_ne_varU : varZ0 ≠ varU := by unfold varZ0 varU; omega
@[simp] theorem varZStar_ne_varU : varZStar ≠ varU := by unfold varZStar varU; omega
@[simp] theorem varZ0_ne_varZ1 : varZ0 ≠ varZ1 := by unfold varZ0 varZ1; omega
@[simp] theorem varZ1_ne_varZ0 : varZ1 ≠ varZ0 := by unfold varZ1 varZ0; omega
@[simp] theorem varZ0_ne_varZStar : varZ0 ≠ varZStar := by unfold varZ0 varZStar; omega
@[simp] theorem varZStar_ne_varZ0 : varZStar ≠ varZ0 := by unfold varZStar varZ0; omega
@[simp] theorem varZ1_ne_varZStar : varZ1 ≠ varZStar := by unfold varZ1 varZStar; omega
@[simp] theorem varZStar_ne_varZ1 : varZStar ≠ varZ1 := by unfold varZStar varZ1; omega
@[simp] theorem varR_ne_varU (i : ℕ) : varR i ≠ varU := by unfold varR varU; omega
@[simp] theorem varU_ne_varR (i : ℕ) : varU ≠ varR i := by unfold varR varU; omega
@[simp] theorem varP_ne_varU (j : ℕ) : varP j ≠ varU := by unfold varP varU; omega
@[simp] theorem varU_ne_varP (j : ℕ) : varU ≠ varP j := by unfold varP varU; omega
@[simp] theorem varR_ne_varZ0 (i : ℕ) : varR i ≠ varZ0 := by unfold varR varZ0; omega
@[simp] theorem varZ0_ne_varR (i : ℕ) : varZ0 ≠ varR i := by unfold varR varZ0; omega
@[simp] theorem varR_ne_varZ1 (i : ℕ) : varR i ≠ varZ1 := by unfold varR varZ1; omega
@[simp] theorem varZ1_ne_varR (i : ℕ) : varZ1 ≠ varR i := by unfold varR varZ1; omega
@[simp] theorem varR_ne_varZStar (i : ℕ) : varR i ≠ varZStar := by unfold varR varZStar; omega
@[simp] theorem varZStar_ne_varR (i : ℕ) : varZStar ≠ varR i := by unfold varR varZStar; omega
@[simp] theorem varP_ne_varZ0 (j : ℕ) : varP j ≠ varZ0 := by unfold varP varZ0; omega
@[simp] theorem varZ0_ne_varP (j : ℕ) : varZ0 ≠ varP j := by unfold varP varZ0; omega
@[simp] theorem varP_ne_varZ1 (j : ℕ) : varP j ≠ varZ1 := by unfold varP varZ1; omega
@[simp] theorem varZ1_ne_varP (j : ℕ) : varZ1 ≠ varP j := by unfold varP varZ1; omega
@[simp] theorem varP_ne_varZStar (j : ℕ) : varP j ≠ varZStar := by unfold varP varZStar; omega
@[simp] theorem varZStar_ne_varP (j : ℕ) : varZStar ≠ varP j := by unfold varP varZStar; omega
@[simp] theorem varR_ne_varP (i j : ℕ) : varR i ≠ varP j := by unfold varR varP; omega
@[simp] theorem varP_ne_varR (j i : ℕ) : varP j ≠ varR i := by unfold varR varP; omega
@[simp] theorem varR_eq_iff (i j : ℕ) : varR i = varR j ↔ i = j := by unfold varR; omega
@[simp] theorem varP_eq_iff (i j : ℕ) : varP i = varP j ↔ i = j := by unfold varP; omega

/-- Type of `z_1` parameterized by carrier type `α`. -/
@[expose] def tyZ1 (α : STy) : STy := α

theorem tyZ1_eq (α : STy) : tyZ1 α = α := rfl

/-- Type of `z_0` parameterized by carrier type `α`. -/
@[expose] def tyZ0 (α : STy) : STy := (α ⤳ α) ⤳ α ⤳ α

theorem tyZ0_eq (α : STy) : tyZ0 α = ((α ⤳ α) ⤳ α ⤳ α) := rfl

/-- Type of `z_*` parameterized by carrier type `α`. -/
@[expose] def tyZStar (α : STy) : STy := (α ⤳ α) ⤳ ((α ⤳ α) ⤳ α) ⤳ α

theorem tyZStar_eq (α : STy) : tyZStar α = ((α ⤳ α) ⤳ ((α ⤳ α) ⤳ α) ⤳ α) := rfl

/-- Type of `r_i` parameterized by carrier type `α`. -/
@[expose] def tyR (α : STy) : STy := (α ⤳ α) ⤳ α ⤳ α

theorem tyR_eq (α : STy) : tyR α = ((α ⤳ α) ⤳ α ⤳ α) := rfl

/-- Type of `p_j` parameterized by carrier type `α`. -/
@[expose] def tyP (α : STy) : STy := α ⤳ α

theorem tyP_eq (α : STy) : tyP α = (α ⤳ α) := rfl

/-- Base context `{r_0, ..., r_{L-1}, z_0, z_1, z_*}` without position variables `p_j`. -/
@[expose] def gammaBase (L : ℕ) (α : STy) : Ctx :=
  ((List.range L).map fun i ↦ ⟨varR i, tyR α⟩) ++
    [⟨varZ0, tyZ0 α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZStar, tyZStar α⟩]

theorem gammaBase_eq (L : ℕ) (α : STy) :
    gammaBase L α = ((List.range L).map fun i ↦ ⟨varR i, tyR α⟩) ++
      [⟨varZ0, tyZ0 α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZStar, tyZStar α⟩] := rfl

/-- Parametric type environment `Γ_m` (`def:Gamma`), with `p_{m-1}, ..., p_0` prepended. -/
@[expose] def gammaCtx (L : ℕ) (α : STy) : ℕ → Ctx
  | 0 => gammaBase L α
  | m + 1 => ⟨varP m, tyP α⟩ :: gammaCtx L α m

@[simp] theorem gammaCtx_zero (L : ℕ) (α : STy) : gammaCtx L α 0 = gammaBase L α := rfl
@[simp] theorem gammaCtx_succ (L : ℕ) (α : STy) (m : ℕ) :
    gammaCtx L α (m + 1) = ⟨varP m, tyP α⟩ :: gammaCtx L α m := rfl

/-- Solution type `σ_R := Γ_1(r_1) → ... → Γ_1(r_L) → Γ_1(z_0) → Γ_1(z_1) → Γ_1(z_*) → Γ_1(p_1)`
`→ α` for the shape-restricted matching instance. -/
@[expose] def sigmaType (L : ℕ) (α : STy) : STy :=
  arrN L (tyR α) (tyZ0 α ⤳ tyZ1 α ⤳ tyZStar α ⤳ tyP α ⤳ α)

theorem sigmaType_eq_arrN (L : ℕ) (α : STy) :
    sigmaType L α = arrN L (tyR α) (tyZ0 α ⤳ tyZ1 α ⤳ tyZStar α ⤳ tyP α ⤳ α) := rfl

/-- Bound variables `r_0, ..., r_{L-1}, z_0, z_1, z_*, p_0` of a shape-restricted solution. -/
@[expose] def shapeVars (L : ℕ) : List ℕ :=
  ((List.range L).map varR) ++ [varZ0, varZ1, varZStar, varP 0]

theorem shapeVars_eq_append (L : ℕ) :
    shapeVars L = ((List.range L).map varR) ++ [varZ0, varZ1, varZStar, varP 0] := rfl

@[simp] theorem shapeVars_length (L : ℕ) : (shapeVars L).length = L + 4 := by
  simp [shapeVars]

/-- Argument types matching `shapeVars L` in order. -/
@[expose] def shapeTypes (L : ℕ) (α : STy) : List STy :=
  List.replicate L (tyR α) ++ [tyZ0 α, tyZ1 α, tyZStar α, tyP α]

theorem shapeTypes_eq_append (L : ℕ) (α : STy) :
    shapeTypes L α = List.replicate L (tyR α) ++ [tyZ0 α, tyZ1 α, tyZStar α, tyP α] := rfl

@[simp] theorem shapeTypes_length (L : ℕ) (α : STy) : (shapeTypes L α).length = L + 4 := by
  simp [shapeTypes]

theorem shapeVars_zip_shapeTypes_perm (L : ℕ) (α : STy) :
    (((shapeVars L).zip (shapeTypes L α)).map
      fun p ↦ (⟨p.1, p.2⟩ : (_ : ℕ) × STy)).Perm (gammaCtx L α 1) := by
  have hzip_r : ((List.range L).map varR).zip (List.replicate L (tyR α)) =
      (List.range L).map fun i ↦ (varR i, tyR α) := by
    apply List.ext_getElem <;> simp
  unfold shapeVars shapeTypes
  rw [List.zip_append (by simp), hzip_r, List.map_append]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, gammaCtx, gammaBase]
  refine List.perm_append_comm.trans ?_
  have h4 : ([⟨varZ0, tyZ0 α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZStar, tyZStar α⟩, ⟨varP 0, tyP α⟩] : Ctx).Perm
      (⟨varP 0, tyP α⟩ :: [⟨varZ0, tyZ0 α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZStar, tyZStar α⟩]) := by
    refine (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans ?_
    refine (List.Perm.cons _ (List.Perm.swap _ _ _)).trans ?_
    exact List.Perm.swap _ _ _
  exact (h4.append_right _).trans (List.Perm.cons _ List.perm_append_comm)

theorem arrList_shapeTypes (L : ℕ) (α : STy) :
    arrList (shapeTypes L α) α = sigmaType L α := by
  unfold shapeTypes sigmaType
  induction L with
  | zero => rfl
  | succ L ih => simp [List.replicate_succ, ih]

theorem shapeVars_nodup (L : ℕ) : (shapeVars L).Nodup := by
  unfold shapeVars
  induction L with
  | zero => simp [varZ0, varZ1, varZStar, varP]
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    have hperm := List.perm_middle (l₁ := (List.range L).map varR) (a := varR L)
      (l₂ := [varZ0, varZ1, varZStar, varP 0])
    rw [hperm.nodup_iff, List.nodup_cons]
    refine ⟨?_, ih⟩
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_exists, not_and, varR, varZ0, varZ1, varZStar, varP]
    exact ⟨fun i hi ↦ by omega, by omega, by omega, by omega, by omega⟩

theorem gammaCtx_wf (L : ℕ) (α : STy) (m : ℕ) : (gammaCtx L α m)✓ := by
  induction m with
  | zero =>
    unfold gammaCtx gammaBase
    rw [Context.haswellformed_def]
    have h1 : ∀ k, (List.map (fun i ↦ (⟨varR i, tyR α⟩ : (_ : ℕ) × STy)) (List.range k) ++
        ([⟨varZ0, tyZ0 α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZStar, tyZStar α⟩] : Ctx)).NodupKeys := by
      intro k
      induction k with
      | zero =>
        simp only [List.range_zero, List.map_nil, List.nil_append, List.nodupKeys_cons,
          List.keys_cons, List.keys_nil, List.mem_cons, List.not_mem_nil, or_false,
          List.nodupKeys_nil, and_true]
        simp [varZ0, varZ1, varZStar]
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
        have hperm := List.perm_middle (l₁ := List.map (fun i ↦ (⟨varR i, tyR α⟩ : (_ : ℕ) × STy))
          (List.range k)) (a := ⟨varR k, tyR α⟩)
          (l₂ := ([⟨varZ0, tyZ0 α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZStar, tyZStar α⟩] : Ctx))
        rw [List.perm_nodupKeys hperm, List.nodupKeys_cons]
        refine ⟨?_, ihk⟩
        simp only [List.keys_append, List.keys_cons, List.keys_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or, varR, varZ0,
          varZ1, varZStar]
        refine ⟨?_, by omega, by omega, by omega⟩
        intro hc
        obtain ⟨σ, hσ⟩ := List.mem_keys.mp hc
        obtain ⟨i, hi, hEq⟩ := List.mem_map.mp hσ
        have hfst := congrArg Sigma.fst hEq
        simp only [List.mem_range] at hi
        dsimp only at hfst
        omega
    exact h1 L
  | succ m ih =>
    rw [gammaCtx, Context.haswellformed_def, List.nodupKeys_cons]
    refine ⟨?_, ih⟩
    suffices ∀ k ≤ m, varP m ∉ (gammaCtx L α k).keys from this m le_rfl
    intro k hk
    induction k with
    | zero =>
      simp only [gammaCtx, gammaBase, List.keys_append, List.keys_cons, List.keys_nil,
        List.mem_append, List.mem_keys, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_exists, not_and]
      refine ⟨?_, by simp [varP, varZ0]; omega, by simp [varP, varZ1]; omega,
        by simp [varP, varZStar]; omega⟩
      intro _ i _ hEq
      have hfst := congrArg Sigma.fst hEq
      simp only [varP, varR] at hfst
      omega
    | succ k ihk =>
      simp only [gammaCtx, List.keys_cons, List.mem_cons, not_or, varP]
      exact ⟨by omega, ihk (by omega)⟩

theorem mem_gammaCtx_cases {L m : ℕ} {α : STy} {x : ℕ} {τ : STy}
    (h : ⟨x, τ⟩ ∈ gammaCtx L α m) :
    (x = varZ1 ∧ τ = tyZ1 α) ∨
    (x = varZ0 ∧ τ = tyZ0 α) ∨
    (x = varZStar ∧ τ = tyZStar α) ∨
    (∃ i < L, x = varR i ∧ τ = tyR α) ∨
    (∃ j < m, x = varP j ∧ τ = tyP α) := by
  induction m with
  | zero =>
    simp only [gammaCtx, gammaBase, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨i, hi, hEq⟩ | h0 | h1 | hstar
    · cases hEq; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)))
    · cases h0; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h1; exact Or.inl ⟨rfl, rfl⟩
    · cases hstar; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | succ m ih =>
    simp only [gammaCtx, List.mem_cons] at h
    rcases h with hEq | hm
    · cases hEq; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, Nat.lt_succ_self m, rfl, rfl⟩)))
    · rcases ih hm with h1 | h2 | h3 | h4 | ⟨j, hj, hx, hτ⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Nat.lt_succ_of_lt hj, hx, hτ⟩)))

theorem varP_not_mem_gammaCtx_dom (L m : ℕ) (α : STy) :
    varP m ∉ (gammaCtx L α m).dom := by
  intro hm
  simp only [Context.dom, List.mem_toFinset, List.mem_keys] at hm
  obtain ⟨τ, hτ⟩ := hm
  rcases mem_gammaCtx_cases hτ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨i, _, h, _⟩ | ⟨j, hj, h, _⟩ <;>
    (simp only [varP, varZ1, varZ0, varZStar, varR] at h; omega)

theorem mem_gammaCtx_z1 (L m : ℕ) (α : STy) :
    (⟨varZ1, tyZ1 α⟩ : (_ : ℕ) × STy) ∈ gammaCtx L α m := by
  induction m with
  | zero => simp [gammaCtx, gammaBase]
  | succ m ih => exact List.mem_cons_of_mem _ ih

theorem mem_gammaCtx_z0 (L m : ℕ) (α : STy) :
    (⟨varZ0, tyZ0 α⟩ : (_ : ℕ) × STy) ∈ gammaCtx L α m := by
  induction m with
  | zero => simp [gammaCtx, gammaBase]
  | succ m ih => exact List.mem_cons_of_mem _ ih

theorem mem_gammaCtx_zStar (L m : ℕ) (α : STy) :
    (⟨varZStar, tyZStar α⟩ : (_ : ℕ) × STy) ∈ gammaCtx L α m := by
  induction m with
  | zero => simp [gammaCtx, gammaBase]
  | succ m ih => exact List.mem_cons_of_mem _ ih

theorem mem_gammaCtx_r {L i : ℕ} (hi : i < L) (m : ℕ) (α : STy) :
    (⟨varR i, tyR α⟩ : (_ : ℕ) × STy) ∈ gammaCtx L α m := by
  induction m with
  | zero =>
    simp only [gammaCtx, gammaBase, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨i, hi, rfl⟩
  | succ m ih => exact List.mem_cons_of_mem _ ih

theorem mem_gammaCtx_p {L m j : ℕ} (hj : j < m) (α : STy) :
    (⟨varP j, tyP α⟩ : (_ : ℕ) × STy) ∈ gammaCtx L α m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j = m
    · subst hjm; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

/-- Syntactic family `Q_m` (`def:ring`). -/
inductive InQ (L m : ℕ) : LTerm → Prop where
  | z1 : InQ L m (fvar varZ1)
  | rule_p {i j : ℕ} {M : LTerm} (hi : i < L) (hj : j < m) (hM : InQ L m M) :
      InQ L m (.app (.app (fvar (varR i)) (fvar (varP j))) M)
  | rule_eta {i j : ℕ} {M : LTerm} (hi : i < L) (hj : j < m) (hM : InQ L m M) :
      InQ L m (.app (.app (fvar (varR i)) (Term.abs (.app (fvar (varP j)) (.bvar 0)))) M)

/-- Syntactic family `R_m` (`def:ring`). -/
inductive InR (L : ℕ) : ℕ → LTerm → Prop where
  | z0 {m : ℕ} {N M : LTerm} (hM : InQ L m M) :
      InR L m (.app (.app (fvar varZ0) N) M)
  | zStar {m : ℕ} {N M : LTerm} (hfresh : varP m ∉ M.fv)
      (hM : InR L (m + 1) (M ^ fvar (varP m))) :
      InR L m (.app (.app (fvar varZStar) N) M.abs)

/-! ### Environment Substitution `applyEnv` -/

/-- Simultaneous-acting environment substitution (for environments whose domain keys are disjoint
from range free variables). -/
@[expose] def applyEnv : List (ℕ × LTerm) → LTerm → LTerm
  | [], M => M
  | p :: ps, M => (applyEnv ps M)[p.1 := p.2]

@[simp] theorem applyEnv_nil (M : LTerm) : applyEnv [] M = M := rfl
@[simp] theorem applyEnv_cons (p : ℕ × LTerm) (ps : List (ℕ × LTerm)) (M : LTerm) :
    applyEnv (p :: ps) M = (applyEnv ps M)[p.1 := p.2] := rfl

theorem applyEnv_bvar (env : List (ℕ × LTerm)) (n : ℕ) :
    applyEnv env (.bvar n) = .bvar n := by
  induction env with
  | nil => rfl
  | cons p ps ih => simp [applyEnv, ih, subst_bvar]

theorem applyEnv_app (env : List (ℕ × LTerm)) (M N : LTerm) :
    applyEnv env (.app M N) = .app (applyEnv env M) (applyEnv env N) := by
  induction env with
  | nil => rfl
  | cons p ps ih => simp only [applyEnv, ih, subst_app]

theorem applyEnv_abs (env : List (ℕ × LTerm)) (M : LTerm) :
    applyEnv env (.abs M) = .abs (applyEnv env M) := by
  induction env with
  | nil => rfl
  | cons p ps ih => simp only [applyEnv, ih, subst_abs]

theorem applyEnv_multiApp (env : List (ℕ × LTerm)) (M : LTerm) (Ns : List LTerm) :
    applyEnv env (multiApp M Ns) = multiApp (applyEnv env M) (Ns.map (applyEnv env)) := by
  induction Ns generalizing M with
  | nil => rfl
  | cons N Ns ih => simp only [multiApp, List.map_cons, ih, applyEnv_app]

theorem applyEnv_fvar_of_not_mem {env : List (ℕ × LTerm)} {x : ℕ}
    (hx : ∀ p ∈ env, p.1 ≠ x) : applyEnv env (fvar x) = fvar x := by
  induction env with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyEnv]
    rw [ih (fun q hq ↦ hx q (List.mem_cons_of_mem _ hq)), subst_fvar]
    have hne : p.1 ≠ x := hx p List.mem_cons_self
    simp [hne]

theorem applyEnv_fvar_of_mem {env : List (ℕ × LTerm)} {x : ℕ} {u : LTerm}
    (hnd : (env.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ env, ∀ q ∈ env, p.1 ∉ q.2.fv)
    (hmem : (x, u) ∈ env) :
    applyEnv env (fvar x) = u := by
  induction env with
  | nil => cases hmem
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    simp only [applyEnv]
    rcases hmem with rfl | hm
    · have hnot : ∀ q ∈ ps, q.1 ≠ x := fun q hq hEq ↦
        hnd.1 (List.mem_map.mpr ⟨q, hq, hEq⟩)
      rw [applyEnv_fvar_of_not_mem hnot, subst_fvar]
      simp
    · rw [ih hnd.2 (fun a ha b hb ↦ hdisj a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)) hm]
      exact subst_fresh p.1 u p.2 (hdisj p List.mem_cons_self (x, u) (List.mem_cons_of_mem _ hm))

theorem applyEnv_open_comm {env : List (ℕ × LTerm)} (hlc : ∀ p ∈ env, p.2.LC) (M N : LTerm) :
    applyEnv env (M ^ N) = (applyEnv env M) ^ (applyEnv env N) := by
  induction env with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyEnv]
    rw [ih (fun q hq ↦ hlc q (List.mem_cons_of_mem _ hq))]
    exact subst_open p.1 p.2 _ _ (hlc p List.mem_cons_self)

theorem applyEnv_lc {env : List (ℕ × LTerm)} {M : LTerm} (hM : M.LC)
    (hlc : ∀ p ∈ env, p.2.LC) : (applyEnv env M).LC := by
  induction env with
  | nil => exact hM
  | cons p ps ih =>
    exact subst_lc (ih fun q hq ↦ hlc q (List.mem_cons_of_mem _ hq)) (hlc p List.mem_cons_self)

theorem applyEnv_perm {env₁ env₂ : List (ℕ × LTerm)} (hperm : env₁.Perm env₂)
    (hnd : (env₁.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ env₁, ∀ q ∈ env₁, p.1 ∉ q.2.fv) (M : LTerm) :
    applyEnv env₁ M = applyEnv env₂ M := by
  have hnd₂ : (env₂.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mp hnd
  have hdisj₂ : ∀ p ∈ env₂, ∀ q ∈ env₂, p.1 ∉ q.2.fv := fun p hp q hq ↦
    hdisj p (hperm.symm.subset hp) q (hperm.symm.subset hq)
  induction M with
  | bvar n => rw [applyEnv_bvar, applyEnv_bvar]
  | fvar x =>
    by_cases hx : ∃ u, (x, u) ∈ env₁
    · obtain ⟨u, hu⟩ := hx
      rw [applyEnv_fvar_of_mem hnd hdisj hu,
        applyEnv_fvar_of_mem hnd₂ hdisj₂ (hperm.subset hu)]
    · have h1 : ∀ p ∈ env₁, p.1 ≠ x := fun p hp hEq ↦ hx ⟨p.2, hEq ▸ hp⟩
      have h2 : ∀ p ∈ env₂, p.1 ≠ x := fun p hp ↦ h1 p (hperm.symm.subset hp)
      rw [applyEnv_fvar_of_not_mem h1, applyEnv_fvar_of_not_mem h2]
  | abs b ih => simp only [applyEnv_abs, ih]
  | app l r ihl ihr => simp only [applyEnv_app, ihl, ihr]

/-- Simultaneous typing substitution for environments whose RHSs are typed in `Δ`. -/
theorem HasType.applyEnv_typing {Γ Δ : Ctx} {env : List (ℕ × LTerm)} {M : LTerm} {τ : STy}
    (hΔ : Δ✓) (hM : HasType Γ M τ)
    (henv_nd : (env.map Prod.fst).Nodup)
    (henv_disj : ∀ p ∈ env, p.1 ∉ Δ.dom)
    (henv_ty : ∀ p ∈ env, ∀ σ, ⟨p.1, σ⟩ ∈ Γ → HasType Δ p.2 σ)
    (hrest : ∀ x σ, ⟨x, σ⟩ ∈ Γ → (∀ p ∈ env, p.1 ≠ x) → ⟨x, σ⟩ ∈ Δ) :
    HasType Δ (applyEnv env M) τ := by
  induction env generalizing Γ Δ with
  | nil =>
    have hsub : ∀ p ∈ Γ, p ∈ Δ := fun ⟨x, σ⟩ hm ↦ hrest x σ hm (fun _ h ↦ by cases h)
    have hperm_sub : ∀ (A B : Ctx), A✓ → B✓ → (∀ p ∈ A, p ∈ B) →
        ∃ C : Ctx, B.Perm (A ++ C) := by
      intro A
      induction A with
      | nil => intro B _ _ _; exact ⟨B, List.Perm.refl B⟩
      | cons a as iha =>
        intro B hA hB hsub'
        have haB : a ∈ B := hsub' a List.mem_cons_self
        obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem haB
        have hperm1 : (B₁ ++ a :: B₂).Perm (a :: (B₁ ++ B₂)) := List.perm_middle
        have hB' : (a :: (B₁ ++ B₂))✓ := (List.perm_nodupKeys hperm1).mp hB
        have hndA := List.nodupKeys_cons.mp hA
        have hndB := List.nodupKeys_cons.mp hB'
        have hsub_as : ∀ p ∈ as, p ∈ B₁ ++ B₂ := by
          intro p hp
          have hpB := hsub' p (List.mem_cons_of_mem _ hp)
          have hp1 : p ∈ a :: (B₁ ++ B₂) := hperm1.subset hpB
          simp only [List.mem_cons] at hp1
          rcases hp1 with rfl | hp'
          · exact absurd (List.mem_keys.mpr ⟨_, hp⟩) hndA.1
          · exact hp'
        obtain ⟨C, hC⟩ := iha (B₁ ++ B₂) hndA.2 hndB.2 hsub_as
        exact ⟨C, hperm1.trans (hC.cons a)⟩
    obtain ⟨C, hC⟩ := hperm_sub Γ Δ hM.wf hΔ hsub
    exact (Typing.weaken hM ((List.perm_nodupKeys hC).mp hΔ)).perm hC.symm
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at henv_nd
    simp only [applyEnv]
    have hp_not_Δ : p.1 ∉ Δ.dom := henv_disj p List.mem_cons_self
    have hps_ne : ∀ q ∈ ps, q.1 ≠ p.1 := fun q hq hEq ↦
      henv_nd.1 (List.mem_map.mpr ⟨q, hq, hEq⟩)
    by_cases hpΓ : p.1 ∈ Γ.keys
    · obtain ⟨σp, hσp⟩ := List.mem_keys.mp hpΓ
      have hp_ty : HasType Δ p.2 σp := henv_ty p List.mem_cons_self σp hσp
      have hΔp : ((⟨p.1, σp⟩ :: Δ) : Ctx)✓ :=
        List.nodupKeys_cons.mpr ⟨by simpa [Context.dom] using hp_not_Δ, hΔ⟩
      have hmid : HasType (⟨p.1, σp⟩ :: Δ) (applyEnv ps M) τ := by
        refine ih (Δ := ⟨p.1, σp⟩ :: Δ) hΔp hM henv_nd.2 ?_ ?_ ?_
        · intro q hq hc
          simp only [Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert] at hc
          rcases hc with hEq | hc
          · exact hps_ne q hq hEq
          · exact henv_disj q (List.mem_cons_of_mem _ hq) hc
        · intro q hq σ hqΓ
          have hqΔ : HasType Δ q.2 σ := henv_ty q (List.mem_cons_of_mem _ hq) σ hqΓ
          have hperm : ((Δ ++ [⟨p.1, σp⟩]) : Ctx).Perm (⟨p.1, σp⟩ :: Δ) :=
            List.perm_append_singleton (⟨p.1, σp⟩ : (_ : ℕ) × STy) Δ
          exact (Typing.weaken hqΔ ((List.perm_nodupKeys hperm).mpr hΔp)).perm hperm
        · intro x σ hxΓ hne_ps
          by_cases hxp : x = p.1
          · subst hxp
            have hσeq : σ = σp := nodupKeys_eq_of_mem hM.wf hxΓ hσp
            subst hσeq; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _
              (hrest x σ hxΓ fun q hq ↦ by
                simp only [List.mem_cons] at hq
                rcases hq with rfl | hq
                · exact Ne.symm hxp
                · exact hne_ps q hq)
      exact Typing.subst_aux (Δ := []) (Γ := Δ) hmid hp_ty
    · have hmid : HasType Δ (applyEnv ps M) τ := by
        refine ih hΔ hM henv_nd.2
          (fun q hq ↦ henv_disj q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ henv_ty q (List.mem_cons_of_mem _ hq)) ?_
        intro x σ hxΓ hne_ps
        refine hrest x σ hxΓ fun q hq ↦ ?_
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · intro hEq; subst hEq; exact hpΓ (List.mem_keys.mpr ⟨σ, hxΓ⟩)
        · exact hne_ps q hq
      have hnotfv : p.1 ∉ (applyEnv ps M).fv := fun hc ↦ hp_not_Δ (hmid.fv_subset hc)
      rwa [subst_fresh _ _ _ hnotfv]

/-- Multi-step β-reduction of `multiApp (closeList xs M) vals` to `applyEnv (xs.zip vals) M`
whenever `xs` is nodup and disjoint from all `v.fv` (`v ∈ vals`). -/
theorem betaSteps_multiApp_closeList_applyEnv {xs : List ℕ} {vals : List LTerm} {M : LTerm}
    (hlen : xs.length = vals.length) (hnd : xs.Nodup) (hM : M.LC)
    (hvals_lc : ∀ v ∈ vals, v.LC)
    (hdisj : ∀ x ∈ xs, ∀ v ∈ vals, x ∉ v.fv) :
    BetaSteps (multiApp (closeList xs M) vals) (applyEnv (xs.zip vals) M) := by
  induction xs generalizing vals M with
  | nil =>
    cases vals with
    | nil => exact Relation.ReflTransGen.refl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vals =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hx_xs, hnd_xs⟩ := List.nodup_cons.mp hnd
      have hv_lc : v.LC := hvals_lc v List.mem_cons_self
      have hvals_lc' : ∀ w ∈ vals, w.LC := fun w hw ↦ hvals_lc w (List.mem_cons_of_mem _ hw)
      have hCL_lc : (closeList xs M).LC := closeList_lc xs hM
      have hAbs_lc : ((closeList xs M) ^* x).abs.LC := closeList_lc (x :: xs) hM
      have hstep1 : BetaSteps (multiApp (((closeList xs M) ^* x).abs.app v) vals)
          (multiApp ((closeList xs M)[x := v]) vals) := by
        have h := betaSteps_head_multiApp (args := vals) hAbs_lc hv_lc hvals_lc'
        rwa [close_open_to_subst _ _ _ hCL_lc hv_lc] at h
      have hpush : (closeList xs M)[x := v] = closeList xs (M[x := v]) := by
        have hgen : ∀ (ys : List ℕ) (T : LTerm), x ∉ ys → (∀ y ∈ ys, y ∉ v.fv) →
            (closeList ys T)[x := v] = closeList ys (T[x := v]) := by
          intro ys T hxys hyv
          induction ys with
          | nil => rfl
          | cons y ys ihy =>
            simp only [List.mem_cons, not_or] at hxys
            have hy_v : y ∉ v.fv := hyv y List.mem_cons_self
            have hne : x ≠ y := hxys.1
            simp only [closeList_cons, subst_abs,
              ← ihy hxys.2 (fun z hz ↦ hyv z (List.mem_cons_of_mem _ hz))]
            congr 1
            exact subst_close_comm 0 x y v (closeList ys T) hne hy_v
        exact hgen xs M hx_xs (fun y hy ↦ hdisj y (List.mem_cons_of_mem _ hy) v List.mem_cons_self)
      rw [hpush] at hstep1
      have hih := ih hlen hnd_xs (subst_lc (x := x) hM hv_lc) hvals_lc'
        (fun y hy w hw ↦ hdisj y (List.mem_cons_of_mem _ hy) w (List.mem_cons_of_mem _ hw))
      have hcomm : applyEnv (xs.zip vals) (M[x := v]) = (applyEnv (xs.zip vals) M)[x := v] := by
        have hgen : ∀ (env : List (ℕ × LTerm)) (T : LTerm),
            (∀ p ∈ env, p.1 ≠ x) → (∀ p ∈ env, x ∉ p.2.fv) → (∀ p ∈ env, p.1 ∉ v.fv) →
            applyEnv env (T[x := v]) = (applyEnv env T)[x := v] := by
          intro env T h1 h2 h3
          induction env with
          | nil => rfl
          | cons p ps ihp =>
            simp only [applyEnv]
            rw [ihp (fun q hq ↦ h1 q (List.mem_cons_of_mem _ hq))
              (fun q hq ↦ h2 q (List.mem_cons_of_mem _ hq))
              (fun q hq ↦ h3 q (List.mem_cons_of_mem _ hq))]
            exact subst_comm (applyEnv ps T) v p.2 x p.1
              (Ne.symm (h1 p List.mem_cons_self))
              (h3 p List.mem_cons_self) (h2 p List.mem_cons_self)
        refine hgen (xs.zip vals) M ?_ ?_ ?_
        · intro p hp hEq
          exact hx_xs (hEq ▸ (List.of_mem_zip hp).1)
        · intro p hp
          exact hdisj x List.mem_cons_self p.2 (List.mem_cons_of_mem _ (List.of_mem_zip hp).2)
        · intro p hp
          exact hdisj p.1 (List.mem_cons_of_mem _ (List.of_mem_zip hp).1) v List.mem_cons_self
      rw [hcomm] at hih
      exact hstep1.trans hih

theorem betaSteps_app2_absN {n : ℕ} {B A C : LTerm} (hLC : (absN (n + 2) B).LC)
    (hA : A.LC) (hC : C.LC) :
    BetaSteps (.app (.app (absN (n + 2) B) A) C) (absN n (B⟦n + 1 ↝ A⟧⟦n ↝ C⟧)) := by
  have h1 : BetaStep (.app (absN (n + 2) B) A) (absN (n + 1) (B⟦n + 1 ↝ A⟧)) := by
    have hb := Xi.base (Beta.beta hLC hA)
    change BetaStep (.app (.abs (absN (n + 1) B)) A) _
    rw [open', openRec_absN, Nat.zero_add] at hb
    exact hb
  have hLC1 : (absN (n + 1) (B⟦n + 1 ↝ A⟧)).LC := betaStep_lc_right h1
  have h2 : BetaStep (.app (absN (n + 1) (B⟦n + 1 ↝ A⟧)) C)
      (absN n (B⟦n + 1 ↝ A⟧⟦n ↝ C⟧)) := by
    have hb := Xi.base (Beta.beta hLC1 hC)
    change BetaStep (.app (.abs (absN n (B⟦n + 1 ↝ A⟧))) C) _
    rw [open', openRec_absN, Nat.zero_add] at hb
    exact hb
  exact Relation.ReflTransGen.head (Xi.appR hC h1) (Relation.ReflTransGen.single h2)

end Papers.arxiv_2602_02091
