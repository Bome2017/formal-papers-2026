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

public import Papers.arxiv_2606_23573.MetricAlpha
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic

/-!
# Core Locally Nameless Infinitary Term Operations

This module develops corecursive opening, closing, simultaneous substitution, and named
re-encoding on coinductive locally nameless infinitary terms `LNRowTerm`, supporting the
`α`-quotiented calculus `Term` in `Substitution.lean`.

## Main definitions

- `LNRowTerm.openRec`, `LNRowTerm.closeRec`: corecursive opening and closing of bound variables.
- `LNRowTerm.substEnv`: corecursive simultaneous substitution on `LNRowTerm`.
- `LNRowTerm.toRowTerm`: fresh-binder conversion from `LNRowTerm` back to named `RowTerm`.

## Main results

- `LNRowTerm.closeRec_openRec_fvar`, `LNRowTerm.openRec_closeRec`, `LNRowTerm.substEnv_openRec`,
  `LNRowTerm.substEnv_comp`: locally nameless substitution algebra.
- `LNRowTerm.toLNInf_toRowTerm`: right-inverse theorem establishing the bijection between
  `FinVarTerm / =^∞_α` and locally closed finite-FV `LNRowTerm`s.
-/

public section

namespace Papers.arxiv_2606_23573

namespace LNRowTerm

private def copyView {α : Type} (v : LNRowTerm) : LNView (LNRowTerm ⊕ α) :=
  match v.destView with
  | .bvar j => .bvar j
  | .fvar x => .fvar x
  | .abs A b => .abs A (.inl b)
  | .app a b => .app (.inl a) (.inl b)
  | .zero => .zero
  | .succ a => .succ (.inl a)
  | .cond a b => .cond (.inl a) (.inl b)

private lemma corec_copy_inl {α : Type} (g : LNRowTerm ⊕ α → LNView (LNRowTerm ⊕ α))
    (hcopy : ∀ v : LNRowTerm, g (.inl v) = copyView v) (v : LNRowTerm) :
    corec g (.inl v) = v := by
  apply bisim (fun a b => a = corec g (.inl b)) _ _ _ rfl
  intro a b hab
  subst hab
  rw [destView_corec, hcopy b]
  unfold copyView
  cases b.destView with
  | bvar _ | fvar _ => rfl
  | zero => trivial
  | abs _ _ => exact ⟨rfl, rfl⟩
  | succ _ => rfl
  | app _ _ | cond _ _ => exact ⟨rfl, rfl⟩

/-- Open bound variable index `k` with an `LNRowTerm` `u` (corecursively). -/
def openRec (k : ℕ) (u : LNRowTerm) (t : LNRowTerm) : LNRowTerm :=
  corec (fun s : LNRowTerm ⊕ (ℕ × LNRowTerm) =>
    match s with
    | .inl v => copyView v
    | .inr (j, v) =>
      match v.destView with
      | .bvar i => if i = j then copyView u else .bvar i
      | .fvar x => .fvar x
      | .abs A b => .abs A (.inr (j + 1, b))
      | .app a b => .app (.inr (j, a)) (.inr (j, b))
      | .zero => .zero
      | .succ a => .succ (.inr (j, a))
      | .cond a b => .cond (.inr (j, a)) (.inr (j, b))) (.inr (k, t))

/-- Close free variable `x` into bound variable index `k` (corecursively). -/
def closeRec (k : ℕ) (x : Var) (t : LNRowTerm) : LNRowTerm :=
  corec (fun s : ℕ × LNRowTerm =>
    match s.2.destView with
    | .bvar i => .bvar i
    | .fvar y => if y = x then .bvar s.1 else .fvar y
    | .abs A b => .abs A (s.1 + 1, b)
    | .app a b => .app (s.1, a) (s.1, b)
    | .zero => .zero
    | .succ a => .succ (s.1, a)
    | .cond a b => .cond (s.1, a) (s.1, b)) (k, t)

/-- Simultaneous substitution of `σ x` for `fvar x` in an `LNRowTerm` (corecursively). -/
def substEnv (σ : Var → LNRowTerm) (t : LNRowTerm) : LNRowTerm :=
  corec (fun s : LNRowTerm ⊕ LNRowTerm =>
    match s with
    | .inl v => copyView v
    | .inr v =>
      match v.destView with
      | .bvar j => .bvar j
      | .fvar x => copyView (σ x)
      | .abs A b => .abs A (.inr b)
      | .app a b => .app (.inr a) (.inr b)
      | .zero => .zero
      | .succ a => .succ (.inr a)
      | .cond a b => .cond (.inr a) (.inr b)) (.inr t)

@[simp]
theorem openRec_bvar_self (k : ℕ) (u : LNRowTerm) : openRec k u (bvar k) = u := by
  let f : LNRowTerm ⊕ (ℕ × LNRowTerm) → LNView (LNRowTerm ⊕ (ℕ × LNRowTerm)) := fun s =>
    match s with
    | .inl v => copyView v
    | .inr (j, v) =>
      match v.destView with
      | .bvar i => if i = j then copyView u else .bvar i
      | .fvar x => .fvar x
      | .abs A b => .abs A (.inr (j + 1, b))
      | .app a b => .app (.inr (j, a)) (.inr (j, b))
      | .zero => .zero
      | .succ a => .succ (.inr (j, a))
      | .cond a b => .cond (.inr (j, a)) (.inr (j, b))
  change corec f (.inr (k, bvar k)) = u
  rw [← corec_copy_inl f (fun _ => rfl) u]
  apply eq_of_destView_eq
  rw [destView_corec, destView_corec]
  simp [f]

@[simp]
theorem openRec_bvar_ne {k i : ℕ} (h : i ≠ k) (u : LNRowTerm) :
    openRec k u (bvar i) = bvar i :=
  eq_of_destView_eq (by unfold openRec; rw [destView_corec]; simp [h])

@[simp]
theorem openRec_fvar (k : ℕ) (u : LNRowTerm) (x : Var) :
    openRec k u (fvar x) = fvar x :=
  eq_of_destView_eq (by unfold openRec; rw [destView_corec]; simp)

@[simp]
theorem openRec_abs (k : ℕ) (u : LNRowTerm) (A : SimpleType) (t : LNRowTerm) :
    openRec k u (abs A t) = abs A (openRec (k + 1) u t) :=
  eq_of_destView_eq (by unfold openRec; rw [destView_corec]; simp)

@[simp]
theorem openRec_app (k : ℕ) (u t s : LNRowTerm) :
    openRec k u (app t s) = app (openRec k u t) (openRec k u s) :=
  eq_of_destView_eq (by unfold openRec; rw [destView_corec]; simp)

@[simp]
theorem openRec_zero (k : ℕ) (u : LNRowTerm) : openRec k u zero = zero :=
  eq_of_destView_eq (by unfold openRec; rw [destView_corec]; simp)

@[simp]
theorem openRec_succ (k : ℕ) (u t : LNRowTerm) :
    openRec k u (succ t) = succ (openRec k u t) :=
  eq_of_destView_eq (by unfold openRec; rw [destView_corec]; simp)

@[simp]
theorem openRec_cond (k : ℕ) (u t s : LNRowTerm) :
    openRec k u (cond t s) = cond (openRec k u t) (openRec k u s) :=
  eq_of_destView_eq (by unfold openRec; rw [destView_corec]; simp)

@[simp]
theorem closeRec_bvar (k : ℕ) (x : Var) (i : ℕ) : closeRec k x (bvar i) = bvar i :=
  eq_of_destView_eq (by unfold closeRec; rw [destView_corec]; simp)

@[simp]
theorem closeRec_fvar (k : ℕ) (x y : Var) :
    closeRec k x (fvar y) = if y = x then bvar k else fvar y :=
  eq_of_destView_eq (by
    unfold closeRec; rw [destView_corec]
    by_cases h : y = x <;> simp [h])

@[simp]
theorem closeRec_abs (k : ℕ) (x : Var) (A : SimpleType) (t : LNRowTerm) :
    closeRec k x (abs A t) = abs A (closeRec (k + 1) x t) :=
  eq_of_destView_eq (by unfold closeRec; rw [destView_corec]; simp)

@[simp]
theorem closeRec_app (k : ℕ) (x : Var) (t s : LNRowTerm) :
    closeRec k x (app t s) = app (closeRec k x t) (closeRec k x s) :=
  eq_of_destView_eq (by unfold closeRec; rw [destView_corec]; simp)

@[simp]
theorem closeRec_zero (k : ℕ) (x : Var) : closeRec k x zero = zero :=
  eq_of_destView_eq (by unfold closeRec; rw [destView_corec]; simp)

@[simp]
theorem closeRec_succ (k : ℕ) (x : Var) (t : LNRowTerm) :
    closeRec k x (succ t) = succ (closeRec k x t) :=
  eq_of_destView_eq (by unfold closeRec; rw [destView_corec]; simp)

@[simp]
theorem closeRec_cond (k : ℕ) (x : Var) (t s : LNRowTerm) :
    closeRec k x (cond t s) = cond (closeRec k x t) (closeRec k x s) :=
  eq_of_destView_eq (by unfold closeRec; rw [destView_corec]; simp)

@[simp]
theorem substEnv_bvar (σ : Var → LNRowTerm) (k : ℕ) : substEnv σ (bvar k) = bvar k :=
  eq_of_destView_eq (by unfold substEnv; rw [destView_corec]; simp)

@[simp]
theorem substEnv_fvar (σ : Var → LNRowTerm) (x : Var) : substEnv σ (fvar x) = σ x := by
  let f : LNRowTerm ⊕ LNRowTerm → LNView (LNRowTerm ⊕ LNRowTerm) := fun s =>
    match s with
    | .inl v => copyView v
    | .inr v =>
      match v.destView with
      | .bvar j => .bvar j
      | .fvar y => copyView (σ y)
      | .abs A b => .abs A (.inr b)
      | .app a b => .app (.inr a) (.inr b)
      | .zero => .zero
      | .succ a => .succ (.inr a)
      | .cond a b => .cond (.inr a) (.inr b)
  change corec f (.inr (fvar x)) = σ x
  rw [← corec_copy_inl f (fun _ => rfl) (σ x)]
  apply eq_of_destView_eq
  rw [destView_corec, destView_corec]
  simp [f]

@[simp]
theorem substEnv_abs (σ : Var → LNRowTerm) (A : SimpleType) (t : LNRowTerm) :
    substEnv σ (abs A t) = abs A (substEnv σ t) :=
  eq_of_destView_eq (by unfold substEnv; rw [destView_corec]; simp)

@[simp]
theorem substEnv_app (σ : Var → LNRowTerm) (t s : LNRowTerm) :
    substEnv σ (app t s) = app (substEnv σ t) (substEnv σ s) :=
  eq_of_destView_eq (by unfold substEnv; rw [destView_corec]; simp)

@[simp]
theorem substEnv_zero (σ : Var → LNRowTerm) : substEnv σ zero = zero :=
  eq_of_destView_eq (by unfold substEnv; rw [destView_corec]; simp)

@[simp]
theorem substEnv_succ (σ : Var → LNRowTerm) (t : LNRowTerm) :
    substEnv σ (succ t) = succ (substEnv σ t) :=
  eq_of_destView_eq (by unfold substEnv; rw [destView_corec]; simp)

@[simp]
theorem substEnv_cond (σ : Var → LNRowTerm) (t s : LNRowTerm) :
    substEnv σ (cond t s) = cond (substEnv σ t) (substEnv σ s) :=
  eq_of_destView_eq (by unfold substEnv; rw [destView_corec]; simp)

private lemma eq_of_dest {t : LNRowTerm} :
    (∀ k, t.destView = .bvar k → t = bvar k) ∧
    (∀ x, t.destView = .fvar x → t = fvar x) ∧
    (∀ A b, t.destView = .abs A b → t = abs A b) ∧
    (∀ a b, t.destView = .app a b → t = app a b) ∧
    (t.destView = .zero → t = zero) ∧
    (∀ a, t.destView = .succ a → t = succ a) ∧
    (∀ a b, t.destView = .cond a b → t = cond a b) :=
  ⟨fun _ h => by rw [← mkView_destView t, h]; simp,
   fun _ h => by rw [← mkView_destView t, h]; simp,
   fun _ _ h => by rw [← mkView_destView t, h]; simp,
   fun _ _ h => by rw [← mkView_destView t, h]; simp,
   fun h => by rw [← mkView_destView t, h]; simp,
   fun _ h => by rw [← mkView_destView t, h]; simp,
   fun _ _ h => by rw [← mkView_destView t, h]; simp⟩

/-- Local closure is monotone in the binder depth `k`. -/
theorem lcAt_mono {j k : ℕ} (hjk : j ≤ k) {t : LNRowTerm} (ht : t.LCAt j) : t.LCAt k := by
  rw [lcAt_iff]
  intro n
  induction n generalizing t j k with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht' := eq_of_dest.1 i hdt
      subst ht'; simp only [lcAt_bvar] at ht; simp; omega
    | fvar x => have ht' := eq_of_dest.2.1 x hdt; subst ht'; simp
    | abs A u =>
      have ht' := eq_of_dest.2.2.1 A u hdt; subst ht'
      rw [lcAt_abs] at ht
      rw [trunc_succ_abs, LNBotTerm.lcAt_abs]
      exact ih (Nat.succ_le_succ hjk) ht
    | app u v =>
      have ht' := eq_of_dest.2.2.2.1 u v hdt; subst ht'
      rw [lcAt_app_iff] at ht
      rw [trunc_succ_app, LNBotTerm.lcAt_app_iff]
      exact ⟨ih hjk ht.1, ih hjk ht.2⟩
    | zero => have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'; simp
    | succ u =>
      have ht' := eq_of_dest.2.2.2.2.2.1 u hdt; subst ht'
      rw [lcAt_succ] at ht
      rw [trunc_succ_succ, LNBotTerm.lcAt_succ]
      exact ih hjk ht
    | cond u v =>
      have ht' := eq_of_dest.2.2.2.2.2.2 u v hdt; subst ht'
      rw [lcAt_cond_iff] at ht
      rw [trunc_succ_cond, LNBotTerm.lcAt_cond_iff]
      exact ⟨ih hjk ht.1, ih hjk ht.2⟩

/-- Opening a term that is already locally closed at `k` leaves it unchanged. -/
theorem openRec_eq_self_of_lcAt {k : ℕ} {t : LNRowTerm} (ht : t.LCAt k) (u : LNRowTerm) :
    openRec k u t = t := by
  apply ext_trunc
  intro n
  induction n generalizing k t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht' := eq_of_dest.1 i hdt; subst ht'
      rw [lcAt_bvar] at ht
      rw [openRec_bvar_ne (Nat.ne_of_lt ht)]
    | fvar x => have ht' := eq_of_dest.2.1 x hdt; subst ht'; rw [openRec_fvar]
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [lcAt_abs] at ht
      rw [openRec_abs, trunc_succ_abs, trunc_succ_abs, ih ht]
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [lcAt_app_iff] at ht
      rw [openRec_app, trunc_succ_app, trunc_succ_app, ih ht.1, ih ht.2]
    | zero => have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'; rw [openRec_zero]
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [lcAt_succ] at ht
      rw [openRec_succ, trunc_succ_succ, trunc_succ_succ, ih ht]
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [lcAt_cond_iff] at ht
      rw [openRec_cond, trunc_succ_cond, trunc_succ_cond, ih ht.1, ih ht.2]

private lemma lcAt_of_structMap (f : ℕ → LNRowTerm → LNRowTerm) (hIn hOut : ℕ → ℕ)
    (hhIn : ∀ k, hIn (k + 1) = hIn k + 1) (hhOut : ∀ k, hOut (k + 1) = hOut k + 1)
    (hbvar : ∀ n k i, i < hIn k → ((f k (bvar i)).trunc (n + 1)).LCAt (hOut k))
    (hfvar : ∀ n k x, ((f k (fvar x)).trunc (n + 1)).LCAt (hOut k))
    (habs : ∀ k A b, f k (abs A b) = abs A (f (k + 1) b))
    (happ : ∀ k a b, f k (app a b) = app (f k a) (f k b))
    (hzero : ∀ k, f k zero = zero)
    (hsucc : ∀ k a, f k (succ a) = succ (f k a))
    (hcond : ∀ k a b, f k (cond a b) = cond (f k a) (f k b))
    {k : ℕ} {t : LNRowTerm} (ht : t.LCAt (hIn k)) : (f k t).LCAt (hOut k) := by
  rw [lcAt_iff]
  intro n
  induction n generalizing k t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht' := eq_of_dest.1 i hdt; subst ht'
      rw [lcAt_bvar] at ht
      exact hbvar n k i ht
    | fvar y =>
      have ht' := eq_of_dest.2.1 y hdt; subst ht'
      exact hfvar n k y
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [lcAt_abs, ← hhIn k] at ht
      rw [habs, trunc_succ_abs, LNBotTerm.lcAt_abs, ← hhOut k]
      exact ih ht
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [lcAt_app_iff] at ht
      rw [happ, trunc_succ_app, LNBotTerm.lcAt_app_iff]
      exact ⟨ih ht.1, ih ht.2⟩
    | zero =>
      have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'
      rw [hzero]; simp
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [lcAt_succ] at ht
      rw [hsucc, trunc_succ_succ, LNBotTerm.lcAt_succ]
      exact ih ht
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [lcAt_cond_iff] at ht
      rw [hcond, trunc_succ_cond, LNBotTerm.lcAt_cond_iff]
      exact ⟨ih ht.1, ih ht.2⟩

/-- Closing `x` at depth `k` increments local closure depth from `k` to `k + 1`. -/
theorem lcAt_closeRec {k : ℕ} {t : LNRowTerm} (ht : t.LCAt k) (x : Var) :
    (closeRec k x t).LCAt (k + 1) :=
  lcAt_of_structMap (fun j => closeRec j x) (fun j => j) (· + 1) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ hi => by rw [closeRec_bvar, trunc_succ_bvar, LNBotTerm.lcAt_bvar]; omega)
    (fun _ _ _ => by rw [closeRec_fvar]; split_ifs <;> simp)
    (fun _ _ _ => closeRec_abs ..) (fun _ _ _ => closeRec_app ..) (fun _ => closeRec_zero ..)
    (fun _ _ => closeRec_succ ..) (fun _ _ _ => closeRec_cond ..) ht

/-- Opening at depth `k` with a locally closed term decreases local closure depth from `k + 1`
to `k`. -/
theorem lcAt_openRec {k : ℕ} {t u : LNRowTerm} (ht : t.LCAt (k + 1)) (hu : u.LCAt 0) :
    (openRec k u t).LCAt k :=
  lcAt_of_structMap (fun j => openRec j u) (· + 1) (fun j => j) (fun _ => rfl) (fun _ => rfl)
    (fun n j i hi => by
      by_cases hij : i = j
      · subst i; rw [openRec_bvar_self]
        exact (lcAt_iff.1 (lcAt_mono (Nat.zero_le j) hu)) (n + 1)
      · rw [openRec_bvar_ne hij, trunc_succ_bvar, LNBotTerm.lcAt_bvar]; omega)
    (fun _ _ _ => by simp)
    (fun _ _ _ => openRec_abs ..) (fun _ _ _ => openRec_app ..) (fun _ => openRec_zero ..)
    (fun _ _ => openRec_succ ..) (fun _ _ _ => openRec_cond ..) ht

/-- Simultaneous substitution of locally closed terms preserves local closure. -/
theorem lcAt_substEnv {k : ℕ} {σ : Var → LNRowTerm} {t : LNRowTerm}
    (ht : t.LCAt k) (hσ : ∀ x, (σ x).LCAt 0) : (substEnv σ t).LCAt k :=
  lcAt_of_structMap (fun _ => substEnv σ) (fun j => j) (fun j => j) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ hi => by rw [substEnv_bvar, trunc_succ_bvar, LNBotTerm.lcAt_bvar]; exact hi)
    (fun n j x => by
      rw [substEnv_fvar]
      exact (lcAt_iff.1 (lcAt_mono (Nat.zero_le j) (hσ x))) (n + 1))
    (fun _ _ _ => substEnv_abs ..) (fun _ _ _ => substEnv_app ..) (fun _ => substEnv_zero ..)
    (fun _ _ => substEnv_succ ..) (fun _ _ _ => substEnv_cond ..) ht

/-- `closeRec k x (openRec k (fvar x) t) = t` when `x ∉ t.fv`. -/
theorem closeRec_openRec_fvar {k : ℕ} {x : Var} {t : LNRowTerm} (hx : x ∉ t.fv) :
    closeRec k x (openRec k (fvar x) t) = t := by
  apply ext_trunc
  intro n
  induction n generalizing k t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht' := eq_of_dest.1 i hdt; subst ht'
      by_cases hik : i = k
      · subst hik; simp
      · simp [openRec_bvar_ne hik]
    | fvar y =>
      have ht' := eq_of_dest.2.1 y hdt; subst ht'
      simp only [fv_fvar, Set.mem_singleton_iff] at hx
      simp [Ne.symm hx]
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [fv_abs] at hx
      rw [openRec_abs, closeRec_abs, trunc_succ_abs, trunc_succ_abs, ih hx]
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [fv_app, Set.mem_union, not_or] at hx
      rw [openRec_app, closeRec_app, trunc_succ_app, trunc_succ_app, ih hx.1, ih hx.2]
    | zero => have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'; simp
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [fv_succ] at hx
      rw [openRec_succ, closeRec_succ, trunc_succ_succ, trunc_succ_succ, ih hx]
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [fv_cond, Set.mem_union, not_or] at hx
      rw [openRec_cond, closeRec_cond, trunc_succ_cond, trunc_succ_cond, ih hx.1, ih hx.2]

/-- `openRec k u (closeRec k x t) = substEnv (Function.update fvar x u) t` when `t.LCAt k`. -/
theorem openRec_closeRec {k : ℕ} {x : Var} {t u : LNRowTerm} (ht : t.LCAt k) :
    openRec k u (closeRec k x t) = substEnv (Function.update fvar x u) t := by
  apply ext_trunc
  intro n
  induction n generalizing k t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht' := eq_of_dest.1 i hdt; subst ht'
      rw [lcAt_bvar] at ht
      rw [closeRec_bvar, openRec_bvar_ne (Nat.ne_of_lt ht), substEnv_bvar]
    | fvar y =>
      have ht' := eq_of_dest.2.1 y hdt; subst ht'
      rw [closeRec_fvar, substEnv_fvar]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [lcAt_abs] at ht
      rw [closeRec_abs, openRec_abs, substEnv_abs, trunc_succ_abs, trunc_succ_abs, ih ht]
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [lcAt_app_iff] at ht
      rw [closeRec_app, openRec_app, substEnv_app, trunc_succ_app, trunc_succ_app,
        ih ht.1, ih ht.2]
    | zero => have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'; simp
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [lcAt_succ] at ht
      rw [closeRec_succ, openRec_succ, substEnv_succ, trunc_succ_succ, trunc_succ_succ, ih ht]
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [lcAt_cond_iff] at ht
      rw [closeRec_cond, openRec_cond, substEnv_cond, trunc_succ_cond, trunc_succ_cond,
        ih ht.1, ih ht.2]

/-- `substEnv` distributes over `openRec` when the substituted terms are locally closed. -/
theorem substEnv_openRec (σ : Var → LNRowTerm) (hσ : ∀ x, (σ x).LCAt 0)
    (k : ℕ) (u t : LNRowTerm) :
    substEnv σ (openRec k u t) = openRec k (substEnv σ u) (substEnv σ t) := by
  apply ext_trunc
  intro n
  induction n generalizing k t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht' := eq_of_dest.1 i hdt; subst ht'
      by_cases hik : i = k
      · subst hik; simp
      · simp [openRec_bvar_ne hik]
    | fvar x =>
      have ht' := eq_of_dest.2.1 x hdt; subst ht'
      rw [openRec_fvar, substEnv_fvar, openRec_eq_self_of_lcAt (lcAt_mono (Nat.zero_le k) (hσ x))]
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [openRec_abs, substEnv_abs, substEnv_abs, openRec_abs, trunc_succ_abs, trunc_succ_abs,
        ih (k + 1) b]
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [openRec_app, substEnv_app, substEnv_app, openRec_app, trunc_succ_app, trunc_succ_app,
        ih k a, ih k b]
    | zero => have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'; simp
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [openRec_succ, substEnv_succ, substEnv_succ, openRec_succ, trunc_succ_succ,
        trunc_succ_succ, ih k a]
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [openRec_cond, substEnv_cond, substEnv_cond, openRec_cond, trunc_succ_cond,
        trunc_succ_cond, ih k a, ih k b]

/-- Composition of two simultaneous substitutions. -/
theorem substEnv_comp (σ₁ σ₂ : Var → LNRowTerm) (t : LNRowTerm) :
    substEnv σ₂ (substEnv σ₁ t) = substEnv (fun x => substEnv σ₂ (σ₁ x)) t := by
  apply ext_trunc
  intro n
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i => have ht' := eq_of_dest.1 i hdt; subst ht'; simp
    | fvar x => have ht' := eq_of_dest.2.1 x hdt; subst ht'; simp
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [substEnv_abs, substEnv_abs, substEnv_abs, trunc_succ_abs, trunc_succ_abs, ih b]
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [substEnv_app, substEnv_app, substEnv_app, trunc_succ_app, trunc_succ_app, ih a, ih b]
    | zero => have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'; simp
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [substEnv_succ, substEnv_succ, substEnv_succ, trunc_succ_succ, trunc_succ_succ, ih a]
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [substEnv_cond, substEnv_cond, substEnv_cond, trunc_succ_cond, trunc_succ_cond, ih a, ih b]

/-- Simultaneous substitution depends only on values on `t.fv`. -/
theorem substEnv_eq_of_eqOn {σ₁ σ₂ : Var → LNRowTerm} {t : LNRowTerm}
    (h : ∀ x ∈ t.fv, σ₁ x = σ₂ x) : substEnv σ₁ t = substEnv σ₂ t := by
  apply ext_trunc
  intro n
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i => have ht' := eq_of_dest.1 i hdt; subst ht'; simp
    | fvar x =>
      have ht' := eq_of_dest.2.1 x hdt; subst ht'
      rw [substEnv_fvar, substEnv_fvar, h x (by simp)]
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [substEnv_abs, substEnv_abs, trunc_succ_abs, trunc_succ_abs]
      exact congrArg _ (ih (fun x hx => h x (by rw [fv_abs]; exact hx)))
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [substEnv_app, substEnv_app, trunc_succ_app, trunc_succ_app]
      exact congrArg₂ _
        (ih (fun x hx => h x (by rw [fv_app]; exact Or.inl hx)))
        (ih (fun x hx => h x (by rw [fv_app]; exact Or.inr hx)))
    | zero => have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'; simp
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [substEnv_succ, substEnv_succ, trunc_succ_succ, trunc_succ_succ]
      exact congrArg _ (ih (fun x hx => h x (by rw [fv_succ]; exact hx)))
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [substEnv_cond, substEnv_cond, trunc_succ_cond, trunc_succ_cond]
      exact congrArg₂ _
        (ih (fun x hx => h x (by rw [fv_cond]; exact Or.inl hx)))
        (ih (fun x hx => h x (by rw [fv_cond]; exact Or.inr hx)))

/-- Identity simultaneous substitution is the identity on `LNRowTerm`. -/
theorem substEnv_fvar_id (t : LNRowTerm) : substEnv fvar t = t := by
  apply ext_trunc
  intro n
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i => have ht' := eq_of_dest.1 i hdt; subst ht'; simp
    | fvar x => have ht' := eq_of_dest.2.1 x hdt; subst ht'; simp
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [substEnv_abs, trunc_succ_abs, trunc_succ_abs, ih b]
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [substEnv_app, trunc_succ_app, trunc_succ_app, ih a, ih b]
    | zero => have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'; simp
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [substEnv_succ, trunc_succ_succ, trunc_succ_succ, ih a]
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [substEnv_cond, trunc_succ_cond, trunc_succ_cond, ih a, ih b]

/-- Free variables of `substEnv σ t` are contained in `⋃ x ∈ t.fv, (σ x).fv`. -/
theorem fv_substEnv_subset (σ : Var → LNRowTerm) (t : LNRowTerm) :
    (substEnv σ t).fv ⊆ ⋃ x ∈ t.fv, (σ x).fv := by
  intro y hy
  obtain ⟨n, hn⟩ := mem_fv_iff.1 hy
  clear hy
  induction n generalizing t with
  | zero => simp at hn
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht' := eq_of_dest.1 i hdt; subst ht'
      rw [substEnv_bvar, trunc_succ_bvar] at hn; simp at hn
    | fvar x =>
      have ht' := eq_of_dest.2.1 x hdt; subst ht'
      rw [substEnv_fvar] at hn
      exact Set.mem_biUnion (by simp) (mem_fv_iff.2 ⟨n + 1, hn⟩)
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [substEnv_abs, trunc_succ_abs, LNBotTerm.fv_abs] at hn
      rw [fv_abs]; exact ih b hn
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [substEnv_app, trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union] at hn
      rw [fv_app]
      rcases hn with ha | hb
      · obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (ih a ha)
        exact Set.mem_biUnion (Or.inl hx) hxy
      · obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (ih b hb)
        exact Set.mem_biUnion (Or.inr hx) hxy
    | zero =>
      have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'
      rw [substEnv_zero, trunc_succ_zero] at hn; simp at hn
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [substEnv_succ, trunc_succ_succ, LNBotTerm.fv_succ] at hn
      rw [fv_succ]; exact ih a hn
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [substEnv_cond, trunc_succ_cond, LNBotTerm.fv_cond, Finset.mem_union] at hn
      rw [fv_cond]
      rcases hn with ha | hb
      · obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (ih a ha)
        exact Set.mem_biUnion (Or.inl hx) hxy
      · obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (ih b hb)
        exact Set.mem_biUnion (Or.inr hx) hxy

/-- Free variables of `closeRec k x t` equal `t.fv \ {x}`. -/
theorem fv_closeRec (k : ℕ) (x : Var) (t : LNRowTerm) : (closeRec k x t).fv = t.fv \ {x} := by
  ext y
  simp only [mem_fv_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing k t with
    | zero => simp at hn
    | succ n ih =>
      cases hdt : t.destView with
      | bvar i =>
        have ht' := eq_of_dest.1 i hdt; subst ht'
        rw [closeRec_bvar, trunc_succ_bvar] at hn; simp at hn
      | fvar z =>
        have ht' := eq_of_dest.2.1 z hdt; subst ht'
        rw [closeRec_fvar] at hn
        by_cases hzx : z = x
        · simp [hzx] at hn
        · simp only [hzx, ↓reduceIte, trunc_succ_fvar, LNBotTerm.fv_fvar,
            Finset.mem_singleton] at hn
          subst hn
          exact ⟨⟨1, by simp⟩, hzx⟩
      | abs A b =>
        have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
        rw [closeRec_abs, trunc_succ_abs, LNBotTerm.fv_abs] at hn
        obtain ⟨⟨m, hm⟩, hne⟩ := ih (k + 1) b hn
        exact ⟨⟨m + 1, by simp [hm]⟩, hne⟩
      | app a b =>
        have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
        rw [closeRec_app, trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union] at hn
        rcases hn with ha | hb
        · obtain ⟨⟨m, hm⟩, hne⟩ := ih k a ha
          exact ⟨⟨m + 1, by simp [hm]⟩, hne⟩
        · obtain ⟨⟨m, hm⟩, hne⟩ := ih k b hb
          exact ⟨⟨m + 1, by simp [hm]⟩, hne⟩
      | zero =>
        have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'
        rw [closeRec_zero, trunc_succ_zero] at hn; simp at hn
      | succ a =>
        have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
        rw [closeRec_succ, trunc_succ_succ, LNBotTerm.fv_succ] at hn
        obtain ⟨⟨m, hm⟩, hne⟩ := ih k a hn
        exact ⟨⟨m + 1, by simp [hm]⟩, hne⟩
      | cond a b =>
        have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
        rw [closeRec_cond, trunc_succ_cond, LNBotTerm.fv_cond, Finset.mem_union] at hn
        rcases hn with ha | hb
        · obtain ⟨⟨m, hm⟩, hne⟩ := ih k a ha
          exact ⟨⟨m + 1, by simp [hm]⟩, hne⟩
        · obtain ⟨⟨m, hm⟩, hne⟩ := ih k b hb
          exact ⟨⟨m + 1, by simp [hm]⟩, hne⟩
  · rintro ⟨⟨n, hn⟩, hne⟩
    refine ⟨n, ?_⟩
    induction n generalizing k t with
    | zero => simp at hn
    | succ n ih =>
      cases hdt : t.destView with
      | bvar i =>
        have ht' := eq_of_dest.1 i hdt; subst ht'
        rw [trunc_succ_bvar] at hn; simp at hn
      | fvar z =>
        have ht' := eq_of_dest.2.1 z hdt; subst ht'
        rw [trunc_succ_fvar, LNBotTerm.fv_fvar, Finset.mem_singleton] at hn
        subst hn
        rw [closeRec_fvar, ite_eq_right hne, trunc_succ_fvar]; simp
      | abs A b =>
        have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
        rw [trunc_succ_abs, LNBotTerm.fv_abs] at hn
        rw [closeRec_abs, trunc_succ_abs, LNBotTerm.fv_abs]
        exact ih (k + 1) b hn
      | app a b =>
        have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
        rw [trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union] at hn
        rw [closeRec_app, trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union]
        exact hn.imp (ih k a) (ih k b)
      | zero =>
        have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'
        rw [trunc_succ_zero] at hn; simp at hn
      | succ a =>
        have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
        rw [trunc_succ_succ, LNBotTerm.fv_succ] at hn
        rw [closeRec_succ, trunc_succ_succ, LNBotTerm.fv_succ]
        exact ih k a hn
      | cond a b =>
        have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
        rw [trunc_succ_cond, LNBotTerm.fv_cond, Finset.mem_union] at hn
        rw [closeRec_cond, trunc_succ_cond, LNBotTerm.fv_cond, Finset.mem_union]
        exact hn.imp (ih k a) (ih k b)

/-- Free variables of `openRec k u t` are contained in `t.fv ∪ u.fv`. -/
theorem fv_openRec_subset (k : ℕ) (u t : LNRowTerm) :
    (openRec k u t).fv ⊆ t.fv ∪ u.fv := by
  intro y hy
  obtain ⟨n, hn⟩ := mem_fv_iff.1 hy
  clear hy
  induction n generalizing k t with
  | zero => simp at hn
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i =>
      have ht' := eq_of_dest.1 i hdt; subst ht'
      by_cases hik : i = k
      · subst i; rw [openRec_bvar_self] at hn
        exact Or.inr (mem_fv_iff.2 ⟨n + 1, hn⟩)
      · rw [openRec_bvar_ne hik, trunc_succ_bvar] at hn; simp at hn
    | fvar x =>
      have ht' := eq_of_dest.2.1 x hdt; subst ht'
      rw [openRec_fvar, trunc_succ_fvar] at hn
      exact Or.inl (mem_fv_iff.2 ⟨n + 1, by rw [trunc_succ_fvar]; exact hn⟩)
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [openRec_abs, trunc_succ_abs, LNBotTerm.fv_abs] at hn
      rw [fv_abs]; exact ih (k + 1) b hn
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [openRec_app, trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union] at hn
      rw [fv_app]
      rcases hn with ha | hb
      · exact (ih k a ha).imp Or.inl id
      · exact (ih k b hb).imp Or.inr id
    | zero =>
      have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'
      rw [openRec_zero, trunc_succ_zero] at hn; simp at hn
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [openRec_succ, trunc_succ_succ, LNBotTerm.fv_succ] at hn
      rw [fv_succ]; exact ih k a hn
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [openRec_cond, trunc_succ_cond, LNBotTerm.fv_cond, Finset.mem_union] at hn
      rw [fv_cond]
      rcases hn with ha | hb
      · exact (ih k a ha).imp Or.inl id
      · exact (ih k b hb).imp Or.inr id

/-- Depth-`n` truncation of `substEnv σ t` depends only on `trunc n t`. -/
theorem trunc_substEnv_eq_of_trunc_eq {σ : Var → LNRowTerm} {n : ℕ} {t₁ t₂ : LNRowTerm}
    (h : trunc n t₁ = trunc n t₂) :
    trunc n (substEnv σ t₁) = trunc n (substEnv σ t₂) := by
  induction n generalizing t₁ t₂ with
  | zero => simp
  | succ n ih =>
    rw [trunc_succ, trunc_succ] at h
    cases h1 : t₁.destView <;> cases h2 : t₂.destView <;>
      simp only [h1, h2, reduceCtorEq] at h
    · have ht1 := eq_of_dest.1 _ h1; have ht2 := eq_of_dest.1 _ h2; subst ht1; subst ht2
      rw [substEnv_bvar, substEnv_bvar, LNBotTerm.bvar.inj h]
    · have ht1 := eq_of_dest.2.1 _ h1; have ht2 := eq_of_dest.2.1 _ h2; subst ht1; subst ht2
      rw [substEnv_fvar, substEnv_fvar, LNBotTerm.fvar.inj h]
    · have ht1 := eq_of_dest.2.2.1 _ _ h1; have ht2 := eq_of_dest.2.2.1 _ _ h2; subst ht1; subst ht2
      rcases LNBotTerm.abs.inj h with ⟨rfl, hb⟩
      rw [substEnv_abs, substEnv_abs, trunc_succ_abs, trunc_succ_abs, ih hb]
    · have ht1 := eq_of_dest.2.2.2.1 _ _ h1; have ht2 := eq_of_dest.2.2.2.1 _ _ h2
      subst ht1; subst ht2
      rcases LNBotTerm.app.inj h with ⟨ha, hb⟩
      rw [substEnv_app, substEnv_app, trunc_succ_app, trunc_succ_app, ih ha, ih hb]
    · have ht1 := eq_of_dest.2.2.2.2.1 h1; have ht2 := eq_of_dest.2.2.2.2.1 h2
      subst ht1; subst ht2; rfl
    · have ht1 := eq_of_dest.2.2.2.2.2.1 _ h1; have ht2 := eq_of_dest.2.2.2.2.2.1 _ h2
      subst ht1; subst ht2
      rw [substEnv_succ, substEnv_succ, trunc_succ_succ, trunc_succ_succ,
        ih (LNBotTerm.succ.inj h)]
    · have ht1 := eq_of_dest.2.2.2.2.2.2 _ _ h1; have ht2 := eq_of_dest.2.2.2.2.2.2 _ _ h2
      subst ht1; subst ht2
      rcases LNBotTerm.cond.inj h with ⟨ha, hb⟩
      rw [substEnv_cond, substEnv_cond, trunc_succ_cond, trunc_succ_cond, ih ha, ih hb]

/-- Convert a locally closed `LNRowTerm` back into a named `RowTerm`, choosing fresh binder names
disjoint from `avoid`. -/
def toRowTerm (env : List Var) (avoid : Finset Var) (t : LNRowTerm) : RowTerm :=
  RowTerm.corec (fun s : List Var × Finset Var × LNRowTerm =>
    match s.2.2.destView with
    | .bvar k => .var (s.1.getD k 0)
    | .fvar x => .var x
    | .abs A b =>
      let z := firstFresh s.2.1
      .abs z A (z :: s.1, insert z s.2.1, b)
    | .app a b => .app (s.1, s.2.1, a) (s.1, s.2.1, b)
    | .zero => .zero
    | .succ a => .succ (s.1, s.2.1, a)
    | .cond a b => .cond (s.1, s.2.1, a) (s.1, s.2.1, b)) (env, avoid, t)

private lemma lookupEnv_getD_of_nodup {env : List Var} (hnodup : env.Nodup)
    {k : ℕ} (hk : k < env.length) :
    BotTerm.lookupEnv env (env.getD k 0) = .bvar k := by
  induction env generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    rw [List.nodup_cons] at hnodup
    cases k with
    | zero =>
      simp [BotTerm.lookupEnv_cons]
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      simp only [List.getD_cons_succ, BotTerm.lookupEnv_cons]
      have hmem : ys.getD k 0 ∈ ys := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        exact List.getElem_mem hk
      have hne : ys.getD k 0 ≠ y := fun h => hnodup.1 (h ▸ hmem)
      simp only [hne, ↓reduceIte, ih hnodup.2 hk]

private lemma lookupEnv_fvar_of_not_mem {env : List Var} {x : Var} (hx : x ∉ env) :
    BotTerm.lookupEnv env x = .fvar x := by
  induction env with
  | nil => exact BotTerm.lookupEnv_nil x
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [BotTerm.lookupEnv_cons, hx.1, ↓reduceIte, ih hx.2]

/-- Round-trip `toLNInf env (toRowTerm env avoid t) = t` for locally closed `t`. -/
theorem toLNInf_toRowTerm (env : List Var) (avoid : Finset Var) (t : LNRowTerm)
    (hnodup : env.Nodup)
    (henv : ∀ y ∈ env, y ∈ avoid)
    (hdisj : ∀ x ∈ t.fv, x ∉ env)
    (hfv : ∀ x ∈ t.fv, x ∈ avoid)
    (hlc : t.LCAt env.length) :
    (toRowTerm env avoid t).toLNInf env = t := by
  apply ext_trunc
  intro n
  induction n generalizing env avoid t with
  | zero => simp
  | succ n ih =>
    rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ]
    unfold toRowTerm
    rw [RowTerm.destView_corec]
    cases hdt : t.destView with
    | bvar k =>
      have ht' := eq_of_dest.1 k hdt; subst ht'
      rw [lcAt_bvar] at hlc
      rw [BotTerm.toLN_var, lookupEnv_getD_of_nodup hnodup hlc, trunc_succ_bvar]
    | fvar x =>
      have ht' := eq_of_dest.2.1 x hdt; subst ht'
      rw [BotTerm.toLN_var, lookupEnv_fvar_of_not_mem (hdisj x (by simp)), trunc_succ_fvar]
    | abs A b =>
      have ht' := eq_of_dest.2.2.1 A b hdt; subst ht'
      rw [lcAt_abs] at hlc
      rw [fv_abs] at hdisj hfv
      let z := firstFresh avoid
      have hz : z ∉ avoid := firstFresh_not_mem avoid
      rw [BotTerm.toLN_abs, trunc_succ_abs]
      congr 1
      rw [← RowTerm.trunc_toLNInf]
      exact ih (z :: env) (insert z avoid) b
        (List.nodup_cons.2 ⟨fun h => hz (henv z h), hnodup⟩)
        (fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (henv y hy'))
        (fun x hx => by
          simp only [List.mem_cons, not_or]
          exact ⟨fun hxz => hz (hxz ▸ hfv x hx), hdisj x hx⟩)
        (fun x hx => Finset.mem_insert_of_mem (hfv x hx)) hlc
    | app a b =>
      have ht' := eq_of_dest.2.2.2.1 a b hdt; subst ht'
      rw [lcAt_app_iff] at hlc
      rw [fv_app] at hdisj hfv
      rw [BotTerm.toLN_app, trunc_succ_app, ← RowTerm.trunc_toLNInf, ← RowTerm.trunc_toLNInf]
      congr 1
      · exact ih env avoid a hnodup henv (fun x hx => hdisj x (Or.inl hx))
          (fun x hx => hfv x (Or.inl hx)) hlc.1
      · exact ih env avoid b hnodup henv (fun x hx => hdisj x (Or.inr hx))
          (fun x hx => hfv x (Or.inr hx)) hlc.2
    | zero =>
      have ht' := eq_of_dest.2.2.2.2.1 hdt; subst ht'
      rw [BotTerm.toLN_zero, trunc_succ_zero]
    | succ a =>
      have ht' := eq_of_dest.2.2.2.2.2.1 a hdt; subst ht'
      rw [lcAt_succ] at hlc
      rw [fv_succ] at hdisj hfv
      rw [BotTerm.toLN_succ, trunc_succ_succ, ← RowTerm.trunc_toLNInf]
      congr 1
      exact ih env avoid a hnodup henv hdisj hfv hlc
    | cond a b =>
      have ht' := eq_of_dest.2.2.2.2.2.2 a b hdt; subst ht'
      rw [lcAt_cond_iff] at hlc
      rw [fv_cond] at hdisj hfv
      rw [BotTerm.toLN_cond, trunc_succ_cond, ← RowTerm.trunc_toLNInf, ← RowTerm.trunc_toLNInf]
      congr 1
      · exact ih env avoid a hnodup henv (fun x hx => hdisj x (Or.inl hx))
          (fun x hx => hfv x (Or.inl hx)) hlc.1
      · exact ih env avoid b hnodup henv (fun x hx => hdisj x (Or.inr hx))
          (fun x hx => hfv x (Or.inr hx)) hlc.2

end LNRowTerm

end Papers.arxiv_2606_23573
