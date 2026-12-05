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

public import Cslib.Foundations.Syntax.HasSubstitution
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2606_23573.LNCore
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic

/-!
# α-Quotiented Infinitary Terms and Capture-Avoiding Substitution

This module formalizes the quotient `Term` of `FinVarTerm` by infinitary `α`-equivalence `=^∞_α`,
its canonical equivalence with locally closed finite-free-variable `LNRowTerm`s, its `2^{-m}`
ultrametric (including completeness for bounded-free-variable Cauchy nets), and corecursive
capture-avoiding substitution (Definition 4, `def:substitution`) from Section 1 of
`arXiv:2606.23573`.

## Main definitions

- `Term`: infinitary terms with finitely many free variables up to `=^∞_α`.
- `Term.alphaTermEquiv`: canonical bijection `Quotient FinVarTerm.alphaEquivInfSetoid ≃ Term`.
- `Term.simulSubst`, `Term.subst`: simultaneous and single capture-avoiding substitution.

## Main results

- `Term.subst_var_self`, `Term.subst_var_ne`, `Term.subst_app`, `Term.subst_abs`,
  `Term.subst_zero`, `Term.subst_succ`, `Term.subst_cond`: the five equations of Definition 4.
- `Term.def_substitution_clause3_capture_witness`: witness showing that excluding `x` in Clause 3
  of Definition 4 (`z ∉ {x, y} ∪ FV(t) ∪ FV(s)`) is necessary to avoid variable capture.
- `Term.subst_comm`, `Term.simulSubst_update_subst`, `Term.trunc_subst_eq_of_trunc_eq`:
  substitution algebra and 1-Lipschitz continuity.
- `Term.exists_limit_of_eventually_trunc_eq`: completeness of `Term` for bounded-FV nets.
-/

public section

namespace Papers.arxiv_2606_23573

/-! ### `Term`: Infinitary Terms up to `=^∞_α` -/

/-- Infinitary terms with finitely many free variables, taken up to infinitary `α`-equivalence
`=^∞_α` (Section 1, line 1587), represented canonically as locally closed finite-FV locally
nameless trees. -/
@[ext]
structure Term : Type where
  /-- Canonical locally nameless coinductive tree. -/
  ln : LNRowTerm
  /-- Local closure (no dangling bound variables). -/
  lc : ln.LCAt 0
  /-- Finiteness of free variables. -/
  fv_finite : ln.fv.Finite

namespace Term

/-- Map a raw `FinVarTerm` to its `α`-equivalence class in `Term`. -/
def ofFinVar (t : FinVarTerm) : Term where
  ln := t.raw.toLNInf []
  lc := t.raw.toLNInf_lcAt []
  fv_finite := by rw [RowTerm.fv_toLNInf_nil]; exact t.fv_finite

/-- Pick a concrete `FinVarTerm` representative of a `Term`. -/
noncomputable def toFinVar (t : Term) : FinVarTerm where
  raw := LNRowTerm.toRowTerm [] t.fv_finite.toFinset t.ln
  fv_finite := by
    rw [← RowTerm.fv_toLNInf_nil]
    rw [LNRowTerm.toLNInf_toRowTerm [] t.fv_finite.toFinset t.ln List.nodup_nil
      (by simp) (by simp) (fun x hx => t.fv_finite.mem_toFinset.2 hx) t.lc]
    exact t.fv_finite

/-- Two `FinVarTerm`s have the same image in `Term` iff they are `=^∞_α`-equivalent. -/
theorem ofFinVar_eq_iff (t u : FinVarTerm) :
    ofFinVar t = ofFinVar u ↔ t.AlphaEquivInf u := by
  rw [FinVarTerm.alphaEquivInf_iff_toLNInf_eq]
  constructor
  · intro h; exact congrArg Term.ln h
  · intro h; exact Term.ext h

/-- Canonical bijection between the quotient `FinVarTerm / =^∞_α` and `Term`. -/
noncomputable def alphaTermEquiv : Quotient FinVarTerm.alphaEquivInfSetoid ≃ Term where
  toFun := Quotient.lift ofFinVar (fun _ _ h =>
    (ofFinVar_eq_iff _ _).2 (FinVarTerm.alphaEquivInfSetoid_r_iff.1 h))
  invFun t := Quotient.mk FinVarTerm.alphaEquivInfSetoid (toFinVar t)
  left_inv q := Quotient.inductionOn q (fun t => by
    apply Quotient.sound
    apply FinVarTerm.alphaEquivInfSetoid_r_iff.2
    rw [← ofFinVar_eq_iff]
    apply Term.ext
    exact LNRowTerm.toLNInf_toRowTerm [] _ _ List.nodup_nil (by simp) (by simp)
      (fun x hx => (ofFinVar t).fv_finite.mem_toFinset.2 hx) (ofFinVar t).lc)
  right_inv t := by
    apply Term.ext
    exact LNRowTerm.toLNInf_toRowTerm [] _ _ List.nodup_nil (by simp) (by simp)
      (fun x hx => t.fv_finite.mem_toFinset.2 hx) t.lc

/-- Free variables of a `Term`. -/
def fv (t : Term) : Set Var := t.ln.fv

/-- Finite set of free variables of a `Term`. -/
noncomputable def fvFinset (t : Term) : Finset Var := t.fv_finite.toFinset

@[simp]
theorem mem_fvFinset {t : Term} {x : Var} : x ∈ t.fvFinset ↔ x ∈ t.fv :=
  Set.Finite.mem_toFinset t.fv_finite

/-- Depth-`n` truncation of a `Term` (as a locally nameless finite term with `⊥`). -/
def trunc (n : ℕ) (t : Term) : LNBotTerm := t.ln.trunc n

/-- Characterization of `Term.trunc` via the underlying `LNRowTerm.trunc`. -/
theorem trunc_eq_ln_trunc (n : ℕ) (t : Term) : t.trunc n = t.ln.trunc n := by rfl

/-- Characterization of `Term.fv` via finite truncations. -/
theorem mem_fv_iff {t : Term} {x : Var} : x ∈ t.fv ↔ ∃ n, x ∈ (t.trunc n).fv :=
  LNRowTerm.mem_fv_iff

@[simp]
theorem trunc_zero (t : Term) : t.trunc 0 = .bot := by simp [trunc]

/-- Extensionality by finite truncations on `Term`. -/
theorem ext_trunc {t s : Term} (h : ∀ n, t.trunc n = s.trunc n) : t = s :=
  Term.ext (LNRowTerm.ext_trunc h)

/-- Truncation coherence on `Term`. -/
theorem trunc_eq_of_trunc_succ_eq {n : ℕ} {t s : Term}
    (h : t.trunc (n + 1) = s.trunc (n + 1)) : t.trunc n = s.trunc n :=
  LNRowTerm.trunc_eq_of_trunc_succ_eq h

/-- The `2^{-m}` ultrametric on `Term` (Definition 2, `def:cut-metric`, modulo `=^∞_α`). -/
noncomputable instance instMetricSpaceTerm : MetricSpace Term :=
  metricSpaceOfApprox trunc
    (fun _ _ => by simp)
    (fun _ _ h => ext_trunc h)

/-- Convergence in `Term` is equivalent to eventual agreement on every depth-`n` truncation. -/
theorem tendsto_iff_eventually_trunc_eq {ι : Type*} {f : ι → Term} {l : Filter ι} {a : Term} :
    Filter.Tendsto f l (nhds a) ↔ ∀ n : ℕ, ∀ᶠ i in l, (f i).trunc n = a.trunc n :=
  tendsto_metricSpaceOfApprox_iff trunc (fun _ _ => by simp)
    (fun _ _ _ h => trunc_eq_of_trunc_succ_eq h) (fun _ _ h => ext_trunc h)

/-- Variable `x` in `Term`. -/
def var (x : Var) : Term :=
  ⟨LNRowTerm.fvar x, LNRowTerm.lcAt_fvar 0 x,
    by rw [LNRowTerm.fv_fvar]; exact Set.finite_singleton x⟩

/-- Lambda abstraction `λ x : A. t` in `Term`. -/
def abs (x : Var) (A : SimpleType) (t : Term) : Term :=
  ⟨LNRowTerm.abs A (LNRowTerm.closeRec 0 x t.ln),
    (LNRowTerm.lcAt_abs 0 A _).2 (LNRowTerm.lcAt_closeRec t.lc x),
    by rw [LNRowTerm.fv_abs, LNRowTerm.fv_closeRec]; exact t.fv_finite.sdiff⟩

/-- Application `t s` in `Term`. -/
def app (t s : Term) : Term :=
  ⟨LNRowTerm.app t.ln s.ln,
    (LNRowTerm.lcAt_app_iff 0 t.ln s.ln).2 ⟨t.lc, s.lc⟩,
    by rw [LNRowTerm.fv_app]; exact t.fv_finite.union s.fv_finite⟩

/-- Numeral zero `0` in `Term`. -/
def zero : Term :=
  ⟨LNRowTerm.zero, LNRowTerm.lcAt_zero 0, by rw [LNRowTerm.fv_zero]; exact Set.finite_empty⟩

/-- Successor `succ(t)` in `Term`. -/
def succ (t : Term) : Term :=
  ⟨LNRowTerm.succ t.ln,
    (LNRowTerm.lcAt_succ 0 t.ln).2 t.lc,
    by rw [LNRowTerm.fv_succ]; exact t.fv_finite⟩

/-- Conditional `cond(t, s)` in `Term`. -/
def cond (t s : Term) : Term :=
  ⟨LNRowTerm.cond t.ln s.ln,
    (LNRowTerm.lcAt_cond_iff 0 t.ln s.ln).2 ⟨t.lc, s.lc⟩,
    by rw [LNRowTerm.fv_cond]; exact t.fv_finite.union s.fv_finite⟩

/-- Numeral `succ^n(0)` in `Term`. -/
def numeral : ℕ → Term
  | 0 => zero
  | n + 1 => succ (numeral n)

@[simp]
theorem numeral_zero : numeral 0 = zero := by rfl

@[simp]
theorem numeral_succ (n : ℕ) : numeral (n + 1) = succ (numeral n) := by rfl

instance instInhabitedTerm : Inhabited Term := ⟨zero⟩

/-- Construct an abstraction from a locally nameless body `b` satisfying `b.LCAt 1`. -/
def mkAbsLN (A : SimpleType) (b : LNRowTerm) (hlc : b.LCAt 1) (hfin : b.fv.Finite) : Term :=
  ⟨LNRowTerm.abs A b, (LNRowTerm.lcAt_abs 0 A b).2 hlc, by rw [LNRowTerm.fv_abs]; exact hfin⟩

/-- Open a locally nameless abstraction body `b` (with `b.LCAt 1`) with a `Term` `u`. -/
def openLN (b : LNRowTerm) (hlc : b.LCAt 1) (hfin : b.fv.Finite) (u : Term) : Term :=
  ⟨LNRowTerm.openRec 0 u.ln b, LNRowTerm.lcAt_openRec hlc u.lc,
    (hfin.union u.fv_finite).subset (LNRowTerm.fv_openRec_subset 0 u.ln b)⟩

/-- Case analysis view for `Term` choosing any abstraction binder outside a finite set `S`. -/
theorem cases_term_avoid (S : Finset Var) (t : Term) :
    (∃ x, t = var x) ∨
    (∃ x A u, x ∉ S ∧ t = abs x A u) ∨
    (∃ u v, t = app u v) ∨
    t = zero ∨
    (∃ u, t = succ u) ∨
    (∃ u v, t = cond u v) := by
  cases hdt : t.ln.destView with
  | bvar k =>
    have htln : t.ln = LNRowTerm.bvar k := by
      rw [← LNRowTerm.mkView_destView t.ln, hdt, LNRowTerm.mkView_bvar]
    have hlc := t.lc
    rw [htln, LNRowTerm.lcAt_bvar] at hlc
    exact (Nat.not_lt_zero k hlc).elim
  | fvar x =>
    refine Or.inl ⟨x, Term.ext ?_⟩
    rw [← LNRowTerm.mkView_destView t.ln, hdt, LNRowTerm.mkView_fvar]; rfl
  | abs A b =>
    have htln : t.ln = LNRowTerm.abs A b := by
      rw [← LNRowTerm.mkView_destView t.ln, hdt, LNRowTerm.mkView_abs]
    have hblc : b.LCAt 1 := (LNRowTerm.lcAt_abs 0 A b).1 (htln ▸ t.lc)
    have hbfv : b.fv = t.ln.fv := by rw [htln, LNRowTerm.fv_abs]
    have hbfin : b.fv.Finite := hbfv ▸ t.fv_finite
    let x := firstFresh (S ∪ hbfin.toFinset)
    have hx_all : x ∉ S ∪ hbfin.toFinset := firstFresh_not_mem _
    simp only [Finset.mem_union, not_or] at hx_all
    have hx : x ∉ b.fv := fun h => hx_all.2 (hbfin.mem_toFinset.2 h)
    let u : Term := openLN b hblc hbfin (var x)
    refine Or.inr (Or.inl ⟨x, A, u, hx_all.1, Term.ext ?_⟩)
    change t.ln =
      LNRowTerm.abs A (LNRowTerm.closeRec 0 x (LNRowTerm.openRec 0 (LNRowTerm.fvar x) b))
    rw [LNRowTerm.closeRec_openRec_fvar hx, htln]
  | app a b =>
    have htln : t.ln = LNRowTerm.app a b := by
      rw [← LNRowTerm.mkView_destView t.ln, hdt, LNRowTerm.mkView_app]
    have hlc := (LNRowTerm.lcAt_app_iff 0 a b).1 (htln ▸ t.lc)
    have hfv : t.ln.fv = a.fv ∪ b.fv := by rw [htln, LNRowTerm.fv_app]
    have hafin : a.fv.Finite := (hfv ▸ t.fv_finite).subset Set.subset_union_left
    have hbfin : b.fv.Finite := (hfv ▸ t.fv_finite).subset Set.subset_union_right
    exact Or.inr (Or.inr (Or.inl ⟨⟨a, hlc.1, hafin⟩, ⟨b, hlc.2, hbfin⟩, Term.ext htln⟩))
  | zero =>
    refine Or.inr (Or.inr (Or.inr (Or.inl (Term.ext ?_))))
    rw [← LNRowTerm.mkView_destView t.ln, hdt, LNRowTerm.mkView_zero]; rfl
  | succ a =>
    have htln : t.ln = LNRowTerm.succ a := by
      rw [← LNRowTerm.mkView_destView t.ln, hdt, LNRowTerm.mkView_succ]
    have halc : a.LCAt 0 := (LNRowTerm.lcAt_succ 0 a).1 (htln ▸ t.lc)
    have hafin : a.fv.Finite := by
      have hfv : t.ln.fv = a.fv := by rw [htln, LNRowTerm.fv_succ]
      exact hfv ▸ t.fv_finite
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a, halc, hafin⟩, Term.ext htln⟩))))
  | cond a b =>
    have htln : t.ln = LNRowTerm.cond a b := by
      rw [← LNRowTerm.mkView_destView t.ln, hdt, LNRowTerm.mkView_cond]
    have hlc := (LNRowTerm.lcAt_cond_iff 0 a b).1 (htln ▸ t.lc)
    have hfv : t.ln.fv = a.fv ∪ b.fv := by rw [htln, LNRowTerm.fv_cond]
    have hafin : a.fv.Finite := (hfv ▸ t.fv_finite).subset Set.subset_union_left
    have hbfin : b.fv.Finite := (hfv ▸ t.fv_finite).subset Set.subset_union_right
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨a, hlc.1, hafin⟩, ⟨b, hlc.2, hbfin⟩, Term.ext htln⟩))))

/-- Case analysis view for `Term`: every `Term` is one of `var`, `abs`, `app`, `zero`,
`succ`, `cond`. -/
theorem cases_term (t : Term) :
    (∃ x, t = var x) ∨
    (∃ x A u, t = abs x A u) ∨
    (∃ u v, t = app u v) ∨
    t = zero ∨
    (∃ u, t = succ u) ∨
    (∃ u v, t = cond u v) := by
  rcases cases_term_avoid ∅ t with h | ⟨x, A, u, _, h⟩ | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨x, A, u, h⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-! ### Simultaneous and Single Capture-Avoiding Substitution (Definition 4) -/

/-- Simultaneous capture-avoiding substitution `t[σ]` on `Term`. -/
def simulSubst (σ : Var → Term) (t : Term) : Term where
  ln := LNRowTerm.substEnv (fun x => (σ x).ln) t.ln
  lc := LNRowTerm.lcAt_substEnv t.lc (fun x => (σ x).lc)
  fv_finite := by
    have hsub := LNRowTerm.fv_substEnv_subset (fun x => (σ x).ln) t.ln
    exact (t.fv_finite.biUnion (fun x _ => (σ x).fv_finite)).subset hsub

/-- Underlying locally nameless representation of `t.simulSubst σ`. -/
theorem ln_simulSubst (σ : Var → Term) (t : Term) :
    (t.simulSubst σ).ln = LNRowTerm.substEnv (fun x => (σ x).ln) t.ln := by rfl

/-- Single capture-avoiding substitution `t[x := s]` on `Term`
(Definition 4, `def:substitution`). -/
def subst (t : Term) (x : Var) (s : Term) : Term :=
  simulSubst (Function.update var x s) t

/-- Single substitution expressed via simultaneous substitution. -/
theorem subst_eq_simulSubst (t : Term) (x : Var) (s : Term) :
    t.subst x s = t.simulSubst (Function.update var x s) := by rfl

instance instHasSubstitutionTerm : Cslib.HasSubstitution Term Var Term where
  subst := subst

@[simp]
theorem fv_var (x : Var) : (var x).fv = {x} := by
  simp [fv, var]

@[simp]
theorem fv_abs (x : Var) (A : SimpleType) (t : Term) : (abs x A t).fv = t.fv \ {x} := by
  simp [fv, abs, LNRowTerm.fv_closeRec]

@[simp]
theorem fv_app (t s : Term) : (app t s).fv = t.fv ∪ s.fv := by
  simp [fv, app]

@[simp]
theorem fv_zero : zero.fv = ∅ := by
  simp [fv, zero]

@[simp]
theorem fv_succ (t : Term) : (succ t).fv = t.fv := by
  simp [fv, succ]

@[simp]
theorem fv_cond (t s : Term) : (cond t s).fv = t.fv ∪ s.fv := by
  simp [fv, cond]

@[simp]
theorem fv_numeral (n : ℕ) : (numeral n).fv = ∅ := by
  induction n with
  | zero => exact fv_zero
  | succ n ih => rw [numeral, fv_succ, ih]

@[simp]
theorem ln_var (x : Var) : (var x).ln = LNRowTerm.fvar x := by rfl

@[simp]
theorem ln_abs (x : Var) (A : SimpleType) (t : Term) :
    (abs x A t).ln = LNRowTerm.abs A (LNRowTerm.closeRec 0 x t.ln) := by rfl

@[simp]
theorem ln_app (t s : Term) : (app t s).ln = LNRowTerm.app t.ln s.ln := by rfl

@[simp]
theorem ln_zero : zero.ln = LNRowTerm.zero := by rfl

@[simp]
theorem ln_succ (t : Term) : (succ t).ln = LNRowTerm.succ t.ln := by rfl

@[simp]
theorem ln_cond (t s : Term) : (cond t s).ln = LNRowTerm.cond t.ln s.ln := by rfl

@[simp]
theorem trunc_succ_var (n : ℕ) (x : Var) : (var x).trunc (n + 1) = .fvar x := by
  simp [trunc, var]

@[simp]
theorem trunc_succ_abs (n : ℕ) (x : Var) (A : SimpleType) (t : Term) :
    (abs x A t).trunc (n + 1) = .abs A ((LNRowTerm.closeRec 0 x t.ln).trunc n) := by
  simp [trunc, abs]

@[simp]
theorem trunc_succ_app (n : ℕ) (t s : Term) :
    (app t s).trunc (n + 1) = .app (t.trunc n) (s.trunc n) := by
  simp [trunc, app]

@[simp]
theorem trunc_succ_zero (n : ℕ) : zero.trunc (n + 1) = .zero := by
  simp [trunc, zero]

@[simp]
theorem trunc_succ_succ (n : ℕ) (t : Term) :
    (succ t).trunc (n + 1) = .succ (t.trunc n) := by
  simp [trunc, succ]

@[simp]
theorem trunc_succ_cond (n : ℕ) (t s : Term) :
    (cond t s).trunc (n + 1) = .cond (t.trunc n) (s.trunc n) := by
  simp [trunc, cond]

/-- Injectivity of `Term.var`. -/
theorem var_injective : Function.Injective var := fun x y h => by
  have h1 := congrArg (fun t => t.trunc 1) h
  simpa using h1

/-- Injectivity of `Term.app`. -/
theorem app_injective {t₁ s₁ t₂ s₂ : Term} (h : app t₁ s₁ = app t₂ s₂) :
    t₁ = t₂ ∧ s₁ = s₂ := by
  have hln := congrArg (fun u => u.ln.destView) h
  simp only [ln_app, LNRowTerm.destView_app, LNView.app.injEq] at hln
  exact ⟨Term.ext hln.1, Term.ext hln.2⟩

/-- Injectivity of `Term.succ`. -/
theorem succ_injective : Function.Injective succ := fun t s h => by
  apply ext_trunc
  intro n
  have h1 := congrArg (fun u => u.trunc (n + 1)) h
  simpa using h1

/-- Injectivity of `Term.cond`. -/
theorem cond_injective {t₁ s₁ t₂ s₂ : Term} (h : cond t₁ s₁ = cond t₂ s₂) :
    t₁ = t₂ ∧ s₁ = s₂ := by
  have hln := congrArg (fun u => u.ln.destView) h
  simp only [ln_cond, LNRowTerm.destView_cond, LNView.cond.injEq] at hln
  exact ⟨Term.ext hln.1, Term.ext hln.2⟩

theorem var_ne_abs {x y : Var} {A : SimpleType} {t : Term} : var x ≠ abs y A t := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem var_ne_app {x : Var} {t s : Term} : var x ≠ app t s := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem var_ne_zero {x : Var} : var x ≠ zero := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem var_ne_succ {x : Var} {t : Term} : var x ≠ succ t := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem var_ne_cond {x : Var} {t s : Term} : var x ≠ cond t s := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem abs_ne_app {x : Var} {A : SimpleType} {t u v : Term} : abs x A t ≠ app u v := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem abs_ne_zero {x : Var} {A : SimpleType} {t : Term} : abs x A t ≠ zero := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem abs_ne_succ {x : Var} {A : SimpleType} {t u : Term} : abs x A t ≠ succ u := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem abs_ne_cond {x : Var} {A : SimpleType} {t u v : Term} : abs x A t ≠ cond u v := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem app_ne_zero {t s : Term} : app t s ≠ zero := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem app_ne_succ {t s u : Term} : app t s ≠ succ u := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem app_ne_cond {t s u v : Term} : app t s ≠ cond u v := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem zero_ne_succ {t : Term} : zero ≠ succ t := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem zero_ne_cond {t s : Term} : zero ≠ cond t s := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

theorem succ_ne_cond {t u v : Term} : succ t ≠ cond u v := fun h => by
  have h1 := congrArg (trunc 1) h; simp at h1

/-- Injectivity of `Term.numeral`. -/
theorem numeral_injective : Function.Injective numeral := by
  intro a b h
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      have h1 := congrArg (fun u => u.trunc 1) h
      simp [numeral, trunc, zero, succ] at h1
  | succ a ih =>
    cases b with
    | zero =>
      have h1 := congrArg (fun u => u.trunc 1) h
      simp [numeral, trunc, zero, succ] at h1
    | succ b =>
      exact congrArg Nat.succ (ih (succ_injective h))

/-- `α`-renaming of a lambda abstraction: `λ y : A. t = λ z : A. t[y := z]` for `z ∉ t.fv \ {y}`. -/
theorem abs_alpha_rename {y z : Var} {A : SimpleType} {t : Term} (hz : z ∉ t.fv \ {y}) :
    abs y A t = abs z A (t.subst y (var z)) := by
  apply Term.ext
  change LNRowTerm.abs A (LNRowTerm.closeRec 0 y t.ln) =
    LNRowTerm.abs A (LNRowTerm.closeRec 0 z
      (LNRowTerm.substEnv (fun w => (Function.update var y (var z) w).ln) t.ln))
  congr 1
  have hfn : (fun w => (Function.update var y (var z) w).ln) =
      Function.update LNRowTerm.fvar y (LNRowTerm.fvar z) := by
    funext w; by_cases h : w = y <;> simp [h, var]
  rw [hfn, ← LNRowTerm.openRec_closeRec t.lc]
  have hz' : z ∉ (LNRowTerm.closeRec 0 y t.ln).fv := by
    rw [LNRowTerm.fv_closeRec]
    exact hz
  exact (LNRowTerm.closeRec_openRec_fvar hz').symm

/-- Abstraction equality on the same binder variable reduces to body equality. -/
theorem abs_eq_abs_same_iff (x : Var) (A B : SimpleType) (t u : Term) :
    abs x A t = abs x B u ↔ A = B ∧ t = u := by
  constructor
  · intro h
    have h1 := congrArg (fun w => w.ln.destView) h
    simp only [abs, LNRowTerm.destView_abs, LNView.abs.injEq] at h1
    rcases h1 with ⟨rfl, hc⟩
    refine ⟨rfl, Term.ext ?_⟩
    have hopen := congrArg (LNRowTerm.openRec 0 (LNRowTerm.fvar x)) hc
    rw [LNRowTerm.openRec_closeRec t.lc, LNRowTerm.openRec_closeRec u.lc] at hopen
    have hid : Function.update LNRowTerm.fvar x (LNRowTerm.fvar x) = LNRowTerm.fvar := by
      funext w; by_cases hw : w = x <;> simp [hw]
    rw [hid, LNRowTerm.substEnv_fvar_id, LNRowTerm.substEnv_fvar_id] at hopen
    exact hopen
  · rintro ⟨rfl, rfl⟩; rfl

/-- Simultaneous substitution on `var`. -/
@[simp]
theorem simulSubst_var (σ : Var → Term) (x : Var) : (var x).simulSubst σ = σ x :=
  Term.ext (LNRowTerm.substEnv_fvar _ x)

/-- Simultaneous substitution on `app`. -/
@[simp]
theorem simulSubst_app (σ : Var → Term) (t s : Term) :
    (app t s).simulSubst σ = app (t.simulSubst σ) (s.simulSubst σ) :=
  Term.ext (LNRowTerm.substEnv_app _ _ _)

/-- Simultaneous substitution on `zero`. -/
@[simp]
theorem simulSubst_zero (σ : Var → Term) : zero.simulSubst σ = zero :=
  Term.ext (LNRowTerm.substEnv_zero _)

/-- Simultaneous substitution on `succ`. -/
@[simp]
theorem simulSubst_succ (σ : Var → Term) (t : Term) :
    (succ t).simulSubst σ = succ (t.simulSubst σ) :=
  Term.ext (LNRowTerm.substEnv_succ _ _)

/-- Simultaneous substitution on `cond`. -/
@[simp]
theorem simulSubst_cond (σ : Var → Term) (t s : Term) :
    (cond t s).simulSubst σ = cond (t.simulSubst σ) (s.simulSubst σ) :=
  Term.ext (LNRowTerm.substEnv_cond _ _ _)

/-- Simultaneous substitution on `abs`: for any `z` fresh for `t` (other than `y`) and for
`σ w` (`w ∈ t.fv \ {y}`), `(λ y : A. t)[σ] = λ z : A. t[σ[y := z]]`. -/
theorem simulSubst_abs (σ : Var → Term) (y z : Var) (A : SimpleType) (t : Term)
    (hz_t : z ∉ t.fv \ {y}) (hz_σ : ∀ w ∈ t.fv, w ≠ y → z ∉ (σ w).fv) :
    (abs y A t).simulSubst σ = abs z A (t.simulSubst (Function.update σ y (var z))) := by
  apply Term.ext
  change LNRowTerm.substEnv (fun w => (σ w).ln) (LNRowTerm.abs A (LNRowTerm.closeRec 0 y t.ln)) =
    LNRowTerm.abs A (LNRowTerm.closeRec 0 z
      (LNRowTerm.substEnv (fun w => (Function.update σ y (var z) w).ln) t.ln))
  rw [LNRowTerm.substEnv_abs]
  congr 1
  let σ' : Var → LNRowTerm := Function.update (fun w => (σ w).ln) z (LNRowTerm.fvar z)
  have hσ'_lc : ∀ w, (σ' w).LCAt 0 := by
    intro w
    by_cases hw : w = z
    · subst w; simp only [σ', Function.update_self]; exact (var z).lc
    · simp only [σ', Function.update_of_ne hw]; exact (σ w).lc
  have heq_close :
      LNRowTerm.substEnv (fun w => (σ w).ln) (LNRowTerm.closeRec 0 y t.ln) =
        LNRowTerm.substEnv σ' (LNRowTerm.closeRec 0 y t.ln) := by
    apply LNRowTerm.substEnv_eq_of_eqOn
    intro w hw
    rw [LNRowTerm.fv_closeRec] at hw
    have hwz : w ≠ z := fun h => hz_t (h ▸ hw)
    simp [σ', hwz]
  have hopen :
      LNRowTerm.openRec 0 (LNRowTerm.fvar z)
          (LNRowTerm.substEnv (fun w => (σ w).ln) (LNRowTerm.closeRec 0 y t.ln)) =
        LNRowTerm.substEnv (fun w => (Function.update σ y (var z) w).ln) t.ln := by
    rw [heq_close]
    have hfz : LNRowTerm.fvar z = LNRowTerm.substEnv σ' (LNRowTerm.fvar z) := by
      simp [σ']
    conv_lhs => rw [hfz]
    rw [← LNRowTerm.substEnv_openRec σ' hσ'_lc, LNRowTerm.openRec_closeRec t.lc,
      LNRowTerm.substEnv_comp]
    apply LNRowTerm.substEnv_eq_of_eqOn
    intro w hw
    by_cases hwy : w = y
    · subst hwy; simp [σ', var]
    · have hwz : w ≠ z := fun h => hz_t ⟨h ▸ hw, h ▸ hwy⟩
      simp [σ', hwy, hwz]
  have hz_not_fv :
      z ∉ (LNRowTerm.substEnv (fun w => (σ w).ln) (LNRowTerm.closeRec 0 y t.ln)).fv := by
    intro hzmem
    have hsub := LNRowTerm.fv_substEnv_subset (fun w => (σ w).ln)
      (LNRowTerm.closeRec 0 y t.ln) hzmem
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 hsub
    rw [LNRowTerm.fv_closeRec, Set.mem_sdiff, Set.mem_singleton_iff] at hw
    exact hz_σ w hw.1 hw.2 hzw
  rw [← hopen, LNRowTerm.closeRec_openRec_fvar hz_not_fv]

/-- Simultaneous substitution depends only on values on `t.fv`. -/
theorem simulSubst_eq_of_eqOn {σ₁ σ₂ : Var → Term} {t : Term}
    (h : ∀ x ∈ t.fv, σ₁ x = σ₂ x) : t.simulSubst σ₁ = t.simulSubst σ₂ :=
  Term.ext (LNRowTerm.substEnv_eq_of_eqOn (fun x hx => congrArg Term.ln (h x hx)))

/-- Identity simultaneous substitution leaves `t` unchanged. -/
@[simp]
theorem simulSubst_var_id (t : Term) : t.simulSubst var = t :=
  Term.ext (LNRowTerm.substEnv_fvar_id t.ln)

/-- Composition of two simultaneous substitutions. -/
theorem simulSubst_comp (σ₁ σ₂ : Var → Term) (t : Term) :
    (t.simulSubst σ₁).simulSubst σ₂ = t.simulSubst (fun x => (σ₁ x).simulSubst σ₂) :=
  Term.ext (LNRowTerm.substEnv_comp _ _ _)

/-- Clause 1a of Definition 4 (`def:substitution`): `x[x := s] = s`. -/
@[simp]
theorem subst_var_self (x : Var) (s : Term) : (var x).subst x s = s := by
  simp [subst]

/-- Clause 1b of Definition 4 (`def:substitution`): `y[x := s] = y` for `y ≠ x`. -/
@[simp]
theorem subst_var_ne {x y : Var} (h : y ≠ x) (s : Term) : (var y).subst x s = var y := by
  simp [subst, h]

/-- Clause 2 of Definition 4 (`def:substitution`): `(t t')[x := s] = (t[x := s])(t'[x := s])`. -/
@[simp]
theorem subst_app (t t' : Term) (x : Var) (s : Term) :
    (app t t').subst x s = app (t.subst x s) (t'.subst x s) :=
  simulSubst_app _ _ _

/-- Clause 3 of Definition 4 (`def:substitution`, repaired with `z ∉ {x, y} ∪ FV(t) ∪ FV(s)`):
`(λ y : A. t)[x := s] = λ z : A. (t[y := z])[x := s]`. -/
theorem subst_abs (y z x : Var) (A : SimpleType) (t s : Term)
    (hzy : z ≠ y) (hzx : z ≠ x) (hzt : z ∉ t.fv) (hzs : z ∉ s.fv) :
    (abs y A t).subst x s = abs z A ((t.subst y (var z)).subst x s) := by
  unfold subst
  rw [simulSubst_abs _ y z A t (fun h => hzt h.1)]
  · congr 1
    rw [simulSubst_comp]
    apply simulSubst_eq_of_eqOn
    intro w _
    by_cases hwy : w = y
    · subst hwy; simp [hzx]
    · by_cases hwx : w = x
      · subst hwx; simp [hwy]
      · simp [hwy, hwx]
  · intro w _ hwy
    by_cases hwx : w = x
    · subst hwx; simp [hzs]
    · simp only [Function.update_of_ne hwx, fv_var, Set.mem_singleton_iff]
      intro hzw
      subst hzw
      exact hzt (by assumption)

/-- Simplified abstraction substitution when `y ≠ x` and `y ∉ s.fv`. -/
theorem subst_abs_fresh {y x : Var} (hyx : y ≠ x) {A : SimpleType} {t s : Term}
    (hys : y ∉ s.fv) : (abs y A t).subst x s = abs y A (t.subst x s) := by
  unfold subst
  rw [simulSubst_abs _ y y A t (by simp)]
  · congr 1
    apply simulSubst_eq_of_eqOn
    intro w _
    by_cases hwy : w = y
    · subst hwy; simp [hyx]
    · simp [hwy]
  · intro w _ hwy
    by_cases hwx : w = x
    · subst hwx; simp [hys]
    · simp [hwx, hwy.symm]

/-- Shadowed abstraction substitution: `(λ x : A. t)[x := s] = λ x : A. t`. -/
@[simp]
theorem subst_abs_self (x : Var) (A : SimpleType) (t s : Term) :
    (abs x A t).subst x s = abs x A t := by
  unfold subst
  rw [simulSubst_abs _ x x A t (by simp)]
  · congr 1
    have hid : Function.update (Function.update var x s) x (var x) = var := by
      funext w; by_cases hw : w = x <;> simp [hw]
    rw [hid, simulSubst_var_id]
  · intro w _ hwx
    simp [hwx, Ne.symm hwx]

/-- Clause 4a of Definition 4 (`def:substitution`): `0[x := s] = 0`. -/
@[simp]
theorem subst_zero (x : Var) (s : Term) : zero.subst x s = zero :=
  simulSubst_zero _

/-- Clause 4b of Definition 4 (`def:substitution`): `succ(t)[x := s] = succ(t[x := s])`. -/
@[simp]
theorem subst_succ (t : Term) (x : Var) (s : Term) :
    (succ t).subst x s = succ (t.subst x s) :=
  simulSubst_succ _ _

/-- Clause 5 of Definition 4 (`def:substitution`):
`cond(t, t')[x := s] = cond(t[x := s], t'[x := s])`. -/
@[simp]
theorem subst_cond (t t' : Term) (x : Var) (s : Term) :
    (cond t t').subst x s = cond (t.subst x s) (t'.subst x s) :=
  simulSubst_cond _ _ _

/-- Substituting `x` for `x` is the identity. -/
@[simp]
theorem subst_id (t : Term) (x : Var) : t.subst x (var x) = t := by
  unfold subst
  have hid : Function.update var x (var x) = var := by
    funext w; by_cases hw : w = x <;> simp [hw]
  rw [hid, simulSubst_var_id]

/-- Substituting for a variable not free in `t` leaves `t` unchanged. -/
theorem subst_of_not_mem_fv {t : Term} {x : Var} (hx : x ∉ t.fv) (s : Term) :
    t.subst x s = t := by
  unfold subst
  rw [simulSubst_eq_of_eqOn (σ₂ := var)]
  · exact simulSubst_var_id t
  · intro w hw
    have hwx : w ≠ x := fun h => hx (h ▸ hw)
    simp [hwx]

/-- Free variables of `t[x := s]` are contained in `(t.fv \ {x}) ∪ s.fv`. -/
theorem fv_subst_subset (t : Term) (x : Var) (s : Term) :
    (t.subst x s).fv ⊆ (t.fv \ {x}) ∪ s.fv := by
  intro y hy
  have hsub := LNRowTerm.fv_substEnv_subset (fun w => (Function.update var x s w).ln) t.ln hy
  obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.1 hsub
  by_cases hwx : w = x
  · subst hwx
    simp only [Function.update_self] at hyw
    exact Or.inr hyw
  · simp only [Function.update_of_ne hwx] at hyw
    have hyw' : y ∈ (var w).fv := hyw
    rw [fv_var, Set.mem_singleton_iff] at hyw'
    subst hyw'
    exact Or.inl ⟨hw, hwx⟩

/-- Substitution commutation lemma: if `x ≠ y` and `x ∉ u.fv`, then
`t[x := s][y := u] = t[y := u][x := s[y := u]]`. -/
theorem subst_comm (t s u : Term) {x y : Var} (hxy : x ≠ y) (hxu : x ∉ u.fv) :
    (t.subst x s).subst y u = (t.subst y u).subst x (s.subst y u) := by
  unfold subst
  rw [simulSubst_comp, simulSubst_comp]
  apply simulSubst_eq_of_eqOn
  intro w _
  by_cases hwx : w = x
  · subst hwx; simp [hxy]
  · by_cases hwy : w = y
    · subst hwy
      simp only [Function.update_of_ne (Ne.symm hxy), Function.update_self, simulSubst_var]
      exact (subst_of_not_mem_fv hxu _).symm
    · simp [hwx, hwy]

/-- Beta-reduction under simultaneous substitution: for any `z` fresh for `t \ {x}` and for
`σ w` (`w ∈ t.fv \ {x}`), `((t[σ[x := z]])[z := a]) = t[σ[x := a]]`. -/
theorem simulSubst_update_subst (σ : Var → Term) (x z : Var) (t a : Term)
    (hz_t : z ∉ t.fv \ {x}) (hz_σ : ∀ w ∈ t.fv, w ≠ x → z ∉ (σ w).fv) :
    (t.simulSubst (Function.update σ x (var z))).subst z a =
      t.simulSubst (Function.update σ x a) := by
  unfold subst
  rw [simulSubst_comp]
  apply simulSubst_eq_of_eqOn
  intro w hw
  by_cases hwx : w = x
  · subst hwx; simp
  · simp only [Function.update_of_ne hwx]
    exact subst_of_not_mem_fv (hz_σ w hw hwx) a

/-- Depth-`n` truncation of `t[σ]` depends only on `t.trunc n`. -/
theorem trunc_simulSubst_eq_of_trunc_eq (σ : Var → Term) {n : ℕ} {t₁ t₂ : Term}
    (h : t₁.trunc n = t₂.trunc n) :
    (t₁.simulSubst σ).trunc n = (t₂.simulSubst σ).trunc n :=
  LNRowTerm.trunc_substEnv_eq_of_trunc_eq h

/-- Depth-`n` truncation of `t[x := s]` depends only on `t.trunc n` (1-Lipschitz continuity). -/
theorem trunc_subst_eq_of_trunc_eq (x : Var) (s : Term) {n : ℕ} {t₁ t₂ : Term}
    (h : t₁.trunc n = t₂.trunc n) :
    (t₁.subst x s).trunc n = (t₂.subst x s).trunc n :=
  trunc_simulSubst_eq_of_trunc_eq _ h

/-- Witness for `## Formalization Notes` (Clause 3 of Definition 4, `def:substitution`):
if `x` is omitted from the forbidden set `{x, y} ∪ FV(t) ∪ FV(s)` and `x = 0` is the first
variable not in `{y} ∪ FV(t) ∪ FV(s)` (for `y = 1`, `t = var 1`, `s = zero`), then picking
`z = firstFresh ({y} ∪ FV(t) ∪ FV(s))` yields `z = 0 = x`, so `λ z : N. (t[y := z])[x := s]`
captures `z` and evaluates to `λ 0 : N. 0`, which is not equal to the true capture-avoiding
substitution `(λ 1 : N. 1)[0 := 0] = λ 1 : N. 1`. -/
theorem def_substitution_clause3_capture_witness :
    let x : Var := 0
    let y : Var := 1
    let t : Term := var y
    let s : Term := zero
    let z : Var := firstFresh ({y} ∪ t.fvFinset ∪ s.fvFinset)
    z = x ∧
      abs z .nat ((t.subst y (var z)).subst x s) ≠ (abs y .nat t).subst x s := by
  dsimp only
  have hS : ({1} ∪ (var 1).fvFinset ∪ zero.fvFinset : Finset Var) = {1} := by
    ext w
    simp
  have hz : firstFresh ({1} ∪ (var 1).fvFinset ∪ zero.fvFinset) = 0 := by
    rw [hS]
    exact Nat.eq_zero_of_le_zero (firstFresh_le_of_not_mem (by simp))
  refine ⟨hz, ?_⟩
  rw [hz, subst_var_self, subst_var_self]
  rw [subst_abs_fresh (by decide : (1 : Var) ≠ 0) (by simp),
    subst_var_ne (by decide : (1 : Var) ≠ 0)]
  intro hEq
  have h2 := congrArg (fun u => u.trunc 2) hEq
  have hL : (abs 0 .nat zero).trunc 2 = LNBotTerm.abs .nat .zero := by
    simp [trunc, abs, zero]
  have hR : (abs 1 .nat (var 1)).trunc 2 = LNBotTerm.abs .nat (.bvar 0) := by
    simp [trunc, abs, var]
  rw [hL, hR] at h2
  exact nomatch h2

/-! ### Completeness of `Term` for Bounded-Free-Variable Cauchy Nets -/

/-- Rebuild an `LNRowTerm` from a coherent family of depth-`n` truncations `a : ℕ → LNBotTerm`. -/
private def lnRowTermOfApprox (a : ℕ → LNBotTerm) : LNRowTerm :=
  LNRowTerm.corec (fun p : ℕ → LNBotTerm =>
    match p 1 with
    | .bvar k => .bvar k
    | .fvar x => .fvar x
    | .abs A _ => .abs A (fun n =>
        match p (n + 1) with
        | .abs _ b => b
        | _ => .bot)
    | .app _ _ => .app
        (fun n => match p (n + 1) with | .app u _ => u | _ => .bot)
        (fun n => match p (n + 1) with | .app _ v => v | _ => .bot)
    | .zero => .zero
    | .succ _ => .succ (fun n => match p (n + 1) with | .succ u => u | _ => .bot)
    | .cond _ _ => .cond
        (fun n => match p (n + 1) with | .cond u _ => u | _ => .bot)
        (fun n => match p (n + 1) with | .cond _ v => v | _ => .bot)
    | .bot => .zero) a

private lemma destView_lnRowTermOfApprox (a : ℕ → LNBotTerm) :
    (lnRowTermOfApprox a).destView =
      match a 1 with
      | .bvar k => .bvar k
      | .fvar x => .fvar x
      | .abs A _ => .abs A (lnRowTermOfApprox (fun n =>
          match a (n + 1) with
          | .abs _ b => b
          | _ => .bot))
      | .app _ _ => .app
          (lnRowTermOfApprox (fun n => match a (n + 1) with | .app u _ => u | _ => .bot))
          (lnRowTermOfApprox (fun n => match a (n + 1) with | .app _ v => v | _ => .bot))
      | .zero => .zero
      | .succ _ => .succ
          (lnRowTermOfApprox (fun n => match a (n + 1) with | .succ u => u | _ => .bot))
      | .cond _ _ => .cond
          (lnRowTermOfApprox (fun n => match a (n + 1) with | .cond u _ => u | _ => .bot))
          (lnRowTermOfApprox (fun n => match a (n + 1) with | .cond _ v => v | _ => .bot))
      | .bot => .zero := by
  unfold lnRowTermOfApprox
  rw [LNRowTerm.destView_corec]
  cases a 1 <;> rfl

private lemma trunc_lnRowTermOfApprox {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → LNRowTerm} {a : ℕ → LNBotTerm}
    (ha : ∀ n, ∀ᶠ i in l, (f i).trunc n = a n) :
    ∀ n, (lnRowTermOfApprox a).trunc n = a n := by
  intro n
  induction n generalizing a f with
  | zero =>
    obtain ⟨i, hi⟩ := (ha 0).exists
    rw [LNRowTerm.trunc_zero, ← hi, LNRowTerm.trunc_zero]
  | succ n ih =>
    rw [LNRowTerm.trunc_succ, destView_lnRowTermOfApprox]
    obtain ⟨i₀, hi₀⟩ := ((ha 1).and (ha (n + 1))).exists
    have h1 : (f i₀).trunc 1 = a 1 := hi₀.1
    cases hdt : (f i₀).destView with
    | bvar k =>
      have ha1 : a 1 = .bvar k := by rw [← h1, LNRowTerm.trunc_succ, hdt]
      have han : a (n + 1) = .bvar k := by rw [← hi₀.2, LNRowTerm.trunc_succ, hdt]
      simp [ha1, han]
    | fvar x =>
      have ha1 : a 1 = .fvar x := by rw [← h1, LNRowTerm.trunc_succ, hdt]
      have han : a (n + 1) = .fvar x := by rw [← hi₀.2, LNRowTerm.trunc_succ, hdt]
      simp [ha1, han]
    | abs A b =>
      have ha1 : a 1 = .abs A .bot := by rw [← h1, LNRowTerm.trunc_succ, hdt]; simp
      have han : a (n + 1) = .abs A (b.trunc n) := by rw [← hi₀.2, LNRowTerm.trunc_succ, hdt]
      simp only [ha1]
      let f' : ι → LNRowTerm := fun i => match (f i).destView with | .abs _ b' => b' | _ => .zero
      let a' : ℕ → LNBotTerm := fun m => match a (m + 1) with | .abs _ c => c | _ => .bot
      have ha' : ∀ m, ∀ᶠ i in l, (f' i).trunc m = a' m := by
        intro m
        filter_upwards [ha 1, ha (m + 1)] with i hi1 him
        have hi1' : (f i).trunc 1 = .abs A .bot := hi1.trans ha1
        rw [LNRowTerm.trunc_succ] at hi1'
        cases hdi : (f i).destView with
        | abs A' b' =>
          simp only [f', a', hdi]
          rw [LNRowTerm.trunc_succ, hdi] at him
          rw [← him]
        | _ => simp [hdi] at hi1'
      have hrec : (lnRowTermOfApprox a').trunc n = a' n := ih ha'
      change LNBotTerm.abs A ((lnRowTermOfApprox a').trunc n) = a (n + 1)
      rw [hrec]
      simp only [a', han]
    | app u v =>
      have ha1 : a 1 = .app .bot .bot := by rw [← h1, LNRowTerm.trunc_succ, hdt]; simp
      have han : a (n + 1) = .app (u.trunc n) (v.trunc n) := by
        rw [← hi₀.2, LNRowTerm.trunc_succ, hdt]
      simp only [ha1]
      let fL : ι → LNRowTerm := fun i => match (f i).destView with | .app u' _ => u' | _ => .zero
      let fR : ι → LNRowTerm := fun i => match (f i).destView with | .app _ v' => v' | _ => .zero
      let aL : ℕ → LNBotTerm := fun m => match a (m + 1) with | .app u' _ => u' | _ => .bot
      let aR : ℕ → LNBotTerm := fun m => match a (m + 1) with | .app _ v' => v' | _ => .bot
      have haL : ∀ m, ∀ᶠ i in l, (fL i).trunc m = aL m := by
        intro m
        filter_upwards [ha 1, ha (m + 1)] with i hi1 him
        have hi1' : (f i).trunc 1 = .app .bot .bot := hi1.trans ha1
        rw [LNRowTerm.trunc_succ] at hi1'
        cases hdi : (f i).destView with
        | app u' v' =>
          simp only [fL, aL, hdi]
          rw [LNRowTerm.trunc_succ, hdi] at him
          rw [← him]
        | _ => simp [hdi] at hi1'
      have haR : ∀ m, ∀ᶠ i in l, (fR i).trunc m = aR m := by
        intro m
        filter_upwards [ha 1, ha (m + 1)] with i hi1 him
        have hi1' : (f i).trunc 1 = .app .bot .bot := hi1.trans ha1
        rw [LNRowTerm.trunc_succ] at hi1'
        cases hdi : (f i).destView with
        | app u' v' =>
          simp only [fR, aR, hdi]
          rw [LNRowTerm.trunc_succ, hdi] at him
          rw [← him]
        | _ => simp [hdi] at hi1'
      have hrecL : (lnRowTermOfApprox aL).trunc n = aL n := ih haL
      have hrecR : (lnRowTermOfApprox aR).trunc n = aR n := ih haR
      change LNBotTerm.app ((lnRowTermOfApprox aL).trunc n)
        ((lnRowTermOfApprox aR).trunc n) = a (n + 1)
      rw [hrecL, hrecR]
      simp only [aL, aR, han]
    | zero =>
      have ha1 : a 1 = .zero := by rw [← h1, LNRowTerm.trunc_succ, hdt]
      have han : a (n + 1) = .zero := by rw [← hi₀.2, LNRowTerm.trunc_succ, hdt]
      simp [ha1, han]
    | succ u =>
      have ha1 : a 1 = .succ .bot := by rw [← h1, LNRowTerm.trunc_succ, hdt]; simp
      have han : a (n + 1) = .succ (u.trunc n) := by rw [← hi₀.2, LNRowTerm.trunc_succ, hdt]
      simp only [ha1]
      let f' : ι → LNRowTerm := fun i => match (f i).destView with | .succ u' => u' | _ => .zero
      let a' : ℕ → LNBotTerm := fun m => match a (m + 1) with | .succ c => c | _ => .bot
      have ha' : ∀ m, ∀ᶠ i in l, (f' i).trunc m = a' m := by
        intro m
        filter_upwards [ha 1, ha (m + 1)] with i hi1 him
        have hi1' : (f i).trunc 1 = .succ .bot := hi1.trans ha1
        rw [LNRowTerm.trunc_succ] at hi1'
        cases hdi : (f i).destView with
        | succ u' =>
          simp only [f', a', hdi]
          rw [LNRowTerm.trunc_succ, hdi] at him
          rw [← him]
        | _ => simp [hdi] at hi1'
      have hrec : (lnRowTermOfApprox a').trunc n = a' n := ih ha'
      change LNBotTerm.succ ((lnRowTermOfApprox a').trunc n) = a (n + 1)
      rw [hrec]
      simp only [a', han]
    | cond u v =>
      have ha1 : a 1 = .cond .bot .bot := by rw [← h1, LNRowTerm.trunc_succ, hdt]; simp
      have han : a (n + 1) = .cond (u.trunc n) (v.trunc n) := by
        rw [← hi₀.2, LNRowTerm.trunc_succ, hdt]
      simp only [ha1]
      let fL : ι → LNRowTerm := fun i => match (f i).destView with | .cond u' _ => u' | _ => .zero
      let fR : ι → LNRowTerm := fun i => match (f i).destView with | .cond _ v' => v' | _ => .zero
      let aL : ℕ → LNBotTerm := fun m => match a (m + 1) with | .cond u' _ => u' | _ => .bot
      let aR : ℕ → LNBotTerm := fun m => match a (m + 1) with | .cond _ v' => v' | _ => .bot
      have haL : ∀ m, ∀ᶠ i in l, (fL i).trunc m = aL m := by
        intro m
        filter_upwards [ha 1, ha (m + 1)] with i hi1 him
        have hi1' : (f i).trunc 1 = .cond .bot .bot := hi1.trans ha1
        rw [LNRowTerm.trunc_succ] at hi1'
        cases hdi : (f i).destView with
        | cond u' v' =>
          simp only [fL, aL, hdi]
          rw [LNRowTerm.trunc_succ, hdi] at him
          rw [← him]
        | _ => simp [hdi] at hi1'
      have haR : ∀ m, ∀ᶠ i in l, (fR i).trunc m = aR m := by
        intro m
        filter_upwards [ha 1, ha (m + 1)] with i hi1 him
        have hi1' : (f i).trunc 1 = .cond .bot .bot := hi1.trans ha1
        rw [LNRowTerm.trunc_succ] at hi1'
        cases hdi : (f i).destView with
        | cond u' v' =>
          simp only [fR, aR, hdi]
          rw [LNRowTerm.trunc_succ, hdi] at him
          rw [← him]
        | _ => simp [hdi] at hi1'
      have hrecL : (lnRowTermOfApprox aL).trunc n = aL n := ih haL
      have hrecR : (lnRowTermOfApprox aR).trunc n = aR n := ih haR
      change LNBotTerm.cond ((lnRowTermOfApprox aL).trunc n)
        ((lnRowTermOfApprox aR).trunc n) = a (n + 1)
      rw [hrecL, hrecR]
      simp only [aL, aR, han]

/-- Completeness of `Term` along a `NeBot` filter for any net with uniformly bounded free
variables whose depth-`n` truncations eventually stabilize. -/
theorem exists_limit_of_eventually_trunc_eq {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → Term} {S : Set Var} (hSfin : S.Finite)
    (hS : ∀ i, (f i).fv ⊆ S)
    (hstab : ∀ n : ℕ, ∃ a : LNBotTerm, ∀ᶠ i in l, (f i).trunc n = a) :
    ∃ lim : Term, Filter.Tendsto f l (nhds lim) ∧ lim.fv ⊆ S := by
  classical
  let a : ℕ → LNBotTerm := fun n => Classical.choose (hstab n)
  have ha : ∀ n, ∀ᶠ i in l, (f i).ln.trunc n = a n := fun n => Classical.choose_spec (hstab n)
  let tln := lnRowTermOfApprox a
  have htrunc : ∀ n, tln.trunc n = a n := trunc_lnRowTermOfApprox ha
  have hlc : tln.LCAt 0 := by
    rw [LNRowTerm.lcAt_iff]
    intro n
    rw [htrunc n]
    obtain ⟨i, hi⟩ := (ha n).exists
    rw [← hi]
    exact (LNRowTerm.lcAt_iff.1 (f i).lc) n
  have hfv_sub : tln.fv ⊆ S := by
    intro x hx
    obtain ⟨n, hn⟩ := LNRowTerm.mem_fv_iff.1 hx
    rw [htrunc n] at hn
    obtain ⟨i, hi⟩ := (ha n).exists
    rw [← hi] at hn
    exact hS i (LNRowTerm.mem_fv_iff.2 ⟨n, hn⟩)
  refine ⟨⟨tln, hlc, hSfin.subset hfv_sub⟩, ?_, hfv_sub⟩
  rw [tendsto_iff_eventually_trunc_eq]
  intro n
  filter_upwards [ha n] with i hi
  exact hi.trans (htrunc n).symm

end Term

end Papers.arxiv_2606_23573
