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

public import Cslib.Foundations.Syntax.Congruence
public import Cslib.Foundations.Syntax.Context
public import Cslib.Foundations.Syntax.HasAlphaEquiv
public import Mathlib.Data.PFunctor.Univariate.M
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2606_23573.Syntax
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Truncation Metric, Infinitary α-Equivalence, and Locally Nameless Trees

This module formalizes Definitions 2–3 (`def:cut-metric`, `def:alpha-equivalence`),
Proposition 1 (`prop:alpha-equivalence-FFVTerm`), and the proper inclusion
`Reg-Λ^∞_T ⊂ FinVar-Λ^∞_T` from Section 1 of `arXiv:2606.23573`.

## Main definitions

- `RowTermBot`, `FinVarTerm`, `FinVarTermBot`: raw and finite-free-variable infinitary terms
  (with and without `⊥`).
- `approxDist`, `metricSpaceOfApprox`: the `2^{-m}` ultrametric induced by depth-`n` truncations.
- `FinVarTerm.AlphaEquivInf`: infinitary `α`-equivalence `=^∞_α`.
- `LNRowTerm`, `RowTerm.toLNInf`: coinductive locally nameless representation.

## Main results

- `FinVarTerm.alphaEquivInf_context_compat` (Proposition 1, `prop:alpha-equivalence-FFVTerm`):
  `=^∞_α` is a congruence on `FinVarTerm`.
- `FinVarTerm.alphaEquivInf_iff_toLNInf_eq`: `=^∞_α` coincides with locally nameless equality.
- `exists_finVar_not_regular`: `Reg-Λ^∞_T` is a proper subset of `FinVar-Λ^∞_T`.
-/

public section

namespace Papers.arxiv_2606_23573

/-! ### Raw Infinitary Terms Extended with `⊥` (`RowTermBot`) -/

/-- Head constructors of raw infinitary terms extended with `⊥`. -/
inductive RowBotHead : Type where
  /-- Truncation constant `⊥`. -/
  | bot : RowBotHead
  /-- Variable head. -/
  | var : Var → RowBotHead
  /-- Lambda abstraction head. -/
  | abs : Var → SimpleType → RowBotHead
  /-- Application head. -/
  | app : RowBotHead
  /-- Zero head. -/
  | zero : RowBotHead
  /-- Successor head. -/
  | succ : RowBotHead
  /-- Conditional head. -/
  | cond : RowBotHead
  deriving DecidableEq

/-- Child index type for each `RowBotHead` constructor. -/
@[expose] def RowBotHead.Arity : RowBotHead → Type
  | .bot => PEmpty
  | .var _ => PEmpty
  | .abs _ _ => Unit
  | .app => Bool
  | .zero => PEmpty
  | .succ => Unit
  | .cond => Bool

/-- Polynomial functor defining `RowTermBot`. -/
@[expose] def rowBotPF : PFunctor.{0, 0} :=
  ⟨RowBotHead, RowBotHead.Arity⟩

/-- Coinductive raw infinitary terms extended with `⊥`. -/
@[ext]
structure RowTermBot : Type where
  /-- Underlying `PFunctor.M` coinductive tree. -/
  toM : PFunctor.M rowBotPF

/-- One-step unfolded view of a `RowTermBot`. -/
inductive RowBotView (α : Type) : Type where
  /-- Truncation constant `⊥`. -/
  | bot : RowBotView α
  /-- Variable `x`. -/
  | var : Var → RowBotView α
  /-- Abstraction `λ x : A. t`. -/
  | abs : Var → SimpleType → α → RowBotView α
  /-- Application `t s`. -/
  | app : α → α → RowBotView α
  /-- Zero `0`. -/
  | zero : RowBotView α
  /-- Successor `succ(t)`. -/
  | succ : α → RowBotView α
  /-- Conditional `cond(t, s)`. -/
  | cond : α → α → RowBotView α

namespace RowTermBot

/-- Construct a `RowTermBot` from a one-step view. -/
def mkView : RowBotView RowTermBot → RowTermBot
  | .bot => ⟨PFunctor.M.mk ⟨.bot, PEmpty.elim⟩⟩
  | .var x => ⟨PFunctor.M.mk ⟨.var x, PEmpty.elim⟩⟩
  | .abs x A t => ⟨PFunctor.M.mk ⟨.abs x A, fun _ => t.toM⟩⟩
  | .app t s => ⟨PFunctor.M.mk ⟨.app, fun b => Bool.casesOn b t.toM s.toM⟩⟩
  | .zero => ⟨PFunctor.M.mk ⟨.zero, PEmpty.elim⟩⟩
  | .succ t => ⟨PFunctor.M.mk ⟨.succ, fun _ => t.toM⟩⟩
  | .cond t s => ⟨PFunctor.M.mk ⟨.cond, fun b => Bool.casesOn b t.toM s.toM⟩⟩

/-- Observe the head constructor and immediate subterms of a `RowTermBot`. -/
def destView (t : RowTermBot) : RowBotView RowTermBot :=
  match PFunctor.M.dest t.toM with
  | ⟨.bot, _⟩ => .bot
  | ⟨.var x, _⟩ => .var x
  | ⟨.abs x A, f⟩ => .abs x A ⟨f ()⟩
  | ⟨.app, f⟩ => .app ⟨f false⟩ ⟨f true⟩
  | ⟨.zero, _⟩ => .zero
  | ⟨.succ, f⟩ => .succ ⟨f ()⟩
  | ⟨.cond, f⟩ => .cond ⟨f false⟩ ⟨f true⟩

instance instInhabitedRowTermBot : Inhabited RowTermBot := ⟨mkView .bot⟩

@[simp]
theorem destView_mkView (v : RowBotView RowTermBot) : destView (mkView v) = v := by
  cases v <;> simp [destView, mkView, PFunctor.M.dest_mk]

@[simp]
theorem mkView_destView (t : RowTermBot) : mkView (destView t) = t := by
  rcases t with ⟨m⟩
  unfold destView
  rcases h : PFunctor.M.dest m with ⟨a, f⟩
  have hm : m = PFunctor.M.mk ⟨a, f⟩ := by rw [← h, PFunctor.M.mk_dest]
  cases a <;> simp only [mkView] <;> apply RowTermBot.ext <;> rw [hm] <;>
    apply congrArg PFunctor.M.mk <;> apply congrArg (Sigma.mk _)
  · funext x; exact x.elim
  · funext x; exact x.elim
  · funext x; cases x; rfl
  · funext b; cases b <;> rfl
  · funext x; exact x.elim
  · funext x; cases x; rfl
  · funext b; cases b <;> rfl

/-- Corecursor for `RowTermBot`. -/
def corec {α : Type} (g : α → RowBotView α) (a : α) : RowTermBot :=
  ⟨PFunctor.M.corec (F := rowBotPF) (fun x =>
    match g x with
    | .bot => ⟨.bot, PEmpty.elim⟩
    | .var v => ⟨.var v, PEmpty.elim⟩
    | .abs v A y => ⟨.abs v A, fun _ => y⟩
    | .app y z => ⟨.app, fun b => Bool.casesOn b y z⟩
    | .zero => ⟨.zero, PEmpty.elim⟩
    | .succ y => ⟨.succ, fun _ => y⟩
    | .cond y z => ⟨.cond, fun b => Bool.casesOn b y z⟩) a⟩

/-- Unfolding equation for `RowTermBot.corec`. -/
theorem destView_corec {α : Type} (g : α → RowBotView α) (a : α) :
    destView (corec g a) =
      match g a with
      | .bot => .bot
      | .var v => .var v
      | .abs v A y => .abs v A (corec g y)
      | .app y z => .app (corec g y) (corec g z)
      | .zero => .zero
      | .succ y => .succ (corec g y)
      | .cond y z => .cond (corec g y) (corec g z) := by
  unfold destView corec
  rw [PFunctor.M.dest_corec]
  cases g a <;> rfl

/-- Depth-`n` truncation of a `RowTermBot` (Definition 2, `def:cut-metric`). -/
def trunc : ℕ → RowTermBot → BotTerm
  | 0, _ => .bot
  | n + 1, t =>
    match destView t with
    | .bot => .bot
    | .var x => .var x
    | .abs x A u => .abs x A (trunc n u)
    | .app u v => .app (trunc n u) (trunc n v)
    | .zero => .zero
    | .succ u => .succ (trunc n u)
    | .cond u v => .cond (trunc n u) (trunc n v)

/-- Embed a `RowTerm` into `RowTermBot`. -/
def ofRowTerm (t : RowTerm) : RowTermBot :=
  corec (fun u =>
    match u.destView with
    | .var x => .var x
    | .abs x A v => .abs x A v
    | .app v w => .app v w
    | .zero => .zero
    | .succ v => .succ v
    | .cond v w => .cond v w) t

/-- Embed a finite `BotTerm` into `RowTermBot`. -/
def ofBotTerm : BotTerm → RowTermBot
  | .bot => mkView .bot
  | .var x => mkView (.var x)
  | .abs x A t => mkView (.abs x A (ofBotTerm t))
  | .app t s => mkView (.app (ofBotTerm t) (ofBotTerm s))
  | .zero => mkView .zero
  | .succ t => mkView (.succ (ofBotTerm t))
  | .cond t s => mkView (.cond (ofBotTerm t) (ofBotTerm s))

/-- Truncating an embedded `RowTerm` agrees with `RowTerm.trunc`. -/
theorem trunc_ofRowTerm (n : ℕ) (t : RowTerm) :
    trunc n (ofRowTerm t) = t.trunc n := by
  induction n generalizing t with
  | zero => simp [trunc]
  | succ n ih =>
    unfold trunc ofRowTerm
    rw [destView_corec, RowTerm.trunc_succ]
    cases t.destView with
    | var _ | zero => rfl
    | abs _ _ u => exact congrArg _ (ih u)
    | app u v => exact congrArg₂ _ (ih u) (ih v)
    | succ u => exact congrArg _ (ih u)
    | cond u v => exact congrArg₂ _ (ih u) (ih v)

/-- Truncation coherence for `RowTermBot`. -/
theorem trunc_eq_of_trunc_succ_eq {n : ℕ} {t s : RowTermBot}
    (h : trunc (n + 1) t = trunc (n + 1) s) : trunc n t = trunc n s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    unfold trunc at h ⊢
    cases hdt : destView t <;> cases hds : destView s <;>
      simp only [hdt, hds, reduceCtorEq] at h ⊢
    · exact h
    · rcases BotTerm.abs.inj h with ⟨rfl, rfl, h1⟩; rw [ih h1]
    · rcases BotTerm.app.inj h with ⟨h1, h2⟩; rw [ih h1, ih h2]
    · rw [ih (BotTerm.succ.inj h)]
    · rcases BotTerm.cond.inj h with ⟨h1, h2⟩; rw [ih h1, ih h2]

/-- Two `RowTermBot`s are equal iff all their truncations agree. -/
theorem ext_trunc {t s : RowTermBot} (h : ∀ n, trunc n t = trunc n s) : t = s := by
  apply RowTermBot.ext
  apply PFunctor.M.bisim (fun m₁ m₂ => ∀ n, trunc n ⟨m₁⟩ = trunc n ⟨m₂⟩) _ t.toM s.toM h
  intro m₁ m₂ huv
  have h1 := huv 1
  unfold trunc at h1
  have hu := congrArg RowTermBot.toM (mkView_destView ⟨m₁⟩)
  have hv := congrArg RowTermBot.toM (mkView_destView ⟨m₂⟩)
  cases hdu : destView ⟨m₁⟩ <;> cases hdv : destView ⟨m₂⟩ <;>
    simp only [hdu, hdv, reduceCtorEq] at h1 hu hv
  · exact ⟨.bot, PEmpty.elim, PEmpty.elim,
      by rw [← hu]; exact PFunctor.M.dest_mk _,
      by rw [← hv]; exact PFunctor.M.dest_mk _, fun i => i.elim⟩
  · cases BotTerm.var.inj h1
    exact ⟨.var _, PEmpty.elim, PEmpty.elim,
      by rw [← hu]; exact PFunctor.M.dest_mk _,
      by rw [← hv]; exact PFunctor.M.dest_mk _, fun i => i.elim⟩
  · rcases BotTerm.abs.inj h1 with ⟨rfl, rfl, _⟩
    refine ⟨.abs _ _, fun _ => _, fun _ => _,
      by rw [← hu]; exact PFunctor.M.dest_mk _,
      by rw [← hv]; exact PFunctor.M.dest_mk _, fun _ n => ?_⟩
    have hn := huv (n + 1)
    simp only [trunc, hdu, hdv, BotTerm.abs.injEq] at hn
    exact hn.2.2
  · refine ⟨.app, fun b => Bool.casesOn b _ _, fun b => Bool.casesOn b _ _,
      by rw [← hu]; exact PFunctor.M.dest_mk _,
      by rw [← hv]; exact PFunctor.M.dest_mk _, fun b n => ?_⟩
    have hn := huv (n + 1)
    simp only [trunc, hdu, hdv, BotTerm.app.injEq] at hn
    cases b
    · exact hn.1
    · exact hn.2
  · exact ⟨.zero, PEmpty.elim, PEmpty.elim,
      by rw [← hu]; exact PFunctor.M.dest_mk _,
      by rw [← hv]; exact PFunctor.M.dest_mk _, fun i => i.elim⟩
  · refine ⟨.succ, fun _ => _, fun _ => _,
      by rw [← hu]; exact PFunctor.M.dest_mk _,
      by rw [← hv]; exact PFunctor.M.dest_mk _, fun _ n => ?_⟩
    have hn := huv (n + 1)
    simp only [trunc, hdu, hdv, BotTerm.succ.injEq] at hn
    exact hn
  · refine ⟨.cond, fun b => Bool.casesOn b _ _, fun b => Bool.casesOn b _ _,
      by rw [← hu]; exact PFunctor.M.dest_mk _,
      by rw [← hv]; exact PFunctor.M.dest_mk _, fun b n => ?_⟩
    have hn := huv (n + 1)
    simp only [trunc, hdu, hdv, BotTerm.cond.injEq] at hn
    cases b
    · exact hn.1
    · exact hn.2

/-- Free variables of a `RowTermBot`. -/
def fv (t : RowTermBot) : Set Var :=
  {x | ∃ n, x ∈ (trunc n t).fv}

end RowTermBot

/-! ### Generic `2^{-m}` Ultrametric from Depth-`n` Approximations (Definition 2) -/

section Ultrametric

variable {α β : Type*}

/-- The `2^{-m}` distance induced by a monotone sequence of depth-`n` approximations
(Definition 2, `def:cut-metric`): `dist(x, y) = 2^{-m}` where `m` is the largest `n` with
`approx n x = approx n y`, or `0` if `x = y`. -/
noncomputable def approxDist (approx : ℕ → α → β) (x y : α) : ℝ := by
  classical
  exact if h : ∃ n, approx n x ≠ approx n y then
    (2 : ℝ) ^ (-((Nat.find h - 1 : ℕ) : ℤ))
  else 0

/-- Construct a `MetricSpace` from a separating family of approximations that agree at depth `0`. -/
@[instance_reducible]
noncomputable def metricSpaceOfApprox (approx : ℕ → α → β)
    (h0 : ∀ x y, approx 0 x = approx 0 y)
    (hext : ∀ x y, (∀ n, approx n x = approx n y) → x = y) :
    MetricSpace α := by
  classical
  have hsymm : ∀ x y, approxDist approx x y = approxDist approx y x := by
    intro x y
    unfold approxDist
    by_cases h : ∃ n, approx n x ≠ approx n y
    · have h' : ∃ n, approx n y ≠ approx n x := h.imp fun _ hn => hn.symm
      rw [dite_eq_left h, dite_eq_left h']
      have hfind : Nat.find h = Nat.find h' := le_antisymm
        (Nat.find_min' h (Ne.symm (Nat.find_spec h')))
        (Nat.find_min' h' (Ne.symm (Nat.find_spec h)))
      rw [hfind]
    · have h' : ¬ ∃ n, approx n y ≠ approx n x := fun ⟨n, hn⟩ => h ⟨n, hn.symm⟩
      rw [dite_eq_right h, dite_eq_right h']
  have htri : ∀ x y z, approxDist approx x z ≤ approxDist approx x y + approxDist approx y z := by
    intro x y z
    have hnonneg : ∀ u v, 0 ≤ approxDist approx u v := by
      intro u v
      unfold approxDist
      split_ifs
      · positivity
      · exact le_rfl
    by_cases hxz : ∃ n, approx n x ≠ approx n z
    · set k := Nat.find hxz
      have hk_spec : approx k x ≠ approx k z := Nat.find_spec hxz
      have hk_pos : 1 ≤ k := by
        by_contra hlt
        have hk0 : k = 0 := by omega
        rw [hk0] at hk_spec
        exact hk_spec (h0 x z)
      by_cases hxy : approx k x ≠ approx k y
      · have hex : ∃ n, approx n x ≠ approx n y := ⟨k, hxy⟩
        have hle : Nat.find hex ≤ k := Nat.find_min' hex hxy
        have hpow : (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) ≤
            (2 : ℝ) ^ (-((Nat.find hex - 1 : ℕ) : ℤ)) := by
          apply zpow_le_zpow_right₀ (by norm_num)
          omega
        have h1 : approxDist approx x z = (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) := by
          unfold approxDist; exact dite_eq_left hxz
        have h2 : approxDist approx x y = (2 : ℝ) ^ (-((Nat.find hex - 1 : ℕ) : ℤ)) := by
          unfold approxDist; exact dite_eq_left hex
        linarith [hnonneg y z]
      · push Not at hxy
        have hyz : approx k y ≠ approx k z := fun h => hk_spec (hxy.trans h)
        have hex : ∃ n, approx n y ≠ approx n z := ⟨k, hyz⟩
        have hle : Nat.find hex ≤ k := Nat.find_min' hex hyz
        have hpow : (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) ≤
            (2 : ℝ) ^ (-((Nat.find hex - 1 : ℕ) : ℤ)) := by
          apply zpow_le_zpow_right₀ (by norm_num)
          omega
        have h1 : approxDist approx x z = (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) := by
          unfold approxDist; exact dite_eq_left hxz
        have h2 : approxDist approx y z = (2 : ℝ) ^ (-((Nat.find hex - 1 : ℕ) : ℤ)) := by
          unfold approxDist; exact dite_eq_left hex
        linarith [hnonneg x y]
    · have h1 : approxDist approx x z = 0 := by
        unfold approxDist; exact dite_eq_right hxz
      linarith [hnonneg x y, hnonneg y z]
  exact
    { dist := approxDist approx
      dist_self := fun x => by
        unfold approxDist
        simp
      dist_comm := hsymm
      dist_triangle := htri
      eq_of_dist_eq_zero := by
        intro x y hdist
        unfold approxDist at hdist
        by_cases h : ∃ n, approx n x ≠ approx n y
        · rw [dite_eq_left h] at hdist
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((Nat.find h - 1 : ℕ) : ℤ)) := by positivity
          linarith
        · push Not at h
          exact hext x y h }

/-- The distance induced by `approxDist` lies in `[0, 1]`. -/
theorem approxDist_mem_Icc (approx : ℕ → α → β) (x y : α) :
    approxDist approx x y ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold approxDist
  split_ifs with h
  · constructor
    · positivity
    · have : (-((Nat.find h - 1 : ℕ) : ℤ)) ≤ 0 := by omega
      calc (2 : ℝ) ^ (-((Nat.find h - 1 : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) this
        _ = 1 := by norm_num
  · exact ⟨le_rfl, by norm_num⟩

/-- `approxDist approx x y ≤ 2^{-m}` iff `approx m x = approx m y` (assuming downward coherence). -/
theorem approxDist_le_two_zpow_neg_iff (approx : ℕ → α → β)
    (h0 : ∀ x y, approx 0 x = approx 0 y)
    (hdown : ∀ n x y, approx (n + 1) x = approx (n + 1) y → approx n x = approx n y)
    (x y : α) (m : ℕ) :
    approxDist approx x y ≤ (2 : ℝ) ^ (-(m : ℤ)) ↔ approx m x = approx m y := by
  classical
  have hmono : ∀ {a b}, a ≤ b → approx b x = approx b y → approx a x = approx a y := by
    intro a b hle hEq
    induction hle with
    | refl => exact hEq
    | step _ ih => exact ih (hdown _ _ _ hEq)
  unfold approxDist
  by_cases h : ∃ n, approx n x ≠ approx n y
  · rw [dite_eq_left h]
    set k := Nat.find h
    have hk_spec : approx k x ≠ approx k y := Nat.find_spec h
    have hk_pos : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec
      exact hk_spec (h0 x y)
    constructor
    · intro hle
      have hle' : (-((k - 1 : ℕ) : ℤ)) ≤ -(m : ℤ) := by
        by_contra hgt
        push Not at hgt
        have : (2 : ℝ) ^ (-(m : ℤ)) < (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) :=
          zpow_lt_zpow_right₀ (by norm_num) hgt
        linarith
      have hmk : m < k := by omega
      by_contra hne
      exact Nat.not_lt.mpr (Nat.find_min' h hne) hmk
    · intro hEq
      have hkm : m < k := by
        by_contra hge
        exact hk_spec (hmono (by omega) hEq)
      apply zpow_le_zpow_right₀ (by norm_num)
      omega
  · rw [dite_eq_right h]
    have hall : ∀ n, approx n x = approx n y := by
      intro n; by_contra hne; exact h ⟨n, hne⟩
    simp only [hall m, iff_true]
    positivity

/-- Exact characterization of `approxDist` matching Definition 2 (`def:cut-metric`):
if `m` is the last index with `approx m x = approx m y`, then `approxDist approx x y = 2^{-m}`. -/
theorem approxDist_eq_two_zpow_neg (approx : ℕ → α → β)
    (hdown : ∀ n x y, approx (n + 1) x = approx (n + 1) y → approx n x = approx n y)
    {x y : α} {m : ℕ} (heq : approx m x = approx m y) (hne : approx (m + 1) x ≠ approx (m + 1) y) :
    approxDist approx x y = (2 : ℝ) ^ (-(m : ℤ)) := by
  classical
  have hmono : ∀ {a b}, a ≤ b → approx b x = approx b y → approx a x = approx a y := by
    intro a b hle hEq
    induction hle with
    | refl => exact hEq
    | step _ ih => exact ih (hdown _ _ _ hEq)
  have hex : ∃ n, approx n x ≠ approx n y := ⟨m + 1, hne⟩
  unfold approxDist
  rw [dite_eq_left hex]
  have hfind : Nat.find hex = m + 1 := by
    apply le_antisymm
    · exact Nat.find_min' hex hne
    · by_contra hlt
      exact Nat.find_spec hex (hmono (by omega) heq)
  simp [hfind]

/-- Convergence in `metricSpaceOfApprox` is equivalent to eventual agreement on every depth `n`. -/
theorem tendsto_metricSpaceOfApprox_iff {ι : Type*} (approx : ℕ → α → β)
    (h0 : ∀ x y, approx 0 x = approx 0 y)
    (hdown : ∀ n x y, approx (n + 1) x = approx (n + 1) y → approx n x = approx n y)
    (hext : ∀ x y, (∀ n, approx n x = approx n y) → x = y)
    {f : ι → α} {l : Filter ι} {a : α} :
    @Filter.Tendsto ι α f l
      (@nhds α (metricSpaceOfApprox approx h0 hext).toUniformSpace.toTopologicalSpace a) ↔
      ∀ n : ℕ, ∀ᶠ i in l, approx n (f i) = approx n a := by
  let _inst : MetricSpace α := metricSpaceOfApprox approx h0 hext
  rw [Metric.tendsto_nhds]
  constructor
  · intro h n
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    filter_upwards [h ((2 : ℝ) ^ (-(n : ℤ))) hpos] with i hi
    exact (approxDist_le_two_zpow_neg_iff approx h0 hdown (f i) a n).1 (le_of_lt hi)
  · intro h ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) < ε := by
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      refine ⟨n, ?_⟩
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h1 : 1 / ε < (2 : ℝ) ^ n := lt_trans hn h2n
      rw [zpow_neg, zpow_natCast, inv_eq_one_div]
      rw [div_lt_iff₀ hε] at h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      linarith
    filter_upwards [h n] with i hi
    have hle : dist (f i) a ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
      (approxDist_le_two_zpow_neg_iff approx h0 hdown (f i) a n).2 hi
    exact lt_of_le_of_lt hle hn

end Ultrametric

/-! ### `FinVarTerm` (`FinVar-Λ^∞_T`), `FinVarTermBot` (`FinVar-Λ^∞_T + ⊥`), and Metric -/

/-- Infinitary raw terms with finitely many free variables (`FinVar-Λ^∞_T`). -/
@[ext]
structure FinVarTerm : Type where
  /-- Underlying raw infinitary term. -/
  raw : RowTerm
  /-- Finiteness of the set of free variables. -/
  fv_finite : raw.fv.Finite

/-- Infinitary raw terms with `⊥` and finitely many free variables (`FinVar-Λ^∞_T + ⊥`). -/
@[ext]
structure FinVarTermBot : Type where
  /-- Underlying raw infinitary term with `⊥`. -/
  raw : RowTermBot
  /-- Finiteness of the set of free variables. -/
  fv_finite : raw.fv.Finite

namespace FinVarTermBot

/-- Depth-`n` truncation on `FinVarTermBot`. -/
def trunc (n : ℕ) (t : FinVarTermBot) : BotTerm := t.raw.trunc n

/-- Embed a `FinVarTerm` into `FinVarTermBot`. -/
def ofFinVarTerm (t : FinVarTerm) : FinVarTermBot where
  raw := RowTermBot.ofRowTerm t.raw
  fv_finite := by
    have hEq : (RowTermBot.ofRowTerm t.raw).fv = t.raw.fv := by
      ext x
      simp only [RowTermBot.fv, Set.mem_ofPred_eq, RowTermBot.trunc_ofRowTerm, RowTerm.mem_fv_iff]
    rw [hEq]
    exact t.fv_finite

/-- The `2^{-m}` ultrametric on `FinVarTermBot` (Definition 2, `def:cut-metric`). -/
noncomputable instance instMetricSpaceFinVarTermBot : MetricSpace FinVarTermBot :=
  metricSpaceOfApprox trunc
    (fun _ _ => by simp [trunc, RowTermBot.trunc])
    (fun _ _ h => by exact FinVarTermBot.ext (RowTermBot.ext_trunc h))

end FinVarTermBot

namespace FinVarTerm

/-- Depth-`n` truncation on `FinVarTerm`. -/
def trunc (n : ℕ) (t : FinVarTerm) : BotTerm := t.raw.trunc n

@[simp]
theorem trunc_zero (t : FinVarTerm) : t.trunc 0 = .bot := by
  simp [trunc]

/-- Finite set of free variables of a `FinVarTerm`. -/
noncomputable def fvFinset (t : FinVarTerm) : Finset Var :=
  t.fv_finite.toFinset

@[simp]
theorem mem_fvFinset {t : FinVarTerm} {x : Var} : x ∈ t.fvFinset ↔ x ∈ t.raw.fv :=
  Set.Finite.mem_toFinset t.fv_finite

/-- Variable term `x` in `FinVarTerm`. -/
def var (x : Var) : FinVarTerm :=
  ⟨RowTerm.var x, by simp⟩

/-- Lambda abstraction `λ x : A. t` in `FinVarTerm`. -/
def abs (x : Var) (A : SimpleType) (t : FinVarTerm) : FinVarTerm :=
  ⟨RowTerm.abs x A t.raw, by
    rw [RowTerm.fv_abs]
    exact t.fv_finite.sdiff⟩

/-- Application `t s` in `FinVarTerm`. -/
def app (t s : FinVarTerm) : FinVarTerm :=
  ⟨RowTerm.app t.raw s.raw, by
    rw [RowTerm.fv_app]
    exact t.fv_finite.union s.fv_finite⟩

/-- Numeral zero `0` in `FinVarTerm`. -/
def zero : FinVarTerm :=
  ⟨RowTerm.zero, by simp⟩

/-- Successor `succ(t)` in `FinVarTerm`. -/
def succ (t : FinVarTerm) : FinVarTerm :=
  ⟨RowTerm.succ t.raw, by
    rw [RowTerm.fv_succ]
    exact t.fv_finite⟩

/-- Conditional `cond(t, s)` in `FinVarTerm`. -/
def cond (t s : FinVarTerm) : FinVarTerm :=
  ⟨RowTerm.cond t.raw s.raw, by
    rw [RowTerm.fv_cond]
    exact t.fv_finite.union s.fv_finite⟩

instance instInhabitedFinVarTerm : Inhabited FinVarTerm := ⟨zero⟩

/-- The `2^{-m}` ultrametric on `FinVarTerm` (Definition 2, `def:cut-metric`). -/
noncomputable instance instMetricSpaceFinVarTerm : MetricSpace FinVarTerm :=
  metricSpaceOfApprox trunc
    (fun _ _ => by simp [trunc])
    (fun _ _ h => by exact FinVarTerm.ext (RowTerm.ext_trunc h))

/-! ### Infinitary `α`-Equivalence (Definition 3 & Proposition 1) -/

/-- Infinitary `α`-equivalence `t =^∞_α u` on `FinVarTerm` (Definition 3, `def:alpha-equivalence`):
`t =^∞_α u ↔ ∀ n, t^{[n]} =_α u^{[n]}`. -/
def AlphaEquivInf (t u : FinVarTerm) : Prop :=
  ∀ n : ℕ, BotTerm.AlphaEquiv (t.trunc n) (u.trunc n)

instance instHasAlphaEquivFinVarTerm : Cslib.HasAlphaEquiv FinVarTerm where
  AlphaEquiv := AlphaEquivInf

/-- One-hole finite syntactic contexts over `FinVarTerm`. -/
inductive Context : Type where
  /-- The hole `[]`. -/
  | hole : Context
  /-- Abstraction context `λ x : A. C`. -/
  | abs : Var → SimpleType → Context → Context
  /-- Left application context `C s`. -/
  | appL : Context → FinVarTerm → Context
  /-- Right application context `t C`. -/
  | appR : FinVarTerm → Context → Context
  /-- Successor context `succ(C)`. -/
  | succ : Context → Context
  /-- Left conditional context `cond(C, s)`. -/
  | condL : Context → FinVarTerm → Context
  /-- Right conditional context `cond(t, C)`. -/
  | condR : FinVarTerm → Context → Context

/-- Plug a term `t` into a one-hole context `C`. -/
def Context.fill : Context → FinVarTerm → FinVarTerm
  | .hole, t => t
  | .abs x A c, t => FinVarTerm.abs x A (c.fill t)
  | .appL c s, t => FinVarTerm.app (c.fill t) s
  | .appR s c, t => FinVarTerm.app s (c.fill t)
  | .succ c, t => FinVarTerm.succ (c.fill t)
  | .condL c s, t => FinVarTerm.cond (c.fill t) s
  | .condR s c, t => FinVarTerm.cond s (c.fill t)

instance instHasHContextFinVarTerm : Cslib.HasHContext FinVarTerm FinVarTerm where
  Context := Context
  fill := Context.fill

/-- `=^∞_α` is an equivalence relation on `FinVarTerm`. -/
theorem alphaEquivInf_equivalence : Equivalence AlphaEquivInf :=
  ⟨fun t n => BotTerm.alphaEquiv_equivalence.refl (t.trunc n),
   fun h n => BotTerm.alphaEquiv_equivalence.symm (h n),
   fun h₁ h₂ n => BotTerm.alphaEquiv_equivalence.trans (h₁ n) (h₂ n)⟩

/-- `=^∞_α` is compatible with lambda abstraction. -/
theorem alphaEquivInf_abs {x : Var} {A : SimpleType} {t u : FinVarTerm}
    (h : AlphaEquivInf t u) : AlphaEquivInf (abs x A t) (abs x A u) := by
  intro n
  cases n with
  | zero => simp only [trunc_zero]; exact .bot
  | succ n =>
    simp only [trunc, abs, RowTerm.trunc_succ_abs, BotTerm.alphaEquiv_iff_toLN_eq, BotTerm.toLN_abs]
    have hn := (BotTerm.alphaEquiv_iff_toLN_eq _ _).1 (h n)
    simp only [trunc] at hn
    have hc1 := BotTerm.toLN_append_singleton [] x (t.raw.trunc n)
    have hc2 := BotTerm.toLN_append_singleton [] x (u.raw.trunc n)
    simp only [List.nil_append, List.length_nil] at hc1 hc2
    rw [hc1, hc2, hn]

/-- `=^∞_α` is compatible with application. -/
theorem alphaEquivInf_app {t₁ t₂ s₁ s₂ : FinVarTerm}
    (ht : AlphaEquivInf t₁ t₂) (hs : AlphaEquivInf s₁ s₂) :
    AlphaEquivInf (app t₁ s₁) (app t₂ s₂) := by
  intro n
  cases n with
  | zero => simp only [trunc_zero]; exact .bot
  | succ n =>
    simp only [trunc, app, RowTerm.trunc_succ_app]
    exact .app (ht n) (hs n)

/-- `=^∞_α` is compatible with successor. -/
theorem alphaEquivInf_succ {t u : FinVarTerm} (h : AlphaEquivInf t u) :
    AlphaEquivInf (succ t) (succ u) := by
  intro n
  cases n with
  | zero => simp only [trunc_zero]; exact .bot
  | succ n =>
    simp only [trunc, succ, RowTerm.trunc_succ_succ]
    exact .succ (h n)

/-- `=^∞_α` is compatible with conditional. -/
theorem alphaEquivInf_cond {t₁ t₂ s₁ s₂ : FinVarTerm}
    (ht : AlphaEquivInf t₁ t₂) (hs : AlphaEquivInf s₁ s₂) :
    AlphaEquivInf (cond t₁ s₁) (cond t₂ s₂) := by
  intro n
  cases n with
  | zero => simp only [trunc_zero]; exact .bot
  | succ n =>
    simp only [trunc, cond, RowTerm.trunc_succ_cond]
    exact .cond (ht n) (hs n)

/-- **Proposition 1 (`prop:alpha-equivalence-FFVTerm`)**: `=^∞_α` is compatible with every
syntactic context over `FinVarTerm` and is therefore a congruence on `FinVarTerm`. -/
theorem alphaEquivInf_context_compat (c : Context) {t u : FinVarTerm} (h : AlphaEquivInf t u) :
    AlphaEquivInf (c.fill t) (c.fill u) := by
  induction c with
  | hole => exact h
  | abs x A c ih => exact alphaEquivInf_abs ih
  | appL c s ih => exact alphaEquivInf_app ih (alphaEquivInf_equivalence.refl s)
  | appR s c ih => exact alphaEquivInf_app (alphaEquivInf_equivalence.refl s) ih
  | succ c ih => exact alphaEquivInf_succ ih
  | condL c s ih => exact alphaEquivInf_cond ih (alphaEquivInf_equivalence.refl s)
  | condR s c ih => exact alphaEquivInf_cond (alphaEquivInf_equivalence.refl s) ih

instance instDefaultCongruenceAlphaEquivInf :
    Cslib.DefaultCongruence FinVarTerm AlphaEquivInf := ⟨⟩

/-- Proposition 1 (`prop:alpha-equivalence-FFVTerm`) packaged as a `Cslib.LawfulCongruence`. -/
instance instLawfulCongruenceAlphaEquivInf :
    Cslib.LawfulCongruence AlphaEquivInf where
  refl := alphaEquivInf_equivalence.refl
  symm _ _ h := alphaEquivInf_equivalence.symm h
  trans _ _ _ h₁ h₂ := alphaEquivInf_equivalence.trans h₁ h₂
  covariant := ⟨fun c _ _ h => alphaEquivInf_context_compat c h⟩

/-- `Setoid` instance for infinitary `α`-equivalence on `FinVarTerm`. -/
def alphaEquivInfSetoid : Setoid FinVarTerm where
  r := AlphaEquivInf
  iseqv := alphaEquivInf_equivalence

/-- The setoid relation of `alphaEquivInfSetoid` is `AlphaEquivInf`. -/
theorem alphaEquivInfSetoid_r_iff {t u : FinVarTerm} :
    alphaEquivInfSetoid.r t u ↔ AlphaEquivInf t u := by rfl

/-- Infinitary `α`-equivalent terms have the exact same set of free variables. -/
theorem fv_eq_of_alphaEquivInf {t u : FinVarTerm} (h : AlphaEquivInf t u) :
    t.raw.fv = u.raw.fv := by
  ext x
  simp only [RowTerm.mem_fv_iff]
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
  · have hln := (BotTerm.alphaEquiv_iff_toLN_eq _ _).1 (h n)
    simp only [trunc] at hln
    rw [← BotTerm.fv_toLN_nil, ← hln, BotTerm.fv_toLN_nil]
    exact hn
  · have hln := (BotTerm.alphaEquiv_iff_toLN_eq _ _).1 (h n)
    simp only [trunc] at hln
    rw [← BotTerm.fv_toLN_nil, hln, BotTerm.fv_toLN_nil]
    exact hn

end FinVarTerm

/-! ### Coinductive Locally Nameless Representation (`LNRowTerm`) -/

/-- Head constructors for coinductive locally nameless infinitary terms. -/
inductive LNHead : Type where
  /-- Bound variable index `k`. -/
  | bvar : ℕ → LNHead
  /-- Free variable `x`. -/
  | fvar : Var → LNHead
  /-- Lambda abstraction of argument type `A`. -/
  | abs : SimpleType → LNHead
  /-- Application. -/
  | app : LNHead
  /-- Numeral zero. -/
  | zero : LNHead
  /-- Successor. -/
  | succ : LNHead
  /-- Conditional. -/
  | cond : LNHead
  deriving DecidableEq

/-- Child index type for each `LNHead`. -/
@[expose] def LNHead.Arity : LNHead → Type
  | .bvar _ => PEmpty
  | .fvar _ => PEmpty
  | .abs _ => Unit
  | .app => Bool
  | .zero => PEmpty
  | .succ => Unit
  | .cond => Bool

/-- Polynomial functor defining `LNRowTerm`. -/
@[expose] def lnPF : PFunctor.{0, 0} :=
  ⟨LNHead, LNHead.Arity⟩

/-- Coinductive locally nameless infinitary terms. -/
@[ext]
structure LNRowTerm : Type where
  /-- Underlying `PFunctor.M` coinductive tree. -/
  toM : PFunctor.M lnPF

/-- One-step view of an `LNRowTerm`. -/
inductive LNView (α : Type) : Type where
  /-- Bound variable `bvar k`. -/
  | bvar : ℕ → LNView α
  /-- Free variable `fvar x`. -/
  | fvar : Var → LNView α
  /-- Lambda abstraction `abs A t`. -/
  | abs : SimpleType → α → LNView α
  /-- Application `app t s`. -/
  | app : α → α → LNView α
  /-- Numeral zero. -/
  | zero : LNView α
  /-- Successor. -/
  | succ : α → LNView α
  /-- Conditional. -/
  | cond : α → α → LNView α

namespace LNRowTerm

/-- Construct an `LNRowTerm` from a one-step `LNView`. -/
def mkView : LNView LNRowTerm → LNRowTerm
  | .bvar k => ⟨PFunctor.M.mk ⟨.bvar k, PEmpty.elim⟩⟩
  | .fvar x => ⟨PFunctor.M.mk ⟨.fvar x, PEmpty.elim⟩⟩
  | .abs A t => ⟨PFunctor.M.mk ⟨.abs A, fun _ => t.toM⟩⟩
  | .app t s => ⟨PFunctor.M.mk ⟨.app, fun b => Bool.casesOn b t.toM s.toM⟩⟩
  | .zero => ⟨PFunctor.M.mk ⟨.zero, PEmpty.elim⟩⟩
  | .succ t => ⟨PFunctor.M.mk ⟨.succ, fun _ => t.toM⟩⟩
  | .cond t s => ⟨PFunctor.M.mk ⟨.cond, fun b => Bool.casesOn b t.toM s.toM⟩⟩

/-- Observe the head constructor and immediate subterms of an `LNRowTerm`. -/
def destView (t : LNRowTerm) : LNView LNRowTerm :=
  match PFunctor.M.dest t.toM with
  | ⟨.bvar k, _⟩ => .bvar k
  | ⟨.fvar x, _⟩ => .fvar x
  | ⟨.abs A, f⟩ => .abs A ⟨f ()⟩
  | ⟨.app, f⟩ => .app ⟨f false⟩ ⟨f true⟩
  | ⟨.zero, _⟩ => .zero
  | ⟨.succ, f⟩ => .succ ⟨f ()⟩
  | ⟨.cond, f⟩ => .cond ⟨f false⟩ ⟨f true⟩

/-- Bound variable constructor. -/
def bvar (k : ℕ) : LNRowTerm := mkView (.bvar k)

/-- Free variable constructor. -/
def fvar (x : Var) : LNRowTerm := mkView (.fvar x)

/-- Lambda abstraction constructor. -/
def abs (A : SimpleType) (t : LNRowTerm) : LNRowTerm := mkView (.abs A t)

/-- Application constructor. -/
def app (t s : LNRowTerm) : LNRowTerm := mkView (.app t s)

/-- Zero constructor. -/
def zero : LNRowTerm := mkView .zero

/-- Successor constructor. -/
def succ (t : LNRowTerm) : LNRowTerm := mkView (.succ t)

/-- Conditional constructor. -/
def cond (t s : LNRowTerm) : LNRowTerm := mkView (.cond t s)

instance instInhabitedLNRowTerm : Inhabited LNRowTerm := ⟨zero⟩

@[simp]
theorem destView_mkView (v : LNView LNRowTerm) : destView (mkView v) = v := by
  cases v <;> simp [destView, mkView, PFunctor.M.dest_mk]

@[simp]
theorem destView_bvar (k : ℕ) : destView (bvar k) = .bvar k := destView_mkView _

@[simp]
theorem destView_fvar (x : Var) : destView (fvar x) = .fvar x := destView_mkView _

@[simp]
theorem destView_abs (A : SimpleType) (t : LNRowTerm) : destView (abs A t) = .abs A t :=
  destView_mkView _

@[simp]
theorem destView_app (t s : LNRowTerm) : destView (app t s) = .app t s := destView_mkView _

@[simp]
theorem destView_zero : destView zero = .zero := destView_mkView _

@[simp]
theorem destView_succ (t : LNRowTerm) : destView (succ t) = .succ t := destView_mkView _

@[simp]
theorem destView_cond (t s : LNRowTerm) : destView (cond t s) = .cond t s := destView_mkView _

@[simp]
theorem mkView_destView (t : LNRowTerm) : mkView (destView t) = t := by
  rcases t with ⟨m⟩
  unfold destView
  rcases h : PFunctor.M.dest m with ⟨a, f⟩
  have hm : m = PFunctor.M.mk ⟨a, f⟩ := by rw [← h, PFunctor.M.mk_dest]
  cases a <;> simp only [mkView] <;> apply LNRowTerm.ext <;> rw [hm] <;>
    apply congrArg PFunctor.M.mk <;> apply congrArg (Sigma.mk _)
  · funext x; exact x.elim
  · funext x; exact x.elim
  · funext x; cases x; rfl
  · funext b; cases b <;> rfl
  · funext x; exact x.elim
  · funext x; cases x; rfl
  · funext b; cases b <;> rfl

@[simp]
theorem mkView_bvar (k : ℕ) : mkView (.bvar k) = bvar k := by rfl

@[simp]
theorem mkView_fvar (x : Var) : mkView (.fvar x) = fvar x := by rfl

@[simp]
theorem mkView_abs (A : SimpleType) (t : LNRowTerm) : mkView (.abs A t) = abs A t := by rfl

@[simp]
theorem mkView_app (t s : LNRowTerm) : mkView (.app t s) = app t s := by rfl

@[simp]
theorem mkView_zero : mkView .zero = zero := by rfl

@[simp]
theorem mkView_succ (t : LNRowTerm) : mkView (.succ t) = succ t := by rfl

@[simp]
theorem mkView_cond (t s : LNRowTerm) : mkView (.cond t s) = cond t s := by rfl

/-- Two `LNRowTerm`s with equal one-step views are equal. -/
theorem eq_of_destView_eq {t s : LNRowTerm} (h : destView t = destView s) : t = s := by
  rw [← mkView_destView t, ← mkView_destView s, h]

/-- Corecursor for `LNRowTerm`. -/
def corec {α : Type} (g : α → LNView α) (a : α) : LNRowTerm :=
  ⟨PFunctor.M.corec (F := lnPF) (fun x =>
    match g x with
    | .bvar k => ⟨.bvar k, PEmpty.elim⟩
    | .fvar v => ⟨.fvar v, PEmpty.elim⟩
    | .abs A y => ⟨.abs A, fun _ => y⟩
    | .app y z => ⟨.app, fun b => Bool.casesOn b y z⟩
    | .zero => ⟨.zero, PEmpty.elim⟩
    | .succ y => ⟨.succ, fun _ => y⟩
    | .cond y z => ⟨.cond, fun b => Bool.casesOn b y z⟩) a⟩

/-- Unfolding equation for `LNRowTerm.corec`. -/
theorem destView_corec {α : Type} (g : α → LNView α) (a : α) :
    destView (corec g a) =
      match g a with
      | .bvar k => .bvar k
      | .fvar v => .fvar v
      | .abs A y => .abs A (corec g y)
      | .app y z => .app (corec g y) (corec g z)
      | .zero => .zero
      | .succ y => .succ (corec g y)
      | .cond y z => .cond (corec g y) (corec g z) := by
  unfold destView corec
  rw [PFunctor.M.dest_corec]
  cases g a <;> rfl

/-- Bisimulation principle for `LNRowTerm`. -/
theorem bisim (R : LNRowTerm → LNRowTerm → Prop)
    (h : ∀ t s, R t s →
      match destView t, destView s with
      | .bvar j, .bvar k => j = k
      | .fvar x, .fvar y => x = y
      | .abs A t', .abs B s' => A = B ∧ R t' s'
      | .app t₁ t₂, .app s₁ s₂ => R t₁ s₁ ∧ R t₂ s₂
      | .zero, .zero => True
      | .succ t', .succ s' => R t' s'
      | .cond t₁ t₂, .cond s₁ s₂ => R t₁ s₁ ∧ R t₂ s₂
      | _, _ => False) :
    ∀ t s, R t s → t = s := by
  intro t s hrs
  apply LNRowTerm.ext
  apply PFunctor.M.bisim (fun m₁ m₂ => R ⟨m₁⟩ ⟨m₂⟩) _ t.toM s.toM hrs
  intro m₁ m₂ hm
  have hstep := h ⟨m₁⟩ ⟨m₂⟩ hm
  have hu := congrArg LNRowTerm.toM (mkView_destView ⟨m₁⟩)
  have hv := congrArg LNRowTerm.toM (mkView_destView ⟨m₂⟩)
  cases hdu : destView ⟨m₁⟩ with
  | bvar j =>
    cases hdv : destView ⟨m₂⟩ with
    | bvar k =>
      simp only [hdu, hdv] at hstep hu hv
      subst hstep
      exact ⟨.bvar _, PEmpty.elim, PEmpty.elim,
        by rw [← hu]; exact PFunctor.M.dest_mk _,
        by rw [← hv]; exact PFunctor.M.dest_mk _, fun i => i.elim⟩
    | _ => simp only [hdu, hdv] at hstep
  | fvar x =>
    cases hdv : destView ⟨m₂⟩ with
    | fvar y =>
      simp only [hdu, hdv] at hstep hu hv
      subst hstep
      exact ⟨.fvar _, PEmpty.elim, PEmpty.elim,
        by rw [← hu]; exact PFunctor.M.dest_mk _,
        by rw [← hv]; exact PFunctor.M.dest_mk _, fun i => i.elim⟩
    | _ => simp only [hdu, hdv] at hstep
  | abs A t' =>
    cases hdv : destView ⟨m₂⟩ with
    | abs B s' =>
      simp only [hdu, hdv] at hstep hu hv
      rcases hstep with ⟨rfl, hr⟩
      exact ⟨.abs _, fun _ => _, fun _ => _,
        by rw [← hu]; exact PFunctor.M.dest_mk _,
        by rw [← hv]; exact PFunctor.M.dest_mk _, fun _ => hr⟩
    | _ => simp only [hdu, hdv] at hstep
  | app t₁ t₂ =>
    cases hdv : destView ⟨m₂⟩ with
    | app s₁ s₂ =>
      simp only [hdu, hdv] at hstep hu hv
      rcases hstep with ⟨hr1, hr2⟩
      refine ⟨.app, fun b => Bool.casesOn b t₁.toM t₂.toM, fun b => Bool.casesOn b s₁.toM s₂.toM,
        by rw [← hu]; exact PFunctor.M.dest_mk _,
        by rw [← hv]; exact PFunctor.M.dest_mk _, fun b => ?_⟩
      cases b
      · exact hr1
      · exact hr2
    | _ => simp only [hdu, hdv] at hstep
  | zero =>
    cases hdv : destView ⟨m₂⟩ with
    | zero =>
      simp only [hdu, hdv] at hu hv
      exact ⟨.zero, PEmpty.elim, PEmpty.elim,
        by rw [← hu]; exact PFunctor.M.dest_mk _,
        by rw [← hv]; exact PFunctor.M.dest_mk _, fun i => i.elim⟩
    | _ => simp only [hdu, hdv] at hstep
  | succ t' =>
    cases hdv : destView ⟨m₂⟩ with
    | succ s' =>
      simp only [hdu, hdv] at hstep hu hv
      exact ⟨.succ, fun _ => _, fun _ => _,
        by rw [← hu]; exact PFunctor.M.dest_mk _,
        by rw [← hv]; exact PFunctor.M.dest_mk _, fun _ => hstep⟩
    | _ => simp only [hdu, hdv] at hstep
  | cond t₁ t₂ =>
    cases hdv : destView ⟨m₂⟩ with
    | cond s₁ s₂ =>
      simp only [hdu, hdv] at hstep hu hv
      rcases hstep with ⟨hr1, hr2⟩
      refine ⟨.cond, fun b => Bool.casesOn b t₁.toM t₂.toM, fun b => Bool.casesOn b s₁.toM s₂.toM,
        by rw [← hu]; exact PFunctor.M.dest_mk _,
        by rw [← hv]; exact PFunctor.M.dest_mk _, fun b => ?_⟩
      cases b
      · exact hr1
      · exact hr2
    | _ => simp only [hdu, hdv] at hstep

/-- Depth-`n` truncation of an `LNRowTerm`. -/
def trunc : ℕ → LNRowTerm → LNBotTerm
  | 0, _ => .bot
  | n + 1, t =>
    match destView t with
    | .bvar k => .bvar k
    | .fvar x => .fvar x
    | .abs A u => .abs A (trunc n u)
    | .app u v => .app (trunc n u) (trunc n v)
    | .zero => .zero
    | .succ u => .succ (trunc n u)
    | .cond u v => .cond (trunc n u) (trunc n v)

@[simp]
theorem trunc_zero (t : LNRowTerm) : trunc 0 t = .bot := by rfl

/-- One-step unfolding equation for `LNRowTerm.trunc (n + 1)`. -/
theorem trunc_succ (n : ℕ) (t : LNRowTerm) :
    trunc (n + 1) t =
      match destView t with
      | .bvar k => .bvar k
      | .fvar x => .fvar x
      | .abs A u => .abs A (trunc n u)
      | .app u v => .app (trunc n u) (trunc n v)
      | .zero => .zero
      | .succ u => .succ (trunc n u)
      | .cond u v => .cond (trunc n u) (trunc n v) := by rfl

@[simp]
theorem trunc_succ_bvar (n k : ℕ) : trunc (n + 1) (bvar k) = .bvar k := by simp [trunc]

@[simp]
theorem trunc_succ_fvar (n : ℕ) (x : Var) : trunc (n + 1) (fvar x) = .fvar x := by simp [trunc]

@[simp]
theorem trunc_succ_abs (n : ℕ) (A : SimpleType) (t : LNRowTerm) :
    trunc (n + 1) (abs A t) = .abs A (trunc n t) := by simp [trunc]

@[simp]
theorem trunc_succ_app (n : ℕ) (t s : LNRowTerm) :
    trunc (n + 1) (app t s) = .app (trunc n t) (trunc n s) := by simp [trunc]

@[simp]
theorem trunc_succ_zero (n : ℕ) : trunc (n + 1) zero = .zero := by simp [trunc]

@[simp]
theorem trunc_succ_succ (n : ℕ) (t : LNRowTerm) :
    trunc (n + 1) (succ t) = .succ (trunc n t) := by simp [trunc]

@[simp]
theorem trunc_succ_cond (n : ℕ) (t s : LNRowTerm) :
    trunc (n + 1) (cond t s) = .cond (trunc n t) (trunc n s) := by simp [trunc]

/-- Truncation coherence for `LNRowTerm`. -/
theorem trunc_eq_of_trunc_succ_eq {n : ℕ} {t s : LNRowTerm}
    (h : trunc (n + 1) t = trunc (n + 1) s) : trunc n t = trunc n s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    unfold trunc at h ⊢
    cases hdt : destView t <;> cases hds : destView s <;>
      simp only [hdt, hds, reduceCtorEq] at h ⊢
    · exact h
    · exact h
    · rcases LNBotTerm.abs.inj h with ⟨rfl, h1⟩; rw [ih h1]
    · rcases LNBotTerm.app.inj h with ⟨h1, h2⟩; rw [ih h1, ih h2]
    · rw [ih (LNBotTerm.succ.inj h)]
    · rcases LNBotTerm.cond.inj h with ⟨h1, h2⟩; rw [ih h1, ih h2]

/-- Two `LNRowTerm`s are equal iff all their truncations agree. -/
theorem ext_trunc {t s : LNRowTerm} (h : ∀ n, trunc n t = trunc n s) : t = s := by
  apply bisim (fun u v => ∀ n, trunc n u = trunc n v) _ t s h
  intro u v huv
  have h1 := huv 1
  unfold trunc at h1
  cases hdu : destView u <;> cases hdv : destView v <;>
    simp only [hdu, hdv, reduceCtorEq] at h1
  · exact LNBotTerm.bvar.inj h1
  · exact LNBotTerm.fvar.inj h1
  · rcases LNBotTerm.abs.inj h1 with ⟨rfl, _⟩
    refine ⟨rfl, fun n => ?_⟩
    have hn := huv (n + 1)
    simp only [trunc, hdu, hdv, LNBotTerm.abs.injEq] at hn
    exact hn.2
  · refine ⟨fun n => ?_, fun n => ?_⟩
    · have hn := huv (n + 1)
      simp only [trunc, hdu, hdv, LNBotTerm.app.injEq] at hn
      exact hn.1
    · have hn := huv (n + 1)
      simp only [trunc, hdu, hdv, LNBotTerm.app.injEq] at hn
      exact hn.2
  · trivial
  · intro n
    have hn := huv (n + 1)
    simp only [trunc, hdu, hdv, LNBotTerm.succ.injEq] at hn
    exact hn
  · refine ⟨fun n => ?_, fun n => ?_⟩
    · have hn := huv (n + 1)
      simp only [trunc, hdu, hdv, LNBotTerm.cond.injEq] at hn
      exact hn.1
    · have hn := huv (n + 1)
      simp only [trunc, hdu, hdv, LNBotTerm.cond.injEq] at hn
      exact hn.2

/-- Free variables of an `LNRowTerm`. -/
def fv (t : LNRowTerm) : Set Var :=
  {x | ∃ n, x ∈ (trunc n t).fv}

/-- Membership characterization of `LNRowTerm.fv`. -/
theorem mem_fv_iff {x : Var} {t : LNRowTerm} : x ∈ t.fv ↔ ∃ n, x ∈ (t.trunc n).fv := by rfl

/-- An `LNRowTerm` is locally closed at binder depth `k` if every bound variable index occurring
under `d` additional abstractions is `< k + d`. -/
def LCAt (k : ℕ) (t : LNRowTerm) : Prop :=
  ∀ n, (trunc n t).LCAt k

/-- Characterization of `LNRowTerm.LCAt`. -/
theorem lcAt_iff {k : ℕ} {t : LNRowTerm} : t.LCAt k ↔ ∀ n, (t.trunc n).LCAt k := by rfl

@[simp]
theorem fv_bvar (k : ℕ) : (bvar k).fv = ∅ := by
  ext y; simp only [mem_fv_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro n; cases n <;> simp

@[simp]
theorem fv_fvar (x : Var) : (fvar x).fv = {x} := by
  ext y; simp only [mem_fv_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨n, hn⟩ => by cases n with | zero => simp at hn | succ n => simpa using hn,
    fun h => ⟨1, by simp [h]⟩⟩

@[simp]
theorem fv_abs (A : SimpleType) (t : LNRowTerm) : (abs A t).fv = t.fv := by
  ext y; simp only [mem_fv_iff]
  exact ⟨fun ⟨n, hn⟩ => by
      cases n with
      | zero => simp at hn
      | succ n => exact ⟨n, by simpa using hn⟩,
    fun ⟨n, hn⟩ => ⟨n + 1, by simpa using hn⟩⟩

@[simp]
theorem fv_app (t s : LNRowTerm) : (app t s).fv = t.fv ∪ s.fv := by
  ext y; simp only [mem_fv_iff, Set.mem_union]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union] at hn
      exact hn.imp (fun h => ⟨n, h⟩) (fun h => ⟨n, h⟩)
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨n + 1, by simp [hn]⟩
    · exact ⟨n + 1, by simp [hn]⟩

@[simp]
theorem fv_zero : zero.fv = ∅ := by
  ext y; simp only [mem_fv_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro n; cases n <;> simp

@[simp]
theorem fv_succ (t : LNRowTerm) : (succ t).fv = t.fv := by
  ext y; simp only [mem_fv_iff]
  exact ⟨fun ⟨n, hn⟩ => by
      cases n with
      | zero => simp at hn
      | succ n => exact ⟨n, by simpa using hn⟩,
    fun ⟨n, hn⟩ => ⟨n + 1, by simpa using hn⟩⟩

@[simp]
theorem fv_cond (t s : LNRowTerm) : (cond t s).fv = t.fv ∪ s.fv := by
  ext y; simp only [mem_fv_iff, Set.mem_union]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [trunc_succ_cond, LNBotTerm.fv_cond, Finset.mem_union] at hn
      exact hn.imp (fun h => ⟨n, h⟩) (fun h => ⟨n, h⟩)
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨n + 1, by simp [hn]⟩
    · exact ⟨n + 1, by simp [hn]⟩

@[simp]
theorem lcAt_bvar (k j : ℕ) : (bvar j).LCAt k ↔ j < k := by
  rw [lcAt_iff]
  exact ⟨fun h => by simpa using h 1, fun h n => by cases n <;> simp [h]⟩

@[simp]
theorem lcAt_fvar (k : ℕ) (x : Var) : (fvar x).LCAt k := by
  rw [lcAt_iff]; intro n; cases n <;> simp

@[simp]
theorem lcAt_abs (k : ℕ) (A : SimpleType) (t : LNRowTerm) :
    (abs A t).LCAt k ↔ t.LCAt (k + 1) := by
  rw [lcAt_iff, lcAt_iff]
  exact ⟨fun h n => by simpa using h (n + 1), fun h n => by cases n <;> simp [h]⟩

theorem lcAt_app_iff (k : ℕ) (t s : LNRowTerm) :
    (app t s).LCAt k ↔ t.LCAt k ∧ s.LCAt k := by
  rw [lcAt_iff, lcAt_iff, lcAt_iff]
  refine ⟨fun h => ⟨fun n => ?_, fun n => ?_⟩,
    fun ⟨ht, hs⟩ n => by cases n <;> simp [LNBotTerm.lcAt_app_iff, ht, hs]⟩
  · have h' := h (n + 1)
    rw [trunc_succ_app, LNBotTerm.lcAt_app_iff] at h'
    exact h'.1
  · have h' := h (n + 1)
    rw [trunc_succ_app, LNBotTerm.lcAt_app_iff] at h'
    exact h'.2

@[simp]
theorem lcAt_zero (k : ℕ) : zero.LCAt k := by
  rw [lcAt_iff]; intro n; cases n <;> simp

@[simp]
theorem lcAt_succ (k : ℕ) (t : LNRowTerm) : (succ t).LCAt k ↔ t.LCAt k := by
  rw [lcAt_iff, lcAt_iff]
  exact ⟨fun h n => by simpa using h (n + 1), fun h n => by cases n <;> simp [h]⟩

theorem lcAt_cond_iff (k : ℕ) (t s : LNRowTerm) :
    (cond t s).LCAt k ↔ t.LCAt k ∧ s.LCAt k := by
  rw [lcAt_iff, lcAt_iff, lcAt_iff]
  refine ⟨fun h => ⟨fun n => ?_, fun n => ?_⟩,
    fun ⟨ht, hs⟩ n => by cases n <;> simp [LNBotTerm.lcAt_cond_iff, ht, hs]⟩
  · have h' := h (n + 1)
    rw [trunc_succ_cond, LNBotTerm.lcAt_cond_iff] at h'
    exact h'.1
  · have h' := h (n + 1)
    rw [trunc_succ_cond, LNBotTerm.lcAt_cond_iff] at h'
    exact h'.2

end LNRowTerm

/-- Corecursive locally nameless encoding of a `RowTerm` under binder environment `env`. -/
def RowTerm.toLNInf (env : List Var) (t : RowTerm) : LNRowTerm :=
  LNRowTerm.corec (fun p : List Var × RowTerm =>
    match p.2.destView with
    | .var x =>
      match BotTerm.lookupEnv p.1 x with
      | .bvar k => .bvar k
      | .fvar y => .fvar y
      | _ => .fvar x
    | .abs x A u => .abs A (x :: p.1, u)
    | .app u v => .app (p.1, u) (p.1, v)
    | .zero => .zero
    | .succ u => .succ (p.1, u)
    | .cond u v => .cond (p.1, u) (p.1, v)) (env, t)

/-- Truncation commutes with the locally nameless encoding. -/
theorem RowTerm.trunc_toLNInf (n : ℕ) (env : List Var) (t : RowTerm) :
    (t.toLNInf env).trunc n = (t.trunc n).toLN env := by
  induction n generalizing env t with
  | zero => simp [LNRowTerm.trunc]
  | succ n ih =>
    unfold LNRowTerm.trunc RowTerm.toLNInf
    rw [LNRowTerm.destView_corec, RowTerm.trunc_succ]
    cases hdt : t.destView with
    | var x =>
      simp only [BotTerm.toLN_var]
      rcases BotTerm.lookupEnv_is_bvar_or_fvar env x with ⟨k, _, hEq⟩ | ⟨_, hEq⟩
      · simp [hEq]
      · simp [hEq]
    | abs x A u =>
      simp only [BotTerm.toLN_abs]
      exact congrArg _ (ih (x :: env) u)
    | app u v =>
      simp only [BotTerm.toLN_app]
      exact congrArg₂ _ (ih env u) (ih env v)
    | zero => simp
    | succ u =>
      simp only [BotTerm.toLN_succ]
      exact congrArg _ (ih env u)
    | cond u v =>
      simp only [BotTerm.toLN_cond]
      exact congrArg₂ _ (ih env u) (ih env v)

/-- `toLNInf env t` is locally closed at binder depth `env.length`. -/
theorem RowTerm.toLNInf_lcAt (env : List Var) (t : RowTerm) :
    (t.toLNInf env).LCAt env.length := by
  intro n
  rw [trunc_toLNInf]
  exact BotTerm.toLN_lcAt env (t.trunc n)

/-- Free variables are preserved by `toLNInf []`. -/
theorem RowTerm.fv_toLNInf_nil (t : RowTerm) : (t.toLNInf []).fv = t.fv := by
  ext x
  simp only [LNRowTerm.fv, Set.mem_ofPred_eq, RowTerm.mem_fv_iff, trunc_toLNInf,
    BotTerm.fv_toLN_nil]

/-- Infinitary `α`-equivalence on `FinVarTerm` coincides with equality of coinductive locally
nameless encodings. -/
theorem FinVarTerm.alphaEquivInf_iff_toLNInf_eq (t u : FinVarTerm) :
    AlphaEquivInf t u ↔ t.raw.toLNInf [] = u.raw.toLNInf [] := by
  constructor
  · intro h
    apply LNRowTerm.ext_trunc
    intro n
    rw [RowTerm.trunc_toLNInf, RowTerm.trunc_toLNInf]
    exact (BotTerm.alphaEquiv_iff_toLN_eq _ _).1 (h n)
  · intro h n
    rw [trunc, trunc, BotTerm.alphaEquiv_iff_toLN_eq, ← RowTerm.trunc_toLNInf,
      ← RowTerm.trunc_toLNInf, h]

/-! ### Properness of `Reg-Λ^∞_T ⊂ FinVar-Λ^∞_T` (Section 1, line 1605) -/

/-- The finite numeral `succ^k(0)` in `RowTerm`. -/
def RowTerm.numeral : ℕ → RowTerm
  | 0 => RowTerm.zero
  | k + 1 => RowTerm.succ (numeral k)

private lemma RowTerm.fv_numeral (k : ℕ) : (RowTerm.numeral k).fv = ∅ := by
  induction k with
  | zero => exact fv_zero
  | succ k ih => rw [numeral, fv_succ, ih]

private lemma RowTerm.numeral_injective : Function.Injective RowTerm.numeral := by
  intro a b h
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      have h' := congrArg destView h
      simp [numeral] at h'
  | succ a ih =>
    cases b with
    | zero =>
      have h' := congrArg destView h
      simp [numeral] at h'
    | succ b =>
      have h' := congrArg destView h
      simp only [numeral, destView_succ, RowView.succ.injEq] at h'
      exact congrArg Nat.succ (ih h')

private def nonRegularCoalg : ℕ ⊕ ℕ → RowView (ℕ ⊕ ℕ)
  | .inl n => .app (.inr n) (.inl (n + 1))
  | .inr 0 => .zero
  | .inr (n + 1) => .succ (.inr n)

/-- Non-regular closed infinitary term `t_k = (succ^k(0)) t_{k+1}`. -/
def nonRegularRowTerm (k : ℕ) : RowTerm :=
  RowTerm.corec nonRegularCoalg (.inl k)

private lemma corec_inr_eq_numeral (k : ℕ) :
    RowTerm.corec nonRegularCoalg (.inr k) = RowTerm.numeral k := by
  induction k with
  | zero =>
    apply RowTerm.ext_trunc
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [RowTerm.trunc_succ, RowTerm.destView_corec]
      simp [nonRegularCoalg, RowTerm.numeral]
  | succ k ih =>
    apply RowTerm.ext_trunc
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [RowTerm.trunc_succ, RowTerm.destView_corec]
      simp only [nonRegularCoalg, RowTerm.numeral, RowTerm.trunc_succ_succ]
      exact congrArg BotTerm.succ (congrArg (RowTerm.trunc n) ih)

private lemma nonRegularRowTerm_dest (k : ℕ) :
    (nonRegularRowTerm k).destView = .app (RowTerm.numeral k) (nonRegularRowTerm (k + 1)) := by
  unfold nonRegularRowTerm
  rw [RowTerm.destView_corec]
  simp only [nonRegularCoalg, corec_inr_eq_numeral]

private lemma nonRegularRowTerm_subterm_numeral (k : ℕ) :
    ∀ m, RowTerm.subterm (nonRegularRowTerm k) (List.replicate m true ++ [false]) =
      some (RowTerm.numeral (k + m)) := by
  intro m
  induction m generalizing k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero]
    rw [RowTerm.subterm_cons, nonRegularRowTerm_dest]
    simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [RowTerm.subterm_cons, nonRegularRowTerm_dest]
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using ih (k + 1)

private lemma nonRegularRowTerm_fv (k : ℕ) : (nonRegularRowTerm k).fv = ∅ := by
  ext x
  simp only [RowTerm.mem_fv_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro n
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [RowTerm.trunc_succ, nonRegularRowTerm_dest]
    simp only [BotTerm.fv_app, Finset.mem_union, not_or]
    refine ⟨?_, ih (k + 1)⟩
    intro hx
    have hmem : x ∈ (RowTerm.numeral k).fv := (RowTerm.mem_fv_iff).2 ⟨n, hx⟩
    rw [RowTerm.fv_numeral] at hmem
    exact hmem

/-- `Reg-Λ^∞_T` is a proper subset of `FinVar-Λ^∞_T` (Section 1): there exists a closed
`FinVarTerm` whose syntactic tree is not regular. -/
theorem exists_finVar_not_regular : ∃ t : FinVarTerm, ¬ t.raw.IsRegular := by
  refine ⟨⟨nonRegularRowTerm 0, by rw [nonRegularRowTerm_fv]; exact Set.finite_empty⟩, ?_⟩
  intro hreg
  rw [RowTerm.isRegular_iff] at hreg
  have hsub : Set.range RowTerm.numeral ⊆
      {u : RowTerm | ∃ p : List Bool, RowTerm.subterm (nonRegularRowTerm 0) p = some u} := by
    rintro u ⟨m, rfl⟩
    exact ⟨List.replicate m true ++ [false], by
      simpa using nonRegularRowTerm_subterm_numeral 0 m⟩
  have hinf : (Set.range RowTerm.numeral).Infinite :=
    Set.infinite_range_of_injective RowTerm.numeral_injective
  exact hinf (hreg.subset hsub)

end Papers.arxiv_2606_23573
