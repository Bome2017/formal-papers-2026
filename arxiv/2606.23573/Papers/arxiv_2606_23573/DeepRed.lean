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

public import Mathlib.Order.SuccPred.Limit
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2606_23573.Reduction
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Transfinite Reductions, `cond`-Convergence, and Depth-Indexed `DeepRed`

This module formalizes transfinite reduction sequences of arbitrary ordinal length `α`,
`cond`-convergence (Definition 8, `def:cond-convergence`) and strong convergence
(Section 3 of `arXiv:2606.23573`), the universe-free depth-indexed infinitary reduction relation
`DeepRed d`, and depth-stratified step relations `LevelStep`, `StepOrSucc`, and `Fin0Red`.

## Main definitions

- `TransfReduction`: transfinite reduction sequence `(t_β)_{β < α}` with contracted positions and
  metric continuity at limit ordinals.
- `IsCondConvergent`, `IsStronglyConvergent`: `cond`-convergence (Definition 8) and strong
  convergence.
- `DeepRed`: universe-free inductive characterization of `cond`-convergent reductions at
  `cond`-depth `≥ d`.
- `LevelStep`, `StepOrSucc`, `Fin0Red`: depth-stratified single-step relations.

## Main results

- `isCondConvergent_imp_isStronglyConvergent`: every `cond`-convergent reduction is strongly
  convergent.
- `exists_stronglyConvergent_not_condConvergent`: strong convergence does not imply
  `cond`-convergence (`main.tex:1900`).
- `DeepRed.of_transfReduction`: every `cond`-convergent transfinite reduction of arbitrary ordinal
  length lifts to `DeepRed`.
- `deepRed0_iff_fin0Red`: `DeepRed 0` decomposes into finitely many `LevelStep 0` steps followed
  by `DeepRed 1`.
-/

namespace Papers.arxiv_2606_23573

public section

universe u

/-! ### Ordinal Limit Helpers -/

theorem ord_lt_add_one {β : Ordinal.{u}} : β < β + 1 := by
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ β

theorem ord_add_one_lt_of_isSuccLimit {lam β : Ordinal.{u}}
    (hlim : Order.IsSuccLimit lam) (hβ : β < lam) : β + 1 < lam := by
  rw [← Order.succ_eq_add_one]
  exact hlim.succ_lt hβ

private lemma ord_pos_of_isSuccLimit {lam : Ordinal.{u}} (hlim : Order.IsSuccLimit lam) :
    (0 : Ordinal.{u}) < lam :=
  hlim.bot_lt

private lemma ord_eq_zero_of_isMin {a : Ordinal.{u}} (ha : IsMin a) : a = 0 :=
  le_antisymm (ha zero_le) zero_le

private lemma term_fv_finite (t : Term) : t.fv.Finite := by
  have hEq : (t.fvFinset : Set Var) = t.fv := by
    ext x; exact Term.mem_fvFinset
  rw [← hEq]
  exact t.fvFinset.finite_toSet

/-! ### Transfinite Reductions, `cond`-Convergence, and Strong Convergence (Definition 8) -/

/-- A transfinite reduction sequence `(t_β)_{β < α}` of ordinal length `α`, recording the
contracted redex position `pos β` at every successor step `β + 1 < α` and requiring metric
convergence `t_β → t_λ` at every limit ordinal `λ < α`. -/
structure TransfReduction (α : Ordinal.{u}) : Type (u + 1) where
  /-- The term at ordinal index `β < α`. -/
  term : ∀ β : Ordinal.{u}, β < α → Term
  /-- The redex position contracted at step `β → β + 1`. -/
  pos : ∀ β : Ordinal.{u}, β + 1 < α → Pos
  /-- Each successor step is a valid position-tracked reduction. -/
  step : ∀ β (h : β + 1 < α),
    ReducesAt (term β (lt_trans ord_lt_add_one h)) (pos β h) (term (β + 1) h)
  /-- Continuity at every limit ordinal `lam < α` in the ultrametric space `Term`. -/
  limit : ∀ lam, Order.IsSuccLimit lam → ∀ (hlam : lam < α),
    Filter.Tendsto (fun γ : Set.Iio lam => term γ.1 (lt_trans γ.2 hlam))
      Filter.atTop (nhds (term lam hlam))

/-- Predicate asserting that every step of `R` contracts a redex of minimum `cond`-depth. -/
abbrev TransfReduction.IsMinCondDepth {α : Ordinal.{u}} (R : TransfReduction α) : Prop :=
  ∀ β (h : β + 1 < α),
    IsMinCondDepthRedex (R.term β (lt_trans ord_lt_add_one h)) (R.pos β h)

/-- `cond`-convergence of a transfinite reduction sequence (Definition 8, `def:cond-convergence`):
for every limit ordinal `λ ≤ α`, the `cond`-depth of the contracted redexes tends to `∞` as
`β → λ`. -/
def IsCondConvergent {α : Ordinal.{u}} (R : TransfReduction α) : Prop :=
  ∀ lam (hlim : Order.IsSuccLimit lam) (hlam : lam ≤ α),
    Filter.Tendsto
      (fun γ : Set.Iio lam =>
        (R.term γ.1 (lt_of_lt_of_le γ.2 hlam)).condDepth
          (R.pos γ.1 (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim γ.2) hlam)))
      Filter.atTop Filter.atTop

/-- Strong convergence of a transfinite reduction sequence (`main.tex:1887`, Kennaway et al.):
at every limit ordinal `λ ≤ α`, the sequence of terms converges in `Term` and the depth
(`pos.length`) of contracted redexes tends to `∞`. -/
abbrev IsStronglyConvergent {α : Ordinal.{u}} (R : TransfReduction α) : Prop :=
  ∀ lam (hlim : Order.IsSuccLimit lam) (hlam : lam ≤ α),
    (∃ lim : Term,
      Filter.Tendsto
        (fun γ : Set.Iio lam => R.term γ.1 (lt_of_lt_of_le γ.2 hlam))
        Filter.atTop (nhds lim)) ∧
    Filter.Tendsto
      (fun γ : Set.Iio lam =>
        (R.pos γ.1 (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim γ.2) hlam)).length)
      Filter.atTop Filter.atTop

/-- Explicit `∃ β < lam, ∀ γ ≥ β` characterization of `IsCondConvergent`. -/
theorem isCondConvergent_iff {α : Ordinal.{u}} {R : TransfReduction α} :
    IsCondConvergent R ↔
      ∀ lam (hlim : Order.IsSuccLimit lam) (hlam : lam ≤ α) (M : ℕ),
        ∃ β : Ordinal.{u}, ∃ _ : β < lam, ∀ γ (hγ : γ < lam), β ≤ γ →
          M ≤ (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
            (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) := by
  constructor
  · intro h lam hlim hlam M
    have : Nonempty (Set.Iio lam) := ⟨⟨0, ord_pos_of_isSuccLimit hlim⟩⟩
    obtain ⟨⟨β, hβ⟩, hge⟩ := (Filter.tendsto_atTop_atTop.1 (h lam hlim hlam)) M
    exact ⟨β, hβ, fun γ hγ hle => hge ⟨γ, hγ⟩ hle⟩
  · intro h lam hlim hlam
    have : Nonempty (Set.Iio lam) := ⟨⟨0, ord_pos_of_isSuccLimit hlim⟩⟩
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨β, hβ, hge⟩ := h lam hlim hlam M
    exact ⟨⟨β, hβ⟩, fun ⟨γ, hγ⟩ hle => hge γ hγ hle⟩

/-- Transfinite reductions never introduce free variables beyond `R.term 0`. -/
theorem TransfReduction.fv_subset {α : Ordinal.{u}} (R : TransfReduction α)
    {β : Ordinal.{u}} (hβ : β < α) (h0 : 0 < α) :
    (R.term β hβ).fv ⊆ (R.term 0 h0).fv := by
  refine wellFounded_lt.induction
    (C := fun ξ => ∀ hξ : ξ < α, (R.term ξ hξ).fv ⊆ (R.term 0 h0).fv) β ?_ hβ
  intro ξ ih
  refine Order.isSuccLimitRecOn
    (motive := fun ξ => (∀ η < ξ, ∀ hη : η < α, (R.term η hη).fv ⊆ (R.term 0 h0).fv) →
      ∀ hξ : ξ < α, (R.term ξ hξ).fv ⊆ (R.term 0 h0).fv)
    ξ ?_ ?_ ?_ ih
  · intro a ha _ _
    have hEq : a = 0 := ord_eq_zero_of_isMin ha
    subst hEq; exact Set.Subset.rfl
  · intro γ _
    rw [Order.succ_eq_add_one]
    intro ihγ hγ1
    exact (R.step γ hγ1).fv_subset.trans (ihγ γ ord_lt_add_one (lt_trans ord_lt_add_one hγ1))
  · intro lam hlim ihlam hlam
    have htend := Term.tendsto_iff_eventually_trunc_eq.1 (R.limit lam hlim hlam)
    intro x hx
    obtain ⟨n, hn⟩ := Term.mem_fv_iff.1 hx
    have : Nonempty (Set.Iio lam) := ⟨⟨0, ord_pos_of_isSuccLimit hlim⟩⟩
    obtain ⟨⟨γ, hγ⟩, hge⟩ := Filter.eventually_atTop.1 (htend n)
    have heq : (R.term γ (lt_trans hγ hlam)).trunc n = (R.term lam hlam).trunc n :=
      hge ⟨γ, hγ⟩ le_rfl
    rw [← heq] at hn
    exact ihlam γ hγ (lt_trans hγ hlam) (Term.mem_fv_iff.2 ⟨n, hn⟩)

/-- If every step in `[β, γ)` has position length `≥ n`, then `R.term β` and `R.term γ` share the
same depth-`n` truncation. -/
theorem TransfReduction.trunc_eq_of_forall_le_length {α : Ordinal.{u}} (R : TransfReduction α)
    {β γ : Ordinal.{u}} {n : ℕ} (hβγ : β ≤ γ) (hγ : γ < α)
    (hlen : ∀ δ (hδ1 : δ + 1 < α), β ≤ δ → δ < γ → n ≤ (R.pos δ hδ1).length) :
    (R.term β (lt_of_le_of_lt hβγ hγ)).trunc n = (R.term γ hγ).trunc n := by
  let P : Ordinal.{u} → Prop := fun ξ =>
    ∀ (hβξ : β ≤ ξ) (hξ : ξ < α),
      (∀ δ (hδ1 : δ + 1 < α), β ≤ δ → δ < ξ → n ≤ (R.pos δ hδ1).length) →
      (R.term β (lt_of_le_of_lt hβξ hξ)).trunc n = (R.term ξ hξ).trunc n
  refine wellFounded_lt.induction (C := P) γ ?_ hβγ hγ hlen
  intro ξ ih
  refine Order.isSuccLimitRecOn (motive := fun ξ => (∀ η < ξ, P η) → P ξ) ξ ?_ ?_ ?_ ih
  · intro a ha _ hβa _ _
    have ha0 : a = 0 := ord_eq_zero_of_isMin ha
    subst ha0
    have hEq : β = 0 := le_antisymm hβa zero_le
    subst hEq; rfl
  · intro δ _
    rw [Order.succ_eq_add_one]
    intro ihδ hβδ1 hδ1 hlen
    rcases lt_or_eq_of_le hβδ1 with hlt | rfl
    · have hβδ : β ≤ δ := by
        have hlt' : β < Order.succ δ := by rwa [Order.succ_eq_add_one]
        exact Order.le_of_lt_succ hlt'
      have h1 := ihδ δ ord_lt_add_one hβδ (lt_trans ord_lt_add_one hδ1)
        (fun ζ hζ1 hβζ hζδ => hlen ζ hζ1 hβζ (lt_trans hζδ ord_lt_add_one))
      have h2 := (R.step δ hδ1).trunc_eq_of_le_length (hlen δ hδ1 hβδ ord_lt_add_one)
      exact h1.trans h2
    · rfl
  · intro lam hlim ihlam hβlam hlam hlen
    rcases lt_or_eq_of_le hβlam with hlt | rfl
    · have htend := Term.tendsto_iff_eventually_trunc_eq.1 (R.limit lam hlim hlam)
      have : Nonempty (Set.Iio lam) := ⟨⟨β, hlt⟩⟩
      obtain ⟨⟨δ₀, hδ₀⟩, hge⟩ := Filter.eventually_atTop.1 (htend n)
      let δ : Ordinal.{u} := max β δ₀
      have hδ_lt : δ < lam := max_lt hlt hδ₀
      have h1 : (R.term β (lt_trans hlt hlam)).trunc n =
          (R.term δ (lt_trans hδ_lt hlam)).trunc n :=
        ihlam δ hδ_lt (le_max_left _ _) (lt_trans hδ_lt hlam)
          (fun ζ hζ1 hβζ hζδ => hlen ζ hζ1 hβζ (lt_trans hζδ hδ_lt))
      have h2 : (R.term δ (lt_trans hδ_lt hlam)).trunc n = (R.term lam hlam).trunc n :=
        hge ⟨δ, hδ_lt⟩ (Subtype.mk_le_mk.2 (le_max_right β δ₀))
      exact h1.trans h2
    · rfl

/-- Every `cond`-convergent transfinite reduction is strongly convergent (`main.tex:1900`). -/
theorem isCondConvergent_imp_isStronglyConvergent {α : Ordinal.{u}} {R : TransfReduction α}
    (h : IsCondConvergent R) : IsStronglyConvergent R := by
  intro lam hlim hlam
  have h0_lt_lam : (0 : Ordinal.{u}) < lam := ord_pos_of_isSuccLimit hlim
  have h0_lt_α : (0 : Ordinal.{u}) < α := lt_of_lt_of_le h0_lt_lam hlam
  have : Nonempty (Set.Iio lam) := ⟨⟨0, h0_lt_lam⟩⟩
  have hlen_tendsto :
      Filter.Tendsto
        (fun γ : Set.Iio lam =>
          (R.pos γ.1 (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim γ.2) hlam)).length)
        Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨β, hβ, hge⟩ := isCondConvergent_iff.1 h lam hlim hlam M
    refine ⟨⟨β, hβ⟩, fun ⟨γ, hγ⟩ hle => ?_⟩
    exact (hge γ hγ hle).trans (Term.condDepth_le_length _ _)
  refine ⟨?_, hlen_tendsto⟩
  have hstab : ∀ n : ℕ, ∃ a : LNBotTerm,
      ∀ᶠ γ : Set.Iio lam in Filter.atTop,
        (R.term γ.1 (lt_of_lt_of_le γ.2 hlam)).trunc n = a := by
    intro n
    obtain ⟨⟨β, hβ⟩, hge⟩ := Filter.tendsto_atTop_atTop.1 hlen_tendsto n
    refine ⟨(R.term β (lt_of_lt_of_le hβ hlam)).trunc n, Filter.eventually_atTop.2 ⟨⟨β, hβ⟩, ?_⟩⟩
    rintro ⟨γ, hγ⟩ hβγ
    symm
    exact R.trunc_eq_of_forall_le_length hβγ (lt_of_lt_of_le hγ hlam)
      (fun δ _ hβδ hδγ => hge ⟨δ, lt_trans hδγ hγ⟩ hβδ)
  obtain ⟨lim, htend, _⟩ := Term.exists_limit_of_eventually_trunc_eq
    (S := (R.term 0 h0_lt_α).fv) (term_fv_finite (R.term 0 h0_lt_α))
    (fun γ => R.fv_subset (lt_of_lt_of_le γ.2 hlam) h0_lt_α) hstab
  exact ⟨lim, htend⟩

/-- An infinite chain `(I 0) ((I 0) ((I 0) ⋯))` of `β`-redexes with no `cond` nodes, used to
witness that strong convergence does not imply `cond`-convergence (`main.tex:1900`). -/
private def redexChainStepFn (s : Option LNRowTerm) : LNView (Option LNRowTerm) :=
  match s with
  | none =>
    .app (some (LNRowTerm.app (LNRowTerm.abs .nat (LNRowTerm.bvar 0)) LNRowTerm.zero)) none
  | some v =>
    match v.destView with
    | .bvar j => .bvar j
    | .fvar x => .fvar x
    | .abs A b => .abs A (some b)
    | .app a b => .app (some a) (some b)
    | .zero => .zero
    | .succ a => .succ (some a)
    | .cond a b => .cond (some a) (some b)

private def redexChainLN : LNRowTerm :=
  LNRowTerm.corec redexChainStepFn none

private lemma corec_redexChain_some (v : LNRowTerm) :
    LNRowTerm.corec redexChainStepFn (some v) = v := by
  apply LNRowTerm.bisim (fun a b => a = LNRowTerm.corec redexChainStepFn (some b)) _ _ _ rfl
  intro a b hab
  subst hab
  rw [LNRowTerm.destView_corec]
  dsimp only [redexChainStepFn]
  cases hb : b.destView with
  | bvar _ | fvar _ => rfl
  | zero => trivial
  | abs _ _ => exact ⟨rfl, rfl⟩
  | succ _ => rfl
  | app _ _ | cond _ _ => exact ⟨rfl, rfl⟩

private lemma redexChainLN_eq :
    redexChainLN =
      LNRowTerm.app (LNRowTerm.app (LNRowTerm.abs .nat (LNRowTerm.bvar 0)) LNRowTerm.zero)
        redexChainLN := by
  apply LNRowTerm.eq_of_destView_eq
  conv_lhs => unfold redexChainLN; rw [LNRowTerm.destView_corec]
  dsimp only [redexChainStepFn]
  simp only [LNRowTerm.destView_app, corec_redexChain_some]
  rfl

private lemma redexChainLN_lc : redexChainLN.LCAt 0 := by
  rw [LNRowTerm.lcAt_iff]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [redexChainLN_eq, LNRowTerm.trunc_succ_app, LNBotTerm.lcAt_app_iff]
    refine ⟨?_, ih⟩
    have hid : (LNRowTerm.app (LNRowTerm.abs .nat (LNRowTerm.bvar 0)) LNRowTerm.zero).LCAt 0 := by
      rw [LNRowTerm.lcAt_app_iff, LNRowTerm.lcAt_abs, LNRowTerm.lcAt_bvar]
      exact ⟨Nat.zero_lt_one, LNRowTerm.lcAt_zero 0⟩
    exact (LNRowTerm.lcAt_iff.1 hid) n

private lemma redexChainLN_fv : redexChainLN.fv = ∅ := by
  ext x
  simp only [LNRowTerm.mem_fv_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [redexChainLN_eq, LNRowTerm.trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union, not_or]
    refine ⟨?_, ih⟩
    cases n with
    | zero => simp
    | succ m =>
      rw [LNRowTerm.trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union, not_or]
      refine ⟨?_, by cases m <;> simp⟩
      cases m with
      | zero => simp
      | succ k =>
        rw [LNRowTerm.trunc_succ_abs, LNBotTerm.fv_abs]
        cases k with
        | zero => simp
        | succ _ => rw [LNRowTerm.trunc_succ_bvar, LNBotTerm.fv_bvar]; exact Finset.notMem_empty x

private def redexChainTerm : Term :=
  ⟨redexChainLN, redexChainLN_lc, by rw [redexChainLN_fv]; exact Set.finite_empty⟩

private lemma redexChainTerm_eq :
    redexChainTerm =
      Term.app (Term.app (Term.abs 0 .nat (Term.var 0)) Term.zero) redexChainTerm := by
  apply Term.ext
  simp only [Term.ln_app, Term.ln_abs, Term.ln_var, Term.ln_zero, LNRowTerm.closeRec_fvar]
  exact redexChainLN_eq

private def redexChainStep : ℕ → Term
  | 0 => redexChainTerm
  | n + 1 => Term.app Term.zero (redexChainStep n)

private lemma redexChainStep_reducesAt (n : ℕ) :
    ReducesAt (redexChainStep n) (List.replicate n true ++ [false]) (redexChainStep (n + 1)) := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, redexChainStep]
    conv => arg 1; rw [redexChainTerm_eq]
    refine ReducesAt.appL (ReducesAt.root (Or.inl ?_))
    simpa [Term.subst_var_self] using BetaReduces.beta 0 .nat (Term.var 0) Term.zero
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, redexChainStep]
    exact ReducesAt.appR ih

private lemma redexChainStep_condDepth (n : ℕ) :
    (redexChainStep n).condDepth (List.replicate n true ++ [false]) = 0 := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, redexChainStep]
    conv_lhs => rw [redexChainTerm_eq]
    simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, redexChainStep, Term.condDepth_app_true]
    exact ih

private lemma redexChainStep_trunc_eq (n m : ℕ) (h : n ≤ m) :
    (redexChainStep n).trunc n = (redexChainStep m).trunc n := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [redexChainStep, Term.trunc_succ_app]
      congr 1
      exact ih m (Nat.le_of_succ_le_succ h)

/-- Strong convergence does not imply `cond`-convergence (`main.tex:1900`): there exists a
transfinite reduction of length `ω` that is strongly convergent (redex depth `n + 1 → ∞` and the
terms converge in `Term`) while every contracted redex has `cond`-depth `0`. -/
theorem exists_stronglyConvergent_not_condConvergent :
    ∃ R : TransfReduction Ordinal.omega0.{u},
      IsStronglyConvergent R ∧ ¬ IsCondConvergent R := by
  classical
  let toNat : ∀ β : Ordinal.{u}, β < Ordinal.omega0.{u} → ℕ :=
    fun β hβ => Classical.choose (Ordinal.lt_omega0.1 hβ)
  have htoNat : ∀ β (hβ : β < Ordinal.omega0.{u}), β = (toNat β hβ : Ordinal.{u}) :=
    fun β hβ => Classical.choose_spec (Ordinal.lt_omega0.1 hβ)
  have htoNat_succ : ∀ β (hβ1 : β + 1 < Ordinal.omega0.{u}),
      toNat (β + 1) hβ1 = toNat β (lt_trans ord_lt_add_one hβ1) + 1 := by
    intro β hβ1
    have h1 := htoNat (β + 1) hβ1
    have h2 := htoNat β (lt_trans ord_lt_add_one hβ1)
    have h3 : ((toNat β (lt_trans ord_lt_add_one hβ1) + 1 : ℕ) : Ordinal.{u}) =
        (toNat (β + 1) hβ1 : Ordinal.{u}) := by
      rw [Nat.cast_succ, ← h2]
      exact h1
    exact Nat.cast_injective h3.symm
  let R : TransfReduction Ordinal.omega0.{u} :=
    { term := fun β hβ => redexChainStep (toNat β hβ)
      pos := fun β hβ1 => List.replicate (toNat β (lt_trans ord_lt_add_one hβ1)) true ++ [false]
      step := fun β hβ1 => by
        rw [htoNat_succ β hβ1]
        exact redexChainStep_reducesAt _
      limit := fun lam hlim hlam =>
        (not_lt_of_ge (Ordinal.omega0_le_of_isSuccLimit hlim) hlam).elim }
  refine ⟨R, ?_, ?_⟩
  · intro lam hlim hlam
    have hlam_eq : lam = Ordinal.omega0.{u} :=
      le_antisymm hlam (Ordinal.omega0_le_of_isSuccLimit hlim)
    subst hlam_eq
    have : Nonempty (Set.Iio (Ordinal.omega0.{u})) :=
      ⟨⟨0, ord_pos_of_isSuccLimit Ordinal.isSuccLimit_omega0⟩⟩
    have hlen : Filter.Tendsto
        (fun γ : Set.Iio (Ordinal.omega0.{u}) =>
          (R.pos γ.1 (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim γ.2) le_rfl)).length)
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨⟨(M : Ordinal.{u}), Ordinal.natCast_lt_omega0 M⟩, ?_⟩
      rintro ⟨γ, hγ⟩ hle
      have hle' : M ≤ toNat γ hγ := by
        change (M : Ordinal.{u}) ≤ γ at hle
        rw [htoNat γ hγ] at hle
        exact Nat.cast_le.1 hle
      change M ≤ (List.replicate (toNat γ hγ) true ++ [false]).length
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      omega
    refine ⟨?_, hlen⟩
    have h0 : (0 : Ordinal.{u}) < Ordinal.omega0.{u} :=
      ord_pos_of_isSuccLimit Ordinal.isSuccLimit_omega0
    have hstab : ∀ n : ℕ, ∃ a : LNBotTerm,
        ∀ᶠ γ : Set.Iio (Ordinal.omega0.{u}) in Filter.atTop,
          (R.term γ.1 γ.2).trunc n = a := by
      intro n
      refine ⟨(redexChainStep n).trunc n,
        Filter.eventually_atTop.2 ⟨⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n⟩, ?_⟩⟩
      rintro ⟨γ, hγ⟩ hle
      have hle' : n ≤ toNat γ hγ := by
        change (n : Ordinal.{u}) ≤ γ at hle
        rw [htoNat γ hγ] at hle
        exact Nat.cast_le.1 hle
      exact (redexChainStep_trunc_eq n (toNat γ hγ) hle').symm
    obtain ⟨lim, htend, _⟩ := Term.exists_limit_of_eventually_trunc_eq
      (S := (R.term 0 h0).fv) (term_fv_finite (R.term 0 h0))
      (fun γ => R.fv_subset γ.2 h0) hstab
    exact ⟨lim, htend⟩
  · intro hcc
    obtain ⟨β, hβ, hge⟩ := isCondConvergent_iff.1 hcc Ordinal.omega0.{u}
      Ordinal.isSuccLimit_omega0 le_rfl 1
    have h1 := hge β hβ le_rfl
    change 1 ≤ (redexChainStep (toNat β hβ)).condDepth
      (List.replicate (toNat β hβ) true ++ [false]) at h1
    rw [redexChainStep_condDepth] at h1
    exact Nat.not_succ_le_zero 0 h1

/-! ### Universe-Free Depth-Indexed Infinitary Reduction (`DeepRed`) -/

/-- Universe-free inductive characterization of `cond`-convergent reductions whose contracted
redexes all have `cond`-depth `≥ d`. -/
inductive DeepRed : ℕ → Term → Term → Prop where
  /-- Reflexivity (zero steps). -/
  | refl (d : ℕ) (t : Term) : DeepRed d t t
  /-- Appending a single step at `cond`-depth `≥ d`. -/
  | step {d : ℕ} {t u v : Term} {p : Pos} :
      DeepRed d t u → ReducesAt u p v → d ≤ u.condDepth p → DeepRed d t v
  /-- Taking the limit of a sequence whose consecutive intervals live at increasing `cond`-depths
  `d + n`. -/
  | limit {d : ℕ} {t lim : Term} {f : ℕ → Term} :
      (∀ n, DeepRed d t (f n)) →
      (∀ n, DeepRed (d + n) (f n) (f (n + 1))) →
      Filter.Tendsto f Filter.atTop (nhds lim) →
      DeepRed d t lim

namespace DeepRed

/-- A single reduction step at `cond`-depth `≥ d` yields `DeepRed d`. -/
theorem of_reducesAt {d : ℕ} {t u : Term} {p : Pos}
    (h : ReducesAt t p u) (hd : d ≤ t.condDepth p) : DeepRed d t u :=
  DeepRed.step (DeepRed.refl d t) h hd

/-- Any finite reduction sequence `t ↦* u` is a `DeepRed 0`. -/
theorem of_reducesStar {t u : Term} (h : ReducesStar t u) : DeepRed 0 t u := by
  induction h with
  | refl => exact DeepRed.refl 0 t
  | tail _ hstep ih =>
    obtain ⟨p, hp⟩ := hstep
    exact DeepRed.step ih hp (Nat.zero_le _)

/-- Monotonicity in depth: reducing at `cond`-depth `≥ d₂` also reduces at `≥ d₁` for `d₁ ≤ d₂`. -/
theorem mono {d₁ d₂ : ℕ} {t u : Term} (hle : d₁ ≤ d₂) (h : DeepRed d₂ t u) : DeepRed d₁ t u := by
  induction h generalizing d₁ with
  | refl _ t => exact DeepRed.refl d₁ t
  | step _ hred hcd ih => exact DeepRed.step (ih hle) hred (hle.trans hcd)
  | limit _ _ htend ih0 ihstep =>
    exact DeepRed.limit (fun n => ih0 n hle)
      (fun n => ihstep n (Nat.add_le_add_right hle n)) htend

/-- Transitivity of `DeepRed d`. -/
theorem trans {d : ℕ} {t u v : Term} (h₁ : DeepRed d t u) (h₂ : DeepRed d u v) :
    DeepRed d t v := by
  induction h₂ with
  | refl _ _ => exact h₁
  | step _ hred hcd ih => exact DeepRed.step (ih h₁) hred hcd
  | limit _ hstep htend ih0 _ => exact DeepRed.limit (fun n => ih0 n h₁) hstep htend

/-- `DeepRed d` never introduces free variables. -/
theorem fv_subset {d : ℕ} {t u : Term} (h : DeepRed d t u) : u.fv ⊆ t.fv := by
  induction h with
  | refl _ _ => exact Set.Subset.rfl
  | step _ hred _ ih => exact hred.fv_subset.trans ih
  | limit _ _ htend ih0 _ =>
    intro x hx
    obtain ⟨n, hn⟩ := Term.mem_fv_iff.1 hx
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Term.tendsto_iff_eventually_trunc_eq.1 htend) n)
    have hEq := hN N le_rfl
    rw [← hEq] at hn
    exact ih0 N (Term.mem_fv_iff.2 ⟨n, hn⟩)

/-- `DeepRed d` preserves all truncations of depth `n ≤ d`. -/
theorem trunc_eq_of_le {d n : ℕ} {t u : Term} (h : DeepRed d t u) (hn : n ≤ d) :
    t.trunc n = u.trunc n := by
  induction h with
  | refl _ _ => rfl
  | step _ hred hcd ih =>
    exact (ih hn).trans (hred.trunc_eq_of_le_condDepth (hn.trans hcd))
  | limit _ _ htend ih0 _ =>
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Term.tendsto_iff_eventually_trunc_eq.1 htend) n)
    exact (ih0 N hn).trans (hN N le_rfl)

/-- `DeepRed d` preserves depth-`d` truncation. -/
theorem trunc_eq {d : ℕ} {t u : Term} (h : DeepRed d t u) : t.trunc d = u.trunc d :=
  h.trunc_eq_of_le le_rfl

/-- Every `cond`-convergent transfinite reduction of arbitrary ordinal length `α : Ordinal.{u}`
whose steps in `[β₀, γ)` all have `cond`-depth `≥ d` lifts to `DeepRed d` via a cofinal
`ω`-sequence at each limit ordinal. -/
theorem of_transfReduction {α : Ordinal.{u}} (R : TransfReduction α)
    {β₀ γ : Ordinal.{u}} {d : ℕ} (hβ₀γ : β₀ ≤ γ) (hγ : γ < α)
    (hcc : ∀ lam (hlim : Order.IsSuccLimit lam) (hlam : lam ≤ γ),
      ∀ M : ℕ, ∃ β < lam, ∀ δ (hδ : δ < lam), β ≤ δ →
        M ≤ (R.term δ (lt_of_lt_of_le hδ (le_trans hlam hγ.le))).condDepth
          (R.pos δ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hδ)
            (le_trans hlam hγ.le))))
    (hge : ∀ δ (hδ1 : δ + 1 < α), β₀ ≤ δ → δ < γ →
      d ≤ (R.term δ (lt_trans ord_lt_add_one hδ1)).condDepth (R.pos δ hδ1)) :
    DeepRed d (R.term β₀ (lt_of_le_of_lt hβ₀γ hγ)) (R.term γ hγ) := by
  classical
  let P : Ordinal.{u} → Prop := fun ξ =>
    ∀ (β₀ : Ordinal.{u}) (d : ℕ) (hβ₀ξ : β₀ ≤ ξ) (hξ : ξ < α),
      (∀ lam (hlim : Order.IsSuccLimit lam) (hlam : lam ≤ ξ),
        ∀ M : ℕ, ∃ β < lam, ∀ δ (hδ : δ < lam), β ≤ δ →
          M ≤ (R.term δ (lt_of_lt_of_le hδ (le_trans hlam hξ.le))).condDepth
            (R.pos δ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hδ)
              (le_trans hlam hξ.le)))) →
      (∀ δ (hδ1 : δ + 1 < α), β₀ ≤ δ → δ < ξ →
        d ≤ (R.term δ (lt_trans ord_lt_add_one hδ1)).condDepth (R.pos δ hδ1)) →
      DeepRed d (R.term β₀ (lt_of_le_of_lt hβ₀ξ hξ)) (R.term ξ hξ)
  refine wellFounded_lt.induction (C := P) γ ?_ β₀ d hβ₀γ hγ hcc hge
  intro ζ ih
  refine Order.isSuccLimitRecOn (motive := fun ζ => (∀ η < ζ, P η) → P ζ) ζ ?_ ?_ ?_ ih
  · intro a ha _ β₀ d hβ₀a _ _ _
    have ha0 : a = 0 := ord_eq_zero_of_isMin ha
    subst ha0
    have hEq : β₀ = 0 := le_antisymm hβ₀a zero_le
    subst hEq; exact DeepRed.refl d _
  · intro ξ _
    rw [Order.succ_eq_add_one]
    intro ihξ β₀ d hβ₀ξ1 hξ1 hcc hge
    rcases lt_or_eq_of_le hβ₀ξ1 with hlt | rfl
    · have hβ₀ξ : β₀ ≤ ξ := by
        have hlt' : β₀ < Order.succ ξ := by rwa [Order.succ_eq_add_one]
        exact Order.le_of_lt_succ hlt'
      have hprev : DeepRed d (R.term β₀ (lt_of_le_of_lt hβ₀ξ (lt_trans ord_lt_add_one hξ1)))
          (R.term ξ (lt_trans ord_lt_add_one hξ1)) :=
        ihξ ξ ord_lt_add_one β₀ d hβ₀ξ (lt_trans ord_lt_add_one hξ1)
          (fun lam hlim hlam => hcc lam hlim (le_trans hlam ord_lt_add_one.le))
          (fun δ hδ1 hβδ hδξ => hge δ hδ1 hβδ (lt_trans hδξ ord_lt_add_one))
      exact DeepRed.step hprev (R.step ξ hξ1) (hge ξ hξ1 hβ₀ξ ord_lt_add_one)
    · exact DeepRed.refl d _
  · intro lam hlim ihlam β₀ d hβ₀lam hlam hcc hge
    rcases lt_or_eq_of_le hβ₀lam with hlt | rfl
    · have hδ_ex : ∀ n : ℕ, ∃ β < lam, ∀ δ (hδ : δ < lam), β ≤ δ →
          d + n ≤ (R.term δ (lt_trans hδ hlam)).condDepth
            (R.pos δ (lt_trans (ord_add_one_lt_of_isSuccLimit hlim hδ) hlam)) :=
        fun n => hcc lam hlim le_rfl (d + n)
      let δseq : ℕ → Ordinal.{u} := fun n => Classical.choose (hδ_ex n)
      have hδ_lt : ∀ n, δseq n < lam := fun n => (Classical.choose_spec (hδ_ex n)).1
      have hδ_ge : ∀ n ξ (hξ : ξ < lam), δseq n ≤ ξ →
          d + n ≤ (R.term ξ (lt_trans hξ hlam)).condDepth
            (R.pos ξ (lt_trans (ord_add_one_lt_of_isSuccLimit hlim hξ) hlam)) :=
        fun n => (Classical.choose_spec (hδ_ex n)).2
      let μ : ℕ → Ordinal.{u} :=
        Nat.rec (max β₀ (δseq 0)) (fun n prev => max (prev + 1) (δseq (n + 1)))
      have hμ_lt : ∀ n, μ n < lam := by
        intro n
        induction n with
        | zero => exact max_lt hlt (hδ_lt 0)
        | succ n ihn => exact max_lt (ord_add_one_lt_of_isSuccLimit hlim ihn) (hδ_lt (n + 1))
      have hμ_step_le : ∀ n, μ n ≤ μ (n + 1) :=
        fun n => le_trans ord_lt_add_one.le (le_max_left _ _)
      have hμ_ge_β₀ : ∀ n, β₀ ≤ μ n := by
        intro n
        induction n with
        | zero => exact le_max_left _ _
        | succ n ihn => exact le_trans ihn (hμ_step_le n)
      have hμ_ge_δ : ∀ n, δseq n ≤ μ n := by
        intro n
        cases n with
        | zero => exact le_max_right _ _
        | succ n => exact le_max_right _ _
      have hμ_cofinal : ∀ ξ < lam, ∃ n : ℕ, ξ ≤ μ n := by
        intro ξ hξ
        refine Classical.byContradiction (fun hno => ?_)
        push Not at hno
        let M := (R.term ξ (lt_trans hξ hlam)).condDepth
          (R.pos ξ (lt_trans (ord_add_one_lt_of_isSuccLimit hlim hξ) hlam))
        have hle : δseq (M + 1) ≤ ξ := le_trans (hμ_ge_δ (M + 1)) (hno (M + 1)).le
        have hcd := hδ_ge (M + 1) ξ hξ hle
        omega
      have htend_idx : Filter.Tendsto (fun n : ℕ => (⟨μ n, hμ_lt n⟩ : Set.Iio lam))
          Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        rintro ⟨ξ, hξ⟩
        obtain ⟨n, hn⟩ := hμ_cofinal ξ hξ
        refine ⟨n, fun m hnm => ?_⟩
        have hmono : ∀ k, μ n ≤ μ (n + k) := by
          intro k
          induction k with
          | zero => exact le_rfl
          | succ k ihk => exact le_trans ihk (hμ_step_le (n + k))
        have hEq : m = n + (m - n) := (Nat.add_sub_cancel' hnm).symm
        exact Subtype.mk_le_mk.2 (le_trans hn (by rw [hEq]; exact hmono (m - n)))
      have htend : Filter.Tendsto (fun n => R.term (μ n) (lt_trans (hμ_lt n) hlam))
          Filter.atTop (nhds (R.term lam hlam)) :=
        (R.limit lam hlim hlam).comp htend_idx
      refine DeepRed.limit (f := fun n => R.term (μ n) (lt_trans (hμ_lt n) hlam)) ?_ ?_ htend
      · intro n
        exact ihlam (μ n) (hμ_lt n) β₀ d (hμ_ge_β₀ n) (lt_trans (hμ_lt n) hlam)
          (fun lam' hlim' hlam' => hcc lam' hlim' (le_trans hlam' (hμ_lt n).le))
          (fun ξ hξ1 hβξ hξμ => hge ξ hξ1 hβξ (lt_trans hξμ (hμ_lt n)))
      · intro n
        exact ihlam (μ (n + 1)) (hμ_lt (n + 1)) (μ n) (d + n) (hμ_step_le n)
          (lt_trans (hμ_lt (n + 1)) hlam)
          (fun lam' hlim' hlam' => hcc lam' hlim' (le_trans hlam' (hμ_lt (n + 1)).le))
          (fun ξ hξ1 hμξ hξμ1 =>
            hδ_ge n ξ (lt_trans hξμ1 (hμ_lt (n + 1))) (le_trans (hμ_ge_δ n) hμξ))
    · exact DeepRed.refl d _

/-! ### Congruences and Simultaneous Substitution for `DeepRed` -/

private lemma trunc_closeRec_eq_of_trunc_eq {m k : ℕ} {x : Var} {a b : LNRowTerm}
    (h : a.trunc m = b.trunc m) :
    (a.closeRec k x).trunc m = (b.closeRec k x).trunc m := by
  induction m generalizing k a b with
  | zero => simp
  | succ m ih =>
    rw [LNRowTerm.trunc_succ, LNRowTerm.trunc_succ] at h
    cases ha : a.destView <;> cases hb : b.destView <;>
      simp only [ha, hb, reduceCtorEq] at h
    · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_bvar] at ha'
      have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_bvar] at hb'
      subst ha'; subst hb'; rw [LNBotTerm.bvar.inj h]
    · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_fvar] at ha'
      have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_fvar] at hb'
      subst ha'; subst hb'; rw [LNBotTerm.fvar.inj h]
    · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_abs] at ha'
      have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_abs] at hb'
      subst ha'; subst hb'
      rcases LNBotTerm.abs.inj h with ⟨rfl, hbody⟩
      rw [LNRowTerm.closeRec_abs, LNRowTerm.closeRec_abs,
        LNRowTerm.trunc_succ_abs, LNRowTerm.trunc_succ_abs, ih hbody]
    · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_app] at ha'
      have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_app] at hb'
      subst ha'; subst hb'
      rcases LNBotTerm.app.inj h with ⟨h1, h2⟩
      rw [LNRowTerm.closeRec_app, LNRowTerm.closeRec_app,
        LNRowTerm.trunc_succ_app, LNRowTerm.trunc_succ_app, ih h1, ih h2]
    · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_zero] at ha'
      have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_zero] at hb'
      subst ha'; subst hb'; rfl
    · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_succ] at ha'
      have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_succ] at hb'
      subst ha'; subst hb'
      rw [LNRowTerm.closeRec_succ, LNRowTerm.closeRec_succ,
        LNRowTerm.trunc_succ_succ, LNRowTerm.trunc_succ_succ, ih (LNBotTerm.succ.inj h)]
    · have ha' := (LNRowTerm.mkView_destView a).symm; rw [ha, LNRowTerm.mkView_cond] at ha'
      have hb' := (LNRowTerm.mkView_destView b).symm; rw [hb, LNRowTerm.mkView_cond] at hb'
      subst ha'; subst hb'
      rcases LNBotTerm.cond.inj h with ⟨h1, h2⟩
      rw [LNRowTerm.closeRec_cond, LNRowTerm.closeRec_cond,
        LNRowTerm.trunc_succ_cond, LNRowTerm.trunc_succ_cond, ih h1, ih h2]

theorem abs (x : Var) (A : SimpleType) {d : ℕ} {t u : Term} (h : DeepRed d t u) :
    DeepRed d (Term.abs x A t) (Term.abs x A u) := by
  induction h with
  | refl d t => exact DeepRed.refl d _
  | step _ hred hcd ih =>
    exact DeepRed.step ih (ReducesAt.abs x A hred) (by simpa using hcd)
  | limit _ _ htend ih0 ihstep =>
    refine DeepRed.limit ih0 ihstep ?_
    rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
    intro n
    cases n with
    | zero => exact Filter.Eventually.of_forall (fun _ => by simp)
    | succ n =>
      filter_upwards [htend n] with k hk
      simp only [Term.trunc_succ_abs]
      rw [Term.trunc_eq_ln_trunc, Term.trunc_eq_ln_trunc] at hk
      exact congrArg _ (trunc_closeRec_eq_of_trunc_eq hk)

theorem appL {d : ℕ} {t t' s : Term} (h : DeepRed d t t') :
    DeepRed d (Term.app t s) (Term.app t' s) := by
  induction h with
  | refl d t => exact DeepRed.refl d _
  | step _ hred hcd ih =>
    exact DeepRed.step ih (ReducesAt.appL hred) (by simpa using hcd)
  | limit _ _ htend ih0 ihstep =>
    refine DeepRed.limit ih0 ihstep ?_
    rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
    intro n
    cases n with
    | zero => exact Filter.Eventually.of_forall (fun _ => by simp)
    | succ n =>
      filter_upwards [htend n] with k hk
      simp only [Term.trunc_succ_app, hk]

theorem appR {d : ℕ} {t s s' : Term} (h : DeepRed d s s') :
    DeepRed d (Term.app t s) (Term.app t s') := by
  induction h with
  | refl d s => exact DeepRed.refl d _
  | step _ hred hcd ih =>
    exact DeepRed.step ih (ReducesAt.appR hred) (by simpa using hcd)
  | limit _ _ htend ih0 ihstep =>
    refine DeepRed.limit ih0 ihstep ?_
    rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
    intro n
    cases n with
    | zero => exact Filter.Eventually.of_forall (fun _ => by simp)
    | succ n =>
      filter_upwards [htend n] with k hk
      simp only [Term.trunc_succ_app, hk]

theorem app {d : ℕ} {t t' s s' : Term} (ht : DeepRed d t t') (hs : DeepRed d s s') :
    DeepRed d (Term.app t s) (Term.app t' s') :=
  (appL ht).trans (appR hs)

theorem succ {d : ℕ} {t t' : Term} (h : DeepRed d t t') :
    DeepRed d (Term.succ t) (Term.succ t') := by
  induction h with
  | refl d t => exact DeepRed.refl d _
  | step _ hred hcd ih =>
    exact DeepRed.step ih (ReducesAt.succ hred) (by simpa using hcd)
  | limit _ _ htend ih0 ihstep =>
    refine DeepRed.limit ih0 ihstep ?_
    rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
    intro n
    cases n with
    | zero => exact Filter.Eventually.of_forall (fun _ => by simp)
    | succ n =>
      filter_upwards [htend n] with k hk
      simp only [Term.trunc_succ_succ, hk]

theorem condL {d : ℕ} {t t' s : Term} (h : DeepRed d t t') :
    DeepRed d (Term.cond t s) (Term.cond t' s) := by
  induction h with
  | refl d t => exact DeepRed.refl d _
  | step _ hred hcd ih =>
    exact DeepRed.step ih (ReducesAt.condL hred) (by simpa using hcd)
  | limit _ _ htend ih0 ihstep =>
    refine DeepRed.limit ih0 ihstep ?_
    rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
    intro n
    cases n with
    | zero => exact Filter.Eventually.of_forall (fun _ => by simp)
    | succ n =>
      filter_upwards [htend n] with k hk
      simp only [Term.trunc_succ_cond, hk]

theorem condR {d : ℕ} {t s s' : Term} (h : DeepRed d s s') :
    DeepRed (d + 1) (Term.cond t s) (Term.cond t s') := by
  induction h with
  | refl d s => exact DeepRed.refl (d + 1) _
  | step _ hred hcd ih =>
    exact DeepRed.step ih (ReducesAt.condR hred) (by simp only [Term.condDepth_cond_true]; omega)
  | limit _ _ htend ih0 ihstep =>
    refine DeepRed.limit ih0
      (fun n => by rw [Nat.add_right_comm]; exact ihstep n) ?_
    rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
    intro n
    cases n with
    | zero => exact Filter.Eventually.of_forall (fun _ => by simp)
    | succ n =>
      filter_upwards [htend n] with k hk
      simp only [Term.trunc_succ_cond, hk]

theorem applyList_left {d : ℕ} {t t' : Term} (h : DeepRed d t t') (args : List Term) :
    DeepRed d (Term.applyList t args) (Term.applyList t' args) := by
  induction args generalizing t t' with
  | nil => rw [Term.applyList_nil, Term.applyList_nil]; exact h
  | cons a rest ih =>
    simp only [Term.applyList_cons]
    exact ih (appL h)

theorem applyList {d : ℕ} {t t' : Term} {args args' : List Term}
    (ht : DeepRed d t t') (hargs : List.Forall₂ (DeepRed d) args args') :
    DeepRed d (Term.applyList t args) (Term.applyList t' args') := by
  induction hargs generalizing t t' with
  | nil => rw [Term.applyList_nil, Term.applyList_nil]; exact ht
  | cons ha _ ih =>
    simp only [Term.applyList_cons]
    exact ih (app ht ha)

theorem simulSubst {d : ℕ} {t u : Term} (h : DeepRed d t u) (σ : Var → Term) :
    DeepRed d (t.simulSubst σ) (u.simulSubst σ) := by
  induction h with
  | refl d t => exact DeepRed.refl d _
  | step _ hred hcd ih =>
    exact DeepRed.step ih (hred.simulSubst σ) (by rw [hred.condDepth_simulSubst]; exact hcd)
  | limit _ _ htend ih0 ihstep =>
    refine DeepRed.limit ih0 ihstep ?_
    rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
    intro n
    filter_upwards [htend n] with k hk
    exact Term.trunc_simulSubst_eq_of_trunc_eq σ hk

theorem subst {d : ℕ} {t u : Term} (h : DeepRed d t u) (x : Var) (s : Term) :
    DeepRed d (t.subst x s) (u.subst x s) := by
  rw [Term.subst_eq_simulSubst, Term.subst_eq_simulSubst]
  exact h.simulSubst _

/-! ### Head-Constructor Inversions for `DeepRed (d + 1)` -/

theorem inv_var {d : ℕ} {x : Var} {u : Term} (h : DeepRed (d + 1) (Term.var x) u) :
    u = Term.var x := by
  have h1 := h.trunc_eq_of_le (Nat.succ_le_succ (Nat.zero_le d))
  rcases Term.cases_term u with ⟨y, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩
  · simp only [Term.trunc_succ_var, LNBotTerm.fvar.injEq] at h1
    rw [h1]
  · simp at h1
  · simp at h1
  · simp at h1
  · simp at h1
  · simp at h1

theorem inv_zero {d : ℕ} {u : Term} (h : DeepRed (d + 1) Term.zero u) : u = Term.zero := by
  have h1 := h.trunc_eq_of_le (Nat.succ_le_succ (Nat.zero_le d))
  rcases Term.cases_term u with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩
  · simp at h1
  · simp at h1
  · simp at h1
  · rfl
  · simp at h1
  · simp at h1

theorem inv_succ {d : ℕ} {t u : Term} (h : DeepRed (d + 1) (Term.succ t) u) :
    ∃ t', u = Term.succ t' ∧ DeepRed (d + 1) t t' := by
  generalize heqD : d + 1 = D at h
  generalize heqT : Term.succ t = s at h
  induction h generalizing d t with
  | refl _ _ => exact ⟨t, heqT.symm, DeepRed.refl _ _⟩
  | step _ hred hcd ih =>
    subst heqD
    obtain ⟨t₁, rfl, hdt⟩ := ih rfl heqT
    obtain ⟨q, t₂, rfl, hsub, rfl⟩ := reducesAt_succ_iff.1 hred
    rw [Term.condDepth_succ] at hcd
    exact ⟨t₂, rfl, DeepRed.step hdt hsub hcd⟩
  | @limit D' s lim f h0 hstep htend ih0 ihstep =>
    classical
    subst heqD
    have hbody : ∀ n, ∃ b, f n = Term.succ b ∧ DeepRed (d + 1) t b :=
      fun n => ih0 n rfl heqT
    let b : ℕ → Term := fun n => Classical.choose (hbody n)
    have hb_eq : ∀ n, f n = Term.succ (b n) := fun n => (Classical.choose_spec (hbody n)).1
    have hb_red : ∀ n, DeepRed (d + 1) t (b n) := fun n => (Classical.choose_spec (hbody n)).2
    have hb_step : ∀ n, DeepRed (d + 1 + n) (b n) (b (n + 1)) := by
      intro n
      have h' := ihstep n (d := d + n) (t := b n) (by omega) (hb_eq n).symm
      obtain ⟨b', hEq', hred'⟩ := h'
      have hEq'' : b (n + 1) = b' := Term.succ_injective ((hb_eq (n + 1)).symm.trans hEq')
      subst hEq''
      exact hred'
    have h1 := (DeepRed.limit h0 hstep htend).trunc_eq_of_le (by omega : 1 ≤ d + 1)
    rw [← heqT, Term.trunc_succ_succ] at h1
    rcases Term.cases_term lim with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
        ⟨lim', rfl⟩ | ⟨_, _, rfl⟩
    · simp at h1
    · simp at h1
    · simp at h1
    · simp at h1
    · refine ⟨lim', rfl, DeepRed.limit hb_red hb_step ?_⟩
      rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
      intro n
      filter_upwards [htend (n + 1)] with k hk
      rw [hb_eq k, Term.trunc_succ_succ, Term.trunc_succ_succ] at hk
      exact LNBotTerm.succ.inj hk
    · simp at h1

theorem inv_abs {d : ℕ} {x : Var} {A : SimpleType} {t u : Term}
    (h : DeepRed (d + 1) (Term.abs x A t) u) :
    ∃ t', u = Term.abs x A t' ∧ DeepRed (d + 1) t t' := by
  generalize heqD : d + 1 = D at h
  generalize heqT : Term.abs x A t = s at h
  induction h generalizing d x A t with
  | refl _ _ => exact ⟨t, heqT.symm, DeepRed.refl _ _⟩
  | step _ hred hcd ih =>
    subst heqD
    obtain ⟨t₁, rfl, hdt⟩ := ih rfl heqT
    obtain ⟨q, t₂, rfl, hsub, rfl⟩ := reducesAt_abs_iff.1 hred
    rw [Term.condDepth_abs] at hcd
    exact ⟨t₂, rfl, DeepRed.step hdt hsub hcd⟩
  | @limit D' s lim f h0 hstep htend ih0 ihstep =>
    classical
    subst heqD
    have hbody : ∀ n, ∃ b, f n = Term.abs x A b ∧ DeepRed (d + 1) t b :=
      fun n => ih0 n rfl heqT
    let b : ℕ → Term := fun n => Classical.choose (hbody n)
    have hb_eq : ∀ n, f n = Term.abs x A (b n) := fun n => (Classical.choose_spec (hbody n)).1
    have hb_red : ∀ n, DeepRed (d + 1) t (b n) := fun n => (Classical.choose_spec (hbody n)).2
    have hb_step : ∀ n, DeepRed (d + 1 + n) (b n) (b (n + 1)) := by
      intro n
      obtain ⟨b', hEq', hred'⟩ := ihstep n (d := d + n) (by omega) (hb_eq n).symm
      have hEq'' : b (n + 1) = b' :=
        ((Term.abs_eq_abs_same_iff x A A _ _).1 ((hb_eq (n + 1)).symm.trans hEq')).2
      subst hEq''
      exact hred'
    have hlim_deep : DeepRed (d + 1) s lim := DeepRed.limit h0 hstep htend
    have h1 := hlim_deep.trunc_eq_of_le (by omega : 1 ≤ d + 1)
    rw [← heqT, Term.trunc_succ_abs] at h1
    rcases Term.cases_term lim with ⟨_, rfl⟩ | ⟨y, B, body, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
        ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · simp at h1
    · simp only [Term.trunc_succ_abs] at h1
      have hAB : A = B := (LNBotTerm.abs.inj h1).1
      subst hAB
      have hx_not_fv : x ∉ (Term.abs y A body).fv := by
        intro hxmem
        have hsub := hlim_deep.fv_subset hxmem
        rw [← heqT, Term.fv_abs] at hsub
        exact hsub.2 rfl
      rw [Term.fv_abs] at hx_not_fv
      have hlim_eq : Term.abs y A body = Term.abs x A (body.subst y (Term.var x)) :=
        Term.abs_alpha_rename hx_not_fv
      refine ⟨body.subst y (Term.var x), hlim_eq, DeepRed.limit hb_red hb_step ?_⟩
      rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
      intro n
      filter_upwards [htend (n + 1)] with k hk
      rw [hb_eq k, hlim_eq, Term.trunc_succ_abs, Term.trunc_succ_abs] at hk
      have hopen := LNRowTerm.trunc_openRec_eq_of_trunc_eq (k := 0) (u := LNRowTerm.fvar x)
        (LNBotTerm.abs.inj hk).2
      rw [LNRowTerm.openRec_closeRec (b k).lc,
        LNRowTerm.openRec_closeRec (body.subst y (Term.var x)).lc,
        Function.update_eq_self, LNRowTerm.substEnv_fvar_id, LNRowTerm.substEnv_fvar_id] at hopen
      rw [Term.trunc_eq_ln_trunc, Term.trunc_eq_ln_trunc]
      exact hopen
    · simp at h1
    · simp at h1
    · simp at h1
    · simp at h1

theorem inv_app {d : ℕ} {t s u : Term} (h : DeepRed (d + 1) (Term.app t s) u) :
    ∃ t' s', u = Term.app t' s' ∧ DeepRed (d + 1) t t' ∧ DeepRed (d + 1) s s' := by
  generalize heqD : d + 1 = D at h
  generalize heqT : Term.app t s = r at h
  induction h generalizing d t s with
  | refl _ _ => exact ⟨t, s, heqT.symm, DeepRed.refl _ _, DeepRed.refl _ _⟩
  | step _ hred hcd ih =>
    subst heqD
    obtain ⟨t₁, s₁, rfl, hdt, hds⟩ := ih rfl heqT
    rcases reducesAt_app_iff.1 hred with ⟨rfl, _⟩ | ⟨q, t₂, rfl, hsub, rfl⟩ |
        ⟨q, s₂, rfl, hsub, rfl⟩
    · simp only [Term.condDepth_nil] at hcd; omega
    · rw [Term.condDepth_app_false] at hcd
      exact ⟨t₂, s₁, rfl, DeepRed.step hdt hsub hcd, hds⟩
    · rw [Term.condDepth_app_true] at hcd
      exact ⟨t₁, s₂, rfl, hdt, DeepRed.step hds hsub hcd⟩
  | @limit D' r lim f h0 hstep htend ih0 ihstep =>
    classical
    subst heqD
    have hpairs : ∀ n, ∃ p : Term × Term,
        f n = Term.app p.1 p.2 ∧ DeepRed (d + 1) t p.1 ∧ DeepRed (d + 1) s p.2 := by
      intro n
      obtain ⟨a, b, hEq, ha, hb⟩ := ih0 n rfl heqT
      exact ⟨(a, b), hEq, ha, hb⟩
    let a : ℕ → Term := fun n => (Classical.choose (hpairs n)).1
    let b : ℕ → Term := fun n => (Classical.choose (hpairs n)).2
    have hfn : ∀ n, f n = Term.app (a n) (b n) := fun n => (Classical.choose_spec (hpairs n)).1
    have ha0 : ∀ n, DeepRed (d + 1) t (a n) := fun n => (Classical.choose_spec (hpairs n)).2.1
    have hb0 : ∀ n, DeepRed (d + 1) s (b n) := fun n => (Classical.choose_spec (hpairs n)).2.2
    have hstep_ab : ∀ n,
        DeepRed (d + 1 + n) (a n) (a (n + 1)) ∧ DeepRed (d + 1 + n) (b n) (b (n + 1)) := by
      intro n
      obtain ⟨a', b', hEq', ha', hb'⟩ := ihstep n (d := d + n) (by omega) (hfn n).symm
      rcases Term.app_injective ((hfn (n + 1)).symm.trans hEq') with ⟨ha_eq, hb_eq⟩
      rw [ha_eq, hb_eq]
      exact ⟨ha', hb'⟩
    have h1 := (DeepRed.limit h0 hstep htend).trunc_eq_of_le (by omega : 1 ≤ d + 1)
    rw [← heqT, Term.trunc_succ_app] at h1
    rcases Term.cases_term lim with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨limL, limR, rfl⟩ | rfl |
        ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · simp at h1
    · simp at h1
    · have htendL : Filter.Tendsto a Filter.atTop (nhds limL) := by
        rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
        intro n
        filter_upwards [htend (n + 1)] with k hk
        rw [hfn k, Term.trunc_succ_app, Term.trunc_succ_app] at hk
        exact (LNBotTerm.app.inj hk).1
      have htendR : Filter.Tendsto b Filter.atTop (nhds limR) := by
        rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
        intro n
        filter_upwards [htend (n + 1)] with k hk
        rw [hfn k, Term.trunc_succ_app, Term.trunc_succ_app] at hk
        exact (LNBotTerm.app.inj hk).2
      exact ⟨limL, limR, rfl,
        DeepRed.limit ha0 (fun n => (hstep_ab n).1) htendL,
        DeepRed.limit hb0 (fun n => (hstep_ab n).2) htendR⟩
    · simp at h1
    · simp at h1
    · simp at h1

theorem inv_cond {d : ℕ} {t s u : Term} (h : DeepRed (d + 1) (Term.cond t s) u) :
    ∃ t' s', u = Term.cond t' s' ∧ DeepRed (d + 1) t t' ∧ DeepRed d s s' := by
  generalize heqD : d + 1 = D at h
  generalize heqT : Term.cond t s = r at h
  induction h generalizing d t s with
  | refl _ _ => exact ⟨t, s, heqT.symm, DeepRed.refl _ _, DeepRed.refl _ _⟩
  | step _ hred hcd ih =>
    subst heqD
    obtain ⟨t₁, s₁, rfl, hdt, hds⟩ := ih rfl heqT
    rcases reducesAt_cond_iff.1 hred with ⟨q, t₂, rfl, hsub, rfl⟩ | ⟨q, s₂, rfl, hsub, rfl⟩
    · rw [Term.condDepth_cond_false] at hcd
      exact ⟨t₂, s₁, rfl, DeepRed.step hdt hsub hcd, hds⟩
    · rw [Term.condDepth_cond_true] at hcd
      exact ⟨t₁, s₂, rfl, hdt, DeepRed.step hds hsub (Nat.le_of_succ_le_succ hcd)⟩
  | @limit D' r lim f h0 hstep htend ih0 ihstep =>
    classical
    subst heqD
    have hpairs : ∀ n, ∃ p : Term × Term,
        f n = Term.cond p.1 p.2 ∧ DeepRed (d + 1) t p.1 ∧ DeepRed d s p.2 := by
      intro n
      obtain ⟨a, b, hEq, ha, hb⟩ := ih0 n rfl heqT
      exact ⟨(a, b), hEq, ha, hb⟩
    let a : ℕ → Term := fun n => (Classical.choose (hpairs n)).1
    let b : ℕ → Term := fun n => (Classical.choose (hpairs n)).2
    have hfn : ∀ n, f n = Term.cond (a n) (b n) := fun n => (Classical.choose_spec (hpairs n)).1
    have ha0 : ∀ n, DeepRed (d + 1) t (a n) := fun n => (Classical.choose_spec (hpairs n)).2.1
    have hb0 : ∀ n, DeepRed d s (b n) := fun n => (Classical.choose_spec (hpairs n)).2.2
    have hstep_ab : ∀ n,
        DeepRed (d + 1 + n) (a n) (a (n + 1)) ∧ DeepRed (d + n) (b n) (b (n + 1)) := by
      intro n
      obtain ⟨a', b', hEq', ha', hb'⟩ := ihstep n (d := d + n) (by omega) (hfn n).symm
      rcases Term.cond_injective ((hfn (n + 1)).symm.trans hEq') with ⟨ha_eq, hb_eq⟩
      rw [ha_eq, hb_eq]
      exact ⟨ha', hb'⟩
    have h1 := (DeepRed.limit h0 hstep htend).trunc_eq_of_le (by omega : 1 ≤ d + 1)
    rw [← heqT, Term.trunc_succ_cond] at h1
    rcases Term.cases_term lim with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
        ⟨_, rfl⟩ | ⟨limL, limR, rfl⟩
    · simp at h1
    · simp at h1
    · simp at h1
    · simp at h1
    · simp at h1
    · have htendL : Filter.Tendsto a Filter.atTop (nhds limL) := by
        rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
        intro n
        filter_upwards [htend (n + 1)] with k hk
        rw [hfn k, Term.trunc_succ_cond, Term.trunc_succ_cond] at hk
        exact (LNBotTerm.cond.inj hk).1
      have htendR : Filter.Tendsto b Filter.atTop (nhds limR) := by
        rw [Term.tendsto_iff_eventually_trunc_eq] at htend ⊢
        intro n
        filter_upwards [htend (n + 1)] with k hk
        rw [hfn k, Term.trunc_succ_cond, Term.trunc_succ_cond] at hk
        exact (LNBotTerm.cond.inj hk).2
      exact ⟨limL, limR, rfl,
        DeepRed.limit ha0 (fun n => (hstep_ab n).1) htendL,
        DeepRed.limit hb0 (fun n => (hstep_ab n).2) htendR⟩

private lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact List.Forall₂.cons hab ih

theorem inv_applyList {d : ℕ} {t u : Term} {args : List Term}
    (h : DeepRed (d + 1) (Term.applyList t args) u) :
    ∃ t' args', u = Term.applyList t' args' ∧ DeepRed (d + 1) t t' ∧
      List.Forall₂ (DeepRed (d + 1)) args args' := by
  induction args using List.reverseRecOn generalizing u with
  | nil =>
    rw [Term.applyList_nil] at h
    exact ⟨u, [], (Term.applyList_nil u).symm, h, .nil⟩
  | append_singleton rest a ih =>
    rw [Term.applyList_concat] at h
    obtain ⟨w, a', rfl, hw, ha'⟩ := inv_app h
    obtain ⟨t', rest', rfl, ht', hrest⟩ := ih hw
    refine ⟨t', rest' ++ [a'], (Term.applyList_concat _ _ _).symm, ht',
      forall₂_append hrest (List.Forall₂.cons ha' .nil)⟩

end DeepRed

/-! ### Depth-Stratified Relations (`LevelStep`, `StepOrSucc`, `Fin0Red`) -/

/-- A single `cond`-depth-`d` contraction preceded by any `DeepRed (d + 1)` reduction. -/
abbrev LevelStep (d : ℕ) (t u : Term) : Prop :=
  ∃ t₁ p, DeepRed (d + 1) t t₁ ∧ ReducesAt t₁ p u ∧ t₁.condDepth p = d

/-- Either a `LevelStep 0` step or stripping a `succ` after a `DeepRed 1` reduction; used to
track strictly decreasing natural-number values along red trace edges in the GTC proof. -/
abbrev StepOrSucc (t u : Term) : Prop :=
  LevelStep 0 t u ∨ ∃ t₁, DeepRed 1 t t₁ ∧ t₁ = Term.succ u

/-- Finitely many `LevelStep 0` steps followed by a `DeepRed 1` tail. -/
abbrev Fin0Red (t u : Term) : Prop :=
  ∃ t', Relation.ReflTransGen (LevelStep 0) t t' ∧ DeepRed 1 t' u

theorem LevelStep.to_deepRed {d : ℕ} {t u : Term} (h : LevelStep d t u) : DeepRed d t u := by
  obtain ⟨t₁, p, h1, hred, hcd⟩ := h
  exact DeepRed.step (h1.mono (Nat.le_succ d)) hred (le_of_eq hcd.symm)

theorem LevelStep.comp_deepRed_succ {d : ℕ} {t t₁ u : Term}
    (h1 : DeepRed (d + 1) t t₁) (h2 : LevelStep d t₁ u) : LevelStep d t u := by
  obtain ⟨t₂, p, h21, hred, hcd⟩ := h2
  exact ⟨t₂, p, h1.trans h21, hred, hcd⟩

theorem StepOrSucc.comp_deepRed_one {t t₁ u : Term}
    (h1 : DeepRed 1 t t₁) (h2 : StepOrSucc t₁ u) : StepOrSucc t u := by
  rcases h2 with hls | ⟨t₂, h21, hEq⟩
  · exact Or.inl (hls.comp_deepRed_succ h1)
  · exact Or.inr ⟨t₂, h1.trans h21, hEq⟩

theorem LevelStep.mono_step {d : ℕ} {t u : Term} {p : Pos}
    (hred : ReducesAt t p u) (hcd : t.condDepth p = d) : LevelStep d t u :=
  ⟨t, p, DeepRed.refl (d + 1) t, hred, hcd⟩

/-- Every `DeepRed 0` reduction decomposes into finitely many `LevelStep 0` steps followed by a
`DeepRed 1` tail, and conversely. -/
theorem deepRed0_iff_fin0Red {t u : Term} : DeepRed 0 t u ↔ Fin0Red t u := by
  constructor
  · intro h
    generalize h0 : (0 : ℕ) = d at h
    induction h with
    | refl _ t => exact ⟨t, .refl, DeepRed.refl 1 t⟩
    | @step d' t₁ u₁ v₁ p _ hred _ ih =>
      obtain ⟨t', hrt, h1⟩ := ih h0
      cases hcd : u₁.condDepth p with
      | zero =>
        exact ⟨v₁, .tail hrt ⟨u₁, p, h1, hred, hcd⟩, DeepRed.refl 1 v₁⟩
      | succ k =>
        exact ⟨t', hrt, DeepRed.step h1 hred (by omega)⟩
    | @limit d t lim f _ hstep htend ih0 _ =>
      subst h0
      obtain ⟨t', hrt, h1⟩ := ih0 1 rfl
      have htail : DeepRed 1 (f 1) lim := by
        refine DeepRed.limit (f := fun k => f (k + 1)) ?_ ?_ ?_
        · intro k
          induction k with
          | zero => exact DeepRed.refl 1 (f 1)
          | succ k ihk =>
            have hs := hstep (k + 1)
            exact ihk.trans (hs.mono (by omega))
        · intro k
          have hs := hstep (k + 1)
          simpa [Nat.zero_add, Nat.add_comm] using hs
        · exact htend.comp (Filter.tendsto_add_atTop_nat 1)
      exact ⟨t', hrt, h1.trans htail⟩
  · rintro ⟨t', hrt, h1⟩
    have h0 : DeepRed 0 t t' := by
      clear h1
      induction hrt with
      | refl => exact DeepRed.refl 0 t
      | tail _ hstep ih => exact ih.trans hstep.to_deepRed
    exact h0.trans (h1.mono (Nat.zero_le 1))

end

end Papers.arxiv_2606_23573
