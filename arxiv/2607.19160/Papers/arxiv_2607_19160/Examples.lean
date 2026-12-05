module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Tay, Harsh Beohar, Charles Grellois,
   "A coalgebraic higher-order modal fixed-point logic", arXiv:2607.19160,
   https://arxiv.org/abs/2607.19160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19160.TopValue
public import Mathlib.Data.ENat.Lattice

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Worked Semantic Examples of Coalgebraic HFL

This module formalizes the three semantic examples from Section 2 of Tay, Beohar, and Grellois,
*A coalgebraic higher-order modal fixed-point logic* (`arXiv:2607.19160`, `main.tex:374-428`,
`454-491`):

1. **Labelled transition systems (HFL, `main.tex:374-392`)**: functor $LS = (\mathcal{P}S)^\Sigma$,
   complete lattice $\mathbbm{2} = \mathrm{Bool}$, modalities $\langle a \rangle$, and the
   non-regular path formula
   $(\nu G. \lambda X. \langle a \rangle(X(G(\lambda Y. \langle b \rangle (XY)))))
     (\lambda Y. \langle b \rangle Y)$.
2. **Markov chains (PHFL, `Example_Markov`, `main.tex:395-428`)**: functor
   $MS = \mathrm{PMF}(S) \times \mathcal{P}(\mathrm{Prop})$, complete lattice $[0, 1]$, nullary
   modalities $p \in \mathrm{Prop}$, expectation modality $\bigcirc$, and the reachability-limit
   formula $(\mu G. \lambda X. (X \lor G(\bigcirc X)))p$.
3. **Binary/unary trees ($\omega + 1$, `main.tex:454-491`)**: functor $TS = (S \times S) + S + 1$,
   complete lattice $\omega + 1 = \mathbb{N}_\infty$, modalities $\langle\mathtt{left}\rangle$ and
   $\langle\mathtt{right}\rangle$, and the formula evaluating to $\min(n_\ell, n_r)$.

## Main results

- `lts_example_satisfies_iff`: exact equivalence with existence of an infinite
  $a b^1 a b^2 \dots a b^n \dots$ path (`main.tex:387-391`).
- `markov_example_satisfies_iff`, `markov_example_satisfies_iff_eps`: exact equivalences for the
  Markov chain example (`main.tex:423-427`).
- `tree_example_denote_eq_min`: exact equality
  $\llbracket \varphi \rrbracket_{\mathbb{S}}^{\omega+1}(s_0) = \min(n_\ell, n_r)$
  (`main.tex:490`).
-/

public section

namespace Papers.arxiv_2607_19160

open CategoryTheory

universe u

/-! ### Example 1: Labelled Transition Systems (`main.tex:374-392`) -/

/-- The labelled transition system endofunctor `L S = (P S)^Σ` (`main.tex:377`). -/
@[expose]
def ltsFunctor (Alph : Type u) : Type u ⥤ Type u where
  obj S := Alph → Set S
  map f := TypeCat.ofHom fun h a ↦ f '' h a
  map_id _ := by ext h a x; simp
  map_comp f g := by ext h a x; simp

/-- Unary diamond modality `⟨a⟩_S(U) = { h | h(a) ∩ U ≠ ∅ }` on `Bool` (`main.tex:379`). -/
noncomputable def ltsDiamond {Alph : Type u} (a : Alph) :
    MonotonePredicateLifting (ltsFunctor Alph) Bool 1 where
  toPredicateLifting := PredicateLifting.mk'
    (fun _ hs h ↦ by
      classical
      exact decide (∃ t ∈ h a, hs 0 t = true))
    (fun {S S'} f hs h ↦ by
      classical
      change decide (∃ t ∈ h a, hs 0 (f t) = true) =
        decide (∃ t' ∈ f '' h a, hs 0 t' = true)
      refine decide_eq_decide.mpr ?_
      constructor
      · rintro ⟨t, ht, hst⟩; exact ⟨f t, ⟨t, ht, rfl⟩, hst⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hst⟩; exact ⟨t, ht, hst⟩)
  mono _ f g hle h := by
    classical
    change decide (∃ t ∈ h a, f 0 t = true) ≤ decide (∃ t ∈ h a, g 0 t = true)
    by_cases h1 : ∃ t ∈ h a, f 0 t = true
    · obtain ⟨t, ht, hft⟩ := h1
      have hgt : g 0 t = true := le_antisymm le_top (hft ▸ hle 0 t)
      have h2 : ∃ t ∈ h a, g 0 t = true := ⟨t, ht, hgt⟩
      simp [show ∃ t ∈ h a, f 0 t = true from ⟨t, ht, hft⟩, h2]
    · simp [h1]

/-- The HFL formula `(ν G^{(•→•)→•}. λ X^{•→•}. ⟨a⟩(X(G(λ Y^•. ⟨b⟩(X Y)))))(λ Y^•. ⟨b⟩ Y)`
(`main.tex:385`). -/
@[expose]
noncomputable def ltsExampleFormula {Alph : Type u} (a b : Alph) :
    Formula ℕ Alph (fun _ ↦ 1) :=
  (Formula.nu 0 (.arrow (.arrow .base .base) .base) <|
    Formula.abs 1 (.arrow .base .base) <|
      Formula.modal a fun _ ↦
        (Formula.var 1).app <|
          (Formula.var 0).app <|
            Formula.abs 2 .base <|
              Formula.modal b fun _ ↦ (Formula.var 1).app (Formula.var 2)).app
    (Formula.abs 2 .base <| Formula.modal b fun _ ↦ Formula.var 2)

/-- Typing proof `∅ ⊢ ltsExampleFormula a b : •`. -/
theorem ltsExampleFormula_hasType {Alph : Type u} (a b : Alph) :
    HasType ∅ (ltsExampleFormula a b) .base := by
  have hL : HasType ∅
      (Formula.nu 0 (.arrow (.arrow .base .base) .base) <|
        Formula.abs 1 (.arrow .base .base) <|
          Formula.modal a fun _ ↦
            (Formula.var 1).app <|
              (Formula.var 0).app <|
                Formula.abs 2 .base <|
                  Formula.modal b fun _ ↦ (Formula.var 1).app (Formula.var 2) :
        Formula ℕ Alph (fun _ ↦ 1))
      (.arrow (.arrow .base .base) .base) := by
    refine HasType.nu (by simp) (HasType.abs (by simp [Ctx.dom_extend]) ?_)
    refine HasType.modal fun _ ↦ ?_
    refine HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
    refine HasType.app (τ₁ := .arrow .base .base) (HasType.var_of_eq (by simp)) ?_
    refine HasType.abs (by simp [Ctx.dom_extend]) ?_
    refine HasType.modal fun _ ↦ ?_
    exact HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))
  have hR : HasType ∅
      (Formula.abs 2 .base <| Formula.modal b fun _ ↦ Formula.var 2 : Formula ℕ Alph (fun _ ↦ 1))
      (.arrow .base .base) :=
    HasType.abs (by simp) (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
  exact HasType.app hL hR

/-- `n`-step `b`-transition relation `s →b^n t` in an `L`-coalgebra (`main.tex:383`). -/
def LtsStepN {Alph : Type u} (coalg : Endofunctor.Coalgebra (ltsFunctor Alph)) (b : Alph) :
    ℕ → coalg.V → coalg.V → Prop
  | 0, s, t => s = t
  | n + 1, s, t => ∃ u ∈ coalg.str s b, LtsStepN coalg b n u t

/-- Existence of an infinite path `s₀ →a s₁ →b^1 u₁ →a s₂ →b^2 u₂ →a ⋯ →a sₙ →b^n uₙ →a ⋯`
(`main.tex:389`). -/
def HasGrowingABPath {Alph : Type u} (coalg : Endofunctor.Coalgebra (ltsFunctor Alph))
    (a b : Alph) (s₀ : coalg.V) : Prop :=
  ∃ u : ℕ → coalg.V, u 0 = s₀ ∧
    ∀ n : ℕ, ∃ s ∈ coalg.str (u n) a, LtsStepN coalg b (n + 1) s (u (n + 1))

private noncomputable def ltsOp {Alph : Type u} (coalg : Endofunctor.Coalgebra (ltsFunctor Alph))
    (a : Alph) : (coalg.V → Bool) →o (coalg.V → Bool) where
  toFun f s := (ltsDiamond a).apply coalg.V (fun _ ↦ f) (coalg.str s)
  monotone' _ _ hle s := (ltsDiamond a).mono coalg.V _ _ (fun _ s' ↦ hle s') (coalg.str s)

private theorem ltsOp_eq_true_iff {Alph : Type u} (coalg : Endofunctor.Coalgebra (ltsFunctor Alph))
    (a : Alph) (f : coalg.V → Bool) (s : coalg.V) :
    ltsOp coalg a f s = true ↔ ∃ t ∈ coalg.str s a, f t = true := by
  classical
  change decide (∃ t ∈ coalg.str s a, f t = true) = true ↔ ∃ t ∈ coalg.str s a, f t = true
  exact decide_eq_true_iff

private theorem ltsOp_iterate_eq_true_iff {Alph : Type u}
    (coalg : Endofunctor.Coalgebra (ltsFunctor Alph)) (b : Alph) :
    ∀ (n : ℕ) (f : coalg.V → Bool) (s : coalg.V),
      ((ltsOp coalg b)^[n] f) s = true ↔ ∃ t, LtsStepN coalg b n s t ∧ f t = true := by
  intro n
  induction n with
  | zero =>
    intro f s
    simp [LtsStepN]
  | succ k ih =>
    intro f s
    rw [Function.iterate_succ_apply', ltsOp_eq_true_iff]
    constructor
    · rintro ⟨u, hu, hku⟩
      obtain ⟨t, hst, hft⟩ := (ih f u).mp hku
      exact ⟨t, ⟨u, hu, hst⟩, hft⟩
    · rintro ⟨t, ⟨u, hu, hst⟩, hft⟩
      exact ⟨u, hu, (ih f u).mpr ⟨t, hst, hft⟩⟩

private noncomputable def ltsOpPow {Alph : Type u} (coalg : Endofunctor.Coalgebra (ltsFunctor Alph))
    (b : Alph) : ℕ → ((coalg.V → Bool) →o (coalg.V → Bool))
  | 0 => OrderHom.id
  | n + 1 => (ltsOp coalg b).comp (ltsOpPow coalg b n)

private theorem ltsOpPow_apply {Alph : Type u} (coalg : Endofunctor.Coalgebra (ltsFunctor Alph))
    (b : Alph) (n : ℕ) (f : coalg.V → Bool) :
    ltsOpPow coalg b n f = (ltsOp coalg b)^[n] f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ltsOp coalg b (ltsOpPow coalg b k f) = (ltsOp coalg b)^[k + 1] f
    rw [ih, Function.iterate_succ_apply']

/-- Example 2.7 (`main.tex:374-392`): `S, s₀ ⊩^2 φ` holds if and only if there exists an infinite
path `s₀ →a s₁ →b^1 u₁ →a s₂ →b^2 u₂ →a ⋯`. -/
theorem lts_example_satisfies_iff {Alph : Type u}
    (coalg : Endofunctor.Coalgebra (ltsFunctor Alph)) (a b : Alph) (s₀ : coalg.V) :
    Satisfies coalg (fun c : Alph ↦ ltsDiamond c) s₀ (ltsExampleFormula_hasType a b) ↔
      HasGrowingABPath coalg a b s₀ := by
  let S := coalg.V
  let opA := ltsOp coalg a
  let opB := ltsOp coalg b
  let Ffix : (((S → Bool) →o (S → Bool)) →o (S → Bool)) →o
      (((S → Bool) →o (S → Bool)) →o (S → Bool)) :=
    { toFun := fun G ↦
        { toFun := fun X ↦ opA (X (G (opB.comp X)))
          monotone' := fun X₁ X₂ hX ↦
            opA.monotone (le_trans
              (X₁.monotone (G.monotone (show opB.comp X₁ ≤ opB.comp X₂ from
                fun f ↦ opB.monotone (hX f))))
              (hX (G (opB.comp X₂)))) }
      monotone' := fun _ _ hG X ↦ opA.monotone (X.monotone (hG (opB.comp X))) }
  have hdenote :
      denoteClosed coalg (fun c : Alph ↦ ltsDiamond c) (ltsExampleFormula_hasType a b) =
        OrderHom.gfp Ffix opB := by
    let interp := fun c : Alph ↦ ltsDiamond c
    let τG := Ty.arrow (.arrow .base .base) .base
    have hL : HasType ∅
        (Formula.nu 0 τG <|
          Formula.abs 1 (.arrow .base .base) <|
            Formula.modal a fun _ ↦
              (Formula.var 1).app <|
                (Formula.var 0).app <|
                  Formula.abs 2 .base <|
                    Formula.modal b fun _ ↦ (Formula.var 1).app (Formula.var 2) :
          Formula ℕ Alph (fun _ ↦ 1)) τG := by
      refine HasType.nu (by simp) (HasType.abs (by simp [Ctx.dom_extend]) ?_)
      refine HasType.modal fun _ ↦ HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
      refine HasType.app (τ₁ := .arrow .base .base) (HasType.var_of_eq (by simp [τG])) ?_
      refine HasType.abs (by simp [Ctx.dom_extend]) (HasType.modal fun _ ↦ ?_)
      exact HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))
    have hR : HasType ∅
        (Formula.abs 2 .base <| Formula.modal b fun _ ↦ Formula.var 2 : Formula ℕ Alph (fun _ ↦ 1))
        (.arrow .base .base) :=
      HasType.abs (by simp) (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
    rw [denoteClosed_eq]
    refine (denote_app coalg interp hL hR (ltsExampleFormula_hasType a b) Env.empty).trans ?_
    have hR_eq : denote coalg interp hR Env.empty = opB := by
      ext f s
      have hbody : HasType ((∅ : Ctx ℕ).extend 2 .base)
          (Formula.modal b fun _ ↦ Formula.var 2 : Formula ℕ Alph (fun _ ↦ 1)) .base :=
        HasType.modal fun _ ↦ HasType.var_of_eq (by simp)
      have hvar2 : HasType ((∅ : Ctx ℕ).extend 2 .base)
          (Formula.var 2 : Formula ℕ Alph (fun _ ↦ 1)) .base := HasType.var_of_eq (by simp)
      rw [denote_abs coalg interp (by simp) hbody hR Env.empty f]
      rw [denote_modal coalg interp (fun _ ↦ hvar2) hbody]
      change (ltsDiamond b).apply S (fun _ ↦ denote coalg interp hvar2 _) (coalg.str s) =
        (ltsDiamond b).apply S (fun _ ↦ f) (coalg.str s)
      congr 1; funext _ s'
      rw [denote_var coalg interp (by simp) hvar2, Env.update_self]
    have hL_eq : denote coalg interp hL Env.empty = OrderHom.gfp Ffix := by
      have hbodyG : HasType ((∅ : Ctx ℕ).extend 0 τG)
          (Formula.abs 1 (.arrow .base .base) <|
            Formula.modal a fun _ ↦
              (Formula.var 1).app <|
                (Formula.var 0).app <|
                  Formula.abs 2 .base <|
                    Formula.modal b fun _ ↦ (Formula.var 1).app (Formula.var 2) :
            Formula ℕ Alph (fun _ ↦ 1)) τG := by
        refine HasType.abs (by simp [Ctx.dom_extend]) (HasType.modal fun _ ↦ ?_)
        refine HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
        refine HasType.app (τ₁ := .arrow .base .base) (HasType.var_of_eq (by simp [τG])) ?_
        refine HasType.abs (by simp [Ctx.dom_extend]) (HasType.modal fun _ ↦ ?_)
        exact HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))
      rw [denote_nu coalg interp (by simp) hbodyG hL Env.empty]
      change OrderHom.gfp _ = OrderHom.gfp Ffix
      congr 1
      ext G X s
      rw [denote_abs coalg interp (by simp) hbodyG (HasType.abs (by simp) hbodyG)]
      have hbodyX : HasType (((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base))
          (Formula.modal a fun _ ↦
            (Formula.var 1).app <|
              (Formula.var 0).app <|
                Formula.abs 2 .base <|
                  Formula.modal b fun _ ↦ (Formula.var 1).app (Formula.var 2) :
            Formula ℕ Alph (fun _ ↦ 1)) .base := by
        refine HasType.modal fun _ ↦ HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
        refine HasType.app (τ₁ := .arrow .base .base) (HasType.var_of_eq (by simp [τG])) ?_
        refine HasType.abs (by simp [Ctx.dom_extend]) (HasType.modal fun _ ↦ ?_)
        exact HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))
      rw [denote_abs coalg interp (by simp [Ctx.dom_extend]) hbodyX hbodyG]
      have hXapp : HasType (((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base))
          ((Formula.var 1).app <|
            (Formula.var 0).app <|
              Formula.abs 2 .base <|
                Formula.modal b fun _ ↦ (Formula.var 1).app (Formula.var 2) :
            Formula ℕ Alph (fun _ ↦ 1)) .base := by
        refine HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
        refine HasType.app (τ₁ := .arrow .base .base) (HasType.var_of_eq (by simp [τG])) ?_
        refine HasType.abs (by simp [Ctx.dom_extend]) (HasType.modal fun _ ↦ ?_)
        exact HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))
      rw [denote_modal coalg interp (fun _ ↦ hXapp) hbodyX]
      change (ltsDiamond a).apply S (fun _ ↦ denote coalg interp hXapp _) (coalg.str s) =
        (ltsDiamond a).apply S (fun _ ↦ X (G (opB.comp X))) (coalg.str s)
      congr 1; funext _ s'
      have hXty : HasType (((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base))
          (Formula.var 1 : Formula ℕ Alph (fun _ ↦ 1)) (.arrow .base .base) :=
        HasType.var_of_eq (by simp)
      have hGapp : HasType (((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base))
          ((Formula.var 0).app <|
            Formula.abs 2 .base <|
              Formula.modal b fun _ ↦ (Formula.var 1).app (Formula.var 2) :
            Formula ℕ Alph (fun _ ↦ 1)) .base := by
        refine HasType.app (τ₁ := .arrow .base .base) (HasType.var_of_eq (by simp [τG])) ?_
        refine HasType.abs (by simp [Ctx.dom_extend]) (HasType.modal fun _ ↦ ?_)
        exact HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))
      rw [denote_app coalg interp hXty hGapp hXapp]
      rw [denote_var coalg interp (by simp) hXty, Env.update_self]
      have hGty : HasType (((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base))
          (Formula.var 0 : Formula ℕ Alph (fun _ ↦ 1)) τG := HasType.var_of_eq (by simp)
      have hYabs : HasType (((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base))
          (Formula.abs 2 .base <| Formula.modal b fun _ ↦ (Formula.var 1).app (Formula.var 2) :
            Formula ℕ Alph (fun _ ↦ 1)) (.arrow .base .base) :=
        HasType.abs (by simp [Ctx.dom_extend])
          (HasType.modal fun _ ↦ HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp))
            (HasType.var_of_eq (by simp)))
      rw [denote_app coalg interp hGty hYabs hGapp]
      rw [denote_var coalg interp (by simp) hGty, Env.update_of_ne _ (by decide), Env.update_self]
      refine congrFun (congrArg (fun u ↦ X (G u)) ?_) s'
      apply OrderHom.ext
      funext f s''
      have hYbody : HasType
          ((((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base)).extend 2 .base)
          (Formula.modal b fun _ ↦ (Formula.var 1).app (Formula.var 2) : Formula ℕ Alph (fun _ ↦ 1))
          .base :=
        HasType.modal fun _ ↦ HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp))
          (HasType.var_of_eq (by simp))
      rw [denote_abs coalg interp (by simp [Ctx.dom_extend]) hYbody hYabs]
      have hXY : HasType
          ((((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base)).extend 2 .base)
          ((Formula.var 1).app (Formula.var 2) : Formula ℕ Alph (fun _ ↦ 1)) .base :=
        HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))
      rw [denote_modal coalg interp (fun _ ↦ hXY) hYbody]
      change (ltsDiamond b).apply S (fun _ ↦ denote coalg interp hXY _) (coalg.str s'') =
        (ltsDiamond b).apply S (fun _ ↦ X f) (coalg.str s'')
      congr 1; funext _ s'''
      have hXty' : HasType
          ((((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base)).extend 2 .base)
          (Formula.var 1 : Formula ℕ Alph (fun _ ↦ 1)) (.arrow .base .base) :=
        HasType.var_of_eq (by simp)
      have hYty' : HasType
          ((((∅ : Ctx ℕ).extend 0 τG).extend 1 (.arrow .base .base)).extend 2 .base)
          (Formula.var 2 : Formula ℕ Alph (fun _ ↦ 1)) .base := HasType.var_of_eq (by simp)
      rw [denote_app coalg interp hXty' hYty' hXY,
        denote_var coalg interp (by simp) hXty', denote_var coalg interp (by simp) hYty',
        Env.update_of_ne _ (by decide), Env.update_self, Env.update_self]
    rw [hL_eq, hR_eq]
  rw [satisfies_iff, hdenote]
  change OrderHom.gfp Ffix opB s₀ = true ↔ HasGrowingABPath coalg a b s₀
  constructor
  · -- Direction `→`: unfold the greatest fixed point step-by-step to build the infinite path.
    intro h0
    let G := OrderHom.gfp Ffix
    have hfix : ∀ (n : ℕ) (x : S), G (ltsOpPow coalg b (n + 1)) x = true →
        ∃ y : S, (∃ s ∈ coalg.str x a, LtsStepN coalg b (n + 1) s y) ∧
          G (ltsOpPow coalg b (n + 2)) y = true := by
      intro n x hx
      have hEq : G = Ffix G := (OrderHom.isFixedPt_gfp Ffix).symm
      have hx' : opA (ltsOpPow coalg b (n + 1) (G (opB.comp (ltsOpPow coalg b (n + 1))))) x =
          true := by
        rw [hEq] at hx
        exact hx
      rw [ltsOp_eq_true_iff] at hx'
      obtain ⟨s, hs, hpow⟩ := hx'
      rw [ltsOpPow_apply, ltsOp_iterate_eq_true_iff] at hpow
      obtain ⟨y, hstep, hGy⟩ := hpow
      exact ⟨y, ⟨s, hs, hstep⟩, hGy⟩
    have hstart : G (ltsOpPow coalg b 1) s₀ = true := by
      have h1 : ltsOpPow coalg b 1 = opB := by ext f s; rfl
      rwa [h1]
    let recSeq : ∀ n : ℕ, {x : S // G (ltsOpPow coalg b (n + 1)) x = true} :=
      Nat.rec ⟨s₀, hstart⟩ fun n p ↦
        ⟨Classical.choose (hfix n p.1 p.2), (Classical.choose_spec (hfix n p.1 p.2)).2⟩
    refine ⟨fun n ↦ (recSeq n).1, rfl, fun n ↦ ?_⟩
    exact (Classical.choose_spec (hfix n (recSeq n).1 (recSeq n).2)).1
  · -- Direction `←`: construct a post-fixed point `G₀ ≤ Ffix G₀` containing `(opB, s₀)`.
    rintro ⟨u, hu0, hpath⟩
    classical
    let G₀ : ((S → Bool) →o (S → Bool)) →o (S → Bool) :=
      { toFun := fun X s ↦
          decide (∃ v : ℕ → S, v 0 = s ∧
            ∀ m : ℕ, opA ((ltsOpPow coalg b m).comp X
              (fun t ↦ decide (t = v (m + 1)))) (v m) = true)
        monotone' := fun X₁ X₂ hX s ↦ by
          change decide (∃ v : ℕ → S, v 0 = s ∧
              ∀ m : ℕ, opA ((ltsOpPow coalg b m).comp X₁
                (fun t ↦ decide (t = v (m + 1)))) (v m) = true) ≤
            decide (∃ v : ℕ → S, v 0 = s ∧
              ∀ m : ℕ, opA ((ltsOpPow coalg b m).comp X₂
                (fun t ↦ decide (t = v (m + 1)))) (v m) = true)
          by_cases h1 : ∃ v : ℕ → S, v 0 = s ∧
              ∀ m : ℕ, opA ((ltsOpPow coalg b m).comp X₁
                (fun t ↦ decide (t = v (m + 1)))) (v m) = true
          · obtain ⟨v, hv0, hvm⟩ := h1
            have h2 : ∃ v : ℕ → S, v 0 = s ∧
                ∀ m : ℕ, opA ((ltsOpPow coalg b m).comp X₂
                  (fun t ↦ decide (t = v (m + 1)))) (v m) = true :=
              ⟨v, hv0, fun m ↦ le_antisymm le_top
                ((hvm m) ▸ opA.monotone ((ltsOpPow coalg b m).monotone (hX _)) (v m))⟩
            rw [decide_eq_true ⟨v, hv0, hvm⟩, decide_eq_true h2]
          · rw [decide_eq_false h1]; exact bot_le }
    have hpost : G₀ ≤ Ffix G₀ := by
      intro X s
      by_cases h1 : G₀ X s = true
      · rw [h1]
        have hex : ∃ v : ℕ → S, v 0 = s ∧
            ∀ m : ℕ, opA ((ltsOpPow coalg b m).comp X
              (fun t ↦ decide (t = v (m + 1)))) (v m) = true := by
          simpa [G₀] using h1
        obtain ⟨v, hv0, hvm⟩ := hex
        have hstep0 : opA (X (fun t ↦ decide (t = v 1))) s = true := by
          simpa [ltsOpPow, hv0] using hvm 0
        have hv1 : G₀ (opB.comp X) (v 1) = true := by
          change decide (∃ v' : ℕ → S, v' 0 = v 1 ∧
            ∀ m : ℕ, opA ((ltsOpPow coalg b m).comp (opB.comp X)
              (fun t ↦ decide (t = v' (m + 1)))) (v' m) = true) = true
          rw [decide_eq_true_eq]
          refine ⟨fun k ↦ v (k + 1), rfl, fun k ↦ ?_⟩
          have hcomp : (ltsOpPow coalg b k).comp (opB.comp X) =
              (ltsOpPow coalg b (k + 1)).comp X := by
            ext f x
            simp only [OrderHom.comp_coe, Function.comp_apply, ltsOpPow_apply]
            rw [← Function.iterate_succ_apply opB k (X f)]
          rw [hcomp]
          exact hvm (k + 1)
        have hle : (fun t ↦ decide (t = v 1)) ≤ G₀ (opB.comp X) := by
          intro t
          by_cases ht : t = v 1
          · subst ht; simp [hv1]
          · simp [ht]
        exact le_trans (le_of_eq hstep0.symm)
          (opA.monotone (X.monotone hle) s)
      · have hf : G₀ X s = false := Bool.eq_false_iff.mpr h1
        simp [hf]
    have hG₀_le : G₀ ≤ OrderHom.gfp Ffix := OrderHom.le_gfp Ffix hpost
    have hG₀_s₀ : G₀ opB s₀ = true := by
      change decide (∃ v : ℕ → S, v 0 = s₀ ∧
        ∀ m : ℕ, opA ((ltsOpPow coalg b m).comp opB
          (fun t ↦ decide (t = v (m + 1)))) (v m) = true) = true
      rw [decide_eq_true_eq]
      refine ⟨u, hu0, fun m ↦ ?_⟩
      obtain ⟨s, hs, hstep⟩ := hpath m
      rw [ltsOp_eq_true_iff]
      refine ⟨s, hs, ?_⟩
      change (ltsOpPow coalg b m (opB (fun t ↦ decide (t = u (m + 1))))) s = true
      rw [ltsOpPow_apply, ← Function.iterate_succ_apply opB m, ltsOp_iterate_eq_true_iff]
      exact ⟨u (m + 1), hstep, by simp⟩
    exact le_antisymm le_top (hG₀_s₀ ▸ hG₀_le opB s₀)

/-! ### Example 2: Markov Chains (`Example_Markov`, `main.tex:395-428`) -/

/-- The Markov chain endofunctor `M S = PMF S × P(Prop)` (`Example_Markov`, `main.tex:400`). -/
@[expose]
noncomputable def markovFunctor (PropVar : Type u) : Type u ⥤ Type u where
  obj S := PMF S × Set PropVar
  map f := TypeCat.ofHom fun p ↦ (p.1.map f, p.2)
  map_id _ := by
    ext p x
    · change (PMF.map id p.1) x = p.1 x; rw [PMF.map_id]
    · rfl
  map_comp f g := by
    ext p x
    · change (PMF.map (g ∘ f) p.1) x = ((p.1.map f).map g) x; rw [PMF.map_comp]
    · rfl

/-- Nullary propositional modality `p_S(P, U) = 1` if `p ∈ U` else `0` (`main.tex:408-412`). -/
noncomputable def markovProp {PropVar : Type 0} (p : PropVar) :
    MonotonePredicateLifting (markovFunctor PropVar) UnitInterval 0 := by
  let : CompleteLattice UnitInterval := unitIntervalCompleteLattice
  exact
    { toPredicateLifting := PredicateLifting.mk'
        (fun _ _ q ↦ @ite UnitInterval (p ∈ q.2) (Classical.propDecidable _) ⊤ ⊥)
        (fun _ _ _ ↦ rfl)
      mono := fun _ _ _ _ _ ↦ le_rfl }

/-- Unary expectation modality `◯_S(f)(P, U) = ∑_{s ∈ S} f(s) P(s)` (`main.tex:416`). -/
noncomputable def markovCircle (PropVar : Type 0) :
    MonotonePredicateLifting (markovFunctor PropVar) UnitInterval 1 := by
  let : CompleteLattice UnitInterval := unitIntervalCompleteLattice
  exact
    { toPredicateLifting := PredicateLifting.mk'
        (fun S hs q ↦ pmfExpectationLifting.apply S hs q.1)
        (fun f hs q ↦ pmfExpectationLifting.naturality_apply f hs q.1)
      mono := fun S f g hle q ↦ pmfExpectationLifting.mono S f g hle q.1 }

/-- Modality signature `PropVar ⊕ Unit` for Example 2 (`p ∈ PropVar` nullary, `◯` unary). -/
abbrev MarkovMod (PropVar : Type 0) : Type 0 := PropVar ⊕ Unit

/-- Arity on `MarkovMod`. -/
@[expose]
def markovArity {PropVar : Type 0} : MarkovMod PropVar → ℕ
  | .inl _ => 0
  | .inr () => 1

/-- Interpretation of `MarkovMod` on `markovFunctor PropVar`. -/
noncomputable def markovInterp (PropVar : Type 0) :
    ∀ m : MarkovMod PropVar,
      MonotonePredicateLifting (markovFunctor PropVar) UnitInterval (markovArity m)
  | .inl p => markovProp p
  | .inr () => markovCircle PropVar

/-- The PHFL formula `(μ G^{•→•}. λ X^•. (X ∨ G(◯ X))) p` (`main.tex:421`). -/
@[expose]
noncomputable def markovExampleFormula {PropVar : Type 0} (p : PropVar) :
    Formula ℕ (MarkovMod PropVar) markovArity :=
  (Formula.mu 0 (.arrow .base .base) <|
    Formula.abs 1 .base <|
      (Formula.var 1).or <|
        (Formula.var 0).app (Formula.modal (.inr ()) fun _ ↦ Formula.var 1)).app
    (Formula.modal (.inl p) Fin.elim0)

/-- Typing proof `∅ ⊢ markovExampleFormula p : •`. -/
theorem markovExampleFormula_hasType {PropVar : Type 0} (p : PropVar) :
    HasType ∅ (markovExampleFormula p) .base := by
  have hrec : HasType ∅
      (Formula.mu 0 (.arrow .base .base) <|
        Formula.abs 1 .base <|
          (Formula.var 1).or <|
            (Formula.var 0).app (Formula.modal (.inr ()) fun _ ↦ Formula.var 1) :
        Formula ℕ (MarkovMod PropVar) markovArity) (.arrow .base .base) := by
    refine HasType.mu (by simp) (HasType.abs (by simp [Ctx.dom_extend]) ?_)
    refine HasType.or (HasType.var_of_eq (by simp)) ?_
    exact HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp))
      (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
  exact HasType.app hrec (HasType.modal fun i ↦ Fin.elim0 i)

/-- Probability of starting at `s₀` and landing in a `p`-satisfying state after `n + 1` steps
in a Markov chain (`main.tex:425`). -/
@[expose]
noncomputable def markovStepHitProb {PropVar : Type 0}
    (coalg : Endofunctor.Coalgebra (markovFunctor PropVar)) (p : PropVar)
    (s₀ : coalg.V) (n : ℕ) : ℝ :=
  ∑' path : Fin (n + 1) → coalg.V,
    (by
      classical
      exact if p ∈ (coalg.str (path (Fin.last n))).2 then (1 : ℝ) else 0) *
      ∏ i : Fin (n + 1),
        ((coalg.str (if i.1 = 0 then s₀ else path ⟨i.1 - 1, by omega⟩)).1 (path i)).toReal

private noncomputable def markovOpE {PropVar : Type 0}
    (coalg : Endofunctor.Coalgebra (markovFunctor PropVar)) (f : coalg.V → ENNReal) (s : coalg.V) :
    ENNReal :=
  ∑' t : coalg.V, f t * (coalg.str s).1 t

private theorem markovOpE_le_one {PropVar : Type 0}
    (coalg : Endofunctor.Coalgebra (markovFunctor PropVar)) {f : coalg.V → ENNReal}
    (hf : ∀ s, f s ≤ 1) (s : coalg.V) : markovOpE coalg f s ≤ 1 := by
  calc
    markovOpE coalg f s ≤ ∑' t : coalg.V, 1 * (coalg.str s).1 t :=
      tsum_le_tsum fun t ↦ mul_le_mul_of_nonneg_right (hf t) bot_le
    _ = 1 := by simp [(coalg.str s).1.tsum_coe]

private theorem markovOpE_iterate_le_one {PropVar : Type 0}
    (coalg : Endofunctor.Coalgebra (markovFunctor PropVar)) {f : coalg.V → ENNReal}
    (hf : ∀ s, f s ≤ 1) : ∀ (n : ℕ) (s : coalg.V), (markovOpE coalg)^[n] f s ≤ 1 := by
  intro n
  induction n with
  | zero => exact hf
  | succ k ih =>
    intro s
    rw [Function.iterate_succ_apply']
    exact markovOpE_le_one coalg ih s

private theorem markovOpE_iterate_succ_eq {PropVar : Type 0}
    (coalg : Endofunctor.Coalgebra (markovFunctor PropVar)) (f : coalg.V → ENNReal) :
    ∀ (n : ℕ) (s₀ : coalg.V),
      (markovOpE coalg)^[n + 1] f s₀ =
        ∑' path : Fin (n + 1) → coalg.V,
          f (path (Fin.last n)) *
            ∏ i : Fin (n + 1),
              (coalg.str (if i.1 = 0 then s₀ else path ⟨i.1 - 1, by omega⟩)).1 (path i) := by
  intro n
  induction n with
  | zero =>
    intro s₀
    let e : (Fin 1 → coalg.V) ≃ coalg.V :=
      { toFun := fun g ↦ g 0
        invFun := fun t _ ↦ t
        left_inv := fun g ↦ by funext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    rw [Function.iterate_one]
    unfold markovOpE
    rw [← e.tsum_eq]
    refine tsum_congr fun g ↦ ?_
    simp [e, Fin.last]
  | succ k ih =>
    intro s₀
    rw [Function.iterate_succ_apply']
    change (∑' s₁ : coalg.V, ((markovOpE coalg)^[k + 1] f s₁) * (coalg.str s₀).1 s₁) = _
    simp_rw [ih, ← ENNReal.tsum_mul_right]
    rw [← tsum_prod' (f := fun (p : coalg.V × (Fin (k + 1) → coalg.V)) ↦
      (f (p.2 (Fin.last k)) *
        ∏ i : Fin (k + 1),
          (coalg.str (if i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩)).1 (p.2 i)) *
        (coalg.str s₀).1 p.1)]
    let e : (coalg.V × (Fin (k + 1) → coalg.V)) ≃ (Fin (k + 2) → coalg.V) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun g ↦ (g 0, Fin.tail g)
        left_inv := fun ⟨s₁, tail⟩ ↦ by
          apply Prod.ext
          · rfl
          · funext i; rfl
        right_inv := fun g ↦ by
          funext i
          refine Fin.cases rfl (fun j ↦ rfl) i }
    rw [← e.tsum_eq]
    refine tsum_congr fun ⟨s₁, tail⟩ ↦ ?_
    have hlast : e (s₁, tail) (Fin.last (k + 1)) = tail (Fin.last k) := rfl
    have hprod :
        ((coalg.str s₀).1 s₁) *
          (∏ i : Fin (k + 1),
            (coalg.str (if i.1 = 0 then s₁ else tail ⟨i.1 - 1, by omega⟩)).1 (tail i)) =
        ∏ i : Fin (k + 2),
          (coalg.str (if i.1 = 0 then s₀ else e (s₁, tail) ⟨i.1 - 1, by omega⟩)).1
            (e (s₁, tail) i) := by
      symm
      rw [Fin.prod_univ_succ]
      symm
      refine congrArg₂ ((· * ·) : ENNReal → ENNReal → ENNReal) rfl
        (Finset.prod_congr rfl fun j _ ↦ ?_)
      refine Fin.cases ?_ (fun m ↦ ?_) j
      · simp [e]
      · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rfl
    rw [hlast, mul_assoc]
    congr 1
    rw [mul_comm]
    exact hprod

attribute [local instance] unitIntervalCompleteLattice in
/-- Example 2.8 (`Example_Markov`, `main.tex:395-428`): `S, s₀ ⊩^{[0,1]} φ` holds if and only if
`s₀` satisfies `p` or `⨆_{n ≥ 1} markovStepHitProb coalg p s₀ n = 1`. -/
theorem markov_example_satisfies_iff {PropVar : Type 0}
    (coalg : Endofunctor.Coalgebra (markovFunctor PropVar)) (p : PropVar) (s₀ : coalg.V) :
    Satisfies coalg (markovInterp PropVar) s₀ (markovExampleFormula_hasType p) ↔
      p ∈ (coalg.str s₀).2 ∨ (⨆ n : ℕ, markovStepHitProb coalg p s₀ n) = 1 := by
  have hfact : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let S := coalg.V
  let interp := markovInterp PropVar
  let opC : (S → UnitInterval) →o (S → UnitInterval) :=
    { toFun := fun f s ↦ (markovCircle PropVar).apply S (fun _ ↦ f) (coalg.str s)
      monotone' := fun _ _ hle s ↦
        (markovCircle PropVar).mono S _ _ (fun _ s' ↦ hle s') (coalg.str s) }
  let pSem : S → UnitInterval := fun s ↦
    (markovProp p).apply S Fin.elim0 (coalg.str s)
  -- Identify `denoteClosed` with `⨆ n : ℕ, (opC^[n] pSem) s₀` via `lfp_wordRecursor`.
  have hdenote :
      denoteClosed coalg interp (markovExampleFormula_hasType p) s₀ =
        ⨆ n : ℕ, (opC^[n] pSem) s₀ := by
    let T : ((S → UnitInterval) →o (S → UnitInterval)) →o
        ((S → UnitInterval) →o (S → UnitInterval)) :=
      { toFun := fun G ↦
          { toFun := fun X ↦ X ⊔ G (opC X)
            monotone' := fun X₁ X₂ hX ↦ sup_le_sup hX (G.monotone (opC.monotone hX)) }
        monotone' := fun G₁ G₂ hG X ↦ sup_le_sup_left (hG (opC X)) X }
    have hrecTy : HasType ∅
        (Formula.mu 0 (.arrow .base .base) <|
          Formula.abs 1 .base <|
            (Formula.var 1).or <|
              (Formula.var 0).app (Formula.modal (.inr ()) fun _ ↦ Formula.var 1) :
          Formula ℕ (MarkovMod PropVar) markovArity) (.arrow .base .base) := by
      refine HasType.mu (by simp) (HasType.abs (by simp [Ctx.dom_extend]) ?_)
      refine HasType.or (HasType.var_of_eq (by simp)) ?_
      exact HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp))
        (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
    have hpTy : HasType ∅
        (Formula.modal (.inl p) Fin.elim0 : Formula ℕ (MarkovMod PropVar) markovArity) .base :=
      HasType.modal fun i ↦ Fin.elim0 i
    have hrecEq : denoteClosed coalg interp hrecTy = OrderHom.lfp T := by
      have hbodyG : HasType ((∅ : Ctx ℕ).extend 0 (.arrow .base .base))
          (Formula.abs 1 .base <|
            (Formula.var 1).or <|
              (Formula.var 0).app (Formula.modal (.inr ()) fun _ ↦ Formula.var 1) :
            Formula ℕ (MarkovMod PropVar) markovArity) (.arrow .base .base) := by
        refine HasType.abs (by simp [Ctx.dom_extend]) (HasType.or (HasType.var_of_eq (by simp)) ?_)
        exact HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp))
          (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
      rw [denoteClosed_eq]
      rw [denote_mu coalg interp (by simp) hbodyG hrecTy Env.empty]
      congr 1
      apply OrderHom.ext; funext G
      apply OrderHom.ext; funext X; funext s
      rw [denote_abs coalg interp (by simp) hbodyG (HasType.abs (by simp) hbodyG)]
      have hbodyX : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          ((Formula.var 1).or <|
            (Formula.var 0).app (Formula.modal (.inr ()) fun _ ↦ Formula.var 1) :
            Formula ℕ (MarkovMod PropVar) markovArity) .base :=
        HasType.or (HasType.var_of_eq (by simp))
          (HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp))
            (HasType.modal fun _ ↦ HasType.var_of_eq (by simp)))
      rw [denote_abs coalg interp (by simp [Ctx.dom_extend]) hbodyX hbodyG]
      have hXty : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          (Formula.var 1 : Formula ℕ (MarkovMod PropVar) markovArity) .base :=
        HasType.var_of_eq (by simp)
      have hGapp : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          ((Formula.var 0).app (Formula.modal (.inr ()) fun _ ↦ Formula.var 1) :
            Formula ℕ (MarkovMod PropVar) markovArity) .base :=
        HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp))
          (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
      rw [denote_or coalg interp hXty hGapp hbodyX]
      rw [Pi.sup_apply]
      rw [denote_var coalg interp (by simp) hXty, Env.update_self]
      change X s ⊔ denote coalg interp hGapp _ s = X s ⊔ G (opC X) s
      congr 1
      have hGty : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          (Formula.var 0 : Formula ℕ (MarkovMod PropVar) markovArity) (.arrow .base .base) :=
        HasType.var_of_eq (by simp)
      have hCty : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          (Formula.modal (.inr ()) fun _ ↦ Formula.var 1 :
            Formula ℕ (MarkovMod PropVar) markovArity) .base :=
        HasType.modal fun _ ↦ HasType.var_of_eq (by simp)
      rw [denote_app coalg interp hGty hCty hGapp,
        denote_var coalg interp (by simp) hGty, Env.update_of_ne _ (by decide), Env.update_self]
      refine congrFun (congrArg G ?_) s
      funext s'
      rw [denote_modal coalg interp (m := .inr ()) (fun _ ↦ hXty) hCty]
      change (markovCircle PropVar).apply S (fun _ ↦ denote coalg interp hXty _) (coalg.str s') =
        (markovCircle PropVar).apply S (fun _ ↦ X) (coalg.str s')
      congr 1; funext _ s''
      rw [denote_var coalg interp (by simp) hXty, Env.update_self]
    have hApp : denoteClosed coalg interp (markovExampleFormula_hasType p) =
        (OrderHom.lfp T) pSem := by
      rw [denoteClosed_eq]
      refine (denote_app coalg interp hrecTy hpTy
        (markovExampleFormula_hasType p) Env.empty).trans ?_
      change (denoteClosed coalg interp hrecTy) _ = _
      rw [hrecEq]
      congr 1
      funext s
      rw [denote_modal coalg interp (m := .inl p) (fun i ↦ Fin.elim0 i) hpTy Env.empty s]
      rfl
    rw [hApp]
    -- Show `OrderHom.lfp T X s = ⨆ n : ℕ, (opC^[n] X) s` directly via Knaster-Tarski.
    let H : (S → UnitInterval) →o (S → UnitInterval) :=
      { toFun := fun Y t ↦ ⨆ n : ℕ, (opC^[n] Y) t
        monotone' := fun Y₁ Y₂ hY t ↦ iSup_mono fun n ↦ (opC.monotone.iterate n hY) t }
    have hle : OrderHom.lfp T ≤ H := by
      refine OrderHom.lfp_le T fun Y t ↦ sup_le ?_ (iSup_le fun n ↦ ?_)
      · exact le_iSup (fun m : ℕ ↦ (opC^[m] Y) t) 0
      · rw [← Function.iterate_succ_apply opC n Y]
        exact le_iSup (fun m : ℕ ↦ (opC^[m] Y) t) (n + 1)
    have hge : H ≤ OrderHom.lfp T := by
      let G := OrderHom.lfp T
      have hfix : T G ≤ G := (OrderHom.isFixedPt_lfp T).le
      have hiter : ∀ (n : ℕ) (Y : S → UnitInterval), opC^[n] Y ≤ G Y := by
        intro n
        induction n with
        | zero => intro Y; exact le_trans le_sup_left (hfix Y)
        | succ k ih =>
          intro Y
          rw [Function.iterate_succ_apply]
          exact le_trans (ih (opC Y)) (le_trans le_sup_right (hfix Y))
      intro Y t
      exact iSup_le fun n ↦ hiter n Y t
    exact le_antisymm (hle pSem s₀) (hge pSem s₀)
  -- Match `((opC^[n + 1] pSem) s₀ : ℝ)` with `markovStepHitProb coalg p s₀ n`.
  let pENN : S → ENNReal := fun s ↦ by
    classical
    exact if p ∈ (coalg.str s).2 then 1 else 0
  have hpENN_le : ∀ s, pENN s ≤ 1 := fun s ↦ by
    classical
    by_cases h : p ∈ (coalg.str s).2 <;> simp [pENN, h]
  have hiter_coe : ∀ (n : ℕ) (s : S),
      ((opC^[n] pSem s : UnitInterval) : ℝ) = ((markovOpE coalg)^[n] pENN s).toReal := by
    intro n
    induction n with
    | zero =>
      intro s
      classical
      change ((@ite UnitInterval (p ∈ (coalg.str s).2) (Classical.propDecidable _) ⊤ ⊥ :
        UnitInterval) : ℝ) = (pENN s).toReal
      by_cases h : p ∈ (coalg.str s).2
      · simp [pENN, h]
      · simp [pENN, h]
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have happly : ((opC (opC^[k] pSem) s : UnitInterval) : ℝ) =
          ∑' t : S, ((opC^[k] pSem t : UnitInterval) : ℝ) * ((coalg.str s).1 t).toReal :=
        pmfExpectationLifting_apply S (fun _ ↦ (opC^[k] pSem)) (coalg.str s).1
      rw [happly]
      change (∑' t : S, ((opC^[k] pSem t : UnitInterval) : ℝ) * ((coalg.str s).1 t).toReal) =
        (∑' t : S, ((markovOpE coalg)^[k] pENN t) * (coalg.str s).1 t).toReal
      rw [ENNReal.tsum_toReal_eq]
      · refine tsum_congr fun t ↦ ?_
        rw [ih t, ENNReal.toReal_mul]
      · intro t
        exact ENNReal.mul_ne_top
          (ne_of_lt (lt_of_le_of_lt (markovOpE_iterate_le_one coalg hpENN_le k t)
            ENNReal.one_lt_top))
          (PMF.apply_ne_top (coalg.str s).1 t)
  have hstep_eq : ∀ n : ℕ,
      ((opC^[n + 1] pSem s₀ : UnitInterval) : ℝ) = markovStepHitProb coalg p s₀ n := by
    intro n
    rw [hiter_coe (n + 1) s₀, markovOpE_iterate_succ_eq coalg pENN n s₀, markovStepHitProb]
    rw [ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun path ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
      congr 1
      classical
      by_cases h : p ∈ (coalg.str (path (Fin.last n))).2 <;> simp [pENN, h]
    · intro path
      refine ENNReal.mul_ne_top
        (ne_of_lt (lt_of_le_of_lt (hpENN_le _) ENNReal.one_lt_top)) ?_
      exact ENNReal.prod_ne_top fun i _ ↦ PMF.apply_ne_top _ _
  -- Conclude equivalence.
  rw [satisfies_iff, hdenote]
  have hcoe_sup : ((⨆ n : ℕ, (opC^[n] pSem) s₀ : UnitInterval) : ℝ) =
      ⨆ n : ℕ, ((opC^[n] pSem s₀ : UnitInterval) : ℝ) :=
    Set.Icc.coe_iSup (a := (0 : ℝ)) (b := 1) zero_le_one
      (S := fun n : ℕ ↦ (opC^[n] pSem) s₀)
  have htop_iff : (⨆ n : ℕ, (opC^[n] pSem) s₀ : UnitInterval) = ⊤ ↔
      (⨆ n : ℕ, ((opC^[n] pSem s₀ : UnitInterval) : ℝ)) = 1 := by
    constructor
    · intro h; rw [← hcoe_sup, h]; rfl
    · intro h; apply Subtype.ext; rw [hcoe_sup]; exact h
  rw [htop_iff]
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ ((opC^[n] pSem s₀ : UnitInterval) : ℝ)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (opC^[n] pSem s₀).2.2⟩
  have hbdd_succ : BddAbove (Set.range fun n : ℕ ↦ markovStepHitProb coalg p s₀ n) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; rw [← hstep_eq n]; exact (opC^[n + 1] pSem s₀).2.2⟩
  have hsplit : (⨆ n : ℕ, ((opC^[n] pSem s₀ : UnitInterval) : ℝ)) =
      max ((pSem s₀ : UnitInterval) : ℝ) (⨆ n : ℕ, markovStepHitProb coalg p s₀ n) := by
    apply le_antisymm
    · refine ciSup_le fun n ↦ ?_
      cases n with
      | zero => exact le_max_left _ _
      | succ k =>
        rw [hstep_eq k]
        exact le_trans (le_ciSup hbdd_succ k) (le_max_right _ _)
    · refine max_le (le_ciSup hbdd 0) (ciSup_le fun k ↦ ?_)
      rw [← hstep_eq k]
      exact le_ciSup hbdd (k + 1)
  rw [hsplit]
  by_cases hp0 : p ∈ (coalg.str s₀).2
  · have hpSem1 : ((pSem s₀ : UnitInterval) : ℝ) = 1 := by
      classical
      change ((@ite UnitInterval (p ∈ (coalg.str s₀).2) (Classical.propDecidable _) ⊤ ⊥ :
        UnitInterval) : ℝ) = 1
      simp [hp0]
    have hle1 : (⨆ n : ℕ, markovStepHitProb coalg p s₀ n) ≤ 1 :=
      ciSup_le fun k ↦ by rw [← hstep_eq k]; exact (opC^[k + 1] pSem s₀).2.2
    simp [hp0, hpSem1, max_eq_left hle1]
  · have hpSem0 : ((pSem s₀ : UnitInterval) : ℝ) = 0 := by
      classical
      change ((@ite UnitInterval (p ∈ (coalg.str s₀).2) (Classical.propDecidable _) ⊤ ⊥ :
        UnitInterval) : ℝ) = 0
      simp [hp0]
    have hge0 : (0 : ℝ) ≤ ⨆ n : ℕ, markovStepHitProb coalg p s₀ n :=
      le_trans (by rw [← hstep_eq 0]; exact (opC^[1] pSem s₀).2.1) (le_ciSup hbdd_succ 0)
    simp [hp0, hpSem0, max_eq_right hge0]

attribute [local instance] unitIntervalCompleteLattice in
/-- Epsilon-characterization of Example 2.8 (`main.tex:427`): `S, s₀ ⊩^{[0,1]} φ` iff for all
`ε > 0`, either `s₀` satisfies `p` or there exists `n ≥ 1` with `markovStepHitProb > 1 - ε`. -/
theorem markov_example_satisfies_iff_eps {PropVar : Type 0}
    (coalg : Endofunctor.Coalgebra (markovFunctor PropVar)) (p : PropVar) (s₀ : coalg.V) :
    Satisfies coalg (markovInterp PropVar) s₀ (markovExampleFormula_hasType p) ↔
      p ∈ (coalg.str s₀).2 ∨ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 - ε < markovStepHitProb coalg p s₀ n := by
  refine Iff.trans (markov_example_satisfies_iff coalg p s₀) ?_
  have hbound : ∀ n : ℕ, markovStepHitProb coalg p s₀ n ≤ 1 := by
    intro n
    let pENN : coalg.V → ENNReal := fun s ↦ by
      classical
      exact if p ∈ (coalg.str s).2 then 1 else 0
    have hpENN_le : ∀ s, pENN s ≤ 1 := fun s ↦ by
      classical
      by_cases h : p ∈ (coalg.str s).2 <;> simp [pENN, h]
    have hstep : markovStepHitProb coalg p s₀ n = ((markovOpE coalg)^[n + 1] pENN s₀).toReal := by
      rw [markovOpE_iterate_succ_eq coalg pENN n s₀, markovStepHitProb, ENNReal.tsum_toReal_eq]
      · refine tsum_congr fun path ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
        congr 1
        classical
        by_cases h : p ∈ (coalg.str (path (Fin.last n))).2 <;> simp [pENN, h]
      · intro path
        refine ENNReal.mul_ne_top (ne_of_lt (lt_of_le_of_lt (hpENN_le _) ENNReal.one_lt_top)) ?_
        exact ENNReal.prod_ne_top fun i _ ↦ PMF.apply_ne_top _ _
    rw [hstep]
    exact (ENNReal.toReal_le_toReal
      (ne_of_lt (lt_of_le_of_lt (markovOpE_iterate_le_one coalg hpENN_le (n + 1) s₀)
        ENNReal.one_lt_top)) ENNReal.one_ne_top).mpr
      (markovOpE_iterate_le_one coalg hpENN_le (n + 1) s₀)
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ markovStepHitProb coalg p s₀ n) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
  refine or_congr_right ⟨fun hsup ε hε ↦ ?_, fun heps ↦ ?_⟩
  · have hlt : 1 - ε < ⨆ n : ℕ, markovStepHitProb coalg p s₀ n := by linarith
    exact (lt_ciSup_iff hbdd).mp hlt
  · apply le_antisymm (ciSup_le hbound)
    by_contra hlt
    push Not at hlt
    set ε := 1 - ⨆ n : ℕ, markovStepHitProb coalg p s₀ n
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := heps ε hε
    have hle : markovStepHitProb coalg p s₀ n ≤ ⨆ m : ℕ, markovStepHitProb coalg p s₀ m :=
      le_ciSup hbdd n
    linarith

/-! ### Example 3: Trees and the Complete Lattice `ω + 1` (`main.tex:454-491`) -/

/-- The tree endofunctor `T S = (S × S) + S + 1` on `Type u` (`main.tex:457`). -/
@[expose]
def treeFunctor : Type u ⥤ Type u where
  obj S := (S × S) ⊕ S ⊕ PUnit.{u + 1}
  map f := TypeCat.ofHom fun
    | .inl (s₁, s₂) => .inl (f s₁, f s₂)
    | .inr (.inl s) => .inr (.inl (f s))
    | .inr (.inr u) => .inr (.inr u)
  map_id _ := by
    ext x
    rcases x with ⟨s₁, s₂⟩ | s | u <;> rfl
  map_comp _ _ := by
    ext x
    rcases x with ⟨s₁, s₂⟩ | s | u <;> rfl

/-- Unary modality `⟨left⟩` on `ℕ∞ = ω + 1` (`main.tex:468-475`). -/
def treeLeft : MonotonePredicateLifting treeFunctor.{u} ENat 1 where
  toPredicateLifting := PredicateLifting.mk'
    (fun _ hs t ↦
      match t with
      | .inl (s₁, _) => hs 0 s₁ + 1
      | .inr (.inl s) => hs 0 s + 1
      | .inr (.inr _) => 0)
    (fun _ _ t ↦ by rcases t with ⟨s₁, s₂⟩ | s | u <;> rfl)
  mono _ _ _ hle t := by
    rcases t with ⟨s₁, s₂⟩ | s | u
    · exact add_le_add (hle 0 s₁) le_rfl
    · exact add_le_add (hle 0 s) le_rfl
    · exact le_rfl

/-- Unary modality `⟨right⟩` on `ℕ∞ = ω + 1` (`main.tex:476-483`). -/
def treeRight : MonotonePredicateLifting treeFunctor.{u} ENat 1 where
  toPredicateLifting := PredicateLifting.mk'
    (fun _ hs t ↦
      match t with
      | .inl (_, s₂) => hs 0 s₂ + 1
      | .inr (.inl s) => hs 0 s + 1
      | .inr (.inr _) => 0)
    (fun _ _ t ↦ by rcases t with ⟨s₁, s₂⟩ | s | u <;> rfl)
  mono _ _ _ hle t := by
    rcases t with ⟨s₁, s₂⟩ | s | u
    · exact add_le_add (hle 0 s₂) le_rfl
    · exact add_le_add (hle 0 s) le_rfl
    · exact le_rfl

/-- Direction modality tag (`false` = `⟨left⟩`, `true` = `⟨right⟩`). -/
def treeInterp : ∀ _ : Bool, MonotonePredicateLifting treeFunctor.{u} ENat 1
  | false => treeLeft
  | true => treeRight

/-- The tree HFL formula
`(μ G^{•→•→•}. λ X^•. λ Y^•. ((X ∧ Y) ∨ G(⟨left⟩ X)(⟨right⟩ Y))) ⊥ ⊥` (`main.tex:488`). -/
@[expose]
noncomputable def treeExampleFormula : Formula ℕ Bool (fun _ ↦ 1) :=
  ((Formula.mu 0 (.arrow .base (.arrow .base .base)) <|
    Formula.abs 1 .base <|
      Formula.abs 2 .base <|
        ((Formula.var 1).and (Formula.var 2)).or <|
          ((Formula.var 0).app (Formula.modal false fun _ ↦ Formula.var 1)).app
            (Formula.modal true fun _ ↦ Formula.var 2)).app Formula.bot).app Formula.bot

/-- Typing proof `∅ ⊢ treeExampleFormula : •`. -/
theorem treeExampleFormula_hasType : HasType ∅ treeExampleFormula .base := by
  have hrec : HasType ∅
      (Formula.mu 0 (.arrow .base (.arrow .base .base)) <|
        Formula.abs 1 .base <|
          Formula.abs 2 .base <|
            ((Formula.var 1).and (Formula.var 2)).or <|
              ((Formula.var 0).app (Formula.modal false fun _ ↦ Formula.var 1)).app
                (Formula.modal true fun _ ↦ Formula.var 2) : Formula ℕ Bool (fun _ ↦ 1))
      (.arrow .base (.arrow .base .base)) := by
    refine HasType.mu (by simp) (HasType.abs (by simp [Ctx.dom_extend])
      (HasType.abs (by simp [Ctx.dom_extend]) ?_))
    refine HasType.or (HasType.and (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))) ?_
    refine HasType.app (τ₁ := .base)
      (HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp))
        (HasType.modal fun _ ↦ HasType.var_of_eq (by simp)))
      (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
  exact HasType.app (HasType.app hrec (HasType.bot ∅)) (HasType.bot ∅)

/-- Existence of a `k`-edge prefix along the leftmost branch from `s` in a `T`-coalgebra. -/
def HasLeftBranchLen (coalg : Endofunctor.Coalgebra treeFunctor.{u}) : ℕ → coalg.V → Prop
  | 0, _ => True
  | k + 1, s =>
    match coalg.str s with
    | .inl (s₁, _) => HasLeftBranchLen coalg k s₁
    | .inr (.inl s₁) => HasLeftBranchLen coalg k s₁
    | .inr (.inr _) => False

/-- Existence of a `k`-edge prefix along the rightmost branch from `s` in a `T`-coalgebra. -/
def HasRightBranchLen (coalg : Endofunctor.Coalgebra treeFunctor.{u}) : ℕ → coalg.V → Prop
  | 0, _ => True
  | k + 1, s =>
    match coalg.str s with
    | .inl (_, s₂) => HasRightBranchLen coalg k s₂
    | .inr (.inl s₂) => HasRightBranchLen coalg k s₂
    | .inr (.inr _) => False

/-- Length `n_ℓ ≤ ω` (number of edges) of the leftmost maximal branch from `s` (`main.tex:490`). -/
@[expose]
noncomputable def leftmostBranchLen (coalg : Endofunctor.Coalgebra treeFunctor.{u})
    (s : coalg.V) : ENat :=
  ⨆ (k : ℕ) (_ : HasLeftBranchLen coalg k s), (k : ENat)

/-- Length `n_r ≤ ω` (number of edges) of the rightmost maximal branch from `s` (`main.tex:490`). -/
@[expose]
noncomputable def rightmostBranchLen (coalg : Endofunctor.Coalgebra treeFunctor.{u})
    (s : coalg.V) : ENat :=
  ⨆ (k : ℕ) (_ : HasRightBranchLen coalg k s), (k : ENat)

private def treeLeftOp (coalg : Endofunctor.Coalgebra treeFunctor.{u}) :
    (coalg.V → ENat) →o (coalg.V → ENat) where
  toFun f s := treeLeft.apply coalg.V (fun _ ↦ f) (coalg.str s)
  monotone' _ _ hle s := treeLeft.mono coalg.V _ _ (fun _ s' ↦ hle s') (coalg.str s)

private def treeRightOp (coalg : Endofunctor.Coalgebra treeFunctor.{u}) :
    (coalg.V → ENat) →o (coalg.V → ENat) where
  toFun f s := treeRight.apply coalg.V (fun _ ↦ f) (coalg.str s)
  monotone' _ _ hle s := treeRight.mono coalg.V _ _ (fun _ s' ↦ hle s') (coalg.str s)

private theorem leftmostBranchLen_succ_eq (coalg : Endofunctor.Coalgebra treeFunctor.{u})
    {s s₁ : coalg.V}
    (hstep : ∀ k : ℕ, HasLeftBranchLen coalg (k + 1) s ↔ HasLeftBranchLen coalg k s₁) :
    leftmostBranchLen coalg s = leftmostBranchLen coalg s₁ + 1 := by
  unfold leftmostBranchLen
  apply le_antisymm
  · refine iSup₂_le fun k hk ↦ ?_
    cases k with
    | zero => simp
    | succ m =>
      have hm : HasLeftBranchLen coalg m s₁ := (hstep m).mp hk
      have hle : (m : ENat) ≤ ⨆ (j : ℕ) (_ : HasLeftBranchLen coalg j s₁), (j : ENat) :=
        le_iSup₂ (f := fun (j : ℕ) (_ : HasLeftBranchLen coalg j s₁) ↦ (j : ENat)) m hm
      have hadd := add_le_add hle (le_rfl : (1 : ENat) ≤ 1)
      simpa [Nat.cast_add, Nat.cast_one] using hadd
  · rw [ENat.iSup_add]
    refine iSup_le fun m ↦ ?_
    by_cases hm : HasLeftBranchLen coalg m s₁
    · simp only [ciSup_pos hm]
      have hsucc : HasLeftBranchLen coalg (m + 1) s := (hstep m).mpr hm
      simpa [Nat.cast_add, Nat.cast_one] using
        le_iSup₂ (f := fun (j : ℕ) (_ : HasLeftBranchLen coalg j s) ↦ (j : ENat)) (m + 1) hsucc
    · simp only [ciSup_neg hm]
      have h1 : HasLeftBranchLen coalg 1 s := (hstep 0).mpr trivial
      have hle1 : ((1 : ℕ) : ENat) ≤
          ⨆ (j : ℕ) (_ : HasLeftBranchLen coalg j s), (j : ENat) :=
        le_iSup₂ (f := fun (j : ℕ) (_ : HasLeftBranchLen coalg j s) ↦ (j : ENat)) 1 h1
      simpa using hle1

private theorem rightmostBranchLen_succ_eq (coalg : Endofunctor.Coalgebra treeFunctor.{u})
    {s s₂ : coalg.V}
    (hstep : ∀ k : ℕ, HasRightBranchLen coalg (k + 1) s ↔ HasRightBranchLen coalg k s₂) :
    rightmostBranchLen coalg s = rightmostBranchLen coalg s₂ + 1 := by
  unfold rightmostBranchLen
  apply le_antisymm
  · refine iSup₂_le fun k hk ↦ ?_
    cases k with
    | zero => simp
    | succ m =>
      have hm : HasRightBranchLen coalg m s₂ := (hstep m).mp hk
      have hle : (m : ENat) ≤ ⨆ (j : ℕ) (_ : HasRightBranchLen coalg j s₂), (j : ENat) :=
        le_iSup₂ (f := fun (j : ℕ) (_ : HasRightBranchLen coalg j s₂) ↦ (j : ENat)) m hm
      have hadd := add_le_add hle (le_rfl : (1 : ENat) ≤ 1)
      simpa [Nat.cast_add, Nat.cast_one] using hadd
  · rw [ENat.iSup_add]
    refine iSup_le fun m ↦ ?_
    by_cases hm : HasRightBranchLen coalg m s₂
    · simp only [ciSup_pos hm]
      have hsucc : HasRightBranchLen coalg (m + 1) s := (hstep m).mpr hm
      simpa [Nat.cast_add, Nat.cast_one] using
        le_iSup₂ (f := fun (j : ℕ) (_ : HasRightBranchLen coalg j s) ↦ (j : ENat)) (m + 1) hsucc
    · simp only [ciSup_neg hm]
      have h1 : HasRightBranchLen coalg 1 s := (hstep 0).mpr trivial
      have hle1 : ((1 : ℕ) : ENat) ≤
          ⨆ (j : ℕ) (_ : HasRightBranchLen coalg j s), (j : ENat) :=
        le_iSup₂ (f := fun (j : ℕ) (_ : HasRightBranchLen coalg j s) ↦ (j : ENat)) 1 h1
      simpa using hle1

private theorem enat_min_add_right (a b c : ENat) : min a b + c = min (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add h le_rfl)]
  · rw [min_eq_right h, min_eq_right (add_le_add h le_rfl)]

private theorem treeLeftOp_iterate_bot (coalg : Endofunctor.Coalgebra treeFunctor.{u}) :
    ∀ (n : ℕ) (s : coalg.V),
      ((treeLeftOp coalg)^[n] ⊥) s = min (n : ENat) (leftmostBranchLen coalg s) := by
  intro n
  induction n with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [Function.iterate_succ_apply']
    change treeLeft.apply coalg.V (fun _ ↦ (treeLeftOp coalg)^[k] ⊥) (coalg.str s) = _
    rcases hstr : coalg.str s with ⟨s₁, s₂⟩ | s₁ | u
    · have hlen : leftmostBranchLen coalg s = leftmostBranchLen coalg s₁ + 1 :=
        leftmostBranchLen_succ_eq coalg fun m ↦ by simp [HasLeftBranchLen, hstr]
      change ((treeLeftOp coalg)^[k] ⊥) s₁ + 1 = _
      rw [ih s₁, hlen, Nat.cast_add, Nat.cast_one, enat_min_add_right]
    · have hlen : leftmostBranchLen coalg s = leftmostBranchLen coalg s₁ + 1 :=
        leftmostBranchLen_succ_eq coalg fun m ↦ by simp [HasLeftBranchLen, hstr]
      change ((treeLeftOp coalg)^[k] ⊥) s₁ + 1 = _
      rw [ih s₁, hlen, Nat.cast_add, Nat.cast_one, enat_min_add_right]
    · have hlen : leftmostBranchLen coalg s = 0 := by
        unfold leftmostBranchLen
        refine le_antisymm (iSup₂_le fun m hm ↦ ?_) bot_le
        cases m with
        | zero => simp
        | succ m' => simp [HasLeftBranchLen, hstr] at hm
      change (0 : ENat) = _
      simp [hlen]

private theorem treeRightOp_iterate_bot (coalg : Endofunctor.Coalgebra treeFunctor.{u}) :
    ∀ (n : ℕ) (s : coalg.V),
      ((treeRightOp coalg)^[n] ⊥) s = min (n : ENat) (rightmostBranchLen coalg s) := by
  intro n
  induction n with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [Function.iterate_succ_apply']
    change treeRight.apply coalg.V (fun _ ↦ (treeRightOp coalg)^[k] ⊥) (coalg.str s) = _
    rcases hstr : coalg.str s with ⟨s₁, s₂⟩ | s₂ | u
    · have hlen : rightmostBranchLen coalg s = rightmostBranchLen coalg s₂ + 1 :=
        rightmostBranchLen_succ_eq coalg fun m ↦ by simp [HasRightBranchLen, hstr]
      change ((treeRightOp coalg)^[k] ⊥) s₂ + 1 = _
      rw [ih s₂, hlen, Nat.cast_add, Nat.cast_one, enat_min_add_right]
    · have hlen : rightmostBranchLen coalg s = rightmostBranchLen coalg s₂ + 1 :=
        rightmostBranchLen_succ_eq coalg fun m ↦ by simp [HasRightBranchLen, hstr]
      change ((treeRightOp coalg)^[k] ⊥) s₂ + 1 = _
      rw [ih s₂, hlen, Nat.cast_add, Nat.cast_one, enat_min_add_right]
    · have hlen : rightmostBranchLen coalg s = 0 := by
        unfold rightmostBranchLen
        refine le_antisymm (iSup₂_le fun m hm ↦ ?_) bot_le
        cases m with
        | zero => simp
        | succ m' => simp [HasRightBranchLen, hstr] at hm
      change (0 : ENat) = _
      simp [hlen]

/-- Example 2.9 (`main.tex:454-491`): on any pointed `T`-coalgebra `(S, s₀)`,
`⟦φ⟧_S^{ω+1}(s₀) = min(n_ℓ, n_r)`. -/
theorem tree_example_denote_eq_min (coalg : Endofunctor.Coalgebra treeFunctor.{u})
    (s₀ : coalg.V) :
    denoteClosed coalg treeInterp treeExampleFormula_hasType s₀ =
      min (leftmostBranchLen coalg s₀) (rightmostBranchLen coalg s₀) := by
  let S := coalg.V
  let opL := treeLeftOp coalg
  let opR := treeRightOp coalg
  let T : ((S → ENat) →o (S → ENat) →o (S → ENat)) →o
      ((S → ENat) →o (S → ENat) →o (S → ENat)) :=
    { toFun := fun G ↦
        { toFun := fun X ↦
            { toFun := fun Y ↦ (X ⊓ Y) ⊔ G (opL X) (opR Y)
              monotone' := fun Y₁ Y₂ hY ↦
                sup_le_sup (inf_le_inf_left X hY) ((G (opL X)).monotone (opR.monotone hY)) }
          monotone' := fun X₁ X₂ hX Y ↦
            sup_le_sup (inf_le_inf_right Y hX) (G.monotone (opL.monotone hX) (opR Y)) }
      monotone' := fun G₁ G₂ hG X Y ↦ sup_le_sup_left (hG (opL X) (opR Y)) (X ⊓ Y) }
  -- Step 1: characterize `OrderHom.lfp T` unconditionally via Knaster–Tarski.
  have hlfp : ∀ (X Y : S → ENat) (s : S),
      OrderHom.lfp T X Y s = ⨆ n : ℕ, ((opL^[n] X) s ⊓ (opR^[n] Y) s) := by
    let H : (S → ENat) →o (S → ENat) →o (S → ENat) :=
      { toFun := fun X ↦
          { toFun := fun Y s ↦ ⨆ n : ℕ, ((opL^[n] X) s ⊓ (opR^[n] Y) s)
            monotone' := fun Y₁ Y₂ hY s ↦
              iSup_mono fun n ↦ inf_le_inf_left _ (opR.monotone.iterate n hY s) }
        monotone' := fun X₁ X₂ hX Y s ↦
          iSup_mono fun n ↦ inf_le_inf_right _ (opL.monotone.iterate n hX s) }
    have hle : OrderHom.lfp T ≤ H := by
      refine OrderHom.lfp_le T fun X Y s ↦ sup_le ?_ (iSup_le fun n ↦ ?_)
      · exact le_iSup (fun m : ℕ ↦ (opL^[m] X) s ⊓ (opR^[m] Y) s) 0
      · rw [← Function.iterate_succ_apply opL n X, ← Function.iterate_succ_apply opR n Y]
        exact le_iSup (fun m : ℕ ↦ (opL^[m] X) s ⊓ (opR^[m] Y) s) (n + 1)
    have hge : H ≤ OrderHom.lfp T := by
      let G := OrderHom.lfp T
      have hfix : T G ≤ G := (OrderHom.isFixedPt_lfp T).le
      have hiter : ∀ (n : ℕ) (X Y : S → ENat), (opL^[n] X ⊓ opR^[n] Y) ≤ G X Y := by
        intro n
        induction n with
        | zero => intro X Y; exact le_trans le_sup_left (hfix X Y)
        | succ k ih =>
          intro X Y
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          exact le_trans (ih (opL X) (opR Y)) (le_trans le_sup_right (hfix X Y))
      intro X Y s
      exact iSup_le fun n ↦ hiter n X Y s
    intro X Y s
    exact le_antisymm (hle X Y s) (hge X Y s)
  -- Step 2: match `denoteClosed` with `OrderHom.lfp T ⊥ ⊥`.
  have hdenote :
      denoteClosed coalg treeInterp treeExampleFormula_hasType = OrderHom.lfp T ⊥ ⊥ := by
    let τG := Ty.arrow .base (.arrow .base .base)
    have hrecTy : HasType ∅
        (Formula.mu 0 τG <|
          Formula.abs 1 .base <|
            Formula.abs 2 .base <|
              ((Formula.var 1).and (Formula.var 2)).or <|
                ((Formula.var 0).app (Formula.modal false fun _ ↦ Formula.var 1)).app
                  (Formula.modal true fun _ ↦ Formula.var 2) : Formula ℕ Bool (fun _ ↦ 1)) τG := by
      refine HasType.mu (by simp) (HasType.abs (by simp [Ctx.dom_extend])
        (HasType.abs (by simp [Ctx.dom_extend]) ?_))
      refine HasType.or (HasType.and (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))) ?_
      refine HasType.app (τ₁ := .base)
        (HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp [τG]))
          (HasType.modal fun _ ↦ HasType.var_of_eq (by simp)))
        (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
    have hbot : HasType ∅ (Formula.bot : Formula ℕ Bool (fun _ ↦ 1)) .base := HasType.bot ∅
    have hrecEq : denoteClosed coalg treeInterp hrecTy = OrderHom.lfp T := by
      have hbodyG : HasType ((∅ : Ctx ℕ).extend 0 τG)
          (Formula.abs 1 .base <|
            Formula.abs 2 .base <|
              ((Formula.var 1).and (Formula.var 2)).or <|
                ((Formula.var 0).app (Formula.modal false fun _ ↦ Formula.var 1)).app
                  (Formula.modal true fun _ ↦ Formula.var 2) : Formula ℕ Bool (fun _ ↦ 1)) τG := by
        refine HasType.abs (by simp [Ctx.dom_extend]) (HasType.abs (by simp [Ctx.dom_extend]) ?_)
        refine HasType.or (HasType.and (HasType.var_of_eq (by simp))
          (HasType.var_of_eq (by simp))) ?_
        refine HasType.app (τ₁ := .base)
          (HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp [τG]))
            (HasType.modal fun _ ↦ HasType.var_of_eq (by simp)))
          (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
      rw [denoteClosed_eq]
      rw [denote_mu coalg treeInterp (by simp) hbodyG hrecTy Env.empty]
      congr 1
      ext G X Y s
      rw [denote_abs coalg treeInterp (by simp) hbodyG (HasType.abs (by simp) hbodyG)]
      have hbodyX : HasType (((∅ : Ctx ℕ).extend 0 τG).extend 1 .base)
          (Formula.abs 2 .base <|
            ((Formula.var 1).and (Formula.var 2)).or <|
              ((Formula.var 0).app (Formula.modal false fun _ ↦ Formula.var 1)).app
                (Formula.modal true fun _ ↦ Formula.var 2) : Formula ℕ Bool (fun _ ↦ 1))
          (.arrow .base .base) := by
        refine HasType.abs (by simp [Ctx.dom_extend]) ?_
        refine HasType.or (HasType.and (HasType.var_of_eq (by simp))
          (HasType.var_of_eq (by simp))) ?_
        refine HasType.app (τ₁ := .base)
          (HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp [τG]))
            (HasType.modal fun _ ↦ HasType.var_of_eq (by simp)))
          (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
      rw [denote_abs coalg treeInterp (by simp [Ctx.dom_extend]) hbodyX hbodyG]
      have hbodyY : HasType ((((∅ : Ctx ℕ).extend 0 τG).extend 1 .base).extend 2 .base)
          (((Formula.var 1).and (Formula.var 2)).or <|
            ((Formula.var 0).app (Formula.modal false fun _ ↦ Formula.var 1)).app
              (Formula.modal true fun _ ↦ Formula.var 2) : Formula ℕ Bool (fun _ ↦ 1)) .base :=
        HasType.or (HasType.and (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp)))
          (HasType.app (τ₁ := .base)
            (HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp [τG]))
              (HasType.modal fun _ ↦ HasType.var_of_eq (by simp)))
            (HasType.modal fun _ ↦ HasType.var_of_eq (by simp)))
      rw [denote_abs coalg treeInterp (by simp [Ctx.dom_extend]) hbodyY hbodyX]
      let Γ₃ := (((∅ : Ctx ℕ).extend 0 τG).extend 1 .base).extend 2 .base
      have hXty : HasType Γ₃ (Formula.var 1 : Formula ℕ Bool (fun _ ↦ 1)) .base :=
        HasType.var_of_eq (by simp [Γ₃])
      have hYty : HasType Γ₃ (Formula.var 2 : Formula ℕ Bool (fun _ ↦ 1)) .base :=
        HasType.var_of_eq (by simp [Γ₃])
      have hGty : HasType Γ₃ (Formula.var 0 : Formula ℕ Bool (fun _ ↦ 1)) τG :=
        HasType.var_of_eq (by simp [Γ₃])
      have hLty : HasType Γ₃
          (Formula.modal false fun _ ↦ Formula.var 1 : Formula ℕ Bool (fun _ ↦ 1))
          .base := HasType.modal fun _ ↦ hXty
      have hRty : HasType Γ₃ (Formula.modal true fun _ ↦ Formula.var 2 : Formula ℕ Bool (fun _ ↦ 1))
          .base := HasType.modal fun _ ↦ hYty
      have hXY : HasType Γ₃ ((Formula.var 1).and (Formula.var 2) : Formula ℕ Bool (fun _ ↦ 1))
          .base := HasType.and hXty hYty
      have hGL : HasType Γ₃
          ((Formula.var 0).app (Formula.modal false fun _ ↦ Formula.var 1) :
            Formula ℕ Bool (fun _ ↦ 1)) (.arrow .base .base) := HasType.app hGty hLty
      have hGLR : HasType Γ₃
          (((Formula.var 0).app (Formula.modal false fun _ ↦ Formula.var 1)).app
            (Formula.modal true fun _ ↦ Formula.var 2) : Formula ℕ Bool (fun _ ↦ 1)) .base :=
        HasType.app hGL hRty
      rw [denote_or coalg treeInterp hXY hGLR hbodyY]
      change denote coalg treeInterp hXY _ s ⊔ denote coalg treeInterp hGLR _ s = _
      rw [denote_and coalg treeInterp hXty hYty hXY,
        denote_var coalg treeInterp (by simp [Γ₃]) hXty,
        denote_var coalg treeInterp (by simp [Γ₃]) hYty,
        Env.update_of_ne _ (by decide), Env.update_self, Env.update_self,
        denote_app coalg treeInterp hGL hRty hGLR,
        denote_app coalg treeInterp hGty hLty hGL,
        denote_var coalg treeInterp (by simp [Γ₃]) hGty,
        Env.update_of_ne _ (by decide), Env.update_of_ne _ (by decide), Env.update_self]
      have hL_eq : denote coalg treeInterp hLty
          (((Env.empty.update 0 τG G).update 1 .base X).update 2 .base Y) = opL X := by
        funext s'
        rw [denote_modal coalg treeInterp (fun _ ↦ hXty) hLty]
        change treeLeft.apply S (fun _ ↦ denote coalg treeInterp hXty _) (coalg.str s') =
          treeLeft.apply S (fun _ ↦ X) (coalg.str s')
        congr 1; funext _ s''
        rw [denote_var coalg treeInterp (by simp [Γ₃]) hXty,
          Env.update_of_ne _ (by decide), Env.update_self]
      have hR_eq : denote coalg treeInterp hRty
          (((Env.empty.update 0 τG G).update 1 .base X).update 2 .base Y) = opR Y := by
        funext s'
        rw [denote_modal coalg treeInterp (fun _ ↦ hYty) hRty]
        change treeRight.apply S (fun _ ↦ denote coalg treeInterp hYty _) (coalg.str s') =
          treeRight.apply S (fun _ ↦ Y) (coalg.str s')
        congr 1; funext _ s''
        rw [denote_var coalg treeInterp (by simp [Γ₃]) hYty, Env.update_self]
      rw [hL_eq, hR_eq]
      rfl
    rw [denoteClosed_eq]
    refine (denote_app coalg treeInterp (HasType.app hrecTy hbot) hbot
      treeExampleFormula_hasType Env.empty).trans ?_
    rw [denote_app coalg treeInterp hrecTy hbot (HasType.app hrecTy hbot) Env.empty,
      denote_bot coalg treeInterp hbot Env.empty]
    change (denoteClosed coalg treeInterp hrecTy) ⊥ ⊥ = OrderHom.lfp T ⊥ ⊥
    rw [hrecEq]
  -- Step 3: combine Steps 1–2 with `treeLeftOp_iterate_bot` and `treeRightOp_iterate_bot`.
  rw [hdenote, hlfp ⊥ ⊥ s₀]
  dsimp only [opL, opR]
  simp_rw [treeLeftOp_iterate_bot coalg, treeRightOp_iterate_bot coalg]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    exact le_min (le_trans (min_le_left _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
  · cases hmin : min (leftmostBranchLen coalg s₀) (rightmostBranchLen coalg s₀) with
    | top =>
      rw [← ENat.iSup_natCast]
      refine iSup_le fun n ↦ ?_
      have hl : (n : ENat) ≤ leftmostBranchLen coalg s₀ :=
        le_trans (le_top) (le_trans (le_of_eq hmin.symm) (min_le_left _ _))
      have hr : (n : ENat) ≤ rightmostBranchLen coalg s₀ :=
        le_trans (le_top) (le_trans (le_of_eq hmin.symm) (min_le_right _ _))
      have hterm : (n : ENat) =
          min (n : ENat) (leftmostBranchLen coalg s₀) ⊓
            min (n : ENat) (rightmostBranchLen coalg s₀) := by
        rw [min_eq_left hl, min_eq_left hr, inf_idem]
      rw [hterm]
      exact le_iSup (fun m : ℕ ↦
        min (m : ENat) (leftmostBranchLen coalg s₀) ⊓
          min (m : ENat) (rightmostBranchLen coalg s₀)) n
    | coe k =>
      have hl : (k : ENat) ≤ leftmostBranchLen coalg s₀ :=
        hmin ▸ min_le_left _ _
      have hr : (k : ENat) ≤ rightmostBranchLen coalg s₀ :=
        hmin ▸ min_le_right _ _
      have hterm : (k : ENat) =
          min (k : ENat) (leftmostBranchLen coalg s₀) ⊓
            min (k : ENat) (rightmostBranchLen coalg s₀) := by
        rw [min_eq_left hl, min_eq_left hr, inf_idem]
      rw [hterm]
      exact le_iSup (fun m : ℕ ↦
        min (m : ENat) (leftmostBranchLen coalg s₀) ⊓
          min (m : ENat) (rightmostBranchLen coalg s₀)) k

end Papers.arxiv_2607_19160
