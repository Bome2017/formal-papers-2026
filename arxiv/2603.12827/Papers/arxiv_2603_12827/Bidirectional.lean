module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunsong Yang, Simon Guilloud, Viktor
   Kunčak, "Are Dependent Types in Set Theory Feasible?", arXiv:2603.12827,
   https://arxiv.org/abs/2603.12827. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.ZFC.Basic
public import Papers.arxiv_2603_12827.DependentProduct
public import Papers.arxiv_2603_12827.Universes

import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Bidirectional Proof Generation and Polymorphic Composition Example

Formalizes Section 4 (`Proof Generation`, `main.tex:275-311`) and Section 5
(`Example: Polymorphic Composition`, `main.tex:312-345`) of
*Are Dependent Types in Set Theory Feasible?* (`arXiv:2603.12827`).

## Main definitions

* `Papers.arxiv_2603_12827.BTerm`: De Bruijn term language with variables, constants,
  `universeOf`, `universeJoin`, abstractions, applications, and dependent products.
* `Papers.arxiv_2603_12827.BCtx`, `Papers.arxiv_2603_12827.EnvSat`: Typing, subtyping, and
  universe contexts and their semantic satisfaction in `ZFSet`.
* `Papers.arxiv_2603_12827.BIsUniv`, `Papers.arxiv_2603_12827.BCheck`,
  `Papers.arxiv_2603_12827.BInfer`, `Papers.arxiv_2603_12827.BSub`: Bidirectional checking,
  inference, and subtyping judgments modeling the three mutually recursive modes of
  `Typecheck.prove` (`main.tex:279-299`).
* `Papers.arxiv_2603_12827.polyComp` and `Papers.arxiv_2603_12827.polyId`: Polymorphic
  composition and identity terms at universe level `U` (`main.tex:326-331`).

## Main results

* `Papers.arxiv_2603_12827.bidirectional_sound`: Soundness of the bidirectional type-checking
  system into set-theoretic membership and subset judgments in `ZFSet`.
* `Papers.arxiv_2603_12827.polyComp_mem_pi` and `Papers.arxiv_2603_12827.polyId_mem_pi`:
  Typing of polymorphic `comp` and `Id`.
* `Papers.arxiv_2603_12827.function_id_comp`: Section 5 main example (`main.tex:333-335`)
  stating `comp(A, B, B, Id(B), f) ∈ A → B`, together with `function_id_comp_eq` showing
  `comp(A, B, B, Id(B), f) = f`.
* `Papers.arxiv_2603_12827.compIdDerivation`: End-to-end derivation of the Section 5 example
  inside the bidirectional checker `BCheck`.
* `Papers.arxiv_2603_12827.function_id_comp_of_tower` and
  `Papers.arxiv_2603_12827.function_id_comp_tower_nonvacuity`: Unconditional finite-tower
  companion and concrete non-degenerate 6-universe witness in `ZFSet.{5}` under standard Lean
  axioms.
-/

public section

namespace Papers.arxiv_2603_12827

universe u v

open ZFSet

/-! ### Section 4: Bidirectional type-checking calculus and soundness -/

/-- De Bruijn term language for the bidirectional type-checking procedure (`main.tex:279-299`),
parameterized by a type `Const` of base constants. -/
inductive BTerm (Const : Type*) where
  /-- De Bruijn index `n`. -/
  | var (n : ℕ)
  /-- Base constant symbol `c`. -/
  | const (c : Const)
  /-- Universe operator `universeOf(e)`. -/
  | univOf (e : BTerm Const)
  /-- Universe join `U₁ ⊔ U₂`. -/
  | univJoin (u₁ u₂ : BTerm Const)
  /-- Dependent abstraction `λ : dom. body`. -/
  | lam (dom body : BTerm Const)
  /-- Function application `app(fn)(arg)`. -/
  | app (fn arg : BTerm Const)
  /-- Dependent product `Π : dom. cod`. -/
  | pi (dom cod : BTerm Const)

namespace BTerm

variable {Const : Type*}

/-- Non-dependent arrow `A → B` as a `BTerm` with shifted codomain. -/
def shift (c : ℕ) : BTerm Const → BTerm Const
  | .var n => if n < c then .var n else .var (n + 1)
  | .const k => .const k
  | .univOf e => .univOf (shift c e)
  | .univJoin u₁ u₂ => .univJoin (shift c u₁) (shift c u₂)
  | .lam dom body => .lam (shift c dom) (shift (c + 1) body)
  | .app fn arg => .app (shift c fn) (shift c arg)
  | .pi dom cod => .pi (shift c dom) (shift (c + 1) cod)

/-- Capture-avoiding substitution replacing de Bruijn index `k` by `s` and lowering indices
above `k` by `1`. -/
def subst (k : ℕ) (s : BTerm Const) : BTerm Const → BTerm Const
  | .var n =>
      if n < k then .var n
      else if n = k then s
      else .var (n - 1)
  | .const c => .const c
  | .univOf e => .univOf (subst k s e)
  | .univJoin u₁ u₂ => .univJoin (subst k s u₁) (subst k s u₂)
  | .lam dom body => .lam (subst k s dom) (subst (k + 1) (shift 0 s) body)
  | .app fn arg => .app (subst k s fn) (subst k s arg)
  | .pi dom cod => .pi (subst k s dom) (subst (k + 1) (shift 0 s) cod)

/-- Non-dependent arrow `A → B` with `B` shifted under the binder. -/
def arrowTerm (dom cod : BTerm Const) : BTerm Const :=
  .pi dom (shift 0 cod)

/-- Iterated `universeOf` applied `n` times to `e`. -/
def univOfIter : ℕ → BTerm Const → BTerm Const
  | 0, e => e
  | n + 1, e => .univOf (univOfIter n e)

/-- Insert value `v` at de Bruijn index `c` into valuation `ρ`. -/
def insertEnv (c : ℕ) (v : ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) : ℕ → ZFSet.{u} :=
  fun n ↦ if n < c then ρ n else if n = c then v else ρ (n - 1)

/-- Push a new bound variable value `v` at index `0` onto valuation `ρ`. -/
def extEnv (v : ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) : ℕ → ZFSet.{u} :=
  insertEnv 0 v ρ

/-- Semantic evaluation of `BTerm` into `ZFSet.{u}`. -/
noncomputable def eval (ρ : ℕ → ZFSet.{u}) (σ : Const → ZFSet.{u}) : BTerm Const → ZFSet.{u}
  | .var n => ρ n
  | .const c => σ c
  | .univOf e => universeOf (eval ρ σ e)
  | .univJoin u₁ u₂ => universeJoin (eval ρ σ u₁) (eval ρ σ u₂)
  | .lam dom body => abs (eval ρ σ dom) (fun v ↦ eval (extEnv v ρ) σ body)
  | .app fn arg => Papers.arxiv_2603_12827.app (eval ρ σ fn) (eval ρ σ arg)
  | .pi dom cod => Papers.arxiv_2603_12827.pi (eval ρ σ dom) (fun v ↦ eval (extEnv v ρ) σ cod)

private theorem extEnv_insertEnv (c : ℕ) (w v : ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    extEnv w (insertEnv c v ρ) = insertEnv (c + 1) v (extEnv w ρ) := by
  funext n
  cases n with
  | zero =>
    simp only [extEnv, insertEnv, Nat.zero_lt_succ, ↓reduceIte, lt_self_iff_false]
  | succ k =>
    simp only [extEnv, insertEnv, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero,
      Nat.add_sub_cancel, Nat.succ_lt_succ_iff, Nat.succ.injEq]
    split_ifs <;> first | rfl | omega

/-- Shifting a term by `1` above cutoff `c` commutes with inserting a value at index `c`. -/
theorem eval_shift (t : BTerm Const) (c : ℕ) (v : ZFSet.{u})
    (ρ : ℕ → ZFSet.{u}) (σ : Const → ZFSet.{u}) :
    eval (insertEnv c v ρ) σ (shift c t) = eval ρ σ t := by
  induction t generalizing c ρ with
  | var n =>
    simp only [shift]
    split_ifs with h1
    · simp only [eval, insertEnv, h1, ↓reduceIte]
    · have h2 : ¬ n + 1 < c := by omega
      have h3 : n + 1 ≠ c := by omega
      simp only [eval, insertEnv, h2, h3, ↓reduceIte, Nat.add_sub_cancel]
  | const k => rfl
  | univOf e ih => simp only [shift, eval, ih]
  | univJoin u₁ u₂ ih₁ ih₂ => simp only [shift, eval, ih₁, ih₂]
  | lam dom body ihd ihb =>
    simp only [shift, eval]
    rw [ihd]
    refine abs_congr fun w _ ↦ ?_
    rw [extEnv_insertEnv, ihb]
  | app fn arg ihf iha => simp only [shift, eval, ihf, iha]
  | pi dom cod ihd ihc =>
    simp only [shift, eval]
    rw [ihd]
    refine pi_congr fun w _ ↦ ?_
    rw [extEnv_insertEnv, ihc]

/-- Semantic substitution lemma: evaluating `subst k s t` equals evaluating `t` with `eval s`
inserted at de Bruijn index `k`. -/
theorem eval_subst (t : BTerm Const) (k : ℕ) (s : BTerm Const)
    (ρ : ℕ → ZFSet.{u}) (σ : Const → ZFSet.{u}) :
    eval ρ σ (subst k s t) = eval (insertEnv k (eval ρ σ s) ρ) σ t := by
  induction t generalizing k s ρ with
  | var n =>
    simp only [subst]
    split_ifs with h1 h2
    · simp only [eval, insertEnv, h1, ↓reduceIte]
    · simp only [eval, insertEnv, h2, lt_self_iff_false, ↓reduceIte]
    · simp only [eval, insertEnv, h1, h2, ↓reduceIte]
  | const c => rfl
  | univOf e ih => simp only [subst, eval, ih]
  | univJoin u₁ u₂ ih₁ ih₂ => simp only [subst, eval, ih₁, ih₂]
  | lam dom body ihd ihb =>
    simp only [subst, eval]
    rw [ihd]
    refine abs_congr fun w _ ↦ ?_
    have hs : eval (extEnv w ρ) σ (shift 0 s) = eval ρ σ s := eval_shift s 0 w ρ σ
    rw [ihb, hs, extEnv_insertEnv]
  | app fn arg ihf iha => simp only [subst, eval, ihf, iha]
  | pi dom cod ihd ihc =>
    simp only [subst, eval]
    rw [ihd]
    refine pi_congr fun w _ ↦ ?_
    have hs : eval (extEnv w ρ) σ (shift 0 s) = eval ρ σ s := eval_shift s 0 w ρ σ
    rw [ihc, hs, extEnv_insertEnv]

/-- Evaluating `arrowTerm A B` yields the non-dependent function space `arrow (eval A) (eval B)`. -/
theorem eval_arrowTerm (ρ : ℕ → ZFSet.{u}) (σ : Const → ZFSet.{u}) (A B : BTerm Const) :
    eval ρ σ (arrowTerm A B) = arrow (eval ρ σ A) (eval ρ σ B) := by
  rw [← pi_const]
  simp only [arrowTerm, eval]
  refine pi_congr fun w _ ↦ ?_
  exact eval_shift B 0 w ρ σ

/-- Evaluating `univOfIter n e` equals `universeOf^[n] (eval e)`. -/
theorem eval_univOfIter (ρ : ℕ → ZFSet.{u}) (σ : Const → ZFSet.{u}) (n : ℕ) (e : BTerm Const) :
    eval ρ σ (univOfIter n e) = universeOf^[n] (eval ρ σ e) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [univOfIter, eval, Function.iterate_succ_apply', ih]

end BTerm

/-- Context for bidirectional type checking (`main.tex:279-299`), storing typing assumptions
`(e, T)`, subtyping assumptions `(A, B)`, and universe assumptions `U`. -/
structure BCtx (Const : Type*) where
  /-- Typing assumptions `e ∈ T`. -/
  types : List (BTerm Const × BTerm Const)
  /-- Subtyping assumptions `A ⊆ B`. -/
  subs : List (BTerm Const × BTerm Const)
  /-- Universe assumptions `IsUniverse U`. -/
  univs : List (BTerm Const)

namespace BCtx

variable {Const : Type*}

/-- Extend context `Γ` with a new bound variable `var 0` of type `dom`, shifting all existing
assumptions by `1`. -/
def extend (Γ : BCtx Const) (dom : BTerm Const) : BCtx Const where
  types := (.var 0, BTerm.shift 0 dom) ::
    Γ.types.map (fun p ↦ (BTerm.shift 0 p.1, BTerm.shift 0 p.2))
  subs := Γ.subs.map (fun p ↦ (BTerm.shift 0 p.1, BTerm.shift 0 p.2))
  univs := Γ.univs.map (BTerm.shift 0)

end BCtx

/-- Semantic satisfaction of a context `Γ` under valuation `ρ` and constant map `σ`. -/
def EnvSat {Const : Type*} (ρ : ℕ → ZFSet.{u}) (σ : Const → ZFSet.{u}) (Γ : BCtx Const) : Prop :=
  (∀ p ∈ Γ.types, BTerm.eval ρ σ p.1 ∈ BTerm.eval ρ σ p.2) ∧
  (∀ p ∈ Γ.subs, BTerm.eval ρ σ p.1 ⊆ BTerm.eval ρ σ p.2) ∧
  (∀ U ∈ Γ.univs, IsUniverse (BTerm.eval ρ σ U))

/-- Extending a satisfied context `Γ` with a value `v ∈ eval dom` satisfies `Γ.extend dom`. -/
theorem EnvSat.extend {Const : Type*} {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}}
    {Γ : BCtx Const} {dom : BTerm Const} {v : ZFSet.{u}}
    (hΓ : EnvSat ρ σ Γ) (hv : v ∈ BTerm.eval ρ σ dom) :
    EnvSat (BTerm.extEnv v ρ) σ (Γ.extend dom) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [BCtx.extend, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · simpa only [BTerm.eval, BTerm.extEnv, BTerm.insertEnv, lt_self_iff_false, ↓reduceIte,
        BTerm.eval_shift] using hv
    · simp only [BTerm.extEnv, BTerm.eval_shift]
      exact hΓ.1 q hq
  · intro p hp
    simp only [BCtx.extend, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [BTerm.extEnv, BTerm.eval_shift]
    exact hΓ.2.1 q hq
  · intro U hU
    simp only [BCtx.extend, List.mem_map] at hU
    obtain ⟨U₀, hU₀, rfl⟩ := hU
    simp only [BTerm.extEnv, BTerm.eval_shift]
    exact hΓ.2.2 U₀ hU₀

/-- Judgment asserting that `U` syntactically denotes a universe in context `Γ`. -/
inductive BIsUniv {Const : Type*} : BCtx Const → BTerm Const → Prop where
  /-- Universe assumption from the context. -/
  | ctx {Γ U} : U ∈ Γ.univs → BIsUniv Γ U
  /-- `universeOf(e)` is always a universe (under Tarski's axiom). -/
  | univOf {Γ e} : BIsUniv Γ (.univOf e)
  /-- Join `U₁ ⊔ U₂` of two universes is a universe. -/
  | univJoin {Γ U₁ U₂} : BIsUniv Γ U₁ → BIsUniv Γ U₂ → BIsUniv Γ (.univJoin U₁ U₂)

mutual

/-- Check mode (`main.tex:281-284`): verify that term `e` has expected type `T`. -/
inductive BCheck {Const : Type v} : BCtx Const → BTerm Const → BTerm Const → Prop where
  /-- Checking an abstraction against a dependent product with matching domain (`T_abs`). -/
  | lam {Γ dom body cod} :
      BCheck (Γ.extend dom) body cod →
      BCheck Γ (.lam dom body) (.pi dom cod)
  /-- Fallback: infer a type `Tinf` and verify subtyping `Tinf ⊆ Texp`. -/
  | sub {Γ e Tinf Texp} :
      BInfer Γ e Tinf →
      BSub Γ Tinf Texp →
      BCheck Γ e Texp

/-- Infer mode (`main.tex:286-294`): synthesize a type `T` for term `e`. -/
inductive BInfer {Const : Type v} : BCtx Const → BTerm Const → BTerm Const → Prop where
  /-- Application: infer `Π(dom).cod` for `fn`, check `arg : dom`, conclude `cod[arg/0]`
  (`T_app`). -/
  | app {Γ fn arg dom cod} :
      BInfer Γ fn (.pi dom cod) →
      BCheck Γ arg dom →
      BInfer Γ (.app fn arg) (BTerm.subst 0 arg cod)
  /-- Abstraction: infer body type in extended context and conclude via `T_abs`. -/
  | lam {Γ dom body cod} :
      BInfer (Γ.extend dom) body cod →
      BInfer Γ (.lam dom body) (.pi dom cod)
  /-- Dependent product: infer universes `U₁, U₂` for domain and codomain and apply `T_form`. -/
  | pi {Γ dom cod U₁ U₂} :
      BInfer Γ dom U₁ →
      BIsUniv Γ U₁ →
      BInfer (Γ.extend dom) cod (BTerm.shift 0 U₂) →
      BIsUniv Γ U₂ →
      BInfer Γ (.pi dom cod) (.univJoin U₁ U₂)
  /-- Context lookup: use a typing assumption `(e, T) ∈ Γ.types`. -/
  | ctx {Γ e T} :
      (e, T) ∈ Γ.types →
      BInfer Γ e T
  /-- Last resort (`main.tex:294`): infer `universeOf(e)` (`T_sort`). -/
  | univOf {Γ e} :
      BInfer Γ e (.univOf e)

/-- Subset mode (`main.tex:296-298`): construct a subtyping judgment `T₁ ⊆ T₂`. -/
inductive BSub {Const : Type v} : BCtx Const → BTerm Const → BTerm Const → Prop where
  /-- Reflexivity `T ⊆ T`. -/
  | refl {Γ T} : BSub Γ T T
  /-- Transitivity of subtyping. -/
  | trans {Γ T₁ T₂ T₃} : BSub Γ T₁ T₂ → BSub Γ T₂ T₃ → BSub Γ T₁ T₃
  /-- Subtyping assumption from the context. -/
  | ctx {Γ T₁ T₂} : (T₁, T₂) ∈ Γ.subs → BSub Γ T₁ T₂
  /-- Cumulativity `U ⊆ universeOf(U)`. -/
  | cumul {Γ U} : BSub Γ U (.univOf U)
  /-- Covariance of dependent product codomains (`lem:pi-subtyping`). -/
  | pi {Γ dom cod₁ cod₂} :
      BSub (Γ.extend dom) cod₁ cod₂ →
      BSub Γ (.pi dom cod₁) (.pi dom cod₂)

end

/-- Soundness of `BIsUniv`: every syntactically recognized universe evaluates to a universe. -/
theorem BIsUniv.sound {Const : Type*} (hT : TarskiAxiom.{u})
    {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}} {Γ : BCtx Const} {U : BTerm Const}
    (hΓ : EnvSat ρ σ Γ) (hU : BIsUniv Γ U) : IsUniverse (BTerm.eval ρ σ U) := by
  induction hU with
  | ctx h => exact hΓ.2.2 _ h
  | univOf => exact isUniverse_universeOf hT _
  | univJoin _ _ ih₁ ih₂ => exact ih₁.join ih₂

mutual

private theorem bCheck_sound_aux {Const : Type v} (hT : TarskiAxiom.{u})
    {Γ : BCtx Const} {e T : BTerm Const} :
    BCheck Γ e T →
      ∀ {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}},
        EnvSat ρ σ Γ → BTerm.eval ρ σ e ∈ BTerm.eval ρ σ T
  | .lam h => fun hΓ ↦ tAbs fun _ hv ↦ bCheck_sound_aux hT h (hΓ.extend hv)
  | .sub h₁ h₂ => fun hΓ ↦ bSub_sound_aux hT h₂ hΓ (bInfer_sound_aux hT h₁ hΓ)

private theorem bInfer_sound_aux {Const : Type v} (hT : TarskiAxiom.{u})
    {Γ : BCtx Const} {e T : BTerm Const} :
    BInfer Γ e T →
      ∀ {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}},
        EnvSat ρ σ Γ → BTerm.eval ρ σ e ∈ BTerm.eval ρ σ T
  | .app hf ha => fun hΓ ↦ by
      rw [BTerm.eval_subst]
      exact tApp (bInfer_sound_aux hT hf hΓ) (bCheck_sound_aux hT ha hΓ)
  | .lam h => fun hΓ ↦ tAbs fun _ hv ↦ bInfer_sound_aux hT h (hΓ.extend hv)
  | .pi hd hU₁ hc hU₂ => fun hΓ ↦ by
      have h1 := hU₁.sound hT hΓ
      have h2 := hU₂.sound hT hΓ
      refine (tForm_pi h1 h2).2 _ _ (bInfer_sound_aux hT hd hΓ) fun _ hv ↦ ?_
      have hcv := bInfer_sound_aux hT hc (hΓ.extend hv)
      simpa only [BTerm.extEnv, BTerm.eval_shift] using hcv
  | .ctx h => fun hΓ ↦ hΓ.1 _ h
  | .univOf => fun _ ↦ mem_universeOf hT _

private theorem bSub_sound_aux {Const : Type v} (hT : TarskiAxiom.{u})
    {Γ : BCtx Const} {T₁ T₂ : BTerm Const} :
    BSub Γ T₁ T₂ →
      ∀ {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}},
        EnvSat ρ σ Γ → BTerm.eval ρ σ T₁ ⊆ BTerm.eval ρ σ T₂
  | .refl => fun _ _ hx ↦ hx
  | .trans h₁ h₂ => fun hΓ ↦ (bSub_sound_aux hT h₁ hΓ).trans (bSub_sound_aux hT h₂ hΓ)
  | .ctx h => fun hΓ ↦ hΓ.2.1 _ h
  | .cumul => fun _ ↦ subset_universeOf hT _
  | .pi h => fun hΓ ↦ pi_subtyping rfl fun _ hv ↦ bSub_sound_aux hT h (hΓ.extend hv)

end

/-- Soundness of the bidirectional proof-generation calculus (`main.tex:279-299`) under
Tarski's axiom: `BCheck` and `BInfer` yield set membership, and `BSub` yields set inclusion. -/
theorem bidirectional_sound {Const : Type v} (hT : TarskiAxiom.{u}) :
    (∀ {Γ : BCtx Const} {e T : BTerm Const}, BCheck Γ e T →
      ∀ {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}},
        EnvSat ρ σ Γ → BTerm.eval ρ σ e ∈ BTerm.eval ρ σ T) ∧
    (∀ {Γ : BCtx Const} {e T : BTerm Const}, BInfer Γ e T →
      ∀ {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}},
        EnvSat ρ σ Γ → BTerm.eval ρ σ e ∈ BTerm.eval ρ σ T) ∧
    (∀ {Γ : BCtx Const} {T₁ T₂ : BTerm Const}, BSub Γ T₁ T₂ →
      ∀ {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}},
        EnvSat ρ σ Γ → BTerm.eval ρ σ T₁ ⊆ BTerm.eval ρ σ T₂) :=
  ⟨fun h ↦ bCheck_sound_aux hT h, fun h ↦ bInfer_sound_aux hT h, fun h ↦ bSub_sound_aux hT h⟩

/-- Check-mode soundness corollary. -/
theorem BCheck.sound {Const : Type*} (hT : TarskiAxiom.{u})
    {Γ : BCtx Const} {e T : BTerm Const} (h : BCheck Γ e T)
    {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}} (hΓ : EnvSat ρ σ Γ) :
    BTerm.eval ρ σ e ∈ BTerm.eval ρ σ T :=
  (bidirectional_sound hT).1 h hΓ

/-- Infer-mode soundness corollary. -/
theorem BInfer.sound {Const : Type*} (hT : TarskiAxiom.{u})
    {Γ : BCtx Const} {e T : BTerm Const} (h : BInfer Γ e T)
    {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}} (hΓ : EnvSat ρ σ Γ) :
    BTerm.eval ρ σ e ∈ BTerm.eval ρ σ T :=
  (bidirectional_sound hT).2.1 h hΓ

/-- Subset-mode soundness corollary. -/
theorem BSub.sound {Const : Type*} (hT : TarskiAxiom.{u})
    {Γ : BCtx Const} {T₁ T₂ : BTerm Const} (h : BSub Γ T₁ T₂)
    {ρ : ℕ → ZFSet.{u}} {σ : Const → ZFSet.{u}} (hΓ : EnvSat ρ σ Γ) :
    BTerm.eval ρ σ T₁ ⊆ BTerm.eval ρ σ T₂ :=
  (bidirectional_sound hT).2.2 h hΓ

/-- Helper derivation: `BSub Γ U (univOfIter n U)` for all `n : ℕ`. -/
theorem BSub.cumulIter {Const : Type*} {Γ : BCtx Const} (U : BTerm Const) :
    ∀ n : ℕ, BSub Γ U (BTerm.univOfIter n U)
  | 0 => .refl
  | n + 1 => .trans (cumulIter U n) .cumul

/-! ### Section 5: Example: Polymorphic Composition -/

/-- Polymorphic function composition at universe level `U` (`main.tex:326-328`):
`comp := λ(A B D : U). λ(g : B → D). λ(f : A → B). λ(a : A). g (f a)`. -/
noncomputable def polyComp (U : ZFSet.{u}) : ZFSet.{u} :=
  abs U fun A ↦ abs U fun B ↦ abs U fun D ↦
    abs (arrow B D) fun g ↦ abs (arrow A B) fun f ↦ abs A fun a ↦ app g (app f a)

/-- Polymorphic identity at universe level `U` (`main.tex:330-331`):
`Id := λ(X : U). λ(x : X). x`. -/
noncomputable def polyId (U : ZFSet.{u}) : ZFSet.{u} :=
  abs U fun X ↦ abs X fun x ↦ x

/-- Typing of `polyId`: `polyId U ∈ Π(X : U). X → X` (`main.tex:330-331`). -/
theorem polyId_mem_pi (U : ZFSet.{u}) :
    polyId U ∈ pi U fun X ↦ arrow X X :=
  tAbs fun _ _ ↦ tAbs_arrow fun _ hx ↦ hx

/-- Typing of `polyComp`:
`polyComp U ∈ Π(A B D : U). (B → D) → (A → B) → A → D` (`main.tex:326-328`). -/
theorem polyComp_mem_pi (U : ZFSet.{u}) :
    polyComp U ∈ pi U fun A ↦ pi U fun B ↦ pi U fun D ↦
      arrow (arrow B D) (arrow (arrow A B) (arrow A D)) :=
  tAbs fun _ _ ↦ tAbs fun _ _ ↦ tAbs fun _ _ ↦
    tAbs_arrow fun _ hg ↦ tAbs_arrow fun _ hf ↦ tAbs_arrow fun _ ha ↦
      tApp_arrow hg (tApp_arrow hf ha)

/-- Base constants for the Section 5 polymorphic composition example (`main.tex:322-335`). -/
inductive PolyCompConst where
  /-- Base universe `Typ`. -/
  | typ
  /-- Domain type `A`. -/
  | A
  /-- Codomain type `B`. -/
  | B
  /-- Function `f : A → B`. -/
  | f

/-- Syntactic `BTerm` encoding of `Id` at `Typ₅ = universeOf^5(Typ)`. -/
def polyIdTerm : BTerm PolyCompConst :=
  .lam (BTerm.univOfIter 5 (.const .typ)) (.lam (.var 0) (.var 0))

/-- Syntactic `BTerm` encoding of `comp` at `Typ₅ = universeOf^5(Typ)`. -/
def polyCompTerm : BTerm PolyCompConst :=
  let typ5 : BTerm PolyCompConst := BTerm.univOfIter 5 (.const .typ)
  .lam typ5 <| .lam typ5 <| .lam typ5 <|
    .lam (BTerm.arrowTerm (.var 1) (.var 0)) <|
    .lam (BTerm.arrowTerm (.var 3) (.var 2)) <|
    .lam (.var 4) <|
    .app (.var 2) (.app (.var 1) (.var 0))

/-- Context for the Section 5 example (`main.tex:333-334`):
`isUniverse(Typ), A ∈ Typ, B ∈ Typ₃, f ∈ A → B`. -/
def polyCompCtx : BCtx PolyCompConst where
  types := [
    (.const .A, .const .typ),
    (.const .B, BTerm.univOfIter 3 (.const .typ)),
    (.const .f, BTerm.arrowTerm (.const .A) (.const .B))
  ]
  subs := []
  univs := [.const .typ]

/-- Target term `comp(A, B, B, Id(B), f)` from Section 5 (`main.tex:334`). -/
def polyCompTargetTerm : BTerm PolyCompConst :=
  .app (.app (.app (.app (.app polyCompTerm (.const .A)) (.const .B)) (.const .B))
    (.app polyIdTerm (.const .B))) (.const .f)

private theorem eval_polyIdTerm (ρ : ℕ → ZFSet.{u}) (σ : PolyCompConst → ZFSet.{u}) :
    BTerm.eval ρ σ polyIdTerm = polyId (universeOf^[5] (σ .typ)) := by
  simp only [polyIdTerm, polyId, BTerm.eval, BTerm.eval_univOfIter, BTerm.extEnv, BTerm.insertEnv,
    lt_self_iff_false, ↓reduceIte]

private theorem eval_polyCompTerm (ρ : ℕ → ZFSet.{u}) (σ : PolyCompConst → ZFSet.{u}) :
    BTerm.eval ρ σ polyCompTerm = polyComp (universeOf^[5] (σ .typ)) := by
  simp only [polyCompTerm, polyComp, BTerm.eval, BTerm.eval_univOfIter, BTerm.eval_arrowTerm]
  rfl

/-- End-to-end bidirectional typing derivation of the Section 5 example (`main.tex:333-335`)
using `BCheck`, `BInfer`, and `BSub`. -/
theorem compIdDerivation :
    BCheck polyCompCtx polyCompTargetTerm (BTerm.arrowTerm (.const .A) (.const .B)) := by
  have hA5 : BCheck polyCompCtx (.const .A) (BTerm.univOfIter 5 (.const .typ)) :=
    .sub (.ctx (T := .const .typ) (by simp only [polyCompCtx, List.mem_cons, true_or]))
      (BSub.cumulIter (.const PolyCompConst.typ) 5)
  have hB5 : BCheck polyCompCtx (.const .B) (BTerm.univOfIter 5 (.const .typ)) :=
    .sub (.ctx (T := BTerm.univOfIter 3 (.const .typ))
        (by simp only [polyCompCtx, List.mem_cons, or_true, true_or]))
      (.trans .cumul .cumul)
  have hId : BInfer polyCompCtx polyIdTerm
      (.pi (BTerm.univOfIter 5 (.const .typ)) (BTerm.arrowTerm (.var 0) (.var 0))) := by
    refine .lam (.lam (.ctx ?_))
    simp only [BCtx.extend, List.mem_cons, true_or]
  have hIdB : BCheck polyCompCtx (.app polyIdTerm (.const .B))
      (BTerm.arrowTerm (.const .B) (.const .B)) := by
    refine .sub (.app hId hB5) .refl
  have hComp : BInfer polyCompCtx polyCompTerm
      (.pi (BTerm.univOfIter 5 (.const .typ))
        (.pi (BTerm.univOfIter 5 (.const .typ))
          (.pi (BTerm.univOfIter 5 (.const .typ))
            (.pi (BTerm.arrowTerm (.var 1) (.var 0))
              (.pi (BTerm.arrowTerm (.var 3) (.var 2))
                (BTerm.arrowTerm (.var 4) (.var 2))))))) := by
    refine .lam (.lam (.lam (.lam (.lam (.lam ?_)))))
    refine .app (dom := .var 4) (cod := .var 4)
      (.ctx (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) ?_
    refine .sub (Tinf := .var 4) ?_ .refl
    refine .app (dom := .var 5) (cod := .var 5)
      (.ctx (List.Mem.tail _ (List.Mem.head _))) ?_
    exact .sub (.ctx (List.Mem.head _)) .refl
  have hf : BCheck polyCompCtx (.const .f) (BTerm.arrowTerm (.const .A) (.const .B)) :=
    .sub (.ctx (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) .refl
  have hstep1 := BInfer.app hComp hA5
  have hstep2 := BInfer.app hstep1 hB5
  have hstep3 := BInfer.app hstep2 hB5
  have hstep4 := BInfer.app hstep3 hIdB
  have hstep5 := BInfer.app hstep4 hf
  exact .sub hstep5 .refl

/-- Section 5 main theorem `function_id_comp` (`main.tex:333-335`):
assuming Tarski's axiom, if `Typ` is a universe, `A ∈ Typ`, `B ∈ universeOf^3(Typ)`, and
`f ∈ A → B`, then `comp(A, B, B, Id(B), f) ∈ A → B`. Derived via `compIdDerivation` and
`bidirectional_sound`. -/
theorem function_id_comp (hT : TarskiAxiom.{u}) {Typ A B f : ZFSet.{u}}
    (hTyp : IsUniverse Typ) (hA : A ∈ Typ)
    (hB : B ∈ universeOf^[3] Typ) (hf : f ∈ arrow A B) :
    app (app (app (app (app (polyComp (universeOf^[5] Typ)) A) B) B)
      (app (polyId (universeOf^[5] Typ)) B)) f ∈ arrow A B := by
  let σ : PolyCompConst → ZFSet.{u}
    | .typ => Typ
    | .A => A
    | .B => B
    | .f => f
  have hsat : EnvSat (fun _ ↦ ∅) σ polyCompCtx := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [polyCompCtx, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hA
      · simpa only [BTerm.eval_univOfIter, BTerm.eval] using hB
      · simpa only [BTerm.eval_arrowTerm, BTerm.eval] using hf
    · intro p hp
      simp only [polyCompCtx, List.not_mem_nil] at hp
    · intro U hU
      simp only [polyCompCtx, List.mem_singleton] at hU
      subst hU
      exact hTyp
  have hres := compIdDerivation.sound hT hsat
  simpa only [polyCompTargetTerm, BTerm.eval, BTerm.eval_arrowTerm, eval_polyCompTerm,
    eval_polyIdTerm, σ] using hres

/-- Computational identity for Section 5: `comp(A, B, B, Id(B), f) = f`. -/
theorem function_id_comp_eq (hT : TarskiAxiom.{u}) {Typ A B f : ZFSet.{u}}
    (hTyp : IsUniverse Typ) (hA : A ∈ Typ)
    (hB : B ∈ universeOf^[3] Typ) (hf : f ∈ arrow A B) :
    app (app (app (app (app (polyComp (universeOf^[5] Typ)) A) B) B)
      (app (polyId (universeOf^[5] Typ)) B)) f = f := by
  have hA5 : A ∈ universeOf^[5] Typ :=
    universeOf_iterate_subset hT Typ (Nat.zero_le 5) hA
  have hB5 : B ∈ universeOf^[5] Typ :=
    universeOf_iterate_subset hT Typ (by decide : 3 ≤ 5) hB
  have hIdB : app (polyId (universeOf^[5] Typ)) B = abs B (fun x ↦ x) :=
    beta_reduction hB5
  have hIdB_mem : app (polyId (universeOf^[5] Typ)) B ∈ arrow B B :=
    tApp (L := fun X ↦ arrow X X) (polyId_mem_pi _) hB5
  have hmem : app (app (app (app (app (polyComp (universeOf^[5] Typ)) A) B) B)
      (app (polyId (universeOf^[5] Typ)) B)) f ∈ arrow A B :=
    function_id_comp hT hTyp hA hB hf
  refine arrow_ext hmem hf fun a ha ↦ ?_
  have hfa : app f a ∈ B := tApp_arrow hf ha
  simp only [polyComp]
  rw [beta_reduction hA5, beta_reduction hB5, beta_reduction hB5,
    beta_reduction hIdB_mem, beta_reduction hf, beta_reduction ha, hIdB, beta_reduction hfa]

/-- Finite 5-step universe tower companion to `function_id_comp` (unconditional in ZFC,
requiring no global Tarski axiom): given a chain `U₀ ⊆ U₃ ⊆ U₅` of universes with `A ∈ U₀`,
`B ∈ U₃`, and `f ∈ A → B`, we have `comp_{U₅}(A, B, B, Id_{U₅}(B), f) ∈ A → B` and `= f`. -/
theorem function_id_comp_of_tower {U₀ U₃ U₅ A B f : ZFSet.{u}}
    (h05 : U₀ ⊆ U₅) (h35 : U₃ ⊆ U₅) (hA : A ∈ U₀) (hB : B ∈ U₃) (hf : f ∈ arrow A B) :
    app (app (app (app (app (polyComp U₅) A) B) B) (app (polyId U₅) B)) f ∈ arrow A B ∧
    app (app (app (app (app (polyComp U₅) A) B) B) (app (polyId U₅) B)) f = f := by
  have hA5 : A ∈ U₅ := h05 hA
  have hB5 : B ∈ U₅ := h35 hB
  have hIdB_mem : app (polyId U₅) B ∈ arrow B B :=
    tApp (L := fun X ↦ arrow X X) (polyId_mem_pi U₅) hB5
  have h1 := tApp (polyComp_mem_pi U₅) hA5
  have h2 := tApp h1 hB5
  have h3 := tApp h2 hB5
  have h4 := tApp_arrow h3 hIdB_mem
  have hmem : app (app (app (app (app (polyComp U₅) A) B) B) (app (polyId U₅) B)) f ∈ arrow A B :=
    tApp_arrow h4 hf
  refine ⟨hmem, arrow_ext hmem hf fun a ha ↦ ?_⟩
  have hfa : app f a ∈ B := tApp_arrow hf ha
  have hIdB : app (polyId U₅) B = abs B (fun x ↦ x) := beta_reduction hB5
  simp only [polyComp]
  rw [beta_reduction hA5, beta_reduction hB5, beta_reduction hB5,
    beta_reduction hIdB_mem, beta_reduction hf, beta_reduction ha, hIdB, beta_reduction hfa]

/-- Concrete unconditional 6-universe tower witness in `ZFSet.{5}` under standard Lean axioms,
inhabiting `IsUniverse U₀ ... U₅`, `U₀ ∈ U₁ ∈ U₂ ∈ U₃ ∈ U₄ ∈ U₅`, `A ∈ U₀`, `B ∈ U₃`
(with `B ∉ U₀`), `f ∈ A → B`, and `comp_{U₅}(A, B, B, Id_{U₅}(B), f) = f ∈ A → B`. -/
theorem function_id_comp_tower_nonvacuity :
    ∃ (U₀ U₁ U₂ U₃ U₄ U₅ A B f : ZFSet.{5}),
      IsUniverse U₀ ∧ IsUniverse U₁ ∧ IsUniverse U₂ ∧
      IsUniverse U₃ ∧ IsUniverse U₄ ∧ IsUniverse U₅ ∧
      U₀ ∈ U₁ ∧ U₁ ∈ U₂ ∧ U₂ ∈ U₃ ∧ U₃ ∈ U₄ ∧ U₄ ∈ U₅ ∧
      A ∈ U₀ ∧ B ∈ U₃ ∧ f ∈ arrow A B ∧
      app (app (app (app (app (polyComp U₅) A) B) B) (app (polyId U₅) B)) f ∈ arrow A B ∧
      app (app (app (app (app (polyComp U₅) A) B) B) (app (polyId U₅) B)) f = f := by
  let V0 : ZFSet.{0} := ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0})
  let U0_1 : ZFSet.{1} := liftZFSet.{0, 1} V0
  let U1_1 : ZFSet.{1} := embeddedUniverse.{0}
  let U0_2 : ZFSet.{2} := liftZFSet.{1, 2} U0_1
  let U1_2 : ZFSet.{2} := liftZFSet.{1, 2} U1_1
  let U2_2 : ZFSet.{2} := embeddedUniverse.{1}
  let U0_3 : ZFSet.{3} := liftZFSet.{2, 3} U0_2
  let U1_3 : ZFSet.{3} := liftZFSet.{2, 3} U1_2
  let U2_3 : ZFSet.{3} := liftZFSet.{2, 3} U2_2
  let U3_3 : ZFSet.{3} := embeddedUniverse.{2}
  let U0_4 : ZFSet.{4} := liftZFSet.{3, 4} U0_3
  let U1_4 : ZFSet.{4} := liftZFSet.{3, 4} U1_3
  let U2_4 : ZFSet.{4} := liftZFSet.{3, 4} U2_3
  let U3_4 : ZFSet.{4} := liftZFSet.{3, 4} U3_3
  let U4_4 : ZFSet.{4} := embeddedUniverse.{3}
  let U₀ : ZFSet.{5} := liftZFSet.{4, 5} U0_4
  let U₁ : ZFSet.{5} := liftZFSet.{4, 5} U1_4
  let U₂ : ZFSet.{5} := liftZFSet.{4, 5} U2_4
  let U₃ : ZFSet.{5} := liftZFSet.{4, 5} U3_4
  let U₄ : ZFSet.{5} := liftZFSet.{4, 5} U4_4
  let U₅ : ZFSet.{5} := embeddedUniverse.{4}
  have hG0 : IsGrothendieckUniverse U₀ :=
    isGrothendieckUniverse_liftZFSet (isGrothendieckUniverse_liftZFSet
      (isGrothendieckUniverse_liftZFSet (isGrothendieckUniverse_liftZFSet
        (isGrothendieckUniverse_liftZFSet isGrothendieckUniverse_vonNeumann_omega))))
  have hG1 : IsGrothendieckUniverse U₁ :=
    isGrothendieckUniverse_liftZFSet (isGrothendieckUniverse_liftZFSet
      (isGrothendieckUniverse_liftZFSet (isGrothendieckUniverse_liftZFSet
        isGrothendieckUniverse_embeddedUniverse)))
  have hG2 : IsGrothendieckUniverse U₂ :=
    isGrothendieckUniverse_liftZFSet (isGrothendieckUniverse_liftZFSet
      (isGrothendieckUniverse_liftZFSet isGrothendieckUniverse_embeddedUniverse))
  have hG3 : IsGrothendieckUniverse U₃ :=
    isGrothendieckUniverse_liftZFSet (isGrothendieckUniverse_liftZFSet
      isGrothendieckUniverse_embeddedUniverse)
  have hG4 : IsGrothendieckUniverse U₄ :=
    isGrothendieckUniverse_liftZFSet isGrothendieckUniverse_embeddedUniverse
  have hG5 : IsGrothendieckUniverse U₅ := isGrothendieckUniverse_embeddedUniverse
  have hU₀ : IsUniverse U₀ := grothendieck_implies_isUniverse hG0
  have hU₁ : IsUniverse U₁ := grothendieck_implies_isUniverse hG1
  have hU₂ : IsUniverse U₂ := grothendieck_implies_isUniverse hG2
  have hU₃ : IsUniverse U₃ := grothendieck_implies_isUniverse hG3
  have hU₄ : IsUniverse U₄ := grothendieck_implies_isUniverse hG4
  have hU₅ : IsUniverse U₅ := grothendieck_implies_isUniverse hG5
  have h01 : U₀ ∈ U₁ := liftZFSet_mem_liftZFSet.mpr (liftZFSet_mem_liftZFSet.mpr
    (liftZFSet_mem_liftZFSet.mpr (liftZFSet_mem_liftZFSet.mpr
      (liftZFSet_mem_embeddedUniverse V0))))
  have h12 : U₁ ∈ U₂ := liftZFSet_mem_liftZFSet.mpr (liftZFSet_mem_liftZFSet.mpr
    (liftZFSet_mem_liftZFSet.mpr (liftZFSet_mem_embeddedUniverse U1_1)))
  have h23 : U₂ ∈ U₃ := liftZFSet_mem_liftZFSet.mpr (liftZFSet_mem_liftZFSet.mpr
    (liftZFSet_mem_embeddedUniverse U2_2))
  have h34 : U₃ ∈ U₄ := liftZFSet_mem_liftZFSet.mpr (liftZFSet_mem_embeddedUniverse U3_3)
  have h45 : U₄ ∈ U₅ := liftZFSet_mem_embeddedUniverse U4_4
  have hsub01 : U₀ ⊆ U₁ := hU₁.isTransitive _ h01
  have hsub12 : U₁ ⊆ U₂ := hU₂.isTransitive _ h12
  have hsub23 : U₂ ⊆ U₃ := hU₃.isTransitive _ h23
  have hsub34 : U₃ ⊆ U₄ := hU₄.isTransitive _ h34
  have hsub45 : U₄ ⊆ U₅ := hU₅.isTransitive _ h45
  have hsub35 : U₃ ⊆ U₅ := hsub34.trans hsub45
  have hsub05 : U₀ ⊆ U₅ := ((hsub01.trans hsub12).trans hsub23).trans hsub35
  have hemp0 : (∅ : ZFSet.{0}) ∈ V0 := ZFSet.mem_vonNeumann.mpr
    (by simpa only [ZFSet.rank_empty] using Ordinal.omega0_pos)
  have hemp : (∅ : ZFSet.{5}) ∈ U₀ := by
    have h := liftZFSet_mem_liftZFSet.{4, 5}.mpr (liftZFSet_mem_liftZFSet.{3, 4}.mpr
      (liftZFSet_mem_liftZFSet.{2, 3}.mpr (liftZFSet_mem_liftZFSet.{1, 2}.mpr
        (liftZFSet_mem_liftZFSet.{0, 1}.mpr hemp0))))
    simpa only [liftZFSet_empty] using h
  let A : ZFSet.{5} := {∅, {∅}}
  let B : ZFSet.{5} := U₂
  let f : ZFSet.{5} := abs A fun x ↦ x
  have hA : A ∈ U₀ := hU₀.pair_mem hemp (hU₀.singleton_mem hemp)
  have hf : f ∈ arrow A B := tAbs_arrow fun x hx ↦ hsub12 (hsub01 (hU₀.isTransitive A hA hx))
  have hres := function_id_comp_of_tower hsub05 hsub35 hA h23 hf
  exact ⟨U₀, U₁, U₂, U₃, U₄, U₅, A, B, f, hU₀, hU₁, hU₂, hU₃, hU₄, hU₅,
    h01, h12, h23, h34, h45, hA, h23, hf, hres.1, hres.2⟩

end Papers.arxiv_2603_12827
