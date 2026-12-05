module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Glover, Jan Hoffmann, "LFPL:
   Revisited and Mechanized", arXiv:2605.12893, https://arxiv.org/abs/2605.12893. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.CoeffMax
public import Papers.arxiv_2605_12893.Operational
import Mathlib.Tactic

/-!
# LFPL⁺: Polynomial Cost Bounds, Logical Relation, and Soundness (Sections 4.3–4.4 & Appendix B)

This module formalizes Subsections 4.3–4.4 (`sec:proving-general-soundness`) and Appendix B
(`app:soundness`) of Glover and Hoffmann, *"LFPL: Revisited and Mechanized"* (`arXiv:2605.12893`),
under standard Lean axioms:

* Coefficientwise polynomial maximum via `PaperLib.Polynomial.coeffMax`.
* Term, value, and environment cost polynomials (`termPoly`, `valPoly`, `envPoly`,
  `sections/soundness.tex:124-158`).
* Example 4.10 (`reverse_cost_bound_example`, `sections/soundness.tex:161-165`): linear cost bound
  `2 * n + 4` for `reverse` applied to a list variable.
* Kripke-style logical relation (`RVal`, `REnv`, `RTerm`, `sections/soundness.tex:174-198`).
* Fundamental Theorem (`fundamental_theorem`, `sections/soundness.tex:201-203`,
  `appendices/soundness.tex:5-54`).
* General Polynomial-Time Soundness (`soundness_general`,
  `sections/soundness.tex:116-120`).
* Absence of closed terms of type `⋄` (`no_closed_diam_term`, `no_closed_lfpl_diam_term`,
  `sections/soundness.tex:92`).
* Concrete Polynomial-Time Soundness of `LFPL⁺` (`soundness_concrete`,
  `sections/soundness.tex:100-103`) and minimal `LFPL`
  (`lfpl_soundness_concrete`), together with non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2605_12893

open PaperLib

namespace LFPLPlus

/-! ## Section 4.3: Term, Value, and Environment Cost Polynomials -/

/-- Coefficientwise maximum `max(P, Q)` of two polynomials in `ℕ[X]`
(`sections/soundness.tex:122`), reusing `PaperLib.Polynomial.coeffMax`. -/
noncomputable abbrev polyMax (P Q : _root_.Polynomial ℕ) : _root_.Polynomial ℕ :=
  PaperLib.Polynomial.coeffMax P Q

theorem eval_le_polyMax_left (P Q : _root_.Polynomial ℕ) (n : ℕ) :
    P.eval n ≤ (polyMax P Q).eval n :=
  PaperLib.Polynomial.eval_le_eval_coeffMax_left P Q (Nat.zero_le n)

theorem eval_le_polyMax_right (P Q : _root_.Polynomial ℕ) (n : ℕ) :
    Q.eval n ≤ (polyMax P Q).eval n :=
  PaperLib.Polynomial.eval_le_eval_coeffMax_right P Q (Nat.zero_le n)

theorem max_eval_le_polyMax (P Q : _root_.Polynomial ℕ) (n : ℕ) :
    max (P.eval n) (Q.eval n) ≤ (polyMax P Q).eval n :=
  PaperLib.Polynomial.sup_eval_le_eval_coeffMax P Q (Nat.zero_le n)

/-- Definition (`sections/soundness.tex:124-141`, Term Polynomial):
Static cost-bounding polynomial `P_M ∈ ℕ[X]` of an `LFPL⁺` term `M`. -/
@[expose] noncomputable def termPoly (cfg : CostConfig) : Term → _root_.Polynomial ℕ
  | .var _ => _root_.Polynomial.C cfg.cVar
  | .null => _root_.Polynomial.C cfg.cNull
  | .inj1 _ M => _root_.Polynomial.C cfg.cInj1 + termPoly cfg M
  | .inj2 _ M => _root_.Polynomial.C cfg.cInj2 + termPoly cfg M
  | .case _ M N₁ N₂ =>
      _root_.Polynomial.C cfg.cCase + termPoly cfg M +
        polyMax (termPoly cfg N₁) (termPoly cfg N₂)
  | .pair _ M₁ M₂ =>
      _root_.Polynomial.C cfg.cPair + termPoly cfg M₁ + termPoly cfg M₂
  | .letp _ M N =>
      _root_.Polynomial.C cfg.cLetp + termPoly cfg M + termPoly cfg N
  | .lam _ M =>
      _root_.Polynomial.C cfg.cLam + termPoly cfg M
  | .app _ M N =>
      _root_.Polynomial.C cfg.cApp + termPoly cfg M + termPoly cfg N
  | .nil _ => _root_.Polynomial.C cfg.cNil
  | .cons _ Md Mh Mt =>
      _root_.Polynomial.C cfg.cCons + termPoly cfg Md + termPoly cfg Mh + termPoly cfg Mt
  | .lrec _ M N₁ N₂ =>
      termPoly cfg M + (_root_.Polynomial.C cfg.cRec + termPoly cfg N₁) +
        _root_.Polynomial.X * (_root_.Polynomial.C (cfg.cVar + cfg.cRec) + termPoly cfg N₂)
  | .record M₁ M₂ =>
      _root_.Polynomial.C cfg.cRecord + polyMax (termPoly cfg M₁) (termPoly cfg M₂)
  | .proj1 M => _root_.Polynomial.C cfg.cProj1 + termPoly cfg M
  | .proj2 M => _root_.Polynomial.C cfg.cProj2 + termPoly cfg M
  | .empty _ => _root_.Polynomial.C cfg.cEmpty
  | .push _ Mh Mt =>
      _root_.Polynomial.C cfg.cPush + termPoly cfg Mh + termPoly cfg Mt
  | .pop _ M N₁ N₂ =>
      _root_.Polynomial.C cfg.cPop + termPoly cfg M +
        polyMax (termPoly cfg N₁) (termPoly cfg N₂)
  | .leaf _ => _root_.Polynomial.C cfg.cLeaf
  | .node _ Md Mx Ml Mr =>
      _root_.Polynomial.C cfg.cNode + termPoly cfg Md + termPoly cfg Mx +
        termPoly cfg Ml + termPoly cfg Mr
  | .trec M N₁ N₂ =>
      termPoly cfg M +
        (_root_.Polynomial.X + 1) * (_root_.Polynomial.C cfg.cTrec + termPoly cfg N₁) +
        _root_.Polynomial.X * (_root_.Polynomial.C (2 * cfg.cVar + cfg.cTrec) + termPoly cfg N₂)

/-- Definition (`sections/soundness.tex:145-158`, Value Polynomial):
Potential-cost polynomial `P_v ∈ ℕ[X]` of an operational value `v`. -/
@[expose] noncomputable def valPoly (cfg : CostConfig) : Val → _root_.Polynomial ℕ
  | .vdiam => 0
  | .vnull => 0
  | .vlpair V M₁ M₂ =>
      (V.map (valPoly cfg)).sum + polyMax (termPoly cfg M₁) (termPoly cfg M₂)
  | .vinj1 _ v => valPoly cfg v
  | .vinj2 _ v => valPoly cfg v
  | .vpair v₁ v₂ => valPoly cfg v₁ + valPoly cfg v₂
  | .vlam V _ M => (V.map (valPoly cfg)).sum + termPoly cfg M
  | .vempty _ => 0
  | .vpush vh vt => valPoly cfg vh + valPoly cfg vt
  | .vnil _ => 0
  | .vcons vh vt => valPoly cfg vh + valPoly cfg vt
  | .vleaf _ => 0
  | .vnode vx vl vr => valPoly cfg vx + valPoly cfg vl + valPoly cfg vr

/-- Definition (`sections/soundness.tex:145-158`, Environment Polynomial):
Potential-cost polynomial `P_𝒱 ∈ ℕ[X]` of an operational environment `𝒱`. -/
@[expose] noncomputable def envPoly (cfg : CostConfig) (V : Env) : _root_.Polynomial ℕ :=
  (V.map (valPoly cfg)).sum

@[simp]
theorem envPoly_nil (cfg : CostConfig) : envPoly cfg [] = 0 := rfl

@[simp]
theorem envPoly_cons (cfg : CostConfig) (v : Val) (V : Env) :
    envPoly cfg (v :: V) = envPoly cfg V + valPoly cfg v := by
  simp [envPoly, add_comm]

theorem eval_envPoly_eq_sum (cfg : CostConfig) (V : Env) (n : ℕ) :
    (envPoly cfg V).eval n = (V.map (fun v => (valPoly cfg v).eval n)).sum := by
  induction V with
  | nil => simp
  | cons v V ih =>
    simp [envPoly_cons, ih, add_comm]

theorem valPoly_eval_le_envPoly_of_getElem? (cfg : CostConfig) {V : Env} {i : ℕ} {v : Val}
    (h : V[i]? = some v) (n : ℕ) :
    (valPoly cfg v).eval n ≤ (envPoly cfg V).eval n := by
  rw [eval_envPoly_eq_sum]
  have hmem : v ∈ V := List.mem_of_getElem? h
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun w => (valPoly cfg w).eval n) hmem)

theorem envPoly_split {cfg : CostConfig} {sp : List Bool} {V V₁ V₂ : Env}
    (hsp : SplitBy sp V V₁ V₂) :
    envPoly cfg V = envPoly cfg V₁ + envPoly cfg V₂ :=
  hsp.sum_map (valPoly cfg)

theorem envPoly_split3 {cfg : CostConfig} {sp : Split3Mask} {V V₁ V₂ V₃ : Env}
    (hsp : Split3By sp V V₁ V₂ V₃) :
    envPoly cfg V = envPoly cfg V₁ + envPoly cfg V₂ + envPoly cfg V₃ :=
  hsp.sum_map (valPoly cfg)

theorem envPoly_split4 {cfg : CostConfig} {sp : Split4Mask} {V V₁ V₂ V₃ V₄ : Env}
    (hsp : Split4By sp V V₁ V₂ V₃ V₄) :
    envPoly cfg V = envPoly cfg V₁ + envPoly cfg V₂ + envPoly cfg V₃ + envPoly cfg V₄ :=
  hsp.sum_map (valPoly cfg)

/-- Simplified cost configuration of Example 4.10 (`sections/soundness.tex:162`):
`cRec = 1`, `cApp = 1`, and all other primitive operation costs `0`. -/
def exampleCostConfig : CostConfig where
  cVar := 0
  cNull := 0
  cRecord := 0
  cProj1 := 0
  cProj2 := 0
  cInj1 := 0
  cInj2 := 0
  cCase := 0
  cPair := 0
  cLetp := 0
  cLam := 0
  cApp := 1
  cEmpty := 0
  cPush := 0
  cPop := 0
  cNil := 0
  cCons := 0
  cRec := 1
  cLeaf := 0
  cNode := 0
  cTrec := 0

/-- Example 4.10 (`sections/soundness.tex:161-165`):
Under `exampleCostConfig` (`C_rec = C_app = 1`, others `0`), `P_{revAppend}(n) = 2 * n + 1` and
`P_{reverse ℓ}(n) = 2 * n + 4`. -/
theorem reverse_cost_bound_example (A : LFPL.Ty) (n : ℕ) :
    (termPoly exampleCostConfig (ofLFPLTerm (LFPL.revAppendTerm A))).eval n = 2 * n + 1 ∧
    (termPoly exampleCostConfig
      (.app [true] (ofLFPLTerm (LFPL.reverseTerm A)) (.var 0))).eval n = 2 * n + 4 := by
  have hRevApp :
      (termPoly exampleCostConfig (ofLFPLTerm (LFPL.revAppendTerm A))).eval n = 2 * n + 1 := by
    rw [LFPL.revAppendTerm_eq]
    simp [termPoly, exampleCostConfig]
    ring
  refine ⟨hRevApp, ?_⟩
  rw [LFPL.reverseTerm_eq]
  simp [termPoly, exampleCostConfig]
  ring

/-! ## Section 4.4 & Appendix B: Logical Relation and Fundamental Theorem -/

/-- Unary Kripke-style value logical relation `RVal cfg A v` (`sections/soundness.tex:183-193`),
defined by structural recursion on the type `A : Ty`. -/
def RVal (cfg : CostConfig) : Ty → Val → Prop
  | .diam, v => v = .vdiam
  | .unit, v => v = .vnull
  | .sum A₁ A₂, v =>
      (∃ v₁, v = .vinj1 A₂ v₁ ∧ RVal cfg A₁ v₁) ∨
      (∃ v₂, v = .vinj2 A₁ v₂ ∧ RVal cfg A₂ v₂)
  | .tensor A₁ A₂, v =>
      ∃ v₁ v₂, v = .vpair v₁ v₂ ∧ RVal cfg A₁ v₁ ∧ RVal cfg A₂ v₂
  | .arrow A B, v =>
      ∃ V Γ M, v = .vlam V A M ∧ EnvHasType V Γ ∧ HasType (A :: Γ) M B ∧
        ∀ v_arg, RVal cfg A v_arg →
          ∀ n, envSize (v_arg :: V) ≤ n →
            ∃ v_res c, Evals cfg (v_arg :: V) M c v_res ∧ RVal cfg B v_res ∧
              c + (valPoly cfg v_res).eval n ≤
                (termPoly cfg M).eval n + (envPoly cfg (v_arg :: V)).eval n
  | .list A, v =>
      ValHasType v (.list A) ∧
        ∀ P : Val → Prop, P (.vnil A) →
          (∀ vh vt, RVal cfg A vh → P vt → P (.vcons vh vt)) → P v
  | .prod A₁ A₂, v =>
      ∃ V Γ M₁ M₂, v = .vlpair V M₁ M₂ ∧ EnvHasType V Γ ∧ HasType Γ M₁ A₁ ∧ HasType Γ M₂ A₂ ∧
        (∀ n, envSize V ≤ n →
          ∃ v₁ c₁, Evals cfg V M₁ c₁ v₁ ∧ RVal cfg A₁ v₁ ∧
            c₁ + (valPoly cfg v₁).eval n ≤ (termPoly cfg M₁).eval n + (envPoly cfg V).eval n) ∧
        (∀ n, envSize V ≤ n →
          ∃ v₂ c₂, Evals cfg V M₂ c₂ v₂ ∧ RVal cfg A₂ v₂ ∧
            c₂ + (valPoly cfg v₂).eval n ≤ (termPoly cfg M₂).eval n + (envPoly cfg V).eval n)
  | .stack A, v =>
      ValHasType v (.stack A) ∧
        ∀ P : Val → Prop, P (.vempty A) →
          (∀ vh vt, RVal cfg A vh → P vt → P (.vpush vh vt)) → P v
  | .tree A, v =>
      ValHasType v (.tree A) ∧
        ∀ P : Val → Prop, P (.vleaf A) →
          (∀ vx vl vr, RVal cfg A vx → P vl → P vr → P (.vnode vx vl vr)) → P v

/-- Every value satisfying `RVal cfg A v` is syntactically well-typed (`ValHasType v A`). -/
theorem RVal.valHasType {cfg : CostConfig} : ∀ {A : Ty} {v : Val},
    RVal cfg A v → ValHasType v A
  | .diam, _, rfl => ⟨.vdiam⟩
  | .unit, _, rfl => ⟨.vnull⟩
  | .sum _ A₂, _, Or.inl ⟨_, rfl, hv₁⟩ =>
      let ⟨dv₁⟩ := hv₁.valHasType
      ⟨.vinj1 A₂ dv₁⟩
  | .sum A₁ _, _, Or.inr ⟨_, rfl, hv₂⟩ =>
      let ⟨dv₂⟩ := hv₂.valHasType
      ⟨.vinj2 A₁ dv₂⟩
  | .tensor _ _, _, ⟨_, _, rfl, hv₁, hv₂⟩ =>
      let ⟨dv₁⟩ := hv₁.valHasType
      let ⟨dv₂⟩ := hv₂.valHasType
      ⟨.vpair dv₁ dv₂⟩
  | .arrow _ _, _, ⟨_, _, _, rfl, ⟨dV⟩, ⟨dM⟩, _⟩ => ⟨.vlam dV dM⟩
  | .list _, _, h => h.1
  | .prod _ _, _, ⟨_, _, _, _, rfl, ⟨dV⟩, ⟨dM₁⟩, ⟨dM₂⟩, _, _⟩ => ⟨.vlpair dV dM₁ dM₂⟩
  | .stack _, _, h => h.1
  | .tree _, _, h => h.1

/-- Term logical relation `RTerm cfg A V M` (`sections/soundness.tex:174-180`). -/
def RTerm (cfg : CostConfig) (A : Ty) (V : Env) (M : Term) : Prop :=
  ∀ n, envSize V ≤ n →
    ∃ v c, Evals cfg V M c v ∧ RVal cfg A v ∧
      c + (valPoly cfg v).eval n ≤ (termPoly cfg M).eval n + (envPoly cfg V).eval n

/-- Environment logical relation `REnv cfg Γ V` (`sections/soundness.tex:195-197`). -/
def REnv (cfg : CostConfig) (Γ : Ctx) (V : Env) : Prop :=
  List.Forall₂ (fun v A => RVal cfg A v) V Γ

theorem REnv.envHasType {cfg : CostConfig} {Γ : Ctx} {V : Env} (h : REnv cfg Γ V) :
    EnvHasType V Γ := by
  rw [envHasType_iff_forall₂]
  exact h.imp fun _ _ hv => hv.valHasType

theorem REnv.lookup {cfg : CostConfig} {Γ : Ctx} {V : Env}
    (h : REnv cfg Γ V) {i : ℕ} {A : Ty} (hΓ : Γ[i]? = some A) :
    ∃ v : Val, V[i]? = some v ∧ RVal cfg A v := by
  induction h generalizing i with
  | nil => cases hΓ
  | cons hv _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hΓ
      subst hΓ
      exact ⟨_, rfl, hv⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hΓ ⊢
      exact ih hΓ

theorem REnv.split {cfg : CostConfig} {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {V : Env}
    (hspΓ : SplitBy sp Γ Γ₁ Γ₂) (hV : REnv cfg Γ V) :
    ∃ V₁ V₂, SplitBy sp V V₁ V₂ ∧ REnv cfg Γ₁ V₁ ∧ REnv cfg Γ₂ V₂ :=
  hspΓ.forall₂ hV

theorem REnv.split3 {cfg : CostConfig} {sp : Split3Mask} {Γ Γ₁ Γ₂ Γ₃ : Ctx} {V : Env}
    (hspΓ : Split3By sp Γ Γ₁ Γ₂ Γ₃) (hV : REnv cfg Γ V) :
    ∃ V₁ V₂ V₃, Split3By sp V V₁ V₂ V₃ ∧
      REnv cfg Γ₁ V₁ ∧ REnv cfg Γ₂ V₂ ∧ REnv cfg Γ₃ V₃ :=
  hspΓ.forall₂ hV

theorem REnv.split4 {cfg : CostConfig} {sp : Split4Mask} {Γ Γ₁ Γ₂ Γ₃ Γ₄ : Ctx} {V : Env}
    (hspΓ : Split4By sp Γ Γ₁ Γ₂ Γ₃ Γ₄) (hV : REnv cfg Γ V) :
    ∃ V₁ V₂ V₃ V₄, Split4By sp V V₁ V₂ V₃ V₄ ∧
      REnv cfg Γ₁ V₁ ∧ REnv cfg Γ₂ V₂ ∧ REnv cfg Γ₃ V₃ ∧ REnv cfg Γ₄ V₄ :=
  hspΓ.forall₂ hV

/-- Inductive list predicate equivalent to `RVal cfg (.list A)` for pattern matching in `lrec`. -/
inductive RValList (cfg : CostConfig) (A : Ty) : Val → Prop
  | vnil : RValList cfg A (.vnil A)
  | vcons {vh vt : Val} : RVal cfg A vh → RValList cfg A vt → RValList cfg A (.vcons vh vt)

theorem rVal_list_iff {cfg : CostConfig} {A : Ty} {v : Val} :
    RVal cfg (.list A) v ↔ RValList cfg A v := by
  constructor
  · intro h
    exact h.2 (RValList cfg A) .vnil fun vh vt hvh hvt => .vcons hvh hvt
  · intro h
    induction h with
    | vnil => exact ⟨⟨.vnil A⟩, fun _ hnil _ => hnil⟩
    | vcons hvh _ ih =>
      rcases hvh.valHasType with ⟨dvh⟩
      rcases ih.1 with ⟨dvt⟩
      exact ⟨⟨.vcons dvh dvt⟩, fun P hnil hcons => hcons _ _ hvh (ih.2 P hnil hcons)⟩

/-- Number of cons cells in a list value, bounded above by `valSize v`. -/
def valListLen : Val → ℕ
  | .vcons _ vt => 1 + valListLen vt
  | _ => 0

theorem valListLen_le_valSize : ∀ (v : Val), valListLen v ≤ valSize v
  | .vcons vh vt => by
      have ih := valListLen_le_valSize vt
      simp only [valListLen, valSize_vcons]
      omega
  | .vdiam | .vnull | .vlpair _ _ _ | .vinj1 _ _ | .vinj2 _ _ | .vpair _ _
  | .vlam _ _ _ | .vempty _ | .vpush _ _ | .vnil _ | .vleaf _ | .vnode _ _ _ => by
      simp [valListLen]

/-- Inductive stack predicate equivalent to `RVal cfg (.stack A)` for pattern matching in `pop`. -/
inductive RValStack (cfg : CostConfig) (A : Ty) : Val → Prop
  | vempty : RValStack cfg A (.vempty A)
  | vpush {vh vt : Val} : RVal cfg A vh → RValStack cfg A vt → RValStack cfg A (.vpush vh vt)

theorem rVal_stack_iff {cfg : CostConfig} {A : Ty} {v : Val} :
    RVal cfg (.stack A) v ↔ RValStack cfg A v := by
  constructor
  · intro h
    exact h.2 (RValStack cfg A) .vempty fun vh vt hvh hvt => .vpush hvh hvt
  · intro h
    induction h with
    | vempty => exact ⟨⟨.vempty A⟩, fun _ hemp _ => hemp⟩
    | vpush hvh _ ih =>
      rcases hvh.valHasType with ⟨dvh⟩
      rcases ih.1 with ⟨dvt⟩
      exact ⟨⟨.vpush dvh dvt⟩, fun P hemp hpush => hpush _ _ hvh (ih.2 P hemp hpush)⟩

/-- Inductive binary-tree predicate equivalent to `RVal cfg (.tree A)` for `trec`. -/
inductive RValTree (cfg : CostConfig) (A : Ty) : Val → Prop
  | vleaf : RValTree cfg A (.vleaf A)
  | vnode {vx vl vr : Val} :
      RVal cfg A vx → RValTree cfg A vl → RValTree cfg A vr →
        RValTree cfg A (.vnode vx vl vr)

theorem rVal_tree_iff {cfg : CostConfig} {A : Ty} {v : Val} :
    RVal cfg (.tree A) v ↔ RValTree cfg A v := by
  constructor
  · intro h
    exact h.2 (RValTree cfg A) .vleaf fun vx vl vr hx hl hr => .vnode hx hl hr
  · intro h
    induction h with
    | vleaf => exact ⟨⟨.vleaf A⟩, fun _ hlf _ => hlf⟩
    | vnode hx _ _ ihl ihr =>
      rcases hx.valHasType with ⟨dx⟩
      rcases ihl.1 with ⟨dl⟩
      rcases ihr.1 with ⟨dr⟩
      exact ⟨⟨.vnode dx dl dr⟩, fun P hlf hnd =>
        hnd _ _ _ hx (ihl.2 P hlf hnd) (ihr.2 P hlf hnd)⟩

/-- Number of internal `.vnode` cells in a binary tree value, bounded above by `valSize v`. -/
def valTreeNodes : Val → ℕ
  | .vnode _ vl vr => 1 + valTreeNodes vl + valTreeNodes vr
  | _ => 0

theorem valTreeNodes_le_valSize : ∀ (v : Val), valTreeNodes v ≤ valSize v
  | .vnode vx vl vr => by
      have ihl := valTreeNodes_le_valSize vl
      have ihr := valTreeNodes_le_valSize vr
      simp only [valTreeNodes, valSize_vnode]
      omega
  | .vdiam | .vnull | .vlpair _ _ _ | .vinj1 _ _ | .vinj2 _ _ | .vpair _ _
  | .vlam _ _ _ | .vempty _ | .vpush _ _ | .vnil _ | .vcons _ _ | .vleaf _ => by
      simp [valTreeNodes]

/-- Dynamic list-recursor soundness helper (`appendices/soundness.tex:38-54`). -/
private theorem lrec_dynamic_bound {cfg : CostConfig} {A B : Ty} {N₁ N₂ : Term}
    {V₂ : Env} (n : ℕ)
    (hN₁ : RTerm cfg B V₂ N₁)
    (hN₂ : ∀ V_step, REnv cfg [.diam, A, B] V_step → RTerm cfg B V_step N₂)
    {v_M : Val} (hv_M : RValList cfg A v_M)
    {sp : List Bool} {V V_M : Env} {M : Term} {c_M : ℕ}
    (hsp : SplitBy sp V V_M V₂)
    (hevalM : Evals cfg V_M M c_M v_M)
    (hSize : valSize v_M + envSize V₂ ≤ n) :
    ∃ v c, Evals cfg V (.lrec sp M N₁ N₂) c v ∧ RVal cfg B v ∧
      c + (valPoly cfg v).eval n ≤
        c_M + (valPoly cfg v_M).eval n + (envPoly cfg V₂).eval n +
          (cfg.cRec + (termPoly cfg N₁).eval n) +
          valListLen v_M * (cfg.cVar + cfg.cRec + (termPoly cfg N₂).eval n) := by
  induction hv_M generalizing sp V V_M M c_M with
  | vnil =>
    have hV₂le : envSize V₂ ≤ n := by omega
    obtain ⟨v, c', heval₁, hrv, hpoly₁⟩ := hN₁ n hV₂le
    refine ⟨v, c_M + c' + cfg.cRec, .listE1 hsp hevalM heval₁, hrv, ?_⟩
    simp only [valPoly, Polynomial.eval_zero, valListLen, Nat.zero_mul, Nat.add_zero]
    omega
  | @vcons vh vt hvh hvt ih =>
    have hvtSize : valSize vt + envSize V₂ ≤ n := by
      simp only [valSize_vcons] at hSize
      omega
    have hspRec : SplitBy (false :: List.replicate V₂.length true) (vt :: V₂) [vt] V₂ :=
      .keepLeft (SplitBy.allRight V₂)
    have hVarEval : Evals cfg [vt] (.var 0) cfg.cVar vt := .var rfl
    obtain ⟨v_T, c_T, hevalT, hrvT, hpolyT⟩ := ih hspRec hVarEval hvtSize
    have hv_T_le : valSize v_T ≤ valSize vt + envSize V₂ := by
      have h1 := non_size_increasing hevalT
      simpa [envSize_cons, Nat.add_comm] using h1
    have hStepEnvSize : envSize [.vdiam, vh, v_T] ≤ n := by
      simp only [envSize_cons, envSize_nil, valSize_vcons, valSize_vdiam] at hSize ⊢
      omega
    have hStepREnv : REnv cfg [.diam, A, B] [.vdiam, vh, v_T] :=
      .cons rfl (.cons hvh (.cons hrvT .nil))
    obtain ⟨v₂, c', heval₂, hrv₂, hpoly₂⟩ := hN₂ _ hStepREnv n hStepEnvSize
    refine ⟨v₂, c_M + c_T + c' + cfg.cRec, .listE2 hsp hevalM hevalT heval₂, hrv₂, ?_⟩
    simp only [envPoly_cons, envPoly_nil, valPoly, Polynomial.eval_add, Polynomial.eval_zero]
      at hpoly₂ ⊢
    simp only [valListLen, Nat.add_mul, Nat.one_mul]
    omega

/-- Dynamic binary-tree recursor soundness helper (`sections/soundness.tex:136-138, 205-206`). -/
private theorem trec_dynamic_bound {cfg : CostConfig} {A B : Ty} {N₁ N₂ : Term} (n : ℕ)
    (hN₁ : RTerm cfg B [] N₁)
    (hN₂ : ∀ V_step, REnv cfg [.diam, A, B, B] V_step → RTerm cfg B V_step N₂)
    {v_M : Val} (hv_M : RValTree cfg A v_M)
    {V : Env} {M : Term} {c_M : ℕ}
    (hevalM : Evals cfg V M c_M v_M)
    (hSize : valSize v_M ≤ n) :
    ∃ v c, Evals cfg V (.trec M N₁ N₂) c v ∧ RVal cfg B v ∧
      c + (valPoly cfg v).eval n ≤
        c_M + (valPoly cfg v_M).eval n +
          (valTreeNodes v_M + 1) * (cfg.cTrec + (termPoly cfg N₁).eval n) +
          valTreeNodes v_M * (2 * cfg.cVar + cfg.cTrec + (termPoly cfg N₂).eval n) := by
  induction hv_M generalizing V M c_M with
  | vleaf =>
    obtain ⟨v, c', heval₁, hrv, hpoly₁⟩ := hN₁ n (by simp)
    refine ⟨v, c_M + c' + cfg.cTrec, .treeE1 hevalM heval₁, hrv, ?_⟩
    simp only [envPoly_nil, valPoly, Polynomial.eval_zero, valTreeNodes, Nat.zero_add,
      Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hpoly₁ ⊢
    omega
  | @vnode vx vl vr hvx hvl hvr ihl ihr =>
    have hvlSize : valSize vl ≤ n := by simp only [valSize_vnode] at hSize; omega
    have hvrSize : valSize vr ≤ n := by simp only [valSize_vnode] at hSize; omega
    obtain ⟨v_L, c_L, hevalL, hrvL, hpolyL⟩ :=
      ihl (Evals.var (V := [vl]) (i := 0) rfl) hvlSize
    obtain ⟨v_R, c_R, hevalR, hrvR, hpolyR⟩ :=
      ihr (Evals.var (V := [vr]) (i := 0) rfl) hvrSize
    have hvL_le : valSize v_L ≤ valSize vl := by
      simpa [envSize_cons, envSize_nil] using non_size_increasing hevalL
    have hvR_le : valSize v_R ≤ valSize vr := by
      simpa [envSize_cons, envSize_nil] using non_size_increasing hevalR
    have hStepSize : envSize [.vdiam, vx, v_L, v_R] ≤ n := by
      simp only [envSize_cons, envSize_nil, valSize_vnode, valSize_vdiam] at hSize ⊢
      omega
    have hStepREnv : REnv cfg [.diam, A, B, B] [.vdiam, vx, v_L, v_R] :=
      .cons rfl (.cons hvx (.cons hrvL (.cons hrvR .nil)))
    obtain ⟨v, c', heval₂, hrv, hpoly₂⟩ := hN₂ _ hStepREnv n hStepSize
    refine ⟨v, c_M + c_L + c_R + c' + cfg.cTrec,
      .treeE2 hevalM hevalL hevalR heval₂, hrv, ?_⟩
    simp only [envPoly_cons, envPoly_nil, valPoly, Polynomial.eval_add, Polynomial.eval_zero]
      at hpoly₂ ⊢
    let K₁ := cfg.cTrec + (termPoly cfg N₁).eval n
    let K₂ := 2 * cfg.cVar + cfg.cTrec + (termPoly cfg N₂).eval n
    change c_M + c_L + c_R + c' + cfg.cTrec + (valPoly cfg v).eval n ≤
      c_M + ((valPoly cfg vx).eval n + (valPoly cfg vl).eval n + (valPoly cfg vr).eval n) +
        (valTreeNodes (.vnode vx vl vr) + 1) * K₁ +
        valTreeNodes (.vnode vx vl vr) * K₂
    change c_L + (valPoly cfg v_L).eval n ≤
      cfg.cVar + (valPoly cfg vl).eval n + (valTreeNodes vl + 1) * K₁ + valTreeNodes vl * K₂
      at hpolyL
    change c_R + (valPoly cfg v_R).eval n ≤
      cfg.cVar + (valPoly cfg vr).eval n + (valTreeNodes vr + 1) * K₁ + valTreeNodes vr * K₂
      at hpolyR
    have hNodesEq₁ :
        (valTreeNodes (.vnode vx vl vr) + 1) * K₁ =
          (valTreeNodes vl + 1) * K₁ + (valTreeNodes vr + 1) * K₁ := by
      simp only [valTreeNodes]; ring
    have hNodesEq₂ :
        valTreeNodes (.vnode vx vl vr) * K₂ =
          K₂ + valTreeNodes vl * K₂ + valTreeNodes vr * K₂ := by
      simp only [valTreeNodes]; ring
    rw [hNodesEq₁, hNodesEq₂]
    have hK₂ : K₂ = 2 * cfg.cVar + cfg.cTrec + (termPoly cfg N₂).eval n := rfl
    omega

/-- Theorem 4.13 (`sections/soundness.tex:201-203` & `appendices/soundness.tex:5-54`,
Fundamental Theorem):
Suppose `Γ ⊢ M : A`. Then for every environment `𝒱` satisfying `REnv cfg Γ 𝒱`, `RTerm cfg A 𝒱 M`
holds. -/
theorem fundamental_theorem (cfg : CostConfig) {Γ : Ctx} {M : Term} {A : Ty}
    (dM : Typing Γ M A) :
    ∀ {V : Env}, REnv cfg Γ V → RTerm cfg A V M := by
  induction dM with
  | var hΓ =>
    intro V hV n _
    obtain ⟨v, hv, hrv⟩ := hV.lookup hΓ
    refine ⟨v, cfg.cVar, .var hv, hrv, ?_⟩
    have hle := valPoly_eval_le_envPoly_of_getElem? cfg hv n
    simp only [termPoly, Polynomial.eval_C]
    omega
  | unitI =>
    intro V _ n _
    refine ⟨.vnull, cfg.cNull, .unitI, rfl, ?_⟩
    simp [termPoly, valPoly]
  | @arrowI Γ' Dom Cod Body dBody ih =>
    intro V hV n _
    refine ⟨.vlam V Dom Body, cfg.cLam, .arrowI, ?_, ?_⟩
    · refine ⟨V, Γ', Body, rfl, hV.envHasType, ⟨dBody⟩, fun v_arg hv_arg m hm => ?_⟩
      exact ih (.cons hv_arg hV) m hm
    · simp only [valPoly, termPoly, Polynomial.eval_add, Polynomial.eval_C]
      change cfg.cLam + ((envPoly cfg V).eval n + (termPoly cfg Body).eval n) ≤
        cfg.cLam + (termPoly cfg Body).eval n + (envPoly cfg V).eval n
      omega
  | arrowE hspΓ _ _ ihM ihN =>
    intro V hV n hn
    obtain ⟨V₁, V₂, hspV, hV₁, hV₂⟩ := hV.split hspΓ
    have hSizeSplit : envSize V = envSize V₁ + envSize V₂ := hspV.sum_map valSize
    have hPolySplit : (envPoly cfg V).eval n =
        (envPoly cfg V₁).eval n + (envPoly cfg V₂).eval n := by
      rw [envPoly_split hspV, Polynomial.eval_add]
    obtain ⟨v_M, c_M, hevalM, hrvM, hpolyM⟩ := ihM hV₁ n (by omega)
    obtain ⟨v_N, c_N, hevalN, hrvN, hpolyN⟩ := ihN hV₂ n (by omega)
    rcases hrvM with ⟨V', Γ', M', rfl, _, _, hClos⟩
    have hvM_le : envSize V' ≤ envSize V₁ := by
      simpa [valSize_vlam, ← envSize_eq_sum] using non_size_increasing hevalM
    have hvN_le : valSize v_N ≤ envSize V₂ := non_size_increasing hevalN
    have hCallSize : envSize (v_N :: V') ≤ n := by
      simp only [envSize_cons]; omega
    obtain ⟨v', c', hevalB, hrv', hpolyB⟩ := hClos v_N hrvN n hCallSize
    refine ⟨v', c_M + c_N + c' + cfg.cApp, .arrowE hspV hevalM hevalN hevalB, hrv', ?_⟩
    simp only [valPoly, Polynomial.eval_add] at hpolyM
    change c_M + ((envPoly cfg V').eval n + (termPoly cfg M').eval n) ≤ _ at hpolyM
    simp only [envPoly_cons, Polynomial.eval_add] at hpolyB
    simp only [termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
    omega
  | sumI1 A₂ _ ih =>
    intro V hV n hn
    obtain ⟨v, c, heval, hrv, hpoly⟩ := ih hV n hn
    refine ⟨.vinj1 A₂ v, c + cfg.cInj1, .sumI1 heval, Or.inl ⟨v, rfl, hrv⟩, ?_⟩
    simp only [valPoly, termPoly, Polynomial.eval_add, Polynomial.eval_C]
    omega
  | sumI2 A₁ _ ih =>
    intro V hV n hn
    obtain ⟨v, c, heval, hrv, hpoly⟩ := ih hV n hn
    refine ⟨.vinj2 A₁ v, c + cfg.cInj2, .sumI2 heval, Or.inr ⟨v, rfl, hrv⟩, ?_⟩
    simp only [valPoly, termPoly, Polynomial.eval_add, Polynomial.eval_C]
    omega
  | @sumE _ _ _ _ _ _ _ _ N₁ N₂ hspΓ _ _ _ ihM ihN₁ ihN₂ =>
    intro V hV n hn
    obtain ⟨V_M, V', hspV, hV_M, hV'⟩ := hV.split hspΓ
    have hSizeSplit : envSize V = envSize V_M + envSize V' := hspV.sum_map valSize
    have hPolySplit : (envPoly cfg V).eval n =
        (envPoly cfg V_M).eval n + (envPoly cfg V').eval n := by
      rw [envPoly_split hspV, Polynomial.eval_add]
    obtain ⟨v_M, c, hevalM, hrvM, hpolyM⟩ := ihM hV_M n (by omega)
    have hvM_le : valSize v_M ≤ envSize V_M := non_size_increasing hevalM
    rcases hrvM with ⟨v₁, rfl, hrv₁⟩ | ⟨v₂, rfl, hrv₂⟩
    · simp only [valSize_vinj1] at hvM_le
      obtain ⟨v', c', heval₁, hrv', hpoly₁⟩ := ihN₁ (.cons hrv₁ hV') n (by simp; omega)
      refine ⟨v', c + c' + cfg.cCase, .sumE1 hspV hevalM heval₁, hrv', ?_⟩
      have hMax := eval_le_polyMax_left (termPoly cfg N₁) (termPoly cfg N₂) n
      simp only [valPoly] at hpolyM
      simp only [envPoly_cons, Polynomial.eval_add] at hpoly₁
      simp only [termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
      omega
    · simp only [valSize_vinj2] at hvM_le
      obtain ⟨v', c', heval₂, hrv', hpoly₂⟩ := ihN₂ (.cons hrv₂ hV') n (by simp; omega)
      refine ⟨v', c + c' + cfg.cCase, .sumE2 hspV hevalM heval₂, hrv', ?_⟩
      have hMax := eval_le_polyMax_right (termPoly cfg N₁) (termPoly cfg N₂) n
      simp only [valPoly] at hpolyM
      simp only [envPoly_cons, Polynomial.eval_add] at hpoly₂
      simp only [termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
      omega
  | tensorI hspΓ _ _ ih₁ ih₂ =>
    intro V hV n hn
    obtain ⟨V₁, V₂, hspV, hV₁, hV₂⟩ := hV.split hspΓ
    have hSizeSplit : envSize V = envSize V₁ + envSize V₂ := hspV.sum_map valSize
    have hPolySplit : (envPoly cfg V).eval n =
        (envPoly cfg V₁).eval n + (envPoly cfg V₂).eval n := by
      rw [envPoly_split hspV, Polynomial.eval_add]
    obtain ⟨v₁, c₁, heval₁, hrv₁, hpoly₁⟩ := ih₁ hV₁ n (by omega)
    obtain ⟨v₂, c₂, heval₂, hrv₂, hpoly₂⟩ := ih₂ hV₂ n (by omega)
    refine ⟨.vpair v₁ v₂, c₁ + c₂ + cfg.cPair, .tensorI hspV heval₁ heval₂,
      ⟨v₁, v₂, rfl, hrv₁, hrv₂⟩, ?_⟩
    simp only [valPoly, termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
    omega
  | tensorE hspΓ _ _ ihM ihN =>
    intro V hV n hn
    obtain ⟨V_M, V', hspV, hV_M, hV'⟩ := hV.split hspΓ
    have hSizeSplit : envSize V = envSize V_M + envSize V' := hspV.sum_map valSize
    have hPolySplit : (envPoly cfg V).eval n =
        (envPoly cfg V_M).eval n + (envPoly cfg V').eval n := by
      rw [envPoly_split hspV, Polynomial.eval_add]
    obtain ⟨v_M, c, hevalM, hrvM, hpolyM⟩ := ihM hV_M n (by omega)
    have hvM_le : valSize v_M ≤ envSize V_M := non_size_increasing hevalM
    rcases hrvM with ⟨v₁, v₂, rfl, hrv₁, hrv₂⟩
    simp only [valSize_vpair] at hvM_le
    obtain ⟨v, c', hevalN, hrv, hpolyN⟩ :=
      ihN (.cons hrv₁ (.cons hrv₂ hV')) n (by simp; omega)
    refine ⟨v, c + c' + cfg.cLetp, .tensorE hspV hevalM hevalN, hrv, ?_⟩
    simp only [valPoly, Polynomial.eval_add] at hpolyM
    simp only [envPoly_cons, Polynomial.eval_add] at hpolyN
    simp only [termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
    omega
  | listI1 A =>
    intro V _ n _
    refine ⟨.vnil A, cfg.cNil, .listI1, rVal_list_iff.mpr .vnil, ?_⟩
    simp [valPoly, termPoly]
  | listI2 hspΓ _ _ _ ihD ihH ihT =>
    intro V hV n hn
    obtain ⟨V_d, V_h, V_t, hspV, hV_d, hV_h, hV_t⟩ := hV.split3 hspΓ
    have hSizeSplit : envSize V = envSize V_d + envSize V_h + envSize V_t :=
      hspV.sum_map valSize
    have hPolySplit : (envPoly cfg V).eval n =
        (envPoly cfg V_d).eval n + (envPoly cfg V_h).eval n + (envPoly cfg V_t).eval n := by
      rw [envPoly_split3 hspV, Polynomial.eval_add, Polynomial.eval_add]
    obtain ⟨v_d, c_d, hevalD, hrvD, hpolyD⟩ := ihD hV_d n (by omega)
    obtain ⟨v_h, c_h, hevalH, hrvH, hpolyH⟩ := ihH hV_h n (by omega)
    obtain ⟨v_t, c_t, hevalT, hrvT, hpolyT⟩ := ihT hV_t n (by omega)
    subst hrvD
    refine ⟨.vcons v_h v_t, c_d + c_h + c_t + cfg.cCons,
      .listI2 hspV hevalD hevalH hevalT,
      rVal_list_iff.mpr (.vcons hrvH (rVal_list_iff.mp hrvT)), ?_⟩
    simp only [valPoly, Polynomial.eval_zero] at hpolyD
    simp only [valPoly, termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
    omega
  | @listE _ _ _ _ _ _ M N₁ N₂ hspΓ _ _ _ ihM ihN₁ ihN₂ =>
    intro V hV n hn
    obtain ⟨V₁, V₂, hspV, hV₁, hV₂⟩ := hV.split hspΓ
    have hSizeSplit : envSize V = envSize V₁ + envSize V₂ := hspV.sum_map valSize
    have hPolySplit : (envPoly cfg V).eval n =
        (envPoly cfg V₁).eval n + (envPoly cfg V₂).eval n := by
      rw [envPoly_split hspV, Polynomial.eval_add]
    obtain ⟨v_M, c_M, hevalM, hrvM, hpolyM⟩ := ihM hV₁ n (by omega)
    have hvM_le : valSize v_M ≤ envSize V₁ := non_size_increasing hevalM
    obtain ⟨v, c, heval, hrv, hDyn⟩ :=
      lrec_dynamic_bound n (ihN₁ hV₂) (fun _ hVs => ihN₂ hVs)
        (rVal_list_iff.mp hrvM) hspV hevalM (by omega)
    refine ⟨v, c, heval, hrv, ?_⟩
    have hLenLe : valListLen v_M ≤ n := le_trans (valListLen_le_valSize v_M) (by omega)
    have hMulLe :
        valListLen v_M * (cfg.cVar + cfg.cRec + (termPoly cfg N₂).eval n) ≤
          n * (cfg.cVar + cfg.cRec + (termPoly cfg N₂).eval n) :=
      Nat.mul_le_mul_right _ hLenLe
    simp only [termPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, hPolySplit]
    omega
  | @prodI Γ' _ _ M₁ M₂ dM₁ dM₂ ih₁ ih₂ =>
    intro V hV n _
    refine ⟨.vlpair V M₁ M₂, cfg.cRecord, .prodI,
      ⟨V, Γ', M₁, M₂, rfl, hV.envHasType, ⟨dM₁⟩, ⟨dM₂⟩, ih₁ hV, ih₂ hV⟩, ?_⟩
    simp only [valPoly, termPoly, Polynomial.eval_add, Polynomial.eval_C]
    change cfg.cRecord + ((envPoly cfg V).eval n +
      (polyMax (termPoly cfg M₁) (termPoly cfg M₂)).eval n) ≤
      cfg.cRecord + (polyMax (termPoly cfg M₁) (termPoly cfg M₂)).eval n + (envPoly cfg V).eval n
    omega
  | prodE1 _ ih =>
    intro V hV n hn
    obtain ⟨v_M, c, hevalM, hrvM, hpolyM⟩ := ih hV n hn
    have hvM_le : valSize v_M ≤ envSize V := non_size_increasing hevalM
    rcases hrvM with ⟨V', _, M₁, M₂, rfl, _, _, _, h₁, _⟩
    simp only [valSize_vlpair, ← envSize_eq_sum] at hvM_le
    obtain ⟨v₁, c', heval₁, hrv₁, hpoly₁⟩ := h₁ n (le_trans hvM_le hn)
    refine ⟨v₁, c + c' + cfg.cProj1, .prodE1 hevalM heval₁, hrv₁, ?_⟩
    have hMax := eval_le_polyMax_left (termPoly cfg M₁) (termPoly cfg M₂) n
    simp only [valPoly, Polynomial.eval_add] at hpolyM
    change c + ((envPoly cfg V').eval n + (polyMax (termPoly cfg M₁) (termPoly cfg M₂)).eval n) ≤
      _ at hpolyM
    simp only [termPoly, Polynomial.eval_add, Polynomial.eval_C]
    omega
  | prodE2 _ ih =>
    intro V hV n hn
    obtain ⟨v_M, c, hevalM, hrvM, hpolyM⟩ := ih hV n hn
    have hvM_le : valSize v_M ≤ envSize V := non_size_increasing hevalM
    rcases hrvM with ⟨V', _, M₁, M₂, rfl, _, _, _, _, h₂⟩
    simp only [valSize_vlpair, ← envSize_eq_sum] at hvM_le
    obtain ⟨v₂, c', heval₂, hrv₂, hpoly₂⟩ := h₂ n (le_trans hvM_le hn)
    refine ⟨v₂, c + c' + cfg.cProj2, .prodE2 hevalM heval₂, hrv₂, ?_⟩
    have hMax := eval_le_polyMax_right (termPoly cfg M₁) (termPoly cfg M₂) n
    simp only [valPoly, Polynomial.eval_add] at hpolyM
    change c + ((envPoly cfg V').eval n + (polyMax (termPoly cfg M₁) (termPoly cfg M₂)).eval n) ≤
      _ at hpolyM
    simp only [termPoly, Polynomial.eval_add, Polynomial.eval_C]
    omega
  | stackI1 A =>
    intro V _ n _
    refine ⟨.vempty A, cfg.cEmpty, .stackI1, rVal_stack_iff.mpr .vempty, ?_⟩
    simp [valPoly, termPoly]
  | stackI2 hspΓ _ _ ihH ihT =>
    intro V hV n hn
    obtain ⟨V_h, V_t, hspV, hV_h, hV_t⟩ := hV.split hspΓ
    have hSizeSplit : envSize V = envSize V_h + envSize V_t := hspV.sum_map valSize
    have hPolySplit : (envPoly cfg V).eval n =
        (envPoly cfg V_h).eval n + (envPoly cfg V_t).eval n := by
      rw [envPoly_split hspV, Polynomial.eval_add]
    obtain ⟨v_h, c_h, hevalH, hrvH, hpolyH⟩ := ihH hV_h n (by omega)
    obtain ⟨v_t, c_t, hevalT, hrvT, hpolyT⟩ := ihT hV_t n (by omega)
    refine ⟨.vpush v_h v_t, c_h + c_t + cfg.cPush, .stackI2 hspV hevalH hevalT,
      rVal_stack_iff.mpr (.vpush hrvH (rVal_stack_iff.mp hrvT)), ?_⟩
    simp only [valPoly, termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
    omega
  | @stackE _ _ _ _ _ _ _ N₁ N₂ hspΓ _ _ _ ihM ihN₁ ihN₂ =>
    intro V hV n hn
    obtain ⟨V_M, V', hspV, hV_M, hV'⟩ := hV.split hspΓ
    have hSizeSplit : envSize V = envSize V_M + envSize V' := hspV.sum_map valSize
    have hPolySplit : (envPoly cfg V).eval n =
        (envPoly cfg V_M).eval n + (envPoly cfg V').eval n := by
      rw [envPoly_split hspV, Polynomial.eval_add]
    obtain ⟨v_M, c, hevalM, hrvM, hpolyM⟩ := ihM hV_M n (by omega)
    have hvM_le : valSize v_M ≤ envSize V_M := non_size_increasing hevalM
    cases rVal_stack_iff.mp hrvM with
    | vempty =>
      obtain ⟨v, c', heval₁, hrv, hpoly₁⟩ := ihN₁ hV' n (by omega)
      refine ⟨v, c + c' + cfg.cPop, .stackE1 hspV hevalM heval₁, hrv, ?_⟩
      have hMax := eval_le_polyMax_left (termPoly cfg N₁) (termPoly cfg N₂) n
      simp only [valPoly, Polynomial.eval_zero] at hpolyM
      simp only [termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
      omega
    | @vpush vh vt hvh hvt =>
      simp only [valSize_vpush] at hvM_le
      obtain ⟨v, c', heval₂, hrv, hpoly₂⟩ :=
        ihN₂ (.cons hvh (.cons (rVal_stack_iff.mpr hvt) hV')) n (by simp; omega)
      refine ⟨v, c + c' + cfg.cPop, .stackE2 hspV hevalM heval₂, hrv, ?_⟩
      have hMax := eval_le_polyMax_right (termPoly cfg N₁) (termPoly cfg N₂) n
      simp only [valPoly, Polynomial.eval_add] at hpolyM
      simp only [envPoly_cons, Polynomial.eval_add] at hpoly₂
      simp only [termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
      omega
  | treeI1 A =>
    intro V _ n _
    refine ⟨.vleaf A, cfg.cLeaf, .treeI1, rVal_tree_iff.mpr .vleaf, ?_⟩
    simp [valPoly, termPoly]
  | treeI2 hspΓ _ _ _ _ ihD ihX ihL ihR =>
    intro V hV n hn
    obtain ⟨V_d, V_x, V_l, V_r, hspV, hV_d, hV_x, hV_l, hV_r⟩ := hV.split4 hspΓ
    have hSizeSplit : envSize V = envSize V_d + envSize V_x + envSize V_l + envSize V_r :=
      hspV.sum_map valSize
    have hPolySplit : (envPoly cfg V).eval n =
        (envPoly cfg V_d).eval n + (envPoly cfg V_x).eval n +
        (envPoly cfg V_l).eval n + (envPoly cfg V_r).eval n := by
      rw [envPoly_split4 hspV]
      simp [Polynomial.eval_add]
    obtain ⟨v_d, c_d, hevalD, hrvD, hpolyD⟩ := ihD hV_d n (by omega)
    obtain ⟨v_x, c_x, hevalX, hrvX, hpolyX⟩ := ihX hV_x n (by omega)
    obtain ⟨v_l, c_l, hevalL, hrvL, hpolyL⟩ := ihL hV_l n (by omega)
    obtain ⟨v_r, c_r, hevalR, hrvR, hpolyR⟩ := ihR hV_r n (by omega)
    subst hrvD
    refine ⟨.vnode v_x v_l v_r, c_d + c_x + c_l + c_r + cfg.cNode,
      .treeI2 hspV hevalD hevalX hevalL hevalR,
      rVal_tree_iff.mpr (.vnode hrvX (rVal_tree_iff.mp hrvL) (rVal_tree_iff.mp hrvR)), ?_⟩
    simp only [valPoly, Polynomial.eval_zero] at hpolyD
    simp only [valPoly, termPoly, Polynomial.eval_add, Polynomial.eval_C, hPolySplit]
    omega
  | @treeE _ _ _ M N₁ N₂ _ _ _ ihM ihN₁ ihN₂ =>
    intro V hV n hn
    obtain ⟨v_M, c_M, hevalM, hrvM, hpolyM⟩ := ihM hV n hn
    have hvM_le : valSize v_M ≤ n := le_trans (non_size_increasing hevalM) hn
    obtain ⟨v, c, heval, hrv, hDyn⟩ :=
      trec_dynamic_bound n (ihN₁ .nil) (fun _ hVs => ihN₂ hVs)
        (rVal_tree_iff.mp hrvM) hevalM hvM_le
    refine ⟨v, c, heval, hrv, ?_⟩
    have hNodesLe : valTreeNodes v_M ≤ n := le_trans (valTreeNodes_le_valSize v_M) hvM_le
    have hMul₁ :
        (valTreeNodes v_M + 1) * (cfg.cTrec + (termPoly cfg N₁).eval n) ≤
          (n + 1) * (cfg.cTrec + (termPoly cfg N₁).eval n) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hNodesLe 1)
    have hMul₂ :
        valTreeNodes v_M * (2 * cfg.cVar + cfg.cTrec + (termPoly cfg N₂).eval n) ≤
          n * (2 * cfg.cVar + cfg.cTrec + (termPoly cfg N₂).eval n) :=
      Nat.mul_le_mul_right _ hNodesLe
    simp only [termPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]
    omega

/-- Every syntactically well-typed value satisfies `RVal cfg A v`, proved by strong induction on
`sizeOf v` (applying `fundamental_theorem` to closure environments). -/
theorem valTyping_rVal (cfg : CostConfig) {v : Val} {A : Ty} (dv : ValTyping v A) :
    RVal cfg A v := by
  have hMain : ∀ k : ℕ,
      (∀ {v : Val} {A : Ty}, sizeOf v < k → ValTyping v A → RVal cfg A v) ∧
      (∀ {V : Env} {Γ : Ctx}, sizeOf V < k → EnvTyping V Γ → REnv cfg Γ V) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      have ihVal : ∀ {v : Val} {A : Ty}, sizeOf v < k → ValTyping v A → RVal cfg A v :=
        ih.1
      have ihEnv : ∀ {V : Env} {Γ : Ctx}, sizeOf V < k → EnvTyping V Γ → REnv cfg Γ V :=
        ih.2
      refine ⟨?_, ?_⟩
      · intro w B hw dw
        have hwLe : sizeOf w ≤ k := Nat.lt_succ_iff.mp hw
        cases dw with
        | vdiam => exact rfl
        | vnull => exact rfl
        | @vlpair V' Γ' M₁ M₂ A₁ A₂ dV dM₁ dM₂ =>
          have hVlt : sizeOf V' < k := by simp at hwLe; omega
          have hrV : REnv cfg Γ' V' := ihEnv hVlt dV
          exact ⟨V', Γ', M₁, M₂, rfl, ⟨dV⟩, ⟨dM₁⟩, ⟨dM₂⟩,
            fundamental_theorem cfg dM₁ hrV, fundamental_theorem cfg dM₂ hrV⟩
        | vinj1 A₂ dv₁ =>
          exact Or.inl ⟨_, rfl, ihVal (by simp at hwLe; omega) dv₁⟩
        | vinj2 A₁ dv₂ =>
          exact Or.inr ⟨_, rfl, ihVal (by simp at hwLe; omega) dv₂⟩
        | vpair dv₁ dv₂ =>
          exact ⟨_, _, rfl,
            ihVal (by simp at hwLe; omega) dv₁,
            ihVal (by simp at hwLe; omega) dv₂⟩
        | @vlam V' Γ' Dom Cod Body dV dBody =>
          have hVlt : sizeOf V' < k := by simp at hwLe; omega
          have hrV : REnv cfg Γ' V' := ihEnv hVlt dV
          exact ⟨V', Γ', Body, rfl, ⟨dV⟩, ⟨dBody⟩, fun v_arg hv_arg n hn =>
            fundamental_theorem cfg dBody (.cons hv_arg hrV) n hn⟩
        | vempty Elem => exact rVal_stack_iff.mpr .vempty
        | vpush dvh dvt =>
          exact rVal_stack_iff.mpr (.vpush
            (ihVal (by simp at hwLe; omega) dvh)
            (rVal_stack_iff.mp (ihVal (by simp at hwLe; omega) dvt)))
        | vnil Elem => exact rVal_list_iff.mpr .vnil
        | vcons dvh dvt =>
          exact rVal_list_iff.mpr (.vcons
            (ihVal (by simp at hwLe; omega) dvh)
            (rVal_list_iff.mp (ihVal (by simp at hwLe; omega) dvt)))
        | vleaf Elem => exact rVal_tree_iff.mpr .vleaf
        | vnode dvx dvl dvr =>
          exact rVal_tree_iff.mpr (.vnode
            (ihVal (by simp at hwLe; omega) dvx)
            (rVal_tree_iff.mp (ihVal (by simp at hwLe; omega) dvl))
            (rVal_tree_iff.mp (ihVal (by simp at hwLe; omega) dvr)))
      · intro W Δ hW dW
        have hWLe : sizeOf W ≤ k := Nat.lt_succ_iff.mp hW
        cases dW with
        | nil => exact .nil
        | cons dv₀ dW' =>
          exact .cons
            (ihVal (by simp at hWLe; omega) dv₀)
            (ihEnv (by simp at hWLe; omega) dW')
  exact (hMain (sizeOf v + 1)).1 (Nat.lt_succ_self _) dv

/-- Every syntactically well-typed environment `𝒱 : Γ` satisfies `REnv cfg Γ 𝒱`. -/
theorem envTyping_rEnv (cfg : CostConfig) : ∀ {V : Env} {Γ : Ctx},
    EnvTyping V Γ → REnv cfg Γ V
  | _, _, .nil => .nil
  | _, _, .cons dv dV => .cons (valTyping_rVal cfg dv) (envTyping_rEnv cfg dV)

/-- Theorem 4.6 (`sections/soundness.tex:116-120`,
General Soundness):
Suppose `Γ ⊢ M : A`. Then for any `𝒱 : Γ`, there exists a value `v : A` and a cost `c ∈ ℕ` such
that `𝒱 ⊢ M ⇓_c v` and `c + P_v(size(𝒱)) ≤ P_M(size(𝒱)) + P_𝒱(size(𝒱))`. -/
theorem soundness_general (cfg : CostConfig) {Γ : Ctx} {M : Term} {A : Ty}
    (hM : HasType Γ M A) {V : Env} (hV : EnvHasType V Γ) :
    ∃ (v : Val) (c : ℕ), ValHasType v A ∧ Evals cfg V M c v ∧
      c + (valPoly cfg v).eval (envSize V) ≤
        (termPoly cfg M).eval (envSize V) + (envPoly cfg V).eval (envSize V) := by
  rcases hM with ⟨dM⟩
  rcases hV with ⟨dV⟩
  obtain ⟨v, c, heval, hrv, hpoly⟩ :=
    fundamental_theorem cfg dM (envTyping_rEnv cfg dV) (envSize V) le_rfl
  exact ⟨v, c, hrv.valHasType, heval, hpoly⟩

/-- Corollary (`sections/soundness.tex:92`): there are no closed `LFPL⁺` terms of type `⋄`. -/
theorem no_closed_diam_term (M : Term) : ¬ HasType [] M .diam := by
  intro hM
  obtain ⟨v, c, _, heval, _⟩ := soundness_general default hM ⟨.nil⟩
  exact no_closed_diam_eval hM heval

/-- Corollary (`sections/soundness.tex:92`): there are no closed minimal `LFPL` terms of type
`⋄`. -/
theorem no_closed_lfpl_diam_term (M : LFPL.Term) : ¬ LFPL.HasType [] M .diam := by
  intro hM
  exact no_closed_diam_term (ofLFPLTerm M) (ofLFPLHasType hM)

/-! ## Concrete Polynomial-Time Soundness (Theorem 4.5) -/

/-- Values of diamond-free type have zero size and zero potential-cost polynomial
(`sections/soundness.tex:159`). -/
theorem diamFree_valSize_and_valPoly_zero (cfg : CostConfig) {A : Ty} (hA : DiamFree A)
    {v : Val} (dv : ValTyping v A) :
    valSize v = 0 ∧ valPoly cfg v = 0 := by
  induction hA generalizing v with
  | unit =>
    cases dv
    simp [valPoly]
  | sum _ _ ih₁ ih₂ =>
    cases dv with
    | vinj1 _ dv₁ =>
      obtain ⟨hs, hp⟩ := ih₁ dv₁
      simp [valPoly, hs, hp]
    | vinj2 _ dv₂ =>
      obtain ⟨hs, hp⟩ := ih₂ dv₂
      simp [valPoly, hs, hp]
  | tensor _ _ ih₁ ih₂ =>
    cases dv with
    | vpair dv₁ dv₂ =>
      obtain ⟨hs₁, hp₁⟩ := ih₁ dv₁
      obtain ⟨hs₂, hp₂⟩ := ih₂ dv₂
      simp [valPoly, hs₁, hs₂, hp₁, hp₂]

/-- For a list value `v_ℓ : L(A)` with `A` diamond-free, `valSize v_ℓ` equals the semantic list
length `(dv_ℓ.sem).length` and `valPoly cfg v_ℓ = 0` (`sections/soundness.tex:159`). -/
theorem diamFree_list_valSize_and_valPoly (cfg : CostConfig) {A : Ty} (hA : DiamFree A) :
    ∀ {v_ℓ : Val} (dv_ℓ : ValTyping v_ℓ (.list A)),
      valSize v_ℓ = dv_ℓ.sem.length ∧ valPoly cfg v_ℓ = 0
  | _, .vnil _ => by simp [valPoly, ValTyping.sem]
  | _, .vcons dvh dvt => by
      obtain ⟨hsh, hph⟩ := diamFree_valSize_and_valPoly_zero cfg hA dvh
      obtain ⟨hst, hpt⟩ := diamFree_list_valSize_and_valPoly cfg hA dvt
      refine ⟨?_, ?_⟩
      · simp only [valSize_vcons, hsh, hst, ValTyping.sem, List.length_cons]
        omega
      · simp [valPoly, hph, hpt]

/-- Theorem 4.5 (`sections/soundness.tex:100-103`,
Concrete Polynomial-Time Soundness of `LFPL⁺`):
Suppose `[L(A)] ⊢ M : B` where `A` is `⋄`-free. Then there exists a polynomial `P_M ∈ ℕ[X]`
(depending only on `cfg` and `M`) such that for any value `v_ℓ : Val` representing a list of
length `n` (`(valSem hv_ℓ).length = n`), there exist a value `v : B` (`hv : ValHasType v B`) and a
cost `c ∈ ℕ` such that `[v_ℓ] ⊢ M ⇓_c v`, `c ≤ P_M.eval n`, and `⟦v⟧ = ⟦M⟧(⟦v_ℓ⟧, ·)`. -/
theorem soundness_concrete (cfg : CostConfig) {A B : Ty} {M : Term}
    (hA : DiamFree A) (hM : HasType [.list A] M B) :
    ∃ P_M : _root_.Polynomial ℕ,
      ∀ (v_ℓ : Val) (hv_ℓ : ValHasType v_ℓ (.list A)),
        ∃ (v : Val) (hv : ValHasType v B) (c : ℕ),
          Evals cfg [v_ℓ] M c v ∧
          c ≤ P_M.eval (valSem hv_ℓ).length ∧
          valSem hv = termSem hM (valSem hv_ℓ, ()) := by
  refine ⟨termPoly cfg M, fun v_ℓ hv_ℓ => ?_⟩
  let dv_ℓ := Classical.choice hv_ℓ
  have hSemIn : valSem hv_ℓ = dv_ℓ.sem := by
    rw [Subsingleton.elim hv_ℓ ⟨dv_ℓ⟩, valSem_eq]
  have hEnv : EnvHasType [v_ℓ] [.list A] := ⟨.cons dv_ℓ .nil⟩
  obtain ⟨v, c, hv, heval, hbound⟩ := soundness_general cfg hM hEnv
  obtain ⟨hSizeEq, hPolyZero⟩ := diamFree_list_valSize_and_valPoly cfg hA dv_ℓ
  have hCoh := evals_coherence hM hEnv heval
  have hpv : evals_preservation hM hEnv heval = hv := Subsingleton.elim _ _
  rw [hpv] at hCoh
  refine ⟨v, hv, c, heval, ?_, ?_⟩
  · rw [hSemIn]
    simp only [envSize_cons, envSize_nil, Nat.zero_add, hSizeEq, envPoly_cons, envPoly_nil,
      hPolyZero, add_zero, Polynomial.eval_zero] at hbound
    omega
  · rw [hCoh, hSemIn, envSem_eq (.cons dv_ℓ .nil)]
    rfl

/-- Specialization of Concrete Polynomial-Time Soundness to minimal `LFPL` terms via the canonical
embedding `ofLFPLTerm`. -/
theorem lfpl_soundness_concrete (cfg : CostConfig) {A B : LFPL.Ty} {M : LFPL.Term}
    (hA : LFPL.DiamFree A) (hM : LFPL.HasType [.list A] M B) :
    ∃ P_M : _root_.Polynomial ℕ,
      ∀ (v_ℓ : Val) (hv_ℓ : ValHasType v_ℓ (.list (ofLFPLTy A))),
        ∃ (v : Val) (hv : ValHasType v (ofLFPLTy B)) (c : ℕ),
          Evals cfg [v_ℓ] (ofLFPLTerm M) c v ∧
          c ≤ P_M.eval (valSem hv_ℓ).length ∧
          valSem hv =
            ofLFPLTpEquiv B
              (LFPL.termSem hM ((ofLFPLTpEquiv (.list A)).symm (valSem hv_ℓ), ())) := by
  obtain ⟨P_M, hSnd⟩ := soundness_concrete cfg (ofLFPLTy_diamFree hA) (ofLFPLHasType hM)
  refine ⟨P_M, fun v_ℓ hv_ℓ => ?_⟩
  obtain ⟨v, hv, c, heval, hle, hsem⟩ := hSnd v_ℓ hv_ℓ
  refine ⟨v, hv, c, heval, hle, ?_⟩
  rw [hsem]
  let dM := Classical.choice hM
  have hmEq : hM = ⟨dM⟩ := Subsingleton.elim _ _
  have hp : ofLFPLHasType hM = ⟨ofLFPLTyping dM⟩ := Subsingleton.elim _ _
  rw [hp, hmEq, termSem_eq_typing_sem (ofLFPLTyping dM), LFPL.termSem_eq_typing_sem dM]
  have hEmb := ofLFPLTyping_sem_eq dM ((ofLFPLTpEquiv (.list A)).symm (valSem hv_ℓ), ())
  rw [ofLFPLCtxMap_cons, ofLFPLCtxMap_nil, Equiv.apply_symm_apply] at hEmb
  exact hEmb

/-- Non-degenerate joint non-vacuity witness for `soundness_concrete`:
evaluating `reverse` on a 3-element binary list `[inl (), inr (), inr ()]` of type
`L(1 + 1)` terminates within `2 * 3 + 4 = 10` cost under `exampleCostConfig` and produces
`[inr (), inr (), inl ()]`. -/
theorem soundness_concrete_nonvacuous :
    let Bit := Ty.sum .unit .unit
    let v0 : Val := .vinj1 .unit .vnull
    let v1 : Val := .vinj2 .unit .vnull
    let v_in : Val := ofValList Bit [v0, v1, v1]
    ∃ (hv_in : ValHasType v_in (.list Bit)) (v_out : Val) (hv_out : ValHasType v_out (.list Bit))
      (c : ℕ),
      (valSem hv_in).length = 3 ∧
      Evals exampleCostConfig [v_in]
        (.app [true] (ofLFPLTerm (LFPL.reverseTerm (.sum .unit .unit))) (.var 0)) c v_out ∧
      c ≤ 10 ∧
      valSem hv_out = [Sum.inr (), Sum.inr (), Sum.inl ()] := by
  intro Bit v0 v1 v_in
  let dv0 : ValTyping v0 Bit := .vinj1 .unit .vnull
  let dv1 : ValTyping v1 Bit := .vinj2 .unit .vnull
  let dv_in : ValTyping v_in (.list Bit) := .vcons dv0 (.vcons dv1 (.vcons dv1 (.vnil Bit)))
  have hv_in : ValHasType v_in (.list Bit) := ⟨dv_in⟩
  have hBitDF : DiamFree Bit := .sum .unit .unit
  have hTermTy : HasType [.list Bit]
      (.app [true] (ofLFPLTerm (LFPL.reverseTerm (.sum .unit .unit))) (.var 0)) (.list Bit) :=
    ⟨.arrowE (.keepRight .nil)
      (ofLFPLTyping (LFPL.reverseTyped (.sum .unit .unit)).typing) (.var rfl)⟩
  obtain ⟨v_out, c, hv_out, heval, hbound⟩ :=
    soundness_general exampleCostConfig hTermTy ⟨.cons dv_in .nil⟩
  obtain ⟨c_ex, heval_ex⟩ :=
    reverse_evals_example exampleCostConfig (.sum .unit .unit) [v0, v1, v1]
  obtain ⟨rfl, rfl⟩ := evals_deterministic heval heval_ex
  obtain ⟨_, hRevBound⟩ := reverse_cost_bound_example (.sum .unit .unit) 3
  obtain ⟨hSizeEq, hPolyZero⟩ := diamFree_list_valSize_and_valPoly exampleCostConfig hBitDF dv_in
  have hSemLen : dv_in.sem.length = 3 := rfl
  have hLen : (valSem hv_in).length = 3 := by
    rw [valSem_eq]
    exact hSemLen
  have hcLe : c ≤ 10 := by
    simp only [envSize_cons, envSize_nil, Nat.zero_add, hSizeEq, hSemLen,
      envPoly_cons, envPoly_nil, hPolyZero, add_zero, Polynomial.eval_zero, hRevBound] at hbound
    omega
  let dv_out : ValTyping (ofValList Bit [v0, v1, v1].reverse) (.list Bit) :=
    .vcons dv1 (.vcons dv1 (.vcons dv0 (.vnil Bit)))
  have hpOut : hv_out = ⟨dv_out⟩ := Subsingleton.elim _ _
  refine ⟨hv_in, _, hv_out, c, hLen, heval, hcLe, ?_⟩
  rw [hpOut, valSem_eq dv_out]
  rfl

end LFPLPlus

end Papers.arxiv_2605_12893
