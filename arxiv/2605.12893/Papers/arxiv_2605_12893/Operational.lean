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

public import Papers.arxiv_2605_12893.ExtendedSyntax
import Mathlib.Tactic

/-!
# LFPL⁺: Operational Semantics, Determinism, Preservation, Coherence, and Size Bound

This module formalizes Subsections 4.1–4.2 (`sec:operational-semantics`, `sec:soundness-size`,
Figures 6–8) and Appendix A (`app:evaluation`, Figures 9–10) of Glover and Hoffmann,
*"LFPL: Revisited and Mechanized"* (`arXiv:2605.12893`), under standard Lean axioms:

* Operational value and environment syntax (`LFPLPlus.Val`, `LFPLPlus.Env`,
  `figures/syntax-val.tex`), value/environment typing (`ValTyping`, `EnvTyping`, `ValHasType`,
  `EnvHasType`), and value/environment denotational semantics (`valSem`, `envSem`).
* Generic cost model (`CostConfig`), all 22 big-step cost-annotated evaluation rules
  (`LFPLPlus.Evals`, `figures/app-jmt-eval.tex`), and Example 4.1 (`reverse_evals_example`).
* Theorem (`evals_deterministic`, `sections/soundness.tex:50-52`): Determinism.
* Theorem (`evals_preservation`, `sections/soundness.tex:54-56`): Type Preservation.
* Theorem (`evals_coherence`, `sections/soundness.tex:59-62`):
  Operational–Denotational Coherence.
* Value and environment sizes (`valSize`, `envSize`, `figures/size-val-env.tex`) and
  Theorem (`non_size_increasing`,
  `sections/soundness.tex:84-87`): The Non-Size-Increasing Property.
-/

public section

namespace Papers.arxiv_2605_12893

namespace LFPLPlus

/-! ## Section 4.1: Operational Values, Environments, and Big-Step Cost Semantics -/

/-- Operational value syntax of `LFPL⁺` (`figures/syntax-val.tex`). Environments `Env` are
represented as `List Val`. -/
inductive Val : Type
  | vdiam : Val
  | vnull : Val
  | vlpair : List Val → Term → Term → Val
  | vinj1 : Ty → Val → Val
  | vinj2 : Ty → Val → Val
  | vpair : Val → Val → Val
  | vlam : List Val → Ty → Term → Val
  | vempty : Ty → Val
  | vpush : Val → Val → Val
  | vnil : Ty → Val
  | vcons : Val → Val → Val
  | vleaf : Ty → Val
  | vnode : Val → Val → Val → Val

/-- Runtime environments `𝒱` represented as de Bruijn lists of `Val` (`figures/syntax-val.tex`). -/
abbrev Env : Type := List Val

mutual
  /-- Syntax-directed typing derivation `ValTyping v A` (`v : A`, `sections/soundness.tex:31`). -/
  inductive ValTyping : Val → Ty → Type
    | vdiam : ValTyping .vdiam .diam
    | vnull : ValTyping .vnull .unit
    | vlpair {V : Env} {Γ : Ctx} {M₁ M₂ : Term} {A₁ A₂ : Ty} :
        EnvTyping V Γ → Typing Γ M₁ A₁ → Typing Γ M₂ A₂ →
          ValTyping (.vlpair V M₁ M₂) (.prod A₁ A₂)
    | vinj1 {v : Val} {A₁ : Ty} (A₂ : Ty) :
        ValTyping v A₁ → ValTyping (.vinj1 A₂ v) (.sum A₁ A₂)
    | vinj2 (A₁ : Ty) {v : Val} {A₂ : Ty} :
        ValTyping v A₂ → ValTyping (.vinj2 A₁ v) (.sum A₁ A₂)
    | vpair {v₁ v₂ : Val} {A₁ A₂ : Ty} :
        ValTyping v₁ A₁ → ValTyping v₂ A₂ → ValTyping (.vpair v₁ v₂) (.tensor A₁ A₂)
    | vlam {V : Env} {Γ : Ctx} {A B : Ty} {M : Term} :
        EnvTyping V Γ → Typing (A :: Γ) M B → ValTyping (.vlam V A M) (.arrow A B)
    | vempty (A : Ty) : ValTyping (.vempty A) (.stack A)
    | vpush {vh vt : Val} {A : Ty} :
        ValTyping vh A → ValTyping vt (.stack A) → ValTyping (.vpush vh vt) (.stack A)
    | vnil (A : Ty) : ValTyping (.vnil A) (.list A)
    | vcons {vh vt : Val} {A : Ty} :
        ValTyping vh A → ValTyping vt (.list A) → ValTyping (.vcons vh vt) (.list A)
    | vleaf (A : Ty) : ValTyping (.vleaf A) (.tree A)
    | vnode {vx vl vr : Val} {A : Ty} :
        ValTyping vx A → ValTyping vl (.tree A) → ValTyping vr (.tree A) →
          ValTyping (.vnode vx vl vr) (.tree A)

  /-- Syntax-directed typing derivation `EnvTyping V Γ` (`𝒱 : Γ`). -/
  inductive EnvTyping : Env → Ctx → Type
    | nil : EnvTyping [] []
    | cons {v : Val} {V : Env} {A : Ty} {Γ : Ctx} :
        ValTyping v A → EnvTyping V Γ → EnvTyping (v :: V) (A :: Γ)
end

mutual
  /-- Unique typing and proof irrelevance for `ValTyping`. -/
  theorem ValTyping.unique_and_eq : ∀ {v : Val} {A₁ A₂ : Ty}
      (d₁ : ValTyping v A₁) (d₂ : ValTyping v A₂), A₁ = A₂ ∧ HEq d₁ d₂
    | _, _, _, .vdiam, .vdiam => ⟨rfl, HEq.rfl⟩
    | _, _, _, .vnull, .vnull => ⟨rfl, HEq.rfl⟩
    | _, _, _, .vlpair dV₁ dM₁₁ dM₂₁, .vlpair dV₂ dM₁₂ dM₂₂ => by
        obtain ⟨rfl, hV⟩ := EnvTyping.unique_and_eq dV₁ dV₂
        obtain ⟨rfl, hM₁⟩ := Typing.unique_and_eq dM₁₁ dM₁₂
        obtain ⟨rfl, hM₂⟩ := Typing.unique_and_eq dM₂₁ dM₂₂
        cases eq_of_heq hV; cases eq_of_heq hM₁; cases eq_of_heq hM₂
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .vinj1 _ dv₁, .vinj1 _ dv₂ => by
        obtain ⟨rfl, hv⟩ := ValTyping.unique_and_eq dv₁ dv₂
        cases eq_of_heq hv; exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .vinj2 _ dv₁, .vinj2 _ dv₂ => by
        obtain ⟨rfl, hv⟩ := ValTyping.unique_and_eq dv₁ dv₂
        cases eq_of_heq hv; exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .vpair d₁₁ d₂₁, .vpair d₁₂ d₂₂ => by
        obtain ⟨rfl, h₁⟩ := ValTyping.unique_and_eq d₁₁ d₁₂
        obtain ⟨rfl, h₂⟩ := ValTyping.unique_and_eq d₂₁ d₂₂
        cases eq_of_heq h₁; cases eq_of_heq h₂; exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .vlam dV₁ dM₁, .vlam dV₂ dM₂ => by
        obtain ⟨rfl, hV⟩ := EnvTyping.unique_and_eq dV₁ dV₂
        obtain ⟨rfl, hM⟩ := Typing.unique_and_eq dM₁ dM₂
        cases eq_of_heq hV; cases eq_of_heq hM; exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .vempty _, .vempty _ => ⟨rfl, HEq.rfl⟩
    | _, _, _, .vpush dh₁ dt₁, .vpush dh₂ dt₂ => by
        obtain ⟨rfl, hh⟩ := ValTyping.unique_and_eq dh₁ dh₂
        obtain ⟨_, ht⟩ := ValTyping.unique_and_eq dt₁ dt₂
        cases eq_of_heq hh; cases eq_of_heq ht; exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .vnil _, .vnil _ => ⟨rfl, HEq.rfl⟩
    | _, _, _, .vcons dh₁ dt₁, .vcons dh₂ dt₂ => by
        obtain ⟨rfl, hh⟩ := ValTyping.unique_and_eq dh₁ dh₂
        obtain ⟨_, ht⟩ := ValTyping.unique_and_eq dt₁ dt₂
        cases eq_of_heq hh; cases eq_of_heq ht; exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .vleaf _, .vleaf _ => ⟨rfl, HEq.rfl⟩
    | _, _, _, .vnode dx₁ dl₁ dr₁, .vnode dx₂ dl₂ dr₂ => by
        obtain ⟨rfl, hx⟩ := ValTyping.unique_and_eq dx₁ dx₂
        obtain ⟨_, hl⟩ := ValTyping.unique_and_eq dl₁ dl₂
        obtain ⟨_, hr⟩ := ValTyping.unique_and_eq dr₁ dr₂
        cases eq_of_heq hx; cases eq_of_heq hl; cases eq_of_heq hr; exact ⟨rfl, HEq.rfl⟩

  /-- Unique typing and proof irrelevance for `EnvTyping`. -/
  theorem EnvTyping.unique_and_eq : ∀ {V : Env} {Γ₁ Γ₂ : Ctx}
      (d₁ : EnvTyping V Γ₁) (d₂ : EnvTyping V Γ₂), Γ₁ = Γ₂ ∧ HEq d₁ d₂
    | _, _, _, .nil, .nil => ⟨rfl, HEq.rfl⟩
    | _, _, _, .cons dv₁ dV₁, .cons dv₂ dV₂ => by
        obtain ⟨rfl, hv⟩ := ValTyping.unique_and_eq dv₁ dv₂
        obtain ⟨rfl, hV⟩ := EnvTyping.unique_and_eq dV₁ dV₂
        cases eq_of_heq hv; cases eq_of_heq hV; exact ⟨rfl, HEq.rfl⟩
end

instance instSubsingletonValTyping {v : Val} {A : Ty} : Subsingleton (ValTyping v A) :=
  ⟨fun d₁ d₂ => eq_of_heq (ValTyping.unique_and_eq d₁ d₂).2⟩

instance instSubsingletonEnvTyping {V : Env} {Γ : Ctx} : Subsingleton (EnvTyping V Γ) :=
  ⟨fun d₁ d₂ => eq_of_heq (EnvTyping.unique_and_eq d₁ d₂).2⟩

/-- Extrinsic value typing judgement `v : A` (`sections/soundness.tex:31`). -/
abbrev ValHasType (v : Val) (A : Ty) : Prop := Nonempty (ValTyping v A)

/-- Extrinsic environment typing judgement `𝒱 : Γ` (`sections/soundness.tex:31`). -/
abbrev EnvHasType (V : Env) (Γ : Ctx) : Prop := Nonempty (EnvTyping V Γ)

private theorem envTyping_to_forall₂ : ∀ {V : Env} {Γ : Ctx},
    EnvTyping V Γ → List.Forall₂ ValHasType V Γ
  | _, _, .nil => .nil
  | _, _, .cons dv dV => .cons ⟨dv⟩ (envTyping_to_forall₂ dV)

theorem envHasType_iff_forall₂ {V : Env} {Γ : Ctx} :
    EnvHasType V Γ ↔ List.Forall₂ ValHasType V Γ := by
  constructor
  · rintro ⟨d⟩
    exact envTyping_to_forall₂ d
  · intro h
    induction h with
    | nil => exact ⟨.nil⟩
    | cons hv _ ih =>
      rcases hv with ⟨dv⟩
      rcases ih with ⟨dV⟩
      exact ⟨.cons dv dV⟩

theorem EnvTyping.length_eq : ∀ {V : Env} {Γ : Ctx}, EnvTyping V Γ → V.length = Γ.length
  | _, _, .nil => rfl
  | _, _, .cons _ dV => congrArg Nat.succ dV.length_eq

mutual
  /-- Denotational semantics `⟦v⟧ ∈ ⟦A⟧` of a typed value (`sections/soundness.tex:57`). -/
  @[expose] def ValTyping.sem : ∀ {v : Val} {A : Ty}, ValTyping v A → tpSem A
    | _, _, .vdiam => ()
    | _, _, .vnull => ()
    | _, _, .vlpair dV dM₁ dM₂ => (dM₁.sem dV.sem, dM₂.sem dV.sem)
    | _, _, .vinj1 _ dv => Sum.inl dv.sem
    | _, _, .vinj2 _ dv => Sum.inr dv.sem
    | _, _, .vpair d₁ d₂ => (d₁.sem, d₂.sem)
    | _, _, .vlam dV dM => fun x => dM.sem (x, dV.sem)
    | _, _, .vempty _ => []
    | _, _, .vpush dh dt => dh.sem :: dt.sem
    | _, _, .vnil _ => []
    | _, _, .vcons dh dt => dh.sem :: dt.sem
    | _, _, .vleaf _ => .leaf
    | _, _, .vnode dx dl dr => .node dx.sem dl.sem dr.sem

  /-- Denotational semantics `⟦𝒱⟧ ∈ ⟦Γ⟧` of a typed environment (`sections/soundness.tex:57`). -/
  @[expose] def EnvTyping.sem : ∀ {V : Env} {Γ : Ctx}, EnvTyping V Γ → ctxSem Γ
    | _, _, .nil => ()
    | _, _, .cons dv dV => (dv.sem, dV.sem)
end

/-- Denotation `⟦v⟧ ∈ ⟦A⟧` from `ValHasType v A`. -/
noncomputable def valSem {v : Val} {A : Ty} (hv : ValHasType v A) : tpSem A :=
  (Classical.choice hv).sem

/-- Denotation `⟦𝒱⟧ ∈ ⟦Γ⟧` from `EnvHasType V Γ`. -/
noncomputable def envSem {V : Env} {Γ : Ctx} (hV : EnvHasType V Γ) : ctxSem Γ :=
  (Classical.choice hV).sem

theorem valSem_eq {v : Val} {A : Ty} (dv : ValTyping v A) : valSem ⟨dv⟩ = dv.sem := by
  unfold valSem; congr 1; exact Subsingleton.elim _ _

theorem envSem_eq {V : Env} {Γ : Ctx} (dV : EnvTyping V Γ) : envSem ⟨dV⟩ = dV.sem := by
  unfold envSem; congr 1; exact Subsingleton.elim _ _

/-- Encoding a list of values `[v₁, ..., vₙ]` as an `LFPL⁺` operational list value
`.vcons v₁ (... (.vnil A))`. -/
@[expose] def ofValList (A : Ty) : List Val → Val
  | [] => .vnil A
  | v :: vs => .vcons v (ofValList A vs)

/-- Generic primitive-operation cost parameters `C_var, ..., C_trec ∈ ℕ`
(`sections/soundness.tex:42`, `macros/lfpl.sty:97-115`). -/
@[ext]
structure CostConfig where
  /-- Cost of variable lookup (`E-Var`). -/
  cVar : ℕ
  /-- Cost of unit introduction (`E-UnitI`). -/
  cNull : ℕ
  /-- Cost of lazy-product introduction (`E-ProdI`). -/
  cRecord : ℕ
  /-- Cost of first lazy projection (`E-ProdE1`). -/
  cProj1 : ℕ
  /-- Cost of second lazy projection (`E-ProdE2`). -/
  cProj2 : ℕ
  /-- Cost of left sum injection (`E-SumI1`). -/
  cInj1 : ℕ
  /-- Cost of right sum injection (`E-SumI2`). -/
  cInj2 : ℕ
  /-- Cost of sum elimination (`E-SumE`). -/
  cCase : ℕ
  /-- Cost of tensor introduction (`E-TensorI`). -/
  cPair : ℕ
  /-- Cost of tensor elimination (`E-TensorE`). -/
  cLetp : ℕ
  /-- Cost of lambda closure creation (`E-ArrowI`). -/
  cLam : ℕ
  /-- Cost of function application (`E-ArrowE`). -/
  cApp : ℕ
  /-- Cost of empty unbounded-stack creation (`E-StackI1`). -/
  cEmpty : ℕ
  /-- Cost of unbounded-stack push (`E-StackI2`). -/
  cPush : ℕ
  /-- Cost of unbounded-stack pop (`E-StackE`). -/
  cPop : ℕ
  /-- Cost of empty list creation (`E-ListI1`). -/
  cNil : ℕ
  /-- Cost of list cons allocation (`E-ListI2`). -/
  cCons : ℕ
  /-- Cost of one step of list recursion (`E-ListE`). -/
  cRec : ℕ
  /-- Cost of empty binary-tree leaf creation (`E-TreeI1`). -/
  cLeaf : ℕ
  /-- Cost of binary-tree node allocation (`E-TreeI2`). -/
  cNode : ℕ
  /-- Cost of one step of binary-tree recursion (`E-TreeE`). -/
  cTrec : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Cost-annotated big-step operational evaluation judgement `𝒱 ⊢ M ⇓_c v`
(`figures/jmt-eval.tex` and `figures/app-jmt-eval.tex`, all 22 rules). -/
inductive Evals (cfg : CostConfig) : Env → Term → ℕ → Val → Prop
  | var {V : Env} {i : ℕ} {v : Val} :
      V[i]? = some v → Evals cfg V (.var i) cfg.cVar v
  | unitI {V : Env} :
      Evals cfg V .null cfg.cNull .vnull
  | sumI1 {V : Env} {A₂ : Ty} {M : Term} {c : ℕ} {v : Val} :
      Evals cfg V M c v → Evals cfg V (.inj1 A₂ M) (c + cfg.cInj1) (.vinj1 A₂ v)
  | sumI2 {V : Env} {A₁ : Ty} {M : Term} {c : ℕ} {v : Val} :
      Evals cfg V M c v → Evals cfg V (.inj2 A₁ M) (c + cfg.cInj2) (.vinj2 A₁ v)
  | sumE1 {sp : List Bool} {V V_M V' : Env} {M N₁ N₂ : Term} {A₂ : Ty} {c c' : ℕ} {v v' : Val} :
      SplitBy sp V V_M V' → Evals cfg V_M M c (.vinj1 A₂ v) →
        Evals cfg (v :: V') N₁ c' v' →
          Evals cfg V (.case sp M N₁ N₂) (c + c' + cfg.cCase) v'
  | sumE2 {sp : List Bool} {V V_M V' : Env} {M N₁ N₂ : Term} {A₁ : Ty} {c c' : ℕ} {v v' : Val} :
      SplitBy sp V V_M V' → Evals cfg V_M M c (.vinj2 A₁ v) →
        Evals cfg (v :: V') N₂ c' v' →
          Evals cfg V (.case sp M N₁ N₂) (c + c' + cfg.cCase) v'
  | tensorI {sp : List Bool} {V V₁ V₂ : Env} {M₁ M₂ : Term} {c₁ c₂ : ℕ} {v₁ v₂ : Val} :
      SplitBy sp V V₁ V₂ → Evals cfg V₁ M₁ c₁ v₁ → Evals cfg V₂ M₂ c₂ v₂ →
        Evals cfg V (.pair sp M₁ M₂) (c₁ + c₂ + cfg.cPair) (.vpair v₁ v₂)
  | tensorE {sp : List Bool} {V V_M V' : Env} {M N : Term} {c c' : ℕ} {v₁ v₂ v : Val} :
      SplitBy sp V V_M V' → Evals cfg V_M M c (.vpair v₁ v₂) →
        Evals cfg (v₁ :: v₂ :: V') N c' v →
          Evals cfg V (.letp sp M N) (c + c' + cfg.cLetp) v
  | arrowI {V : Env} {A : Ty} {M : Term} :
      Evals cfg V (.lam A M) cfg.cLam (.vlam V A M)
  | arrowE {sp : List Bool} {V V₁ V₂ V' : Env} {A : Ty} {M N M' : Term}
      {c₁ c₂ c' : ℕ} {v v' : Val} :
      SplitBy sp V V₁ V₂ → Evals cfg V₁ M c₁ (.vlam V' A M') →
        Evals cfg V₂ N c₂ v → Evals cfg (v :: V') M' c' v' →
          Evals cfg V (.app sp M N) (c₁ + c₂ + c' + cfg.cApp) v'
  | listI1 {V : Env} {A : Ty} :
      Evals cfg V (.nil A) cfg.cNil (.vnil A)
  | listI2 {sp : Split3Mask} {V V_d V_h V_t : Env} {Md Mh Mt : Term}
      {c_d c_h c_t : ℕ} {v_h v_t : Val} :
      Split3By sp V V_d V_h V_t → Evals cfg V_d Md c_d .vdiam →
        Evals cfg V_h Mh c_h v_h → Evals cfg V_t Mt c_t v_t →
          Evals cfg V (.cons sp Md Mh Mt) (c_d + c_h + c_t + cfg.cCons) (.vcons v_h v_t)
  | listE1 {sp : List Bool} {V V_M V' : Env} {A : Ty} {M N₁ N₂ : Term} {c c' : ℕ} {v : Val} :
      SplitBy sp V V_M V' → Evals cfg V_M M c (.vnil A) → Evals cfg V' N₁ c' v →
        Evals cfg V (.lrec sp M N₁ N₂) (c + c' + cfg.cRec) v
  | listE2 {sp : List Bool} {V V_M V' : Env} {M N₁ N₂ : Term}
      {c c_T c' : ℕ} {v_h v_t v_T v₂ : Val} :
      SplitBy sp V V_M V' → Evals cfg V_M M c (.vcons v_h v_t) →
        Evals cfg (v_t :: V')
          (.lrec (false :: List.replicate V'.length true) (.var 0) N₁ N₂) c_T v_T →
        Evals cfg [.vdiam, v_h, v_T] N₂ c' v₂ →
          Evals cfg V (.lrec sp M N₁ N₂) (c + c_T + c' + cfg.cRec) v₂
  | prodI {V : Env} {M₁ M₂ : Term} :
      Evals cfg V (.record M₁ M₂) cfg.cRecord (.vlpair V M₁ M₂)
  | prodE1 {V V' : Env} {M M₁ M₂ : Term} {c c' : ℕ} {v : Val} :
      Evals cfg V M c (.vlpair V' M₁ M₂) → Evals cfg V' M₁ c' v →
        Evals cfg V (.proj1 M) (c + c' + cfg.cProj1) v
  | prodE2 {V V' : Env} {M M₁ M₂ : Term} {c c' : ℕ} {v : Val} :
      Evals cfg V M c (.vlpair V' M₁ M₂) → Evals cfg V' M₂ c' v →
        Evals cfg V (.proj2 M) (c + c' + cfg.cProj2) v
  | stackI1 {V : Env} {A : Ty} :
      Evals cfg V (.empty A) cfg.cEmpty (.vempty A)
  | stackI2 {sp : List Bool} {V V_h V_t : Env} {Mh Mt : Term} {c_h c_t : ℕ} {v_h v_t : Val} :
      SplitBy sp V V_h V_t → Evals cfg V_h Mh c_h v_h → Evals cfg V_t Mt c_t v_t →
        Evals cfg V (.push sp Mh Mt) (c_h + c_t + cfg.cPush) (.vpush v_h v_t)
  | stackE1 {sp : List Bool} {V V_M V' : Env} {A : Ty} {M N₁ N₂ : Term} {c c' : ℕ} {v : Val} :
      SplitBy sp V V_M V' → Evals cfg V_M M c (.vempty A) → Evals cfg V' N₁ c' v →
        Evals cfg V (.pop sp M N₁ N₂) (c + c' + cfg.cPop) v
  | stackE2 {sp : List Bool} {V V_M V' : Env} {M N₁ N₂ : Term}
      {c c' : ℕ} {v_h v_t v : Val} :
      SplitBy sp V V_M V' → Evals cfg V_M M c (.vpush v_h v_t) →
        Evals cfg (v_h :: v_t :: V') N₂ c' v →
          Evals cfg V (.pop sp M N₁ N₂) (c + c' + cfg.cPop) v
  | treeI1 {V : Env} {A : Ty} :
      Evals cfg V (.leaf A) cfg.cLeaf (.vleaf A)
  | treeI2 {sp : Split4Mask} {V V_d V_x V_l V_r : Env} {Md Mx Ml Mr : Term}
      {c_d c_x c_l c_r : ℕ} {v_x v_l v_r : Val} :
      Split4By sp V V_d V_x V_l V_r → Evals cfg V_d Md c_d .vdiam →
        Evals cfg V_x Mx c_x v_x → Evals cfg V_l Ml c_l v_l → Evals cfg V_r Mr c_r v_r →
          Evals cfg V (.node sp Md Mx Ml Mr) (c_d + c_x + c_l + c_r + cfg.cNode)
            (.vnode v_x v_l v_r)
  | treeE1 {V : Env} {A : Ty} {M N₁ N₂ : Term} {c c' : ℕ} {v : Val} :
      Evals cfg V M c (.vleaf A) → Evals cfg [] N₁ c' v →
        Evals cfg V (.trec M N₁ N₂) (c + c' + cfg.cTrec) v
  | treeE2 {V : Env} {M N₁ N₂ : Term}
      {c c_L c_R c' : ℕ} {v_x v_l v_r v_L v_R v : Val} :
      Evals cfg V M c (.vnode v_x v_l v_r) →
        Evals cfg [v_l] (.trec (.var 0) N₁ N₂) c_L v_L →
        Evals cfg [v_r] (.trec (.var 0) N₁ N₂) c_R v_R →
        Evals cfg [.vdiam, v_x, v_L, v_R] N₂ c' v →
          Evals cfg V (.trec M N₁ N₂) (c + c_L + c_R + c' + cfg.cTrec) v

/-- Operational evaluation of `revAppend` (`Example 4.1`, `sections/soundness.tex:44-46`):
for every list of values `vs`, `revAppend (ofValList A vs)` evaluates to a closure that prepends
`vs.reverse` onto any accumulator list value `acc`. -/
theorem revAppend_evals_example (cfg : CostConfig) (A : LFPL.Ty) (vs : List Val) :
    ∃ (vFn : Val) (c₁ : ℕ),
      Evals cfg [ofValList (ofLFPLTy A) vs]
        (.app [true] (ofLFPLTerm (LFPL.revAppendTerm A)) (.var 0)) c₁ vFn ∧
      ∀ ys : List Val, ∃ c₂ : ℕ,
        Evals cfg [vFn, ofValList (ofLFPLTy A) ys]
          (.app [false, true] (.var 0) (.var 0)) c₂
          (ofValList (ofLFPLTy A) (vs.reverse ++ ys)) := by
  let A' := ofLFPLTy A
  let baseBr : Term := .lam A'.list (.var 0)
  let stepBr : Term :=
    .lam A'.list
      (.app [true, true, true, false] (.var 0)
        (.cons ⟨[true, false, true], [true, false]⟩ (.var 0) (.var 0) (.var 0)))
  suffices ∀ ws : List Val, ∃ (vFn : Val) (cRec : ℕ),
      Evals cfg [ofValList A' ws] (.lrec [false] (.var 0) baseBr stepBr) cRec vFn ∧
      ∀ ys : List Val, ∃ c₂ : ℕ,
        Evals cfg [vFn, ofValList A' ys] (.app [false, true] (.var 0) (.var 0)) c₂
          (ofValList A' (ws.reverse ++ ys)) by
    obtain ⟨vFn, cRec, hRec, hApp⟩ := this vs
    refine ⟨vFn, cfg.cLam + cfg.cVar + cRec + cfg.cApp, ?_, hApp⟩
    rw [LFPL.revAppendTerm_eq]
    simpa [A', baseBr, stepBr] using
      (Evals.arrowE (cfg := cfg) (.keepRight .nil)
        (Evals.arrowI (cfg := cfg) (V := []) (A := A'.list)
          (M := .lrec [false] (.var 0) baseBr stepBr))
        (Evals.var (cfg := cfg) (V := [ofValList A' vs]) (i := 0) rfl) hRec)
  intro ws
  induction ws with
  | nil =>
    refine ⟨.vlam [] A'.list (.var 0), cfg.cVar + cfg.cLam + cfg.cRec, ?_, ?_⟩
    · exact .listE1 (.keepLeft .nil) (.var rfl) .arrowI
    · intro ys
      exact ⟨cfg.cVar + cfg.cVar + cfg.cVar + cfg.cApp,
        .arrowE (.keepLeft (.keepRight .nil)) (.var rfl) (.var rfl) (.var rfl)⟩
  | cons w ws ih =>
    obtain ⟨vTailFn, cTail, hTailRec, hTailApp⟩ := ih
    let vCur : Val := .vlam [.vdiam, w, vTailFn] A'.list
      (.app [true, true, true, false] (.var 0)
        (.cons ⟨[true, false, true], [true, false]⟩ (.var 0) (.var 0) (.var 0)))
    refine ⟨vCur, cfg.cVar + cTail + cfg.cLam + cfg.cRec, ?_, ?_⟩
    · exact .listE2 (.keepLeft .nil) (.var rfl) hTailRec .arrowI
    · intro ys
      obtain ⟨c₂, hCall⟩ := hTailApp (w :: ys)
      have hConsEval : Evals cfg [ofValList A' ys, .vdiam, w]
          (.cons ⟨[true, false, true], [true, false]⟩ (.var 0) (.var 0) (.var 0))
          (cfg.cVar + cfg.cVar + cfg.cVar + cfg.cCons)
          (ofValList A' (w :: ys)) :=
        .listI2 ⟨[ofValList A' ys, w],
          .keepRight (.keepLeft (.keepRight .nil)), .keepRight (.keepLeft .nil)⟩
          (.var rfl) (.var rfl) (.var rfl)
      cases hCall with
      | arrowE hspCall hFnVar hArgVar hBody =>
        obtain ⟨rfl, rfl⟩ :=
          SplitBy.unique hspCall (.keepLeft (.keepRight .nil))
        cases hFnVar with
        | var hfv =>
          injection hfv with hfv'
          cases hArgVar with
          | var hav =>
            injection hav with hav'
            rw [← hav'] at hBody
            have hFnInCtx : Evals cfg [vTailFn] (.var 0) cfg.cVar _ :=
              .var (by rw [List.getElem?_cons_zero, hfv'])
            have hInner : Evals cfg [ofValList A' ys, .vdiam, w, vTailFn]
                (.app [true, true, true, false] (.var 0)
                  (.cons ⟨[true, false, true], [true, false]⟩ (.var 0) (.var 0) (.var 0)))
                _
                (ofValList A' (ws.reverse ++ w :: ys)) :=
              .arrowE (.keepRight (.keepRight (.keepRight (.keepLeft .nil))))
                hFnInCtx hConsEval hBody
            have hRevEq : (w :: ws).reverse ++ ys = ws.reverse ++ w :: ys := by
              simp [List.reverse_cons, List.append_assoc]
            rw [hRevEq]
            exact ⟨_, .arrowE (.keepLeft (.keepRight .nil)) (.var rfl) (.var rfl) hInner⟩

/-- Example 4.1 (`sections/soundness.tex:44-46`):
Operational evaluation `[v_ℓ] ⊢ reverse x ⇓_c v_ℓ'` produces the exact reversed list value! -/
theorem reverse_evals_example (cfg : CostConfig) (A : LFPL.Ty) (vs : List Val) :
    ∃ c : ℕ,
      Evals cfg [ofValList (ofLFPLTy A) vs]
        (.app [true] (ofLFPLTerm (LFPL.reverseTerm A)) (.var 0)) c
        (ofValList (ofLFPLTy A) vs.reverse) := by
  obtain ⟨vFn, c₁, hEval₁, hApp⟩ := revAppend_evals_example cfg A vs
  obtain ⟨c₂, hCall⟩ := hApp []
  simp only [List.append_nil] at hCall
  cases hCall with
  | arrowE hspCall hFnVar hArgVar hBody =>
    obtain ⟨rfl, rfl⟩ := SplitBy.unique hspCall (.keepLeft (.keepRight .nil))
    cases hFnVar with
    | var hfv =>
      injection hfv with hfv'
      cases hfv'
      cases hArgVar with
      | var hav =>
        injection hav with hav'
        cases hav'
        have hRevTerm : ofLFPLTerm (LFPL.reverseTerm A) =
            .lam (ofLFPLTy A).list
              (.app [false]
                (.app [true] (ofLFPLTerm (LFPL.revAppendTerm A)) (.var 0))
                (.nil (ofLFPLTy A))) := by
          rw [LFPL.reverseTerm_eq]
          rfl
        rw [hRevTerm]
        exact ⟨_, .arrowE (.keepRight .nil) .arrowI (.var rfl)
          (.arrowE (.keepLeft .nil) hEval₁ .listI1 hBody)⟩

/-- Theorem (`sections/soundness.tex:50-52`, Determinism):
If `𝒱 ⊢ M ⇓_c v` and `𝒱 ⊢ M ⇓_{c'} v'` then `c = c'` and `v = v'`. -/
theorem evals_deterministic {cfg : CostConfig} {V : Env} {M : Term} {c c' : ℕ} {v v' : Val}
    (h₁ : Evals cfg V M c v) (h₂ : Evals cfg V M c' v') : c = c' ∧ v = v' := by
  induction h₁ generalizing c' v' with
  | var hv₁ =>
    cases h₂ with
    | var hv₂ => exact ⟨rfl, Option.some.inj (hv₁.symm.trans hv₂)⟩
  | unitI =>
    cases h₂; exact ⟨rfl, rfl⟩
  | sumI1 _ ih =>
    cases h₂ with
    | sumI1 h₂' => obtain ⟨rfl, rfl⟩ := ih h₂'; exact ⟨rfl, rfl⟩
  | sumI2 _ ih =>
    cases h₂ with
    | sumI2 h₂' => obtain ⟨rfl, rfl⟩ := ih h₂'; exact ⟨rfl, rfl⟩
  | sumE1 hsp₁ _ _ ihM ihN =>
    cases h₂ with
    | sumE1 hsp₂ hM₂ hN₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, hvinj⟩ := ihM hM₂
      injection hvinj with _ hvEq
      subst hvEq
      obtain ⟨rfl, rfl⟩ := ihN hN₂
      exact ⟨rfl, rfl⟩
    | sumE2 hsp₂ hM₂ _ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨_, hvinj⟩ := ihM hM₂
      cases hvinj
  | sumE2 hsp₁ _ _ ihM ihN =>
    cases h₂ with
    | sumE1 hsp₂ hM₂ _ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨_, hvinj⟩ := ihM hM₂
      cases hvinj
    | sumE2 hsp₂ hM₂ hN₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, hvinj⟩ := ihM hM₂
      injection hvinj with _ hvEq
      subst hvEq
      obtain ⟨rfl, rfl⟩ := ihN hN₂
      exact ⟨rfl, rfl⟩
  | tensorI hsp₁ _ _ ih₁ ih₂ =>
    cases h₂ with
    | tensorI hsp₂ h₁' h₂' =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩
  | tensorE hsp₁ _ _ ihM ihN =>
    cases h₂ with
    | tensorE hsp₂ hM₂ hN₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, hvp⟩ := ihM hM₂
      injection hvp with hv₁ hv₂
      subst hv₁ hv₂
      obtain ⟨rfl, rfl⟩ := ihN hN₂
      exact ⟨rfl, rfl⟩
  | arrowI =>
    cases h₂; exact ⟨rfl, rfl⟩
  | arrowE hsp₁ _ _ _ ihM ihN ihB =>
    cases h₂ with
    | arrowE hsp₂ hM₂ hN₂ hB₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, hvl⟩ := ihM hM₂
      injection hvl with hV' hA hM'
      subst hV' hA hM'
      obtain ⟨rfl, hvEq⟩ := ihN hN₂
      subst hvEq
      obtain ⟨rfl, rfl⟩ := ihB hB₂
      exact ⟨rfl, rfl⟩
  | listI1 =>
    cases h₂; exact ⟨rfl, rfl⟩
  | listI2 hsp₁ _ _ _ ihD ihH ihT =>
    cases h₂ with
    | listI2 hsp₂ hD₂ hH₂ hT₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := Split3By.unique hsp₁ hsp₂
      obtain ⟨rfl, _⟩ := ihD hD₂
      obtain ⟨rfl, rfl⟩ := ihH hH₂
      obtain ⟨rfl, rfl⟩ := ihT hT₂
      exact ⟨rfl, rfl⟩
  | listE1 hsp₁ _ _ ihM ihN₁ =>
    cases h₂ with
    | listE1 hsp₂ hM₂ hN₁₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, _⟩ := ihM hM₂
      obtain ⟨rfl, rfl⟩ := ihN₁ hN₁₂
      exact ⟨rfl, rfl⟩
    | listE2 hsp₂ hM₂ _ _ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨_, hc⟩ := ihM hM₂
      cases hc
  | listE2 hsp₁ _ _ _ ihM ihRec ihN₂ =>
    cases h₂ with
    | listE1 hsp₂ hM₂ _ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨_, hc⟩ := ihM hM₂
      cases hc
    | listE2 hsp₂ hM₂ hRec₂ hN₂₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, hc⟩ := ihM hM₂
      injection hc with hvh hvt
      subst hvh hvt
      obtain ⟨rfl, hvT⟩ := ihRec hRec₂
      subst hvT
      obtain ⟨rfl, rfl⟩ := ihN₂ hN₂₂
      exact ⟨rfl, rfl⟩
  | prodI =>
    cases h₂; exact ⟨rfl, rfl⟩
  | prodE1 _ _ ihM ih₁ =>
    cases h₂ with
    | prodE1 hM₂ h₁₂ =>
      obtain ⟨rfl, hvl⟩ := ihM hM₂
      injection hvl with hV' hM₁ hM₂'
      subst hV' hM₁ hM₂'
      obtain ⟨rfl, rfl⟩ := ih₁ h₁₂
      exact ⟨rfl, rfl⟩
  | prodE2 _ _ ihM ih₂ =>
    cases h₂ with
    | prodE2 hM₂ h₂₂ =>
      obtain ⟨rfl, hvl⟩ := ihM hM₂
      injection hvl with hV' hM₁ hM₂'
      subst hV' hM₁ hM₂'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂₂
      exact ⟨rfl, rfl⟩
  | stackI1 =>
    cases h₂; exact ⟨rfl, rfl⟩
  | stackI2 hsp₁ _ _ ihH ihT =>
    cases h₂ with
    | stackI2 hsp₂ hH₂ hT₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, rfl⟩ := ihH hH₂
      obtain ⟨rfl, rfl⟩ := ihT hT₂
      exact ⟨rfl, rfl⟩
  | stackE1 hsp₁ _ _ ihM ihN₁ =>
    cases h₂ with
    | stackE1 hsp₂ hM₂ hN₁₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, _⟩ := ihM hM₂
      obtain ⟨rfl, rfl⟩ := ihN₁ hN₁₂
      exact ⟨rfl, rfl⟩
    | stackE2 hsp₂ hM₂ _ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨_, hc⟩ := ihM hM₂
      cases hc
  | stackE2 hsp₁ _ _ ihM ihN₂ =>
    cases h₂ with
    | stackE1 hsp₂ hM₂ _ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨_, hc⟩ := ihM hM₂
      cases hc
    | stackE2 hsp₂ hM₂ hN₂₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, hc⟩ := ihM hM₂
      injection hc with hvh hvt
      subst hvh hvt
      obtain ⟨rfl, rfl⟩ := ihN₂ hN₂₂
      exact ⟨rfl, rfl⟩
  | treeI1 =>
    cases h₂; exact ⟨rfl, rfl⟩
  | treeI2 hsp₁ _ _ _ _ ihD ihX ihL ihR =>
    cases h₂ with
    | treeI2 hsp₂ hD₂ hX₂ hL₂ hR₂ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Split4By.unique hsp₁ hsp₂
      obtain ⟨rfl, _⟩ := ihD hD₂
      obtain ⟨rfl, rfl⟩ := ihX hX₂
      obtain ⟨rfl, rfl⟩ := ihL hL₂
      obtain ⟨rfl, rfl⟩ := ihR hR₂
      exact ⟨rfl, rfl⟩
  | treeE1 _ _ ihM ihN₁ =>
    cases h₂ with
    | treeE1 hM₂ hN₁₂ =>
      obtain ⟨rfl, _⟩ := ihM hM₂
      obtain ⟨rfl, rfl⟩ := ihN₁ hN₁₂
      exact ⟨rfl, rfl⟩
    | treeE2 hM₂ _ _ _ =>
      obtain ⟨_, hc⟩ := ihM hM₂
      cases hc
  | treeE2 _ _ _ _ ihM ihL ihR ihN₂ =>
    cases h₂ with
    | treeE1 hM₂ _ =>
      obtain ⟨_, hc⟩ := ihM hM₂
      cases hc
    | treeE2 hM₂ hL₂ hR₂ hN₂₂ =>
      obtain ⟨rfl, hc⟩ := ihM hM₂
      injection hc with hvx hvl hvr
      subst hvx hvl hvr
      obtain ⟨rfl, hvL⟩ := ihL hL₂
      subst hvL
      obtain ⟨rfl, hvR⟩ := ihR hR₂
      subst hvR
      obtain ⟨rfl, rfl⟩ := ihN₂ hN₂₂
      exact ⟨rfl, rfl⟩

/-- Splitting `EnvTyping V Γ` along `SplitBy sp V V₁ V₂` and `SplitBy sp Γ Γ₁ Γ₂` preserves
both typing and semantic splitting. -/
theorem EnvTyping.split {sp : List Bool} {V V₁ V₂ : Env} {Γ Γ₁ Γ₂ : Ctx}
    (dV : EnvTyping V Γ) (hspV : SplitBy sp V V₁ V₂) (hspΓ : SplitBy sp Γ Γ₁ Γ₂) :
    ∃ (dV₁ : EnvTyping V₁ Γ₁) (dV₂ : EnvTyping V₂ Γ₂),
      ctxSemSplit hspΓ dV.sem = (dV₁.sem, dV₂.sem) :=
  match V, Γ, dV with
  | _, _, .nil => by
      cases hspV; cases hspΓ
      exact ⟨.nil, .nil, rfl⟩
  | _, _, @EnvTyping.cons _ _ A₀ Γ₀ dv dV' => by
      cases sp with
      | nil => cases hspV
      | cons b ds =>
        cases hspV with
        | keepLeft hspV' =>
          have hex : ∃ Γ₁' : Ctx, Γ₁ = A₀ :: Γ₁' ∧ SplitBy ds Γ₀ Γ₁' Γ₂ := by
            cases hspΓ with
            | keepLeft h' => exact ⟨_, rfl, h'⟩
          rcases hex with ⟨Γ₁', rfl, hspΓ'⟩
          obtain ⟨dV₁, dV₂, hsem⟩ := EnvTyping.split dV' hspV' hspΓ'
          refine ⟨.cons dv dV₁, dV₂, ?_⟩
          rw [Subsingleton.elim hspΓ (SplitBy.keepLeft hspΓ'), ctxSemSplit_keepLeft hspΓ']
          simp only [EnvTyping.sem, hsem]
        | keepRight hspV' =>
          have hex : ∃ Γ₂' : Ctx, Γ₂ = A₀ :: Γ₂' ∧ SplitBy ds Γ₀ Γ₁ Γ₂' := by
            cases hspΓ with
            | keepRight h' => exact ⟨_, rfl, h'⟩
          rcases hex with ⟨Γ₂', rfl, hspΓ'⟩
          obtain ⟨dV₁, dV₂, hsem⟩ := EnvTyping.split dV' hspV' hspΓ'
          refine ⟨dV₁, .cons dv dV₂, ?_⟩
          rw [Subsingleton.elim hspΓ (SplitBy.keepRight hspΓ'), ctxSemSplit_keepRight hspΓ']
          simp only [EnvTyping.sem, hsem]

/-- Lookup compatibility between `EnvTyping` and `ctxSemGet`. -/
theorem EnvTyping.lookup : ∀ {V : Env} {Γ : Ctx} {i : ℕ} {v : Val} {A : Ty}
    (dV : EnvTyping V Γ), V[i]? = some v → (hΓ : Γ[i]? = some A) →
    ∃ dv : ValTyping v A, dv.sem = ctxSemGet dV.sem hΓ
  | _, _, _, _, _, .nil, hv, _ => nomatch hv
  | _, _, 0, _, _, .cons dv₀ _, hv, hΓ => by
      injection hv with hv'
      injection hΓ with hΓ'
      subst hv' hΓ'
      exact ⟨dv₀, rfl⟩
  | _ :: V', _ :: Γ', i + 1, v, A, .cons _ dV, hv, hΓ => by
      have hv' : V'[i]? = some v := by simpa using hv
      have hΓ' : Γ'[i]? = some A := by simpa using hΓ
      obtain ⟨dv, hsem⟩ := EnvTyping.lookup dV hv' hΓ'
      exact ⟨dv, hsem⟩

/-- Simultaneous Preservation + Coherence on derivations (`sections/soundness.tex:54-62`). -/
theorem evals_typing_and_coherence {cfg : CostConfig} {V : Env} {Γ : Ctx} {M : Term}
    {A : Ty} {c : ℕ} {v : Val}
    (heval : Evals cfg V M c v) (dM : Typing Γ M A) (dV : EnvTyping V Γ) :
    ∃ dv : ValTyping v A, dv.sem = dM.sem dV.sem := by
  induction heval generalizing Γ A with
  | var hv =>
    cases dM with
    | var hΓ => exact dV.lookup hv hΓ
  | unitI =>
    cases dM; exact ⟨.vnull, rfl⟩
  | @sumI1 _ A₂ _ _ _ _ ih =>
    cases dM with
    | sumI1 _ dM' =>
      obtain ⟨dv, hsem⟩ := ih dM' dV
      exact ⟨.vinj1 A₂ dv, congrArg Sum.inl hsem⟩
  | @sumI2 _ A₁ _ _ _ _ ih =>
    cases dM with
    | sumI2 _ dM' =>
      obtain ⟨dv, hsem⟩ := ih dM' dV
      exact ⟨.vinj2 A₁ dv, congrArg Sum.inr hsem⟩
  | sumE1 hspV _ _ ihM ihN₁ =>
    cases dM with
    | sumE hspΓ dM' dN₁ _ =>
      obtain ⟨dV_M, dV', hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dvinj, hsemM⟩ := ihM dM' dV_M
      cases dvinj with
      | vinj1 _ dv =>
        obtain ⟨dv', hsemN⟩ := ihN₁ dN₁ (.cons dv dV')
        refine ⟨dv', ?_⟩
        simp only [Typing.sem_sumE, hspSem, ← hsemM, ValTyping.sem]
        exact hsemN
  | sumE2 hspV _ _ ihM ihN₂ =>
    cases dM with
    | sumE hspΓ dM' _ dN₂ =>
      obtain ⟨dV_M, dV', hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dvinj, hsemM⟩ := ihM dM' dV_M
      cases dvinj with
      | vinj2 _ dv =>
        obtain ⟨dv', hsemN⟩ := ihN₂ dN₂ (.cons dv dV')
        refine ⟨dv', ?_⟩
        simp only [Typing.sem_sumE, hspSem, ← hsemM, ValTyping.sem]
        exact hsemN
  | tensorI hspV _ _ ih₁ ih₂ =>
    cases dM with
    | tensorI hspΓ dM₁ dM₂ =>
      obtain ⟨dV₁, dV₂, hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dv₁, hs₁⟩ := ih₁ dM₁ dV₁
      obtain ⟨dv₂, hs₂⟩ := ih₂ dM₂ dV₂
      refine ⟨.vpair dv₁ dv₂, ?_⟩
      simp only [Typing.sem_tensorI, hspSem, ValTyping.sem, hs₁, hs₂]
  | tensorE hspV _ _ ihM ihN =>
    cases dM with
    | tensorE hspΓ dM' dN =>
      obtain ⟨dV_M, dV', hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dvp, hsM⟩ := ihM dM' dV_M
      cases dvp with
      | vpair dv₁ dv₂ =>
        obtain ⟨dv, hsN⟩ := ihN dN (.cons dv₁ (.cons dv₂ dV'))
        refine ⟨dv, ?_⟩
        simp only [Typing.sem_tensorE, hspSem, ← hsM, ValTyping.sem]
        exact hsN
  | arrowI =>
    cases dM with
    | arrowI dM' => exact ⟨.vlam dV dM', rfl⟩
  | arrowE hspV _ _ _ ihM ihN ihB =>
    cases dM with
    | arrowE hspΓ dM' dN' =>
      obtain ⟨dV₁, dV₂, hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dvl, hsM⟩ := ihM dM' dV₁
      obtain ⟨dv, hsN⟩ := ihN dN' dV₂
      cases dvl with
      | vlam dV' dBody =>
        obtain ⟨dv', hsB⟩ := ihB dBody (.cons dv dV')
        refine ⟨dv', ?_⟩
        simp only [Typing.sem_arrowE, hspSem, ← hsM, ← hsN, ValTyping.sem]
        exact hsB
  | listI1 =>
    cases dM; exact ⟨.vnil _, rfl⟩
  | listI2 hspV _ _ _ ihD ihH ihT =>
    cases dM with
    | listI2 hspΓ dD dH dT =>
      rcases hspV with ⟨V₂₃, hv₁, hv₂⟩
      rcases hspΓ with ⟨Γ₂₃, hγ₁, hγ₂⟩
      obtain ⟨dV_d, dV₂₃, hs₁⟩ := dV.split hv₁ hγ₁
      obtain ⟨dV_h, dV_t, hs₂⟩ := dV₂₃.split hv₂ hγ₂
      obtain ⟨_, _⟩ := ihD dD dV_d
      obtain ⟨dv_h, hsH⟩ := ihH dH dV_h
      obtain ⟨dv_t, hsT⟩ := ihT dT dV_t
      refine ⟨.vcons dv_h dv_t, ?_⟩
      simp only [Typing.sem_listI2, ctxSemSplit3_eq hγ₁ hγ₂, hs₁, hs₂, ValTyping.sem, hsH, hsT]
  | listE1 hspV _ _ ihM ihN₁ =>
    cases dM with
    | listE hspΓ dM' dN₁ _ =>
      obtain ⟨dV_M, dV', hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dvnil, hsM⟩ := ihM dM' dV_M
      cases dvnil
      obtain ⟨dv, hsN₁⟩ := ihN₁ dN₁ dV'
      refine ⟨dv, ?_⟩
      simp only [Typing.sem_listE, hspSem, ← hsM, ValTyping.sem, LFPL.listIter_nil]
      exact hsN₁
  | @listE2 _ _ _ V' _ N₁ N₂ _ _ _ _ _ _ _ hspV _ _ _ ihM ihRec ihN₂ =>
    cases dM with
    | @listE _ _ _ Γ' elemTy _ _ _ _ hspΓ dM' dN₁ dN₂ =>
      obtain ⟨dV_M, dV', hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dvcons, hsM⟩ := ihM dM' dV_M
      cases dvcons with
      | vcons dv_h dv_t =>
        have hspRec : SplitBy (false :: List.replicate V'.length true)
            (Ty.list elemTy :: Γ') [Ty.list elemTy] Γ' := by
          rw [dV'.length_eq]
          exact .keepLeft (SplitBy.allRight Γ')
        let dRecTerm : Typing (Ty.list elemTy :: Γ')
            (.lrec (false :: List.replicate V'.length true) (.var 0) N₁ N₂) A :=
          .listE hspRec (.var rfl) dN₁ dN₂
        obtain ⟨dv_T, hsRec⟩ := ihRec dRecTerm (.cons dv_t dV')
        obtain ⟨dv₂, hsN₂⟩ := ihN₂ dN₂ (.cons .vdiam (.cons dv_h (.cons dv_T .nil)))
        refine ⟨dv₂, ?_⟩
        have hsRec' : dv_T.sem =
            LFPL.listIter dv_t.sem (dN₁.sem dV'.sem)
              (fun v w => dN₂.sem ((), (v, (w, ())))) := by
          rw [hsRec]
          simp only [dRecTerm, Typing.sem_listE, EnvTyping.sem]
          have hspSemRec : ctxSemSplit hspRec (dv_t.sem, dV'.sem) =
              ((dv_t.sem, ()), dV'.sem) := by
            have h1 : ∀ (Δ : Ctx) (h : SplitBy (List.replicate Δ.length true) Δ [] Δ)
                (ρ : ctxSem Δ), ctxSemSplit h ρ = ((), ρ) := by
              intro Δ h ρ
              have hp : h = SplitBy.allRight Δ := Subsingleton.elim _ _
              subst hp
              induction Δ with
              | nil => cases ρ; rfl
              | cons _ Δ ihΔ =>
                rcases ρ with ⟨x, ρ'⟩
                simp [SplitBy.allRight, ihΔ ρ']
            have hlen : V'.length = Γ'.length := dV'.length_eq
            have hSub' : SplitBy (List.replicate V'.length true) Γ' [] Γ' := by
              rw [hlen]
              exact SplitBy.allRight Γ'
            have hspEq : hspRec = .keepLeft hSub' := Subsingleton.elim _ _
            rw [hspEq, ctxSemSplit_keepLeft hSub']
            dsimp only
            suffices ∀ (k : ℕ) (_ : k = Γ'.length)
                (hSub'' : SplitBy (List.replicate k true) Γ' [] Γ'),
                ctxSemSplit hSub'' dV'.sem = ((), dV'.sem) by
              rw [this V'.length hlen hSub']
            rintro _ rfl hSub''
            exact h1 Γ' hSub'' dV'.sem
          rw [hspSemRec]
          rfl
        simp only [Typing.sem_listE, hspSem, ← hsM, ValTyping.sem, LFPL.listIter_cons, ← hsRec']
        exact hsN₂
  | prodI =>
    cases dM with
    | prodI dM₁ dM₂ => exact ⟨.vlpair dV dM₁ dM₂, rfl⟩
  | prodE1 _ _ ihM ih₁ =>
    cases dM with
    | prodE1 dM' =>
      obtain ⟨dvl, hsM⟩ := ihM dM' dV
      cases dvl with
      | vlpair dV' dM₁ _ =>
        obtain ⟨dv, hs₁⟩ := ih₁ dM₁ dV'
        refine ⟨dv, ?_⟩
        simp only [Typing.sem_prodE1, ← hsM, ValTyping.sem]
        exact hs₁
  | prodE2 _ _ ihM ih₂ =>
    cases dM with
    | prodE2 dM' =>
      obtain ⟨dvl, hsM⟩ := ihM dM' dV
      cases dvl with
      | vlpair dV' _ dM₂ =>
        obtain ⟨dv, hs₂⟩ := ih₂ dM₂ dV'
        refine ⟨dv, ?_⟩
        simp only [Typing.sem_prodE2, ← hsM, ValTyping.sem]
        exact hs₂
  | stackI1 =>
    cases dM; exact ⟨.vempty _, rfl⟩
  | stackI2 hspV _ _ ihH ihT =>
    cases dM with
    | stackI2 hspΓ dH dT =>
      obtain ⟨dV_h, dV_t, hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dv_h, hsH⟩ := ihH dH dV_h
      obtain ⟨dv_t, hsT⟩ := ihT dT dV_t
      refine ⟨.vpush dv_h dv_t, ?_⟩
      simp only [Typing.sem_stackI2, hspSem, ValTyping.sem, hsH, hsT]
  | stackE1 hspV _ _ ihM ihN₁ =>
    cases dM with
    | stackE hspΓ dM' dN₁ _ =>
      obtain ⟨dV_M, dV', hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dvemp, hsM⟩ := ihM dM' dV_M
      cases dvemp
      obtain ⟨dv, hsN₁⟩ := ihN₁ dN₁ dV'
      refine ⟨dv, ?_⟩
      simp only [Typing.sem_stackE, hspSem, ← hsM, ValTyping.sem]
      exact hsN₁
  | stackE2 hspV _ _ ihM ihN₂ =>
    cases dM with
    | stackE hspΓ dM' _ dN₂ =>
      obtain ⟨dV_M, dV', hspSem⟩ := dV.split hspV hspΓ
      obtain ⟨dvpush, hsM⟩ := ihM dM' dV_M
      cases dvpush with
      | vpush dv_h dv_t =>
        obtain ⟨dv, hsN₂⟩ := ihN₂ dN₂ (.cons dv_h (.cons dv_t dV'))
        refine ⟨dv, ?_⟩
        simp only [Typing.sem_stackE, hspSem, ← hsM, ValTyping.sem]
        exact hsN₂
  | treeI1 =>
    cases dM; exact ⟨.vleaf _, rfl⟩
  | treeI2 hspV _ _ _ _ ihD ihX ihL ihR =>
    cases dM with
    | treeI2 hspΓ dD dX dL dR =>
      rcases hspV with ⟨V₂₃₄, hv₁, V₃₄, hv₂, hv₃⟩
      rcases hspΓ with ⟨Γ₂₃₄, hγ₁, Γ₃₄, hγ₂, hγ₃⟩
      obtain ⟨dV_d, dV₂₃₄, hs₁⟩ := dV.split hv₁ hγ₁
      obtain ⟨dV_x, dV₃₄, hs₂⟩ := dV₂₃₄.split hv₂ hγ₂
      obtain ⟨dV_l, dV_r, hs₃⟩ := dV₃₄.split hv₃ hγ₃
      obtain ⟨_, _⟩ := ihD dD dV_d
      obtain ⟨dv_x, hsX⟩ := ihX dX dV_x
      obtain ⟨dv_l, hsL⟩ := ihL dL dV_l
      obtain ⟨dv_r, hsR⟩ := ihR dR dV_r
      refine ⟨.vnode dv_x dv_l dv_r, ?_⟩
      simp only [Typing.sem_treeI2, ctxSemSplit4_eq hγ₁ ⟨Γ₃₄, hγ₂, hγ₃⟩, ctxSemSplit3_eq hγ₂ hγ₃,
        hs₁, hs₂, hs₃, ValTyping.sem, hsX, hsL, hsR]
  | treeE1 _ _ ihM ihN₁ =>
    cases dM with
    | treeE dM' dN₁ _ =>
      obtain ⟨dvleaf, hsM⟩ := ihM dM' dV
      cases dvleaf
      obtain ⟨dv, hsN₁⟩ := ihN₁ dN₁ .nil
      refine ⟨dv, ?_⟩
      simp only [Typing.sem_treeE, ← hsM, ValTyping.sem, treeIter_leaf]
      exact hsN₁
  | @treeE2 _ _ N₁ N₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihM ihL ihR ihN₂ =>
    cases dM with
    | @treeE _ elemTy _ _ _ _ dM' dN₁ dN₂ =>
      obtain ⟨dvnode, hsM⟩ := ihM dM' dV
      cases dvnode with
      | vnode dv_x dv_l dv_r =>
        let dTrecVar : Typing [Ty.tree elemTy] (.trec (.var 0) N₁ N₂) A :=
          .treeE (.var rfl) dN₁ dN₂
        obtain ⟨dv_L, hsL⟩ := ihL dTrecVar (.cons dv_l .nil)
        obtain ⟨dv_R, hsR⟩ := ihR dTrecVar (.cons dv_r .nil)
        obtain ⟨dv, hsN₂⟩ :=
          ihN₂ dN₂ (.cons .vdiam (.cons dv_x (.cons dv_L (.cons dv_R .nil))))
        refine ⟨dv, ?_⟩
        simp only [dTrecVar, Typing.sem_treeE, Typing.sem_var, EnvTyping.sem] at hsL hsR ⊢
        change dv_L.sem = treeIter dv_l.sem (dN₁.sem ())
          (fun vx vl vr => dN₂.sem ((), vx, vl, vr, ())) at hsL
        change dv_R.sem = treeIter dv_r.sem (dN₁.sem ())
          (fun vx vl vr => dN₂.sem ((), vx, vl, vr, ())) at hsR
        rw [← hsM, ValTyping.sem, treeIter_node, ← hsL, ← hsR]
        exact hsN₂

/-- Theorem (`sections/soundness.tex:54-56`, Preservation):
If `Γ ⊢ M : A`, `𝒱 : Γ`, and `𝒱 ⊢ M ⇓_c v`, then `v : A`. -/
theorem evals_preservation {cfg : CostConfig} {Γ : Ctx} {M : Term} {A : Ty}
    {V : Env} {c : ℕ} {v : Val}
    (hM : HasType Γ M A) (hV : EnvHasType V Γ) (heval : Evals cfg V M c v) :
    ValHasType v A := by
  rcases hM with ⟨dM⟩
  rcases hV with ⟨dV⟩
  obtain ⟨dv, _⟩ := evals_typing_and_coherence heval dM dV
  exact ⟨dv⟩

/-- Theorem (`sections/soundness.tex:59-62`, Coherence):
If `Γ ⊢ M : A`, `𝒱 : Γ`, and `𝒱 ⊢ M ⇓_c v`, then `⟦v⟧ = ⟦M⟧(⟦𝒱⟧)`. -/
theorem evals_coherence {cfg : CostConfig} {Γ : Ctx} {M : Term} {A : Ty}
    {V : Env} {c : ℕ} {v : Val}
    (hM : HasType Γ M A) (hV : EnvHasType V Γ) (heval : Evals cfg V M c v) :
    valSem (evals_preservation hM hV heval) = termSem hM (envSem hV) := by
  rcases hM with ⟨dM⟩
  rcases hV with ⟨dV⟩
  obtain ⟨dv, hsem⟩ := evals_typing_and_coherence heval dM dV
  have hp : evals_preservation ⟨dM⟩ ⟨dV⟩ heval = ⟨dv⟩ := Subsingleton.elim _ _
  rw [hp, valSem_eq, termSem_eq_typing_sem, envSem_eq]
  exact hsem

/-! ## Section 4.2: Size of Values/Environments and The Non-Size-Increasing Property -/

/-- Size `size(v) ∈ ℕ` of an operational value (`figures/size-val-env.tex`), counting the diamonds
contained within `v`. -/
@[expose] def valSize : Val → ℕ
  | .vdiam => 1
  | .vnull => 0
  | .vlpair V _ _ => (V.map valSize).sum
  | .vinj1 _ v => valSize v
  | .vinj2 _ v => valSize v
  | .vpair v₁ v₂ => valSize v₁ + valSize v₂
  | .vlam V _ _ => (V.map valSize).sum
  | .vempty _ => 0
  | .vpush vh vt => valSize vh + valSize vt
  | .vnil _ => 0
  | .vcons vh vt => 1 + valSize vh + valSize vt
  | .vleaf _ => 0
  | .vnode vx vl vr => 1 + valSize vx + valSize vl + valSize vr

@[simp]
theorem valSize_vdiam : valSize .vdiam = 1 := by simp [valSize]

@[simp]
theorem valSize_vnull : valSize .vnull = 0 := by simp [valSize]

@[simp]
theorem valSize_vlpair (V : Env) (M₁ M₂ : Term) :
    valSize (.vlpair V M₁ M₂) = (V.map valSize).sum := by simp [valSize]

@[simp]
theorem valSize_vinj1 (A₂ : Ty) (v : Val) : valSize (.vinj1 A₂ v) = valSize v := by simp [valSize]

@[simp]
theorem valSize_vinj2 (A₁ : Ty) (v : Val) : valSize (.vinj2 A₁ v) = valSize v := by simp [valSize]

@[simp]
theorem valSize_vpair (v₁ v₂ : Val) :
    valSize (.vpair v₁ v₂) = valSize v₁ + valSize v₂ := by simp [valSize]

@[simp]
theorem valSize_vlam (V : Env) (A : Ty) (M : Term) :
    valSize (.vlam V A M) = (V.map valSize).sum := by simp [valSize]

@[simp]
theorem valSize_vempty (A : Ty) : valSize (.vempty A) = 0 := by simp [valSize]

@[simp]
theorem valSize_vpush (vh vt : Val) :
    valSize (.vpush vh vt) = valSize vh + valSize vt := by simp [valSize]

@[simp]
theorem valSize_vnil (A : Ty) : valSize (.vnil A) = 0 := by simp [valSize]

@[simp]
theorem valSize_vcons (vh vt : Val) :
    valSize (.vcons vh vt) = 1 + valSize vh + valSize vt := by simp [valSize]

@[simp]
theorem valSize_vleaf (A : Ty) : valSize (.vleaf A) = 0 := by simp [valSize]

@[simp]
theorem valSize_vnode (vx vl vr : Val) :
    valSize (.vnode vx vl vr) = 1 + valSize vx + valSize vl + valSize vr := by simp [valSize]

/-- Size `size(𝒱) ∈ ℕ` of an operational environment (`figures/size-val-env.tex`). -/
@[expose] def envSize (V : Env) : ℕ :=
  (V.map valSize).sum

theorem envSize_eq_sum (V : Env) : envSize V = (V.map valSize).sum := rfl

@[simp]
theorem envSize_nil : envSize [] = 0 := rfl

@[simp]
theorem envSize_cons (v : Val) (V : Env) : envSize (v :: V) = envSize V + valSize v := by
  simp [envSize, Nat.add_comm]

theorem valSize_le_envSize_of_getElem? {V : Env} {i : ℕ} {v : Val} (h : V[i]? = some v) :
    valSize v ≤ envSize V := by
  have hmem : v ∈ V := List.mem_of_getElem? h
  exact List.le_sum_of_mem (List.mem_map_of_mem hmem)

/-- Theorem (`sections/soundness.tex:84-90`,
The Non-Size-Increasing Property):
For all environments `𝒱`, terms `M`, values `v`, and costs `c` such that `𝒱 ⊢ M ⇓_c v`, we have
`size(v) ≤ size(𝒱)` (proved by rule induction on `𝒱 ⊢ M ⇓_c v`). -/
theorem non_size_increasing {cfg : CostConfig} {V : Env} {M : Term} {c : ℕ} {v : Val}
    (heval : Evals cfg V M c v) : valSize v ≤ envSize V := by
  induction heval with
  | var hv => exact valSize_le_envSize_of_getElem? hv
  | unitI => simp
  | sumI1 _ ih => simpa using ih
  | sumI2 _ ih => simpa using ih
  | sumE1 hsp _ _ ihM ihN =>
    have hsum := hsp.sum_map valSize
    simp only [valSize] at ihM
    simp only [envSize_cons] at ihN
    simp only [envSize] at ihM ihN ⊢
    omega
  | sumE2 hsp _ _ ihM ihN =>
    have hsum := hsp.sum_map valSize
    simp only [valSize] at ihM
    simp only [envSize_cons] at ihN
    simp only [envSize] at ihM ihN ⊢
    omega
  | tensorI hsp _ _ ih₁ ih₂ =>
    have hsum := hsp.sum_map valSize
    simp only [valSize, envSize] at ih₁ ih₂ ⊢
    omega
  | tensorE hsp _ _ ihM ihN =>
    have hsum := hsp.sum_map valSize
    simp only [valSize] at ihM
    simp only [envSize_cons] at ihN
    simp only [envSize] at ihM ihN ⊢
    omega
  | arrowI => simp [envSize]
  | arrowE hsp _ _ _ ihM ihN ihB =>
    have hsum := hsp.sum_map valSize
    simp only [valSize] at ihM
    simp only [envSize_cons] at ihB
    simp only [envSize] at ihM ihN ihB ⊢
    omega
  | listI1 => simp
  | listI2 hsp _ _ _ ihD ihH ihT =>
    have hsum := hsp.sum_map valSize
    simp only [valSize, envSize] at ihD ihH ihT ⊢
    omega
  | listE1 hsp _ _ _ ihN₁ =>
    have hsum := hsp.sum_map valSize
    simp only [envSize] at ihN₁ ⊢
    omega
  | listE2 hsp _ _ _ ihM ihRec ihN₂ =>
    have hsum := hsp.sum_map valSize
    simp only [valSize] at ihM
    simp only [envSize_cons, envSize_nil, valSize] at ihRec ihN₂
    simp only [envSize] at ihM ihRec ihN₂ ⊢
    omega
  | prodI => simp [envSize]
  | prodE1 _ _ ihM ih₁ =>
    simp only [valSize, envSize] at ihM ih₁ ⊢
    omega
  | prodE2 _ _ ihM ih₂ =>
    simp only [valSize, envSize] at ihM ih₂ ⊢
    omega
  | stackI1 => simp
  | stackI2 hsp _ _ ihH ihT =>
    have hsum := hsp.sum_map valSize
    simp only [valSize, envSize] at ihH ihT ⊢
    omega
  | stackE1 hsp _ _ _ ihN₁ =>
    have hsum := hsp.sum_map valSize
    simp only [envSize] at ihN₁ ⊢
    omega
  | stackE2 hsp _ _ ihM ihN₂ =>
    have hsum := hsp.sum_map valSize
    simp only [valSize] at ihM
    simp only [envSize_cons] at ihN₂
    simp only [envSize] at ihM ihN₂ ⊢
    omega
  | treeI1 => simp
  | treeI2 hsp _ _ _ _ ihD ihX ihL ihR =>
    have hsum := hsp.sum_map valSize
    simp only [valSize, envSize] at ihD ihX ihL ihR ⊢
    omega
  | treeE1 _ _ _ ihN₁ =>
    simp only [envSize_nil] at ihN₁
    omega
  | treeE2 _ _ _ _ ihM ihL ihR ihN₂ =>
    simp only [valSize] at ihM
    simp only [envSize_cons, envSize_nil, valSize] at ihL ihR ihN₂
    simp only [envSize] at ihM ⊢
    omega

/-- Combined Preservation and Non-Size-Increasing statement (`sections/soundness.tex:84-87`):
when `Γ ⊢ M : A`, `𝒱 : Γ`, and `𝒱 ⊢ M ⇓_c v`, the output value `v` has type `A` and
`size(v) ≤ size(𝒱)`. -/
theorem evals_typed_non_size_increasing {cfg : CostConfig} {Γ : Ctx} {M : Term} {A : Ty}
    {V : Env} {v : Val} {c : ℕ}
    (hM : HasType Γ M A) (hV : EnvHasType V Γ) (heval : Evals cfg V M c v) :
    ValHasType v A ∧ valSize v ≤ envSize V :=
  ⟨evals_preservation hM hV heval, non_size_increasing heval⟩

/-- Operational corollary (`sections/soundness.tex:92`): no closed `LFPL⁺` term of type `⋄` can
evaluate to a value, because `size(vdiam) = 1 > 0 = size(·)`. (Combined with `soundness_general` in
`Soundness.lean`, this immediately yields `¬ HasType [] M .diam`.) -/
theorem no_closed_diam_eval {cfg : CostConfig} {M : Term} {c : ℕ} {v : Val}
    (hM : HasType [] M .diam) (heval : Evals cfg [] M c v) : False := by
  have hv : ValHasType v .diam := evals_preservation hM ⟨.nil⟩ heval
  rcases hv with ⟨dv⟩
  cases dv
  have hsize := non_size_increasing heval
  simp [envSize] at hsize

end LFPLPlus

end Papers.arxiv_2605_12893
