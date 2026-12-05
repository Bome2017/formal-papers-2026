module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leni Aniva, Iori Oikawa, David Dill, Clark
   Barrett, "Nazrin: An Atomic Neural Proof Automation Tactic in Lean 4", arXiv:2602.18767v1,
   https://arxiv.org/abs/2602.18767v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18767.Expr
public import Papers.arxiv_2602_18767.GoalState
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup

/-!
# Atomic Tactics, Action-Space Finiteness, Operational Semantics, and Four Properties

This module formalizes Section 4.1, Table 1, Figures 2–3, and Table 2 of `arXiv:2602.18767`
(`main.tex`, lines 460–744 and 918–955):

- Complete set of atomic tactics (`AtomicTactic`) covering all built-in rules (Figure 2),
  synthetic rules (Figure 3), positional rules `rewritePos` / `generalizeAt` (`main.tex:695–725`),
  and Table 1's `.proj` rule.
- The 7 tactic grades (`TacticGrade`, Table 2, `main.tex:918–955`).
- Finiteness of the valid atomic tactic action space for any finite environment and goal
  (`validAtomicTactics_finite`, `main.tex:500–515, 670–673`), contrasted with the infinitude
  of non-atomic `simp` premise lists and `conv` navigation sequences (`nonAtomic_simp_infinite`,
  `nonAtomic_conv_infinite`, `main.tex:501–505`).
- Deterministic metavariable-assigning operational semantics (`stepTactic`) and proofs of all
  four properties relied upon in Section 4.1 (`main.tex:727–739`):
  1. Invariance (`stepTactic_invariance`)
  2. Completeness (`stepTactic_completeness`)
  3. Progress (`stepTactic_progress`)
  4. Determinism (`stepTactic_determinism`)
  together with preservation of `GoalState.WellFormed` (`stepTactic_preserves_wellFormed`).
-/

public section

namespace Papers.arxiv_2602_18767

/-- Reserved constant IDs for kernel combinators used in Figures 2–3 (`Eq.refl`, `Eq.mp`,
`Eq.mpr`, `congrArg`, `congrFun`, `decide`, `contradict`, `rec`). -/
@[expose] def eqReflConst : ℕ := 900001
/-- Reserved constant ID for `Eq.mp` (used by `motivatedApply`, Figure 3). -/
@[expose] def eqMpConst : ℕ := 900002
/-- Reserved constant ID for `Eq.mpr` (used by `rewritePos`, Listing 1 / Section 4.1). -/
@[expose] def eqMprConst : ℕ := 900003
/-- Reserved constant ID for `congrArg` (used by `congruenceArg`, Figure 3). -/
@[expose] def congrArgConst : ℕ := 900004
/-- Reserved constant ID for `congrFun` (used by `congruenceFun`, Figure 3). -/
@[expose] def congrFunConst : ℕ := 900005
/-- Reserved constant ID for `decide` proof term (Figure 2). -/
@[expose] def decideConst : ℕ := 900006
/-- Reserved constant ID for `contradict` proof term (Figure 2). -/
@[expose] def contradictConst : ℕ := 900007
/-- Reserved constant ID for `Eq` head symbol. -/
@[expose] def eqConst : ℕ := 900008

/-- Specification of an equational rewrite lemma `h : conds → lhs = rhs` (`main.tex:697–706,
961–964`). -/
@[ext] structure RewriteRule : Type where
  /-- Left-hand side expression of the equation. -/
  lhs : NExpr
  /-- Right-hand side expression of the equation. -/
  rhs : NExpr
  /-- Side-condition targets generated when rewriting (`main.tex:961–964`). -/
  sideConds : List NExpr
  deriving DecidableEq, Repr

/-- Proof environment supplying finite premises, recursors, projections, rewrite lemmas,
default inhabitants, and normalization steps (`main.tex:272–276, 540–688`). -/
structure TacticEnv : Type where
  /-- Finite set of available global constant identifiers (premises). -/
  premises : Finset ℕ
  /-- Parameter count (`n`) for `apply(f)` / `motivatedApply(f)` on constant `f`. -/
  constArity : ℕ → ℕ
  /-- Argument domain types for `apply(f)` / `motivatedApply(f)`. -/
  constArgTypes : ℕ → List NExpr
  /-- Result codomain type `B` for `motivatedApply(f)` (Figure 3). -/
  constCodomain : ℕ → NExpr
  /-- Finite set of available recursor IDs for `induction`. -/
  recursors : Finset ℕ
  /-- Number of minor premises for each recursor. -/
  recMinors : ℕ → ℕ
  /-- Number of constructors for `cases` on a hypothesis type. -/
  casesCtors : NExpr → ℕ
  /-- Finite set of `(structId, fieldIdx)` projections (Table 1 `.proj`). -/
  structProjs : Finset (ℕ × ℕ)
  /-- Optional equational rewrite rule attached to a premise constant ID. -/
  rewriteRule : ℕ → Option RewriteRule
  /-- Whether a target is decidable by `decide` (Figure 2). -/
  isDecidable : NExpr → Bool
  /-- Whether a goal context and target contain a contradiction (Figure 2). -/
  hasContradiction : Goal → Bool
  /-- Default inhabitant generated by `inhabit` (Figure 3; `main.tex:516–517`). -/
  defaultInhabitant : NExpr → Option NExpr
  /-- Single typeclass unfolding step for `normalize` (Figure 3; `main.tex:626–629`). -/
  normalizeStep : NExpr → Option NExpr

/-- The atomic tactic action set of Section 4.1 (Figures 2–3, Table 1, and positional rules,
`main.tex:551–725`). -/
inductive AtomicTactic : Type
  /-- Built-in `intro`: introduce a bound variable for `∀ x : X, Y` (Figure 2). -/
  | intro
  /-- Built-in `exact(x)` for a free variable `x` in context (Figure 2). -/
  | exactFVar (fvarId : ℕ)
  /-- Built-in `exact(c)` for a constant `c` (Figure 2). -/
  | exactConst (constId : ℕ)
  /-- Built-in `decide` (Figure 2). -/
  | decide
  /-- Built-in `contradiction` (Figure 2). -/
  | contradiction
  /-- Built-in `rfl` (Figure 2). -/
  | rfl
  /-- Built-in `assumption` selecting context hypothesis index `idx` (Figure 2). -/
  | assumption (hypIdx : ℕ)
  /-- Built-in `apply(f)` (Figure 2). -/
  | apply (constId : ℕ)
  /-- Built-in `cases(m)` on free variable `fvarId` (Figure 2). -/
  | cases (fvarId : ℕ)
  /-- Built-in `induction(m, r)` on free variable `fvarId` with recursor `recId` (Figure 2). -/
  | induction (fvarId recId : ℕ)
  /-- Built-in `revert(i)` reverting context hypothesis at index `hypIdx` (Figure 2). -/
  | revert (hypIdx : ℕ)
  /-- Projection step matching Table 1 `.proj` (`apply`/`cases`). -/
  | projApply (structId fieldIdx : ℕ)
  /-- Synthetic `pi`: generate raw `∀ x : ?X, ?z` (Figure 3). -/
  | pi
  /-- Synthetic `inhabit`: close goal with default inhabitant (Figure 3). -/
  | inhabit
  /-- Synthetic `reduceBeta`: β-reduce subexpressions in target (Figure 3). -/
  | reduceBeta
  /-- Synthetic `normalize`: unfold typeclass calls in target (Figure 3). -/
  | normalize
  /-- Synthetic `tailArg`: raw unary application `?f ?x` (Figure 3). -/
  | tailArg
  /-- Synthetic `motivatedApply(f)`: apply `f` via equality conduit `?c` (Figure 3). -/
  | motivatedApply (constId : ℕ)
  /-- Synthetic `congruenceArg` (Figure 3). -/
  | congruenceArg
  /-- Synthetic `congruenceFun` (Figure 3). -/
  | congruenceFun
  /-- Positional `rewritePos(heq, locus, symm)` acting on the target (Semi-retrograde). -/
  | rewritePosTarget (eqId : ℕ) (locus : Locus) (symm : Bool)
  /-- Positional `rewritePos(heq, locus, symm)` acting on hypothesis `hypIdx` (Semi-prograde). -/
  | rewritePosHyp (hypIdx eqId : ℕ) (locus : Locus) (symm : Bool)
  /-- Positional `generalizeAt(locus)` abstracting a subexpression of target (`main.tex:708`). -/
  | generalizeAt (locus : Locus)
  deriving DecidableEq, Repr

/-- The 7 tactic grade categories from Table 2 (`main.tex:918–955`). -/
inductive TacticGrade : Type
  /-- Closes a goal completely (e.g., `decide`, `rfl`, `exact`, `assumption`, `inhabit`). -/
  | terminal
  /-- Acts on an entire free variable (e.g., `cases`). -/
  | holoPrograde
  /-- Acts on the entire target (e.g., `apply`, `intro`, `pi`, `tailArg`). -/
  | holoRetrograde
  /-- Acts on both target and free variable (e.g., `revert`, `induction`). -/
  | holoBigrade
  /-- Acts on a subexpression of a free variable (e.g., `rewritePosHyp`). -/
  | semiPrograde
  /-- Acts on a subexpression of the target (e.g., `rewritePosTarget`, `generalizeAt`). -/
  | semiRetrograde
  /-- Acts on parts of both target and free variables (e.g., `normalize`, `reduceBeta`). -/
  | semiBigrade
  deriving DecidableEq, Repr

/-- Assign each atomic tactic its Table 2 grade (`main.tex:936–955`). -/
@[expose] def AtomicTactic.grade : AtomicTactic → TacticGrade
  | .exactFVar _ | .exactConst _ | .decide | .contradiction | .rfl
  | .assumption _ | .inhabit => .terminal
  | .cases _ => .holoPrograde
  | .intro | .apply _ | .projApply _ _ | .pi | .tailArg
  | .motivatedApply _ | .congruenceArg | .congruenceFun => .holoRetrograde
  | .revert _ | .induction _ _ => .holoBigrade
  | .rewritePosHyp _ _ _ _ => .semiPrograde
  | .rewritePosTarget _ _ _ | .generalizeAt _ => .semiRetrograde
  | .reduceBeta | .normalize => .semiBigrade

/-! ### Action-Space Finiteness (`main.tex:500–515, 670–673, 1103–1104`) -/

/-- Parameterless atomic tactics (fixed finite set of 10 tactics). -/
@[expose] def parameterlessTactics : Finset AtomicTactic :=
  { .intro, .decide, .contradiction, .rfl, .pi, .inhabit, .reduceBeta, .normalize,
    .tailArg, .congruenceArg, .congruenceFun }

/-- Explicit finite set of all syntactically valid atomic tactics for goal `g` in environment
`env` (`main.tex:500–515, 670–673`). -/
@[expose] def validAtomicTactics (env : TacticEnv) (g : Goal) : Finset AtomicTactic :=
  let fvs := g.ctxFVars
  let idxs := Finset.range g.ctx.length
  let prems := env.premises
  let targetLoci := g.target.loci
  let hypRewriteLoci : Finset (ℕ × Locus) :=
    (g.ctx.zipIdx.map fun ⟨h, i⟩ => (h.ty.loci.image fun p => (i, p))).foldr (· ∪ ·) ∅
  parameterlessTactics
    ∪ fvs.image AtomicTactic.exactFVar
    ∪ prems.image AtomicTactic.exactConst
    ∪ idxs.image AtomicTactic.assumption
    ∪ prems.image AtomicTactic.apply
    ∪ fvs.image AtomicTactic.cases
    ∪ (fvs ×ˢ env.recursors).image (fun p => AtomicTactic.induction p.1 p.2)
    ∪ idxs.image AtomicTactic.revert
    ∪ env.structProjs.image (fun p => AtomicTactic.projApply p.1 p.2)
    ∪ prems.image AtomicTactic.motivatedApply
    ∪ ((prems ×ˢ targetLoci) ×ˢ ({false, true} : Finset Bool)).image
        (fun p => AtomicTactic.rewritePosTarget p.1.1 p.1.2 p.2)
    ∪ ((hypRewriteLoci ×ˢ prems) ×ˢ ({false, true} : Finset Bool)).image
        (fun p => AtomicTactic.rewritePosHyp p.1.1.1 p.1.2 p.1.1.2 p.2)
    ∪ targetLoci.image AtomicTactic.generalizeAt

/-- Atomic action-space finiteness (`main.tex:500–515, 670–673, 1103–1104`): for any finite
environment and goal, the subtype of valid atomic tactics is finite. -/
theorem validAtomicTactics_finite (env : TacticEnv) (g : Goal) :
    Finite { t : AtomicTactic // t ∈ validAtomicTactics env g } :=
  Finset.finite_toSet (validAtomicTactics env g)

/-- Non-atomic contrast 1 (`main.tex:502–503`): when the environment contains at least one
premise, the `simp` tactic parameter space (arbitrary-length premise lists) is infinite. -/
theorem nonAtomic_simp_infinite {env : TacticEnv} (hne : env.premises.Nonempty) :
    Infinite (List { c : ℕ // c ∈ env.premises }) := by
  rcases hne with ⟨c, hc⟩
  refine Infinite.of_injective (fun n : ℕ => List.replicate n ⟨c, hc⟩) ?_
  intro n m h
  have hlen := congrArg List.length h
  simpa using hlen

/-- Non-atomic contrast 2 (`main.tex:503–505`): the `conv` tactic navigation space
(arbitrary-length sequences of expression directions) is infinite. -/
theorem nonAtomic_conv_infinite : Infinite Locus := by
  refine Infinite.of_injective (fun n : ℕ => List.replicate n Dir.fn) ?_
  intro n m h
  have hlen := congrArg List.length h
  simpa using hlen

/-! ### Operational Semantics and the Four Properties (`main.tex:551–739`) -/

/-- Single β-reduction pass reducing top-level and nested `(λ _ : _, body) arg` redexes
(`reduceBeta`, Figure 3, `main.tex:621–624`). -/
@[expose] def NExpr.reduceBetaPass : NExpr → NExpr
  | .app (.lam _ _ body) arg => (body.reduceBetaPass).open' arg.reduceBetaPass
  | .app f a => .app f.reduceBetaPass a.reduceBetaPass
  | .lam n d b => .lam n d.reduceBetaPass b.reduceBetaPass
  | .forallE n d b => .forallE n d.reduceBetaPass b.reduceBetaPass
  | .letE n t v b => .letE n t.reduceBetaPass v.reduceBetaPass b.reduceBetaPass
  | .mdata md b => .mdata md b.reduceBetaPass
  | .proj s i b => .proj s i b.reduceBetaPass
  | e => e

/-- Build nested function applications `f a₁ ... aₙ`. -/
@[expose] def NExpr.mkAppN (f : NExpr) : List NExpr → NExpr
  | [] => f
  | a :: as => (NExpr.app f a).mkAppN as

/-- Build a chain of fresh metavariable goals starting at `baseId` from a list of `(ctx, target)`
pairs. -/
@[expose] def mkFreshGoals (baseId : ℕ) : List (List Hyp × NExpr) → List Goal
  | [] => []
  | (ctx, ty) :: rest => ⟨baseId, ctx, ty⟩ :: mkFreshGoals (baseId + 1) rest

/-- Local transition outcome returned by an atomic tactic acting on a single goal `?g`. -/
structure TacticOutcome : Type where
  /-- Proof term assigned to the discharged/transformed goal `?g`. -/
  assignment : NExpr
  /-- Descendant goals spawned with fresh metavariable IDs. -/
  newGoals : List Goal
  /-- Updated fresh metavariable counter. -/
  nextMVar' : ℕ
  /-- Updated fresh free-variable counter. -/
  nextFVar' : ℕ

/-- Local well-formedness invariant on a `TacticOutcome` relative to `(s, g)`. -/
structure TacticOutcome.ValidFor (out : TacticOutcome) (s : GoalState) : Prop where
  /-- Counter monotonicity for metavariables. -/
  mvar_mono : s.nextMVar ≤ out.nextMVar'
  /-- Counter monotonicity for free variables. -/
  fvar_mono : s.nextFVar ≤ out.nextFVar'
  /-- Spawned goal IDs are pairwise distinct. -/
  new_nodup : (out.newGoals.map Goal.id).Nodup
  /-- Every spawned goal ID is strictly fresh (`≥ s.nextMVar` and `< out.nextMVar'`). -/
  new_id_bounds : ∀ g' ∈ out.newGoals, s.nextMVar ≤ g'.id ∧ g'.id < out.nextMVar'
  /-- Every context free variable in spawned goals is below `out.nextFVar'`. -/
  new_ctx_fvar : ∀ g' ∈ out.newGoals, ∀ h ∈ g'.ctx, h.fvarId < out.nextFVar'

private lemma mkFreshGoals_mem_bounds {baseId : ℕ} {specs : List (List Hyp × NExpr)}
    {g' : Goal} (hg : g' ∈ mkFreshGoals baseId specs) :
    baseId ≤ g'.id ∧ g'.id < baseId + specs.length := by
  induction specs generalizing baseId with
  | nil => cases hg
  | cons p rest ih =>
    rcases p with ⟨ctx, ty⟩
    simp only [mkFreshGoals, List.mem_cons] at hg
    rcases hg with rfl | hrest
    · simp only [List.length_cons]; exact ⟨le_rfl, by omega⟩
    · have hb := ih hrest
      simp only [List.length_cons]
      exact ⟨by omega, by omega⟩

private lemma mkFreshGoals_nodup (baseId : ℕ) (specs : List (List Hyp × NExpr)) :
    (mkFreshGoals baseId specs).map Goal.id |>.Nodup := by
  induction specs generalizing baseId with
  | nil => exact List.nodup_nil
  | cons p rest ih =>
    rcases p with ⟨ctx, ty⟩
    simp only [mkFreshGoals, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (baseId + 1)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨g', hg', hid⟩
    have hb := mkFreshGoals_mem_bounds hg'
    omega

private lemma mkFreshGoals_mem_ctx {baseId : ℕ} {specs : List (List Hyp × NExpr)}
    {g' : Goal} (hg : g' ∈ mkFreshGoals baseId specs) :
    ∃ ty, (g'.ctx, ty) ∈ specs := by
  induction specs generalizing baseId with
  | nil => cases hg
  | cons p rest ih =>
    rcases p with ⟨ctx, ty⟩
    simp only [mkFreshGoals, List.mem_cons] at hg
    rcases hg with rfl | hrest
    · exact ⟨ty, List.mem_cons_self⟩
    · rcases ih hrest with ⟨ty', hmem⟩
      exact ⟨ty', List.mem_cons_of_mem _ hmem⟩

/-- Compute the local outcome of applying atomic tactic `t` to goal `g` inside state `s`
(`main.tex:551–725`). -/
@[expose] def evalAtomicTactic (env : TacticEnv) (s : GoalState) (g : Goal) :
    AtomicTactic → Option TacticOutcome
  | .intro =>
    match g.target with
    | .forallE n dom body =>
      let x := s.nextFVar
      let hId := s.nextMVar
      let g' : Goal := ⟨hId, g.ctx ++ [⟨x, dom⟩], body.open' (.fvar x)⟩
      some ⟨.lam n dom ((NExpr.mvar hId).closeRec 0 x), [g'], s.nextMVar + 1, s.nextFVar + 1⟩
    | _ => none
  | .exactFVar x =>
    if g.ctx.any (fun h => h.fvarId == x) then
      some ⟨.fvar x, [], s.nextMVar, s.nextFVar⟩
    else none
  | .exactConst c =>
    if c ∈ env.premises then
      some ⟨.const c, [], s.nextMVar, s.nextFVar⟩
    else none
  | .decide =>
    if env.isDecidable g.target then
      some ⟨.app (.const decideConst) g.target, [], s.nextMVar, s.nextFVar⟩
    else none
  | .contradiction =>
    if env.hasContradiction g then
      some ⟨.app (.const contradictConst) g.target, [], s.nextMVar, s.nextFVar⟩
    else none
  | .rfl =>
    match g.target with
    | .app (.app (.const c) lhs) rhs =>
      if c = eqConst ∧ lhs = rhs then
        some ⟨.app (.const eqReflConst) lhs, [], s.nextMVar, s.nextFVar⟩
      else none
    | _ => none
  | .assumption idx =>
    match g.ctx[idx]? with
    | some h =>
      if h.ty = g.target then
        some ⟨.fvar h.fvarId, [], s.nextMVar, s.nextFVar⟩
      else none
    | none => none
  | .apply c =>
    if c ∈ env.premises then
      let argTys := env.constArgTypes c
      let goals := mkFreshGoals s.nextMVar (argTys.map fun ty => (g.ctx, ty))
      let args := goals.map (fun g' => NExpr.mvar g'.id)
      some ⟨(NExpr.const c).mkAppN args, goals, s.nextMVar + argTys.length, s.nextFVar⟩
    else none
  | .cases fv =>
    match g.ctx.find? (fun h => h.fvarId == fv) with
    | some h =>
      let k := env.casesCtors h.ty
      let specs := (List.range k).map fun _ => (g.ctx, g.target)
      let goals := mkFreshGoals s.nextMVar specs
      let branches := goals.map (fun g' => NExpr.mvar g'.id)
      some ⟨(NExpr.fvar fv).mkAppN branches, goals, s.nextMVar + k, s.nextFVar⟩
    | none => none
  | .induction fv recId =>
    if recId ∈ env.recursors && g.ctx.any (fun h => h.fvarId == fv) then
      let k := env.recMinors recId
      let specs := (List.range k).map fun _ => (g.ctx, g.target)
      let goals := mkFreshGoals s.nextMVar specs
      let minors := goals.map (fun g' => NExpr.mvar g'.id)
      some ⟨(NExpr.const recId).mkAppN (.fvar fv :: minors), goals, s.nextMVar + k, s.nextFVar⟩
    else none
  | .revert idx =>
    if idx < g.ctx.length then
      let kept := g.ctx.take idx
      let rev := g.ctx.drop idx
      let newTarget := rev.foldr (fun h acc => .forallE "" h.ty (acc.closeRec 0 h.fvarId)) g.target
      let hId := s.nextMVar
      let g' : Goal := ⟨hId, kept, newTarget⟩
      let args := rev.map (fun h => NExpr.fvar h.fvarId)
      some ⟨(NExpr.mvar hId).mkAppN args, [g'], s.nextMVar + 1, s.nextFVar⟩
    else none
  | .projApply structId fieldIdx =>
    if (structId, fieldIdx) ∈ env.structProjs then
      let hId := s.nextMVar
      let g' : Goal := ⟨hId, g.ctx, g.target⟩
      some ⟨.proj structId fieldIdx (.mvar hId), [g'], s.nextMVar + 1, s.nextFVar⟩
    else none
  | .pi =>
    let xId := s.nextMVar
    let zId := s.nextMVar + 1
    let fv := s.nextFVar
    let gx : Goal := ⟨xId, g.ctx, .sort 0⟩
    let gz : Goal := ⟨zId, g.ctx ++ [⟨fv, .mvar xId⟩], .sort 0⟩
    some ⟨.forallE "" (.mvar xId) ((NExpr.mvar zId).closeRec 0 fv),
      [gx, gz], s.nextMVar + 2, s.nextFVar + 1⟩
  | .inhabit =>
    match env.defaultInhabitant g.target with
    | some val => some ⟨val, [], s.nextMVar, s.nextFVar⟩
    | none => none
  | .reduceBeta =>
    let t' := g.target.reduceBetaPass
    if t' ≠ g.target then
      let hId := s.nextMVar
      some ⟨.mvar hId, [⟨hId, g.ctx, t'⟩], s.nextMVar + 1, s.nextFVar⟩
    else none
  | .normalize =>
    match env.normalizeStep g.target with
    | some t' =>
      if t' ≠ g.target then
        let hId := s.nextMVar
        some ⟨.mvar hId, [⟨hId, g.ctx, t'⟩], s.nextMVar + 1, s.nextFVar⟩
      else none
    | none => none
  | .tailArg =>
    let tyId := s.nextMVar
    let fId := s.nextMVar + 1
    let xId := s.nextMVar + 2
    let gTy : Goal := ⟨tyId, g.ctx, .sort 0⟩
    let gF : Goal := ⟨fId, g.ctx, .forallE "" (.mvar tyId) g.target⟩
    let gX : Goal := ⟨xId, g.ctx, .mvar tyId⟩
    some ⟨.app (.mvar fId) (.mvar xId), [gTy, gF, gX], s.nextMVar + 3, s.nextFVar⟩
  | .motivatedApply c =>
    if c ∈ env.premises then
      let argTys := env.constArgTypes c
      let cod := env.constCodomain c
      let cId := s.nextMVar
      let gC : Goal := ⟨cId, g.ctx, .app (.app (.const eqConst) cod) g.target⟩
      let argGoals := mkFreshGoals (s.nextMVar + 1) (argTys.map fun ty => (g.ctx, ty))
      let args := argGoals.map (fun g' => NExpr.mvar g'.id)
      some ⟨.app (.app (.const eqMpConst) (.mvar cId)) ((NExpr.const c).mkAppN args),
        gC :: argGoals, s.nextMVar + 1 + argTys.length, s.nextFVar⟩
    else none
  | .congruenceArg =>
    match g.target with
    | .app (.app (.const c) _) _ =>
      if c = eqConst then
        let aTy := s.nextMVar
        let a1 := s.nextMVar + 1
        let a2 := s.nextMVar + 2
        let fId := s.nextMVar + 3
        let hId := s.nextMVar + 4
        let gATy : Goal := ⟨aTy, g.ctx, .sort 0⟩
        let gA1 : Goal := ⟨a1, g.ctx, .mvar aTy⟩
        let gA2 : Goal := ⟨a2, g.ctx, .mvar aTy⟩
        let gF : Goal := ⟨fId, g.ctx, .forallE "" (.mvar aTy) (.sort 0)⟩
        let gH : Goal := ⟨hId, g.ctx, .app (.app (.const eqConst) (.mvar a1)) (.mvar a2)⟩
        let term := (NExpr.const congrArgConst).mkAppN
          [.mvar aTy, .mvar a1, .mvar a2, .mvar fId, .mvar hId]
        some ⟨term, [gATy, gA1, gA2, gF, gH], s.nextMVar + 5, s.nextFVar⟩
      else none
    | _ => none
  | .congruenceFun =>
    match g.target with
    | .app (.app (.const c) _) _ =>
      if c = eqConst then
        let aTy := s.nextMVar
        let aId := s.nextMVar + 1
        let f1 := s.nextMVar + 2
        let f2 := s.nextMVar + 3
        let hId := s.nextMVar + 4
        let gATy : Goal := ⟨aTy, g.ctx, .sort 0⟩
        let gA : Goal := ⟨aId, g.ctx, .mvar aTy⟩
        let gF1 : Goal := ⟨f1, g.ctx, .forallE "" (.mvar aTy) (.sort 0)⟩
        let gF2 : Goal := ⟨f2, g.ctx, .forallE "" (.mvar aTy) (.sort 0)⟩
        let gH : Goal := ⟨hId, g.ctx, .app (.app (.const eqConst) (.mvar f1)) (.mvar f2)⟩
        let term := (NExpr.const congrFunConst).mkAppN
          [.mvar aTy, .mvar aId, .mvar f1, .mvar f2, .mvar hId]
        some ⟨term, [gATy, gA, gF1, gF2, gH], s.nextMVar + 5, s.nextFVar⟩
      else none
    | _ => none
  | .rewritePosTarget eqId locus symm =>
    if eqId ∈ env.premises then
      match env.rewriteRule eqId with
      | some rule =>
        let src := if symm then rule.rhs else rule.lhs
        let dst := if symm then rule.lhs else rule.rhs
        match g.target.subexprAt locus with
        | some sub =>
          if sub = src then
            match g.target.replaceAt locus dst with
            | some target' =>
              let mainId := s.nextMVar
              let sideGoals := mkFreshGoals (s.nextMVar + 1)
                (rule.sideConds.map fun ty => (g.ctx, ty))
              let mainGoal : Goal := ⟨mainId, g.ctx, target'⟩
              let proofArgs := sideGoals.map (fun g' => NExpr.mvar g'.id)
              let eqProof := (NExpr.const eqId).mkAppN proofArgs
              some ⟨.app (.app (.const eqMprConst) eqProof) (.mvar mainId),
                mainGoal :: sideGoals, s.nextMVar + 1 + rule.sideConds.length, s.nextFVar⟩
            | none => none
          else none
        | none => none
      | none => none
    else none
  | .rewritePosHyp hypIdx eqId locus symm =>
    if eqId ∈ env.premises then
      match g.ctx[hypIdx]?, env.rewriteRule eqId with
      | some hyp, some rule =>
        let src := if symm then rule.rhs else rule.lhs
        let dst := if symm then rule.lhs else rule.rhs
        match hyp.ty.subexprAt locus with
        | some sub =>
          if sub = src then
            match hyp.ty.replaceAt locus dst with
            | some ty' =>
              let ctx' := g.ctx.set hypIdx ⟨hyp.fvarId, ty'⟩
              let mainId := s.nextMVar
              let sideGoals := mkFreshGoals (s.nextMVar + 1)
                (rule.sideConds.map fun ty => (g.ctx, ty))
              let mainGoal : Goal := ⟨mainId, ctx', g.target⟩
              let proofArgs := sideGoals.map (fun g' => NExpr.mvar g'.id)
              let eqProof := (NExpr.const eqId).mkAppN proofArgs
              some ⟨.app (.app (.const eqMprConst) eqProof) (.mvar mainId),
                mainGoal :: sideGoals, s.nextMVar + 1 + rule.sideConds.length, s.nextFVar⟩
            | none => none
          else none
        | none => none
      | _, _ => none
    else none
  | .generalizeAt locus =>
    match g.target.subexprAt locus with
    | some sub =>
      let y := s.nextFVar
      match g.target.replaceAt locus (.fvar y) with
      | some target' =>
        let hId := s.nextMVar
        let g' : Goal := ⟨hId, g.ctx ++ [⟨y, .sort 0⟩], target'⟩
        some ⟨.app (.lam "" (.sort 0) ((NExpr.mvar hId).closeRec 0 y)) sub,
          [g'], s.nextMVar + 1, s.nextFVar + 1⟩
      | none => none
    | none => none

/-- Replace goal `gid` in a goal list with `newGoals` at the exact position of `gid`. -/
@[expose] def replaceGoalInList (gid : ℕ) (newGoals : List Goal) : List Goal → List Goal
  | [] => []
  | g :: gs => if g.id = gid then newGoals ++ gs else g :: replaceGoalInList gid newGoals gs

/-- Deterministic operational step of applying atomic tactic `t` to goal `gid` in `s`
(`main.tex:551–739`). -/
@[expose] def stepTactic (env : TacticEnv) (s : GoalState) (gid : ℕ) (t : AtomicTactic) :
    Option GoalState :=
  match s.findGoal gid with
  | none => none
  | some g =>
    match evalAtomicTactic env s g t with
    | none => none
    | some out =>
      some {
        goals := replaceGoalInList gid out.newGoals s.goals
        assignments := Function.update s.assignments gid (some out.assignment)
        nextMVar := out.nextMVar'
        nextFVar := out.nextFVar'
      }

private lemma replaceGoalInList_mem_of_nodup {gid : ℕ} {newGoals gs : List Goal} {g' : Goal}
    (hnodup : (gs.map Goal.id).Nodup) (h : g' ∈ replaceGoalInList gid newGoals gs) :
    g' ∈ newGoals ∨ (g' ∈ gs ∧ g'.id ≠ gid) := by
  induction gs with
  | nil => simp [replaceGoalInList] at h
  | cons g rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [replaceGoalInList] at h
    split_ifs at h with heq
    · rcases List.mem_append.mp h with hn | hr
      · exact Or.inl hn
      · refine Or.inr ⟨List.mem_cons_of_mem g hr, fun hid => ?_⟩
        apply hnodup.1
        rw [heq, ← hid]
        exact List.mem_map_of_mem hr
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact Or.inr ⟨List.mem_cons_self, heq⟩
      · rcases ih hnodup.2 hrest with hn | ⟨hr, hne⟩
        · exact Or.inl hn
        · exact Or.inr ⟨List.mem_cons_of_mem g hr, hne⟩

private lemma replaceGoalInList_mem_other {gid : ℕ} {newGoals gs : List Goal} {g : Goal}
    (hg : g ∈ gs) (hne : g.id ≠ gid) : g ∈ replaceGoalInList gid newGoals gs := by
  induction gs with
  | nil => cases hg
  | cons g0 rest ih =>
    simp only [replaceGoalInList]
    split_ifs with heq
    · rcases List.mem_cons.mp hg with rfl | hrest
      · exact absurd heq hne
      · exact List.mem_append_right newGoals hrest
    · rcases List.mem_cons.mp hg with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem g0 (ih hrest)

private lemma replaceGoalInList_nodup {gid : ℕ} {newGoals gs : List Goal}
    (hgs : (gs.map Goal.id).Nodup) (hnew : (newGoals.map Goal.id).Nodup)
    (hdisj : ∀ g' ∈ newGoals, ∀ g ∈ gs, g'.id ≠ g.id) :
    ((replaceGoalInList gid newGoals gs).map Goal.id).Nodup := by
  induction gs with
  | nil => simp [replaceGoalInList]
  | cons g rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hgs
    simp only [replaceGoalInList]
    split_ifs with heq
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnew, hgs.2, fun id₁ h₁ id₂ h₂ => ?_⟩
      rcases List.mem_map.mp h₁ with ⟨g', hg', rfl⟩
      rcases List.mem_map.mp h₂ with ⟨g₂, hg₂, rfl⟩
      exact hdisj g' hg' g₂ (List.mem_cons_of_mem g hg₂)
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hgs.2 (fun g' hg' g₂ hg₂ => hdisj g' hg' g₂ (List.mem_cons_of_mem g hg₂))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨g', hg', hid⟩
      rcases replaceGoalInList_mem_of_nodup hgs.2 hg' with hn | ⟨hr, _⟩
      · exact hdisj g' hn g List.mem_cons_self hid
      · exact hgs.1 (hid ▸ List.mem_map_of_mem hr)

private lemma list_set_mem_fvar_lt {ctx : List Hyp} {idx : ℕ} {hyp : Hyp} {ty' : NExpr} {bound : ℕ}
    (hctx : ∀ h ∈ ctx, h.fvarId < bound) (hhy : hyp.fvarId < bound) :
    ∀ h ∈ ctx.set idx ⟨hyp.fvarId, ty'⟩, h.fvarId < bound := by
  intro h hh
  rcases List.mem_iff_getElem.mp hh with ⟨i, hi, rfl⟩
  rw [List.length_set] at hi
  by_cases hidx : idx = i
  · subst hidx
    rw [List.getElem_set_self]
    exact hhy
  · rw [List.getElem_set_ne hidx]
    exact hctx _ (List.getElem_mem hi)

private lemma nodup_pair_nat (n : ℕ) : ([n, n + 1] : List ℕ).Nodup := by
  rw [List.nodup_cons]
  exact ⟨by simp, List.nodup_singleton _⟩

private lemma nodup_triple_nat (n : ℕ) : ([n, n + 1, n + 2] : List ℕ).Nodup := by
  rw [List.nodup_cons]
  exact ⟨by simp, nodup_pair_nat (n + 1)⟩

private lemma nodup_five_nat (n : ℕ) :
    ([n, n + 1, n + 2, n + 3, n + 4] : List ℕ).Nodup := by
  rw [List.nodup_cons, List.nodup_cons]
  exact ⟨by simp, by simp, nodup_triple_nat (n + 2)⟩

private lemma validFor_terminal (s : GoalState) (a : NExpr) :
    TacticOutcome.ValidFor ⟨a, [], s.nextMVar, s.nextFVar⟩ s :=
  ⟨le_rfl, le_rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private lemma validFor_single_same_fvar (s : GoalState) (a : NExpr) (ctx : List Hyp)
    (target : NExpr) (hctx : ∀ h ∈ ctx, h.fvarId < s.nextFVar) :
    TacticOutcome.ValidFor ⟨a, [⟨s.nextMVar, ctx, target⟩], s.nextMVar + 1, s.nextFVar⟩ s := by
  refine ⟨Nat.le_succ _, le_rfl, List.nodup_singleton _, ?_, ?_⟩
  · intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  · intro g' hg' h hh
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact hctx h hh

private lemma validFor_single_succ_fvar (s : GoalState) (a : NExpr) (ctx : List Hyp)
    (dom target : NExpr) (hctx : ∀ h ∈ ctx, h.fvarId < s.nextFVar) :
    TacticOutcome.ValidFor
      ⟨a, [⟨s.nextMVar, ctx ++ [⟨s.nextFVar, dom⟩], target⟩],
        s.nextMVar + 1, s.nextFVar + 1⟩ s := by
  refine ⟨Nat.le_succ _, Nat.le_succ _, List.nodup_singleton _, ?_, ?_⟩
  · intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  · intro g' hg' h hh
    simp only [List.mem_singleton] at hg'
    subst hg'
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with hh | rfl
    · exact Nat.lt_trans (hctx h hh) (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _

/-- Every successful call to `evalAtomicTactic` on a well-formed goal state satisfies the
freshness and monotonicity invariants `TacticOutcome.ValidFor`. -/
theorem evalAtomicTactic_validFor {env : TacticEnv} {s : GoalState} {g : Goal}
    {t : AtomicTactic} {out : TacticOutcome}
    (hwf : s.WellFormed) (hg : g ∈ s.goals)
    (heval : evalAtomicTactic env s g t = some out) :
    out.ValidFor s := by
  have hctx := hwf.ctx_fvar_lt g hg
  cases t with
  | intro =>
    cases htg : g.target with
    | forallE n dom body =>
      simp only [evalAtomicTactic, htg, Option.some.injEq] at heval
      subst heval
      exact validFor_single_succ_fvar s _ g.ctx dom _ hctx
    | bvar _ | mvar _ | sort _ | lam _ _ _ | fvar _ | lit _ | const _ | app _ _
    | letE _ _ _ _ | mdata _ _ | proj _ _ _ =>
      simp only [evalAtomicTactic, htg, reduceCtorEq] at heval
  | exactFVar x =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    exact validFor_terminal s _
  | exactConst c =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    exact validFor_terminal s _
  | decide =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    exact validFor_terminal s _
  | contradiction =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    exact validFor_terminal s _
  | rfl =>
    simp only [evalAtomicTactic] at heval
    cases htg : g.target with
    | app f rhs =>
      cases hf : f with
      | app f0 lhs =>
        cases hf0 : f0 with
        | const c =>
          simp only [htg, hf, hf0] at heval
          split_ifs at heval with hif
          simp only [Option.some.injEq] at heval; subst heval
          exact validFor_terminal s _
        | _ => simp only [htg, hf, hf0, reduceCtorEq] at heval
      | _ => simp only [htg, hf, reduceCtorEq] at heval
    | _ => simp only [htg, reduceCtorEq] at heval
  | assumption idx =>
    simp only [evalAtomicTactic] at heval
    cases hget : g.ctx[idx]? with
    | none => simp only [hget, reduceCtorEq] at heval
    | some hyp =>
      simp only [hget] at heval
      split_ifs at heval with hif
      simp only [Option.some.injEq] at heval; subst heval
      exact validFor_terminal s _
  | apply c =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    refine ⟨Nat.le_add_right _ _, le_rfl, mkFreshGoals_nodup _ _, ?_, ?_⟩
    · intro g' hg'
      have hb := mkFreshGoals_mem_bounds hg'
      simpa [List.length_map] using hb
    · intro g' hg' h hh
      rcases mkFreshGoals_mem_ctx hg' with ⟨_, hspec⟩
      rcases List.mem_map.mp hspec with ⟨_, _, heq⟩
      have hctxEq : g'.ctx = g.ctx := (Prod.mk.inj heq).1.symm
      exact hctx h (hctxEq ▸ hh)
  | cases fv =>
    simp only [evalAtomicTactic] at heval
    cases hfind : g.ctx.find? (fun h => h.fvarId == fv) with
    | none => simp only [hfind, reduceCtorEq] at heval
    | some hyp =>
      simp only [hfind, Option.some.injEq] at heval; subst heval
      refine ⟨Nat.le_add_right _ _, le_rfl, mkFreshGoals_nodup _ _, ?_, ?_⟩
      · intro g' hg'
        have hb := mkFreshGoals_mem_bounds hg'
        simpa [List.length_map, List.length_range] using hb
      · intro g' hg' h hh
        rcases mkFreshGoals_mem_ctx hg' with ⟨_, hspec⟩
        rcases List.mem_map.mp hspec with ⟨_, _, heq⟩
        have hctxEq : g'.ctx = g.ctx := (Prod.mk.inj heq).1.symm
        exact hctx h (hctxEq ▸ hh)
  | induction fv recId =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    refine ⟨Nat.le_add_right _ _, le_rfl, mkFreshGoals_nodup _ _, ?_, ?_⟩
    · intro g' hg'
      have hb := mkFreshGoals_mem_bounds hg'
      simpa [List.length_map, List.length_range] using hb
    · intro g' hg' h hh
      rcases mkFreshGoals_mem_ctx hg' with ⟨_, hspec⟩
      rcases List.mem_map.mp hspec with ⟨_, _, heq⟩
      have hctxEq : g'.ctx = g.ctx := (Prod.mk.inj heq).1.symm
      exact hctx h (hctxEq ▸ hh)
  | revert idx =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    exact validFor_single_same_fvar s _ (g.ctx.take idx) _
      (fun h hh => hctx h (List.mem_of_mem_take hh))
  | projApply structId fieldIdx =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    exact validFor_single_same_fvar s _ g.ctx g.target hctx
  | pi =>
    simp only [evalAtomicTactic, Option.some.injEq] at heval; subst heval
    refine ⟨Nat.le_add_right _ _, Nat.le_succ _, nodup_pair_nat s.nextMVar, ?_, ?_⟩
    · intro g' hg'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega⟩
    · intro g' hg' h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl
      · exact Nat.lt_trans (hctx h hh) (Nat.lt_succ_self _)
      · simp only [List.mem_append, List.mem_singleton] at hh
        rcases hh with hh | rfl
        · exact Nat.lt_trans (hctx h hh) (Nat.lt_succ_self _)
        · exact Nat.lt_succ_self _
  | inhabit =>
    simp only [evalAtomicTactic] at heval
    cases hdef : env.defaultInhabitant g.target with
    | none => simp only [hdef, reduceCtorEq] at heval
    | some val =>
      simp only [hdef, Option.some.injEq] at heval; subst heval
      exact validFor_terminal s _
  | reduceBeta =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    exact validFor_single_same_fvar s _ g.ctx _ hctx
  | normalize =>
    simp only [evalAtomicTactic] at heval
    cases hnorm : env.normalizeStep g.target with
    | none => simp only [hnorm, reduceCtorEq] at heval
    | some t' =>
      simp only [hnorm] at heval
      split_ifs at heval with hif
      simp only [Option.some.injEq] at heval; subst heval
      exact validFor_single_same_fvar s _ g.ctx t' hctx
  | tailArg =>
    simp only [evalAtomicTactic, Option.some.injEq] at heval; subst heval
    refine ⟨Nat.le_add_right _ _, le_rfl, nodup_triple_nat s.nextMVar, ?_, ?_⟩
    · intro g' hg'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega⟩
    · intro g' hg' h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;> exact hctx h hh
  | motivatedApply c =>
    simp only [evalAtomicTactic] at heval
    split_ifs at heval with hif
    simp only [Option.some.injEq] at heval; subst heval
    refine ⟨by dsimp only; omega, le_rfl, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, mkFreshGoals_nodup _ _⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨g', hg', hid⟩
      have hb := mkFreshGoals_mem_bounds hg'
      dsimp only at hid; omega
    · intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hrest
      · dsimp only; exact ⟨le_rfl, by omega⟩
      · have hb := mkFreshGoals_mem_bounds hrest
        simp only [List.length_map] at hb
        dsimp only; exact ⟨by omega, by omega⟩
    · intro g' hg' h hh
      rcases List.mem_cons.mp hg' with rfl | hrest
      · exact hctx h hh
      · rcases mkFreshGoals_mem_ctx hrest with ⟨_, hspec⟩
        rcases List.mem_map.mp hspec with ⟨_, _, heq⟩
        have hctxEq : g'.ctx = g.ctx := (Prod.mk.inj heq).1.symm
        exact hctx h (hctxEq ▸ hh)
  | congruenceArg =>
    simp only [evalAtomicTactic] at heval
    cases htg : g.target with
    | app f rhs =>
      cases hf : f with
      | app f0 lhs =>
        cases hf0 : f0 with
        | const c =>
          simp only [htg, hf, hf0] at heval
          split_ifs at heval with hif
          simp only [Option.some.injEq] at heval; subst heval
          refine ⟨Nat.le_add_right _ _, le_rfl, nodup_five_nat s.nextMVar, ?_, ?_⟩
          · intro g' hg'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
            rcases hg' with rfl | rfl | rfl | rfl | rfl <;>
              dsimp only <;> exact ⟨by omega, by omega⟩
          · intro g' hg' h hh
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
            rcases hg' with rfl | rfl | rfl | rfl | rfl <;> exact hctx h hh
        | _ => simp only [htg, hf, hf0, reduceCtorEq] at heval
      | _ => simp only [htg, hf, reduceCtorEq] at heval
    | _ => simp only [htg, reduceCtorEq] at heval
  | congruenceFun =>
    simp only [evalAtomicTactic] at heval
    cases htg : g.target with
    | app f rhs =>
      cases hf : f with
      | app f0 lhs =>
        cases hf0 : f0 with
        | const c =>
          simp only [htg, hf, hf0] at heval
          split_ifs at heval with hif
          simp only [Option.some.injEq] at heval; subst heval
          refine ⟨Nat.le_add_right _ _, le_rfl, nodup_five_nat s.nextMVar, ?_, ?_⟩
          · intro g' hg'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
            rcases hg' with rfl | rfl | rfl | rfl | rfl <;>
              dsimp only <;> exact ⟨by omega, by omega⟩
          · intro g' hg' h hh
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
            rcases hg' with rfl | rfl | rfl | rfl | rfl <;> exact hctx h hh
        | _ => simp only [htg, hf, hf0, reduceCtorEq] at heval
      | _ => simp only [htg, hf, reduceCtorEq] at heval
    | _ => simp only [htg, reduceCtorEq] at heval
  | rewritePosTarget eqId locus symm =>
    simp only [evalAtomicTactic] at heval
    by_cases hprem : eqId ∈ env.premises
    · simp only [hprem, ite_true] at heval
      cases hrule : env.rewriteRule eqId with
      | none => simp only [hrule, reduceCtorEq] at heval
      | some rule =>
        simp only [hrule] at heval
        cases hsub : g.target.subexprAt locus with
        | none => simp only [hsub, reduceCtorEq] at heval
        | some sub =>
          simp only [hsub] at heval
          by_cases hmatch : sub = (if symm then rule.rhs else rule.lhs)
          · simp only [hmatch, ite_true] at heval
            cases hrep : g.target.replaceAt locus (if symm then rule.lhs else rule.rhs) with
            | none => simp only [hrep, reduceCtorEq] at heval
            | some target' =>
              simp only [hrep, Option.some.injEq] at heval; subst heval
              refine ⟨by dsimp only; omega, le_rfl, ?_, ?_, ?_⟩
              · rw [List.map_cons, List.nodup_cons]
                refine ⟨?_, mkFreshGoals_nodup _ _⟩
                intro hmem
                rcases List.mem_map.mp hmem with ⟨g', hg', hid⟩
                have hb := mkFreshGoals_mem_bounds hg'
                dsimp only at hid; omega
              · intro g' hg'
                rcases List.mem_cons.mp hg' with rfl | hrest
                · dsimp only; exact ⟨le_rfl, by omega⟩
                · have hb := mkFreshGoals_mem_bounds hrest
                  simp only [List.length_map] at hb
                  dsimp only; exact ⟨by omega, by omega⟩
              · intro g' hg' h hh
                rcases List.mem_cons.mp hg' with rfl | hrest
                · exact hctx h hh
                · rcases mkFreshGoals_mem_ctx hrest with ⟨_, hspec⟩
                  rcases List.mem_map.mp hspec with ⟨_, _, heq⟩
                  have hctxEq : g'.ctx = g.ctx := (Prod.mk.inj heq).1.symm
                  exact hctx h (hctxEq ▸ hh)
          · simp only [hmatch, ite_false, reduceCtorEq] at heval
    · simp only [hprem, ite_false, reduceCtorEq] at heval
  | rewritePosHyp hypIdx eqId locus symm =>
    simp only [evalAtomicTactic] at heval
    by_cases hprem : eqId ∈ env.premises
    · simp only [hprem, ite_true] at heval
      cases hget : g.ctx[hypIdx]? with
      | none => simp only [hget, reduceCtorEq] at heval
      | some hyp =>
        cases hrule : env.rewriteRule eqId with
        | none => simp only [hget, hrule, reduceCtorEq] at heval
        | some rule =>
          simp only [hget, hrule] at heval
          cases hsub : hyp.ty.subexprAt locus with
          | none => simp only [hsub, reduceCtorEq] at heval
          | some sub =>
            simp only [hsub] at heval
            by_cases hmatch : sub = (if symm then rule.rhs else rule.lhs)
            · simp only [hmatch, ite_true] at heval
              cases hrep : hyp.ty.replaceAt locus (if symm then rule.lhs else rule.rhs) with
              | none => simp only [hrep, reduceCtorEq] at heval
              | some ty' =>
                simp only [hrep, Option.some.injEq] at heval; subst heval
                have hhypMem : hyp ∈ g.ctx := List.mem_of_getElem? hget
                refine ⟨by dsimp only; omega, le_rfl, ?_, ?_, ?_⟩
                · rw [List.map_cons, List.nodup_cons]
                  refine ⟨?_, mkFreshGoals_nodup _ _⟩
                  intro hmem
                  rcases List.mem_map.mp hmem with ⟨g', hg', hid⟩
                  have hb := mkFreshGoals_mem_bounds hg'
                  dsimp only at hid; omega
                · intro g' hg'
                  rcases List.mem_cons.mp hg' with rfl | hrest
                  · dsimp only; exact ⟨le_rfl, by omega⟩
                  · have hb := mkFreshGoals_mem_bounds hrest
                    simp only [List.length_map] at hb
                    dsimp only; exact ⟨by omega, by omega⟩
                · intro g' hg' h hh
                  rcases List.mem_cons.mp hg' with rfl | hrest
                  · exact list_set_mem_fvar_lt hctx (hctx hyp hhypMem) h hh
                  · rcases mkFreshGoals_mem_ctx hrest with ⟨_, hspec⟩
                    rcases List.mem_map.mp hspec with ⟨_, _, heq⟩
                    have hctxEq : g'.ctx = g.ctx := (Prod.mk.inj heq).1.symm
                    exact hctx h (hctxEq ▸ hh)
            · simp only [hmatch, ite_false, reduceCtorEq] at heval
    · simp only [hprem, ite_false, reduceCtorEq] at heval
  | generalizeAt locus =>
    simp only [evalAtomicTactic] at heval
    cases hsub : g.target.subexprAt locus with
    | none => simp only [hsub, reduceCtorEq] at heval
    | some sub =>
      simp only [hsub] at heval
      cases hrep : g.target.replaceAt locus (.fvar s.nextFVar) with
      | none => simp only [hrep, reduceCtorEq] at heval
      | some target' =>
        simp only [hrep, Option.some.injEq] at heval; subst heval
        exact validFor_single_succ_fvar s _ g.ctx (.sort 0) target' hctx

private lemma stepTactic_eq_some_iff {env : TacticEnv} {s s' : GoalState}
    {gid : ℕ} {t : AtomicTactic} :
    stepTactic env s gid t = some s' ↔
      ∃ g out, s.findGoal gid = some g ∧ evalAtomicTactic env s g t = some out ∧
        s' = { goals := replaceGoalInList gid out.newGoals s.goals
               assignments := Function.update s.assignments gid (some out.assignment)
               nextMVar := out.nextMVar'
               nextFVar := out.nextFVar' } := by
  unfold stepTactic
  constructor
  · intro hstep
    cases hfind : s.findGoal gid with
    | none => simp only [hfind, reduceCtorEq] at hstep
    | some g =>
      simp only [hfind] at hstep
      cases heval : evalAtomicTactic env s g t with
      | none => simp only [heval, reduceCtorEq] at hstep
      | some out =>
        simp only [heval, Option.some.injEq] at hstep
        exact ⟨g, out, rfl, heval, hstep.symm⟩
  · rintro ⟨g, out, hfind, heval, rfl⟩
    simp only [hfind, heval]

/-- Every atomic tactic step preserves `GoalState.WellFormed`. -/
theorem stepTactic_preserves_wellFormed {env : TacticEnv} {s s' : GoalState}
    {gid : ℕ} {t : AtomicTactic}
    (hwf : s.WellFormed) (hstep : stepTactic env s gid t = some s') :
    s'.WellFormed := by
  rcases stepTactic_eq_some_iff.mp hstep with ⟨g, out, hfind, heval, rfl⟩
  rcases GoalState.mem_of_findGoal hfind with ⟨hgMem, hgId⟩
  have hv := evalAtomicTactic_validFor hwf hgMem heval
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact replaceGoalInList_nodup hwf.nodup_ids hv.new_nodup (fun g' hg' g0 hg0 => by
      have h1 := (hv.new_id_bounds g' hg').1
      have h2 := hwf.goal_id_lt g0 hg0
      omega)
  · intro g' hg'
    rcases replaceGoalInList_mem_of_nodup hwf.nodup_ids hg' with hn | ⟨hr, _⟩
    · exact (hv.new_id_bounds g' hn).2
    · exact Nat.lt_of_lt_of_le (hwf.goal_id_lt g' hr) hv.mvar_mono
  · intro g' hg'
    dsimp only at hg' ⊢
    rcases replaceGoalInList_mem_of_nodup hwf.nodup_ids hg' with hn | ⟨hr, hne⟩
    · have hge := (hv.new_id_bounds g' hn).1
      have hlt := hwf.goal_id_lt g hgMem
      have hne' : g'.id ≠ gid := by omega
      rw [Function.update_of_ne hne']
      cases hassign : s.assignments g'.id with
      | none => rfl
      | some e =>
        have := hwf.assigned_lt g'.id e hassign
        omega
    · rw [Function.update_of_ne hne]
      exact hwf.active_unassigned g' hr
  · intro m e hm
    dsimp only at hm ⊢
    by_cases hmg : m = gid
    · subst hmg
      exact Nat.lt_of_lt_of_le (hgId ▸ hwf.goal_id_lt g hgMem) hv.mvar_mono
    · rw [Function.update_of_ne hmg] at hm
      exact Nat.lt_of_lt_of_le (hwf.assigned_lt m e hm) hv.mvar_mono
  · intro g' hg' h hh
    rcases replaceGoalInList_mem_of_nodup hwf.nodup_ids hg' with hn | ⟨hr, _⟩
    · exact hv.new_ctx_fvar g' hn h hh
    · exact Nat.lt_of_lt_of_le (hwf.ctx_fvar_lt g' hr h hh) hv.fvar_mono

/-- **Property 1 — Invariance (`main.tex:730–732`)**: No atomic tactic ever modifies the value of
an already-assigned metavariable. -/
theorem stepTactic_invariance {env : TacticEnv} {s s' : GoalState}
    {gid m : ℕ} {t : AtomicTactic} {e : NExpr}
    (hwf : s.WellFormed) (hstep : stepTactic env s gid t = some s')
    (hassign : s.assignments m = some e) :
    s'.assignments m = some e := by
  rcases stepTactic_eq_some_iff.mp hstep with ⟨g, out, hfind, _, rfl⟩
  rcases GoalState.mem_of_findGoal hfind with ⟨hgMem, hgId⟩
  have hun : s.assignments gid = none := hgId ▸ hwf.active_unassigned g hgMem
  have hne : m ≠ gid := by
    intro hEq; subst hEq; rw [hun] at hassign; exact nomatch hassign
  simp only [Function.update_of_ne hne, hassign]

/-- **Property 2 — Completeness (`main.tex:733`)**: Whenever an atomic tactic removes a goal `m`
from the active goal set, it assigns a value to `m`. -/
theorem stepTactic_completeness {env : TacticEnv} {s s' : GoalState}
    {gid m : ℕ} {t : AtomicTactic}
    (hstep : stepTactic env s gid t = some s')
    (hmem : m ∈ s.goalIds) (hnot : m ∉ s'.goalIds) :
    (s'.assignments m).isSome := by
  rcases stepTactic_eq_some_iff.mp hstep with ⟨_, out, _, _, rfl⟩
  rcases (s.mem_goalIds_iff m).mp hmem with ⟨gm, hgmMem, hgmId⟩
  by_cases hmg : m = gid
  · subst hmg
    simp [Function.update_self]
  · exfalso
    apply hnot
    rw [GoalState.mem_goalIds_iff]
    exact ⟨gm, replaceGoalInList_mem_other hgmMem (hgmId.symm ▸ hmg), hgmId⟩

/-- **Property 3 — Progress (`main.tex:734–736`)**: No atomic tactic leaves the targeted goal
unmodified; the targeted goal `gid` is strictly removed from `goalIds` and `s' ≠ s`. -/
theorem stepTactic_progress {env : TacticEnv} {s s' : GoalState}
    {gid : ℕ} {t : AtomicTactic}
    (hwf : s.WellFormed) (hstep : stepTactic env s gid t = some s') :
    gid ∈ s.goalIds ∧ gid ∉ s'.goalIds ∧ s' ≠ s := by
  rcases stepTactic_eq_some_iff.mp hstep with ⟨g, out, hfind, heval, rfl⟩
  rcases GoalState.mem_of_findGoal hfind with ⟨hgMem, hgId⟩
  have hv := evalAtomicTactic_validFor hwf hgMem heval
  have hmem : gid ∈ s.goalIds := (s.mem_goalIds_iff gid).mpr ⟨g, hgMem, hgId⟩
  let sNext : GoalState :=
    { goals := replaceGoalInList gid out.newGoals s.goals
      assignments := Function.update s.assignments gid (some out.assignment)
      nextMVar := out.nextMVar'
      nextFVar := out.nextFVar' }
  have hnot : gid ∉ sNext.goalIds := by
    rw [GoalState.mem_goalIds_iff]
    rintro ⟨g', hg', hid'⟩
    rcases replaceGoalInList_mem_of_nodup hwf.nodup_ids hg' with hn | ⟨_, hne⟩
    · have hge := (hv.new_id_bounds g' hn).1
      have hlt := hwf.goal_id_lt g hgMem
      omega
    · exact hne hid'
  refine ⟨hmem, hnot, fun heq => hnot (by
    have hs : sNext = s := heq
    rw [hs]; exact hmem)⟩

/-- **Property 4 — Determinism (`main.tex:737–738`)**: Applying the same atomic tactic to the
same goal in the same state always yields the identical resulting goal state. -/
theorem stepTactic_determinism {env : TacticEnv} {s s₁ s₂ : GoalState}
    {gid : ℕ} {t : AtomicTactic}
    (h1 : stepTactic env s gid t = some s₁) (h2 : stepTactic env s gid t = some s₂) :
    s₁ = s₂ := by
  rw [h1] at h2
  exact Option.some.inj h2

/-! ### Semantic API Lemmas for Downstream Transposition & Atomization -/

/-- `mkFreshGoals` on an empty list of specs produces the empty goal list. -/
theorem mkFreshGoals_nil (nm : ℕ) : mkFreshGoals nm [] = [] := rfl

/-- Applying `mkAppN` to zero arguments returns the head expression unchanged. -/
theorem NExpr.mkAppN_nil (f : NExpr) : f.mkAppN [] = f := rfl

/-- Replacing the head goal in a list splices `newGoals` in front of `rest`. -/
theorem replaceGoalInList_head (g : Goal) (newGoals rest : List Goal) :
    replaceGoalInList g.id newGoals (g :: rest) = newGoals ++ rest := by
  simp [replaceGoalInList]

/-- Removing two distinct goals from a list commutes. -/
theorem replaceGoalInList_nil_comm (gs : List Goal) {id₁ id₂ : ℕ} (hne : id₁ ≠ id₂) :
    replaceGoalInList id₂ [] (replaceGoalInList id₁ [] gs) =
      replaceGoalInList id₁ [] (replaceGoalInList id₂ [] gs) := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [replaceGoalInList]
    by_cases h1 : g.id = id₁
    · simp only [h1, hne, ite_true, ite_false, List.nil_append, replaceGoalInList]
    · by_cases h2 : g.id = id₂
      · simp only [h2, hne.symm, ite_true, ite_false, List.nil_append, replaceGoalInList]
      · simp only [h1, h2, ite_false, replaceGoalInList, ih]

/-- Removing goal `g₁` preserves lookup of any distinct active goal `g₂` in a nodup goal list. -/
theorem findGoal_replaceGoalInList_of_ne {gs : List Goal} {g₁ g₂ : Goal}
    (hnodup : (gs.map Goal.id).Nodup) (h₂ : g₂ ∈ gs) (hne : g₂.id ≠ g₁.id) :
    (replaceGoalInList g₁.id [] gs).find? (fun g => g.id == g₂.id) = some g₂ := by
  induction gs with
  | nil => cases h₂
  | cons g rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [replaceGoalInList]
    split_ifs with heq
    · simp only [List.nil_append]
      rcases List.mem_cons.mp h₂ with rfl | hrest
      · exact absurd heq hne
      · exact findGoal_of_mem_nodup hnodup.2 hrest
    · simp only [List.find?_cons]
      rcases List.mem_cons.mp h₂ with rfl | hrest
      · simp
      · have hgne : g.id ≠ g₂.id := fun hEq => hnodup.1 (hEq ▸ List.mem_map_of_mem hrest)
        rw [beq_eq_false_iff_ne.mpr hgne]
        exact ih hnodup.2 hrest

/-- Constructing a successful `stepTactic` result from `findGoal` and `evalAtomicTactic`. -/
theorem stepTactic_of_eval {env : TacticEnv} {s : GoalState} {gid : ℕ} {g : Goal}
    {t : AtomicTactic} {out : TacticOutcome}
    (hfind : s.findGoal gid = some g) (heval : evalAtomicTactic env s g t = some out) :
    stepTactic env s gid t =
      some ⟨replaceGoalInList gid out.newGoals s.goals,
        Function.update s.assignments gid (some out.assignment),
        out.nextMVar', out.nextFVar'⟩ := by
  simp only [stepTactic, hfind, heval]

/-- Constructing a failed `stepTactic` result from `findGoal` and failed `evalAtomicTactic`. -/
theorem stepTactic_of_eval_none {env : TacticEnv} {s : GoalState} {gid : ℕ} {g : Goal}
    {t : AtomicTactic}
    (hfind : s.findGoal gid = some g) (heval : evalAtomicTactic env s g t = none) :
    stepTactic env s gid t = none := by
  simp only [stepTactic, hfind, heval]

/-- Evaluating `.exactFVar x` when `x` is present in `g.ctx`. -/
theorem evalAtomicTactic_exactFVar {env : TacticEnv} {s : GoalState} {g : Goal} {x : ℕ}
    (hx : g.ctx.any (fun h => h.fvarId == x) = true) :
    evalAtomicTactic env s g (.exactFVar x) = some ⟨.fvar x, [], s.nextMVar, s.nextFVar⟩ := by
  simp [evalAtomicTactic, hx]

/-- Evaluating `.exactConst c` when `c ∈ env.premises`. -/
theorem evalAtomicTactic_exactConst {env : TacticEnv} {s : GoalState} {g : Goal} {c : ℕ}
    (hc : c ∈ env.premises) :
    evalAtomicTactic env s g (.exactConst c) = some ⟨.const c, [], s.nextMVar, s.nextFVar⟩ := by
  simp [evalAtomicTactic, hc]

/-- Evaluating `.projApply sId fIdx` when `(sId, fIdx) ∈ env.structProjs`. -/
theorem evalAtomicTactic_projApply {env : TacticEnv} {s : GoalState} {g : Goal}
    {sId fIdx : ℕ} (hp : (sId, fIdx) ∈ env.structProjs) :
    evalAtomicTactic env s g (.projApply sId fIdx) =
      some ⟨.proj sId fIdx (.mvar s.nextMVar), [⟨s.nextMVar, g.ctx, g.target⟩],
        s.nextMVar + 1, s.nextFVar⟩ := by
  simp [evalAtomicTactic, hp]

/-- Evaluating `.tailArg` unconditionally splits a goal into 3 subgoals. -/
theorem evalAtomicTactic_tailArg (env : TacticEnv) (s : GoalState) (g : Goal) :
    evalAtomicTactic env s g .tailArg =
      some ⟨.app (.mvar (s.nextMVar + 1)) (.mvar (s.nextMVar + 2)),
        [⟨s.nextMVar, g.ctx, .sort 0⟩,
         ⟨s.nextMVar + 1, g.ctx, .forallE "" (.mvar s.nextMVar) g.target⟩,
         ⟨s.nextMVar + 2, g.ctx, .mvar s.nextMVar⟩],
        s.nextMVar + 3, s.nextFVar⟩ := rfl

/-- Evaluating `.inhabit` when `env.defaultInhabitant g.target = some e`. -/
theorem evalAtomicTactic_inhabit {env : TacticEnv} {s : GoalState} {g : Goal} {e : NExpr}
    (hdef : env.defaultInhabitant g.target = some e) :
    evalAtomicTactic env s g .inhabit = some ⟨e, [], s.nextMVar, s.nextFVar⟩ := by
  simp [evalAtomicTactic, hdef]

/-- Characterization of `.inhabit` outcome from `defaultInhabitant`. -/
theorem evalAtomicTactic_inhabit_eq_some {env : TacticEnv} {s : GoalState} {g : Goal}
    {e : NExpr} {out : TacticOutcome}
    (hdef : env.defaultInhabitant g.target = some e)
    (heval : evalAtomicTactic env s g .inhabit = some out) :
    out = ⟨e, [], s.nextMVar, s.nextFVar⟩ := by
  rw [evalAtomicTactic_inhabit hdef] at heval
  exact (Option.some.inj heval).symm

/-- Evaluating `.assumption idx` when hypothesis `idx` matches `g.target`. -/
theorem evalAtomicTactic_assumption_some {env : TacticEnv} {s : GoalState} {g : Goal}
    {idx : ℕ} {h : Hyp} (hget : g.ctx[idx]? = some h) (hty : h.ty = g.target) :
    evalAtomicTactic env s g (.assumption idx) =
      some ⟨.fvar h.fvarId, [], s.nextMVar, s.nextFVar⟩ := by
  simp [evalAtomicTactic, hget, hty]

/-- Evaluating `.assumption idx` fails when hypothesis `idx`'s type differs from `g.target`. -/
theorem evalAtomicTactic_assumption_none_of_ne {env : TacticEnv} {s : GoalState} {g : Goal}
    {idx : ℕ} {h : Hyp} (hget : g.ctx[idx]? = some h) (hne : h.ty ≠ g.target) :
    evalAtomicTactic env s g (.assumption idx) = none := by
  simp [evalAtomicTactic, hget, hne]

/-- Evaluating `.rewritePosTarget` under matching premise, rule, subexpression, and replacement. -/
theorem evalAtomicTactic_rewritePosTarget {env : TacticEnv} {s : GoalState} {g : Goal}
    {eqId : ℕ} {p : Locus} {symm : Bool} {rule : RewriteRule} {target' : NExpr}
    (hprem : eqId ∈ env.premises) (hrule : env.rewriteRule eqId = some rule)
    (hsub : g.target.subexprAt p = some (if symm then rule.rhs else rule.lhs))
    (hrep : g.target.replaceAt p (if symm then rule.lhs else rule.rhs) = some target') :
    evalAtomicTactic env s g (.rewritePosTarget eqId p symm) =
      some ⟨.app (.app (.const eqMprConst) ((NExpr.const eqId).mkAppN
        ((mkFreshGoals (s.nextMVar + 1) (rule.sideConds.map fun ty => (g.ctx, ty))).map
          fun g' => NExpr.mvar g'.id))) (.mvar s.nextMVar),
        ⟨s.nextMVar, g.ctx, target'⟩ ::
          mkFreshGoals (s.nextMVar + 1) (rule.sideConds.map fun ty => (g.ctx, ty)),
        s.nextMVar + 1 + rule.sideConds.length, s.nextFVar⟩ := by
  simp [evalAtomicTactic, hprem, hrule, hsub, hrep]

/-- Evaluating `.rewritePosHyp` under matching premise, hypothesis, rule, subexpr, and repl. -/
theorem evalAtomicTactic_rewritePosHyp {env : TacticEnv} {s : GoalState} {g : Goal}
    {hypIdx eqId : ℕ} {p : Locus} {symm : Bool} {hyp : Hyp} {rule : RewriteRule} {ty' : NExpr}
    (hprem : eqId ∈ env.premises) (hget : g.ctx[hypIdx]? = some hyp)
    (hrule : env.rewriteRule eqId = some rule)
    (hsub : hyp.ty.subexprAt p = some (if symm then rule.rhs else rule.lhs))
    (hrep : hyp.ty.replaceAt p (if symm then rule.lhs else rule.rhs) = some ty') :
    evalAtomicTactic env s g (.rewritePosHyp hypIdx eqId p symm) =
      some ⟨.app (.app (.const eqMprConst) ((NExpr.const eqId).mkAppN
        ((mkFreshGoals (s.nextMVar + 1) (rule.sideConds.map fun ty => (g.ctx, ty))).map
          fun g' => NExpr.mvar g'.id))) (.mvar s.nextMVar),
        ⟨s.nextMVar, g.ctx.set hypIdx ⟨hyp.fvarId, ty'⟩, g.target⟩ ::
          mkFreshGoals (s.nextMVar + 1) (rule.sideConds.map fun ty => (g.ctx, ty)),
        s.nextMVar + 1 + rule.sideConds.length, s.nextFVar⟩ := by
  simp [evalAtomicTactic, hprem, hget, hrule, hsub, hrep]

end Papers.arxiv_2602_18767
