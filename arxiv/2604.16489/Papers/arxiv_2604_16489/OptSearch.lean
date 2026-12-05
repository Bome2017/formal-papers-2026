module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Zhao, Han Huang, Fangji Fu, Zhifeng
   Hao, "Generalizing Unit Commitment Problem Solving via SAT-based Decoupling",
   arXiv:2604.16489, https://arxiv.org/abs/2604.16489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2604_16489.ComparisonCNF
public import Papers.arxiv_2604_16489.FixedPoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear-Search Optimal SAT Solution Algorithm (Algorithm 1)

This module formalizes Algorithm 1 (`alg:sat-optimal-solution-search-algorithm`, `main.tex:505-528`)
and the theoretical completeness guarantee (`main.tex:363-364, 527`) of Zhao, Huang, Fu, and Hao
(`arXiv:2604.16489`).

Given any CNF formula `Ψ` with an `(n, m)`-bit fixed-point objective vector `O = (o_1, ..., o_L)`
and any sound and complete SAT solver, Algorithm 1 repeatedly solves `Ψ`, extracts the objective
value `Ω`, encodes the strict-improvement constraint `O < Ω` via the binary-comparison CNF
`compareGtCNF` (`eq:compare-opt-1`–`eq:compare-opt-15`) on fresh auxiliary variables, and appends it
to `Ψ` until UNSAT is reached.

## Main definitions

- `Papers.arxiv_2604_16489.IsSoundCompleteSolver`: specification of a sound and complete SAT
  solver oracle on `Cslib.Logic.PL.CNF V`.
- `Papers.arxiv_2604_16489.exhaustiveSATSolver`: constructive, executable sound-and-complete SAT
  solver for any `[DecidableEq V]`.
- `Papers.arxiv_2604_16489.SearchVar`, `strictImproveCNF`: fresh per-iteration variable namespace
  and CNF encoding of `O < Ω` built directly from `compareGtCNF`.
- `Papers.arxiv_2604_16489.linearSearchLoop`, `linearSearchOpt`: fuel-bounded (anytime) and
  full-horizon realizations of Algorithm 1 (`alg:sat-optimal-solution-search-algorithm`).
- `Papers.arxiv_2604_16489.SATOptReduction`: sound-and-complete reduction of a constrained
  optimization problem `(Feasible, obj)` to a CNF formula with an `(n, m)`-bit objective vector.
- `Papers.arxiv_2604_16489.variantExtensionReduction`: pure CNF-extension combinator lifting a
  base `SATOptReduction` to a constrained variant without changing the solver.

## Main results

- `Papers.arxiv_2604_16489.exhaustiveSATSolver_isSoundComplete`: unconditional inhabitation of
  `IsSoundCompleteSolver`.
- `Papers.arxiv_2604_16489.linearSearchLoop_anytime`: under any finite iteration budget (modeling
  time-limited execution, `main.tex:364, 538`), any returned assignment is feasible for `Ψ` and no
  worse than the initial incumbent.
- `Papers.arxiv_2604_16489.linearSearchOpt_eq_none_iff`: Algorithm 1 returns `none` iff `Ψ` is
  unsatisfiable (`main.tex:525`).
- `Papers.arxiv_2604_16489.linearSearchOpt_optimal`: whenever `Ψ` is satisfiable, Algorithm 1
  terminates within `2 ^ L + 1` solver calls and returns a globally optimal solution minimizing
  `fixedPointVal n m (fun i => σ (o i))` over all satisfying assignments of `Ψ`
  (`main.tex:363, 527`).
- `Papers.arxiv_2604_16489.decoupled_solve_optimality`: variant-independent global optimality of
  Algorithm 1 over any `SATOptReduction`.
- `Papers.arxiv_2604_16489.optSearch_nonvacuous_witness`: concrete non-degenerate execution
  witness using `exhaustiveSATSolver` on a multi-model 3-bit fixed-point problem.
-/

public section

namespace Papers.arxiv_2604_16489

open Cslib.Logic.PL

/-- Specification of a sound and complete SAT solver on `Cslib.Logic.PL.CNF V`. -/
structure IsSoundCompleteSolver {V : Type*} (solve : CNF V → Option (V → Bool)) : Prop where
  /-- Every assignment returned by the solver satisfies the input CNF. -/
  sound : ∀ (φ : CNF V) (σ : V → Bool), solve φ = some σ → φ.eval σ = true
  /-- Returning `none` certifies unsatisfiability. -/
  complete : ∀ (φ : CNF V), solve φ = none → ¬ φ.Satisfiable

/-! ### Constructive sound and complete SAT solver (unconditional inhabitant) -/

/-- Recursive exhaustive search over a finite variable list `vs`. -/
private def searchVars {V : Type*} [DecidableEq V] (φ : CNF V) :
    List V → (V → Bool) → Option (V → Bool)
  | [], σ => if φ.eval σ then some σ else none
  | v :: vs, σ =>
      match searchVars φ vs (Function.update σ v false) with
      | some τ => some τ
      | none => searchVars φ vs (Function.update σ v true)

private theorem searchVars_sound {V : Type*} [DecidableEq V] (φ : CNF V) (vs : List V)
    (σ τ : V → Bool) (h : searchVars φ vs σ = some τ) : φ.eval τ = true := by
  induction vs generalizing σ with
  | nil =>
    unfold searchVars at h
    split at h
    · cases h; assumption
    · cases h
  | cons v vs ih =>
    unfold searchVars at h
    cases h0 : searchVars φ vs (Function.update σ v false) with
    | some τ0 =>
      rw [h0] at h
      cases h
      exact ih (Function.update σ v false) h0
    | none =>
      rw [h0] at h
      exact ih (Function.update σ v true) h

private theorem searchVars_complete {V : Type*} [DecidableEq V] (φ : CNF V) (vs : List V)
    (σ : V → Bool) (hnone : searchVars φ vs σ = none) (τ : V → Bool)
    (hagree : ∀ u, u ∉ vs → τ u = σ u) : φ.eval τ = false := by
  induction vs generalizing σ with
  | nil =>
    unfold searchVars at hnone
    have heq : τ = σ := funext fun u => hagree u (List.not_mem_nil)
    subst heq
    split at hnone
    · cases hnone
    · rename_i hf
      cases hev : φ.eval τ
      · rfl
      · exact absurd hev hf
  | cons v vs ih =>
    unfold searchVars at hnone
    cases h0 : searchVars φ vs (Function.update σ v false) with
    | some τ0 =>
      rw [h0] at hnone
      cases hnone
    | none =>
      rw [h0] at hnone
      cases hv : τ v
      · refine ih (Function.update σ v false) h0 fun u hu => ?_
        by_cases huv : u = v
        · subst huv; simp [hv]
        · simp [Function.update, huv, hagree u (by simp [hu, huv])]
      · refine ih (Function.update σ v true) hnone fun u hu => ?_
        by_cases huv : u = v
        · subst huv; simp [hv]
        · simp [Function.update, huv, hagree u (by simp [hu, huv])]

/-- Constructive, executable sound-and-complete SAT solver for any `[DecidableEq V]`, enumerating
truth assignments over `φ.vars`. -/
def exhaustiveSATSolver {V : Type*} [DecidableEq V] (φ : CNF V) : Option (V → Bool) :=
  searchVars φ φ.vars (fun _ => false)

/-- `exhaustiveSATSolver` is unconditionally sound and complete for every `[DecidableEq V]`. -/
theorem exhaustiveSATSolver_isSoundComplete {V : Type*} [DecidableEq V] :
    IsSoundCompleteSolver (@exhaustiveSATSolver V _) := by
  refine ⟨fun φ σ h => searchVars_sound φ φ.vars _ σ h, fun φ hnone ⟨τ, hτ⟩ => ?_⟩
  let τ' : V → Bool := fun u => if u ∈ φ.vars then τ u else false
  have hcongr : φ.eval τ' = φ.eval τ := by
    refine CNF.eval_congr fun u hu => ?_
    simp [τ', hu]
  have hfalse : φ.eval τ' = false :=
    searchVars_complete φ φ.vars (fun _ => false) hnone τ' fun u hu => by simp [τ', hu]
  rw [hcongr, hτ] at hfalse
  cases hfalse

/-! ### Per-iteration strict-improvement constraint `O < Ω` (`main.tex:516-517`) -/

/-- Variable universe for Algorithm 1: original formula variables (`Sum.inl v`) disjointly paired
with fresh per-iteration comparison variables (`Sum.inr (iter, cv)`). -/
abbrev SearchVar (V : Type*) (L : ℕ) : Type _ :=
  V ⊕ (ℕ × CompVar L)

/-- Unit clauses fixing the `X` operand of iteration `iter`'s binary comparator to constant bit
vector `bound`. -/
def fixBoundClauses {V : Type*} {L : ℕ} (iter : ℕ) (bound : Fin L → Bool) :
    CNF (SearchVar V L) :=
  (List.finRange L).map fun i => [(Sum.inr (iter, CompVar.x i), bound i)]

/-- CNF encoding of the strict-improvement constraint `O < Ω` (`Ω > O`) at iteration `iter`,
directly instantiating the paper's binary-comparison CNF `compareGtCNF L` (`eq:compare-opt-1`–`15`)
with `X := bound` (`Ω`) and `Y := o` (`O`). -/
def strictImproveCNF {V : Type*} {L : ℕ} (o : Fin L → V) (iter : ℕ) (bound : Fin L → Bool) :
    CNF (SearchVar V L) :=
  fixBoundClauses iter bound ++
    compareGtCNFOn
      (fun i => Sum.inr (iter, CompVar.x i))
      (fun i => Sum.inl (o i))
      (fun i => Sum.inr (iter, CompVar.t i))
      (fun i => Sum.inr (iter, CompVar.e i))

/-- Exact evaluation characterization of `strictImproveCNF o iter bound`. -/
theorem eval_strictImproveCNF_iff {V : Type*} {L : ℕ} (o : Fin L → V) (iter : ℕ)
    (bound : Fin L → Bool) (τ : SearchVar V L → Bool) :
    (strictImproveCNF o iter bound).eval τ = true ↔
      (∀ i : Fin L, τ (Sum.inr (iter, CompVar.x i)) = bound i) ∧
      (∀ i : Fin L,
        τ (Sum.inr (iter, CompVar.t i)) = canonT bound (fun j => τ (Sum.inl (o j))) i ∧
        τ (Sum.inr (iter, CompVar.e i)) = canonE bound (fun j => τ (Sum.inl (o j))) i) ∧
      fixedPointNat (fun i => τ (Sum.inl (o i))) < fixedPointNat bound := by
  unfold strictImproveCNF fixBoundClauses
  rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff, eval_compareGtCNFOn_iff]
  have hfix :
      (∀ i ∈ List.finRange L,
        Clause.eval τ [(Sum.inr (iter, CompVar.x i), bound i)] = true) ↔
      ∀ i : Fin L, τ (Sum.inr (iter, CompVar.x i)) = bound i := by
    simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, beq_iff_eq]
  rw [hfix]
  constructor
  · rintro ⟨hxb, hdefs, hlt⟩
    have hfun : (fun i => τ (Sum.inr (iter, CompVar.x i))) = bound := funext hxb
    refine ⟨hxb, fun i => ?_, ?_⟩
    · simpa [hfun] using hdefs i
    · simpa [hfun] using hlt
  · rintro ⟨hxb, hdefs, hlt⟩
    have hfun : (fun i => τ (Sum.inr (iter, CompVar.x i))) = bound := funext hxb
    refine ⟨hxb, fun i => ?_, ?_⟩
    · simpa [hfun] using hdefs i
    · simpa [hfun] using hlt

/-- Accumulated CNF after appending strict-improvement constraints for a history of bounds
`bounds = [Ω_0, ..., Ω_{k-1}]` at iterations `0, ..., k - 1`. -/
def accumulatedCNF {V : Type*} {L : ℕ} (psi0 : CNF V) (o : Fin L → V)
    (bounds : List (Fin L → Bool)) : CNF (SearchVar V L) :=
  psi0.relabel Sum.inl ++
    (bounds.mapIdx (fun iter b => strictImproveCNF o iter b)).flatten

private theorem accumulatedCNF_nil {V : Type*} {L : ℕ} (psi0 : CNF V) (o : Fin L → V) :
    accumulatedCNF psi0 o [] = psi0.relabel Sum.inl := by
  simp [accumulatedCNF]

private theorem accumulatedCNF_append_singleton {V : Type*} {L : ℕ} (psi0 : CNF V) (o : Fin L → V)
    (bounds : List (Fin L → Bool)) (b : Fin L → Bool) :
    accumulatedCNF psi0 o (bounds ++ [b]) =
      accumulatedCNF psi0 o bounds ++ strictImproveCNF o bounds.length b := by
  unfold accumulatedCNF
  rw [List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, Nat.zero_add]

private theorem eval_flatten_eq_true_iff {V : Type*} (τ : V → Bool) (l : List (CNF V)) :
    CNF.eval τ l.flatten = true ↔ ∀ φ ∈ l, φ.eval τ = true := by
  induction l with
  | nil => simp [CNF.eval_nil]
  | cons φ φs ih =>
    rw [List.flatten_cons, CNF.eval_append, Bool.and_eq_true, ih, List.forall_mem_cons]

/-- Exact projection/extension characterization of `accumulatedCNF`: a base assignment `σ`
extends to a model of `accumulatedCNF psi0 o bounds` iff `σ` satisfies `psi0` and has objective
strictly below every recorded bound `b ∈ bounds`. -/
theorem exists_ext_accumulatedCNF_iff {V : Type*} {L : ℕ} (psi0 : CNF V) (o : Fin L → V)
    (bounds : List (Fin L → Bool)) (σ : V → Bool) :
    (∃ τ : SearchVar V L → Bool,
      (∀ v, τ (Sum.inl v) = σ v) ∧ (accumulatedCNF psi0 o bounds).eval τ = true) ↔
    psi0.eval σ = true ∧
      ∀ b ∈ bounds, fixedPointNat (fun i => σ (o i)) < fixedPointNat b := by
  constructor
  · rintro ⟨τ, hproj, hsat⟩
    unfold accumulatedCNF at hsat
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel, eval_flatten_eq_true_iff] at hsat
    have hcomp : τ ∘ Sum.inl = σ := funext hproj
    refine ⟨by simpa [hcomp] using hsat.1, fun b hb => ?_⟩
    rcases List.getElem_of_mem hb with ⟨k, hk, rfl⟩
    have hmem : strictImproveCNF o k bounds[k] ∈
        bounds.mapIdx (fun iter b => strictImproveCNF o iter b) := by
      rw [List.mem_iff_getElem]
      refine ⟨k, by simp [hk], ?_⟩
      simp
    have hkSat := (eval_strictImproveCNF_iff o k bounds[k] τ).mp (hsat.2 _ hmem)
    simpa [hproj] using hkSat.2.2
  · rintro ⟨hpsi, hlt⟩
    let τ : SearchVar V L → Bool := fun
      | Sum.inl v => σ v
      | Sum.inr (iter, .x i) => if h : iter < bounds.length then bounds[iter] i else false
      | Sum.inr (iter, .y i) => σ (o i)
      | Sum.inr (iter, .t i) =>
          if h : iter < bounds.length then canonT bounds[iter] (fun j => σ (o j)) i else false
      | Sum.inr (iter, .e i) =>
          if h : iter < bounds.length then canonE bounds[iter] (fun j => σ (o j)) i else false
    refine ⟨τ, fun _ => rfl, ?_⟩
    unfold accumulatedCNF
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel, eval_flatten_eq_true_iff]
    refine ⟨hpsi, fun φ hφ => ?_⟩
    rw [List.mem_iff_getElem] at hφ
    rcases hφ with ⟨k, hk, rfl⟩
    have hk' : k < bounds.length := by simpa using hk
    simp only [List.getElem_mapIdx]
    rw [eval_strictImproveCNF_iff]
    refine ⟨fun i => by simp [τ, hk'], fun i => by simp [τ, hk'],
      hlt bounds[k] (List.getElem_mem hk')⟩

/-- Projection soundness for any model `τ` of `accumulatedCNF psi0 o bounds`. -/
theorem eval_of_accumulatedCNF {V : Type*} {L : ℕ} {psi0 : CNF V} {o : Fin L → V}
    {bounds : List (Fin L → Bool)} {τ : SearchVar V L → Bool}
    (hsat : (accumulatedCNF psi0 o bounds).eval τ = true) :
    psi0.eval (fun v => τ (Sum.inl v)) = true ∧
      ∀ b ∈ bounds, fixedPointNat (fun i => τ (Sum.inl (o i))) < fixedPointNat b :=
  (exists_ext_accumulatedCNF_iff psi0 o bounds (fun v => τ (Sum.inl v))).mp ⟨τ, fun _ => rfl, hsat⟩

/-! ### Algorithm 1 (`alg:sat-optimal-solution-search-algorithm`, `main.tex:505-528`) -/

/-- Fuel-bounded execution loop of Algorithm 1 (`main.tex:511-520`): at each step, solves `psi`; if
UNSAT returns `latest`, otherwise records `vBase`, encodes `O < Ω` at iteration `iter`, appends it
to `psi`, and continues. -/
def linearSearchLoop {V : Type*} {L : ℕ}
    (solve : CNF (SearchVar V L) → Option (SearchVar V L → Bool))
    (o : Fin L → V) :
    ℕ → ℕ → CNF (SearchVar V L) → Option (V → Bool) → Option (V → Bool)
  | 0, _, _, latest => latest
  | fuel + 1, iter, psi, latest =>
      match solve psi with
      | none => latest
      | some v =>
          let vBase : V → Bool := fun x => v (Sum.inl x)
          let omega : Fin L → Bool := fun i => vBase (o i)
          let psi' := psi ++ strictImproveCNF o iter omega
          linearSearchLoop solve o fuel (iter + 1) psi' (some vBase)

/-- Full-horizon Algorithm 1 (`alg:sat-optimal-solution-search-algorithm`, `main.tex:505-528`)
starting from `V_latest = none`, `iter = 0`, `Ψ = psi.relabel Sum.inl`, with guaranteed termination
budget `2 ^ L + 1`. -/
def linearSearchOpt {V : Type*} {L : ℕ}
    (solve : CNF (SearchVar V L) → Option (SearchVar V L → Bool))
    (o : Fin L → V) (psi : CNF V) : Option (V → Bool) :=
  linearSearchLoop solve o (2 ^ L + 1) 0 (psi.relabel Sum.inl) none

/-- **Anytime Feasibility & Monotone Improvement** (`main.tex:364, 538`): for any finite iteration
budget `fuel` (modeling time-limited execution), every solution returned by `linearSearchLoop` is
feasible for `psi0` and achieves an objective value no worse than the current incumbent. -/
theorem linearSearchLoop_anytime {V : Type*} {L : ℕ}
    {solve : CNF (SearchVar V L) → Option (SearchVar V L → Bool)}
    (hsolve : IsSoundCompleteSolver solve)
    (psi0 : CNF V) (o : Fin L → V) :
    ∀ (fuel : ℕ) (bounds : List (Fin L → Bool)) (latest : Option (V → Bool)),
      (∀ σ₀, latest = some σ₀ →
        psi0.eval σ₀ = true ∧ (∀ b ∈ bounds, fixedPointNat (fun i => σ₀ (o i)) ≤ fixedPointNat b) ∧
        (∃ b ∈ bounds, fixedPointNat b = fixedPointNat (fun i => σ₀ (o i)))) →
      (∀ σ, linearSearchLoop solve o fuel bounds.length (accumulatedCNF psi0 o bounds) latest =
          some σ →
        psi0.eval σ = true ∧
        ∀ σ₀, latest = some σ₀ →
          fixedPointNat (fun i => σ (o i)) ≤ fixedPointNat (fun i => σ₀ (o i))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro bounds latest hlat σ hret
    simp only [linearSearchLoop] at hret
    have h := hlat σ hret
    refine ⟨h.1, fun σ₀ h0 => ?_⟩
    rw [hret] at h0
    cases h0
    exact le_rfl
  | succ fuel ih =>
    intro bounds latest hlat σ hret
    unfold linearSearchLoop at hret
    cases hcall : solve (accumulatedCNF psi0 o bounds) with
    | none =>
      rw [hcall] at hret
      dsimp only at hret
      have h := hlat σ hret
      refine ⟨h.1, fun σ₀ h0 => ?_⟩
      rw [hret] at h0
      cases h0
      exact le_rfl
    | some v =>
      rw [hcall] at hret
      dsimp only at hret
      have hv := eval_of_accumulatedCNF (hsolve.sound _ v hcall)
      let vBase : V → Bool := fun x => v (Sum.inl x)
      let omega : Fin L → Bool := fun i => vBase (o i)
      have hacc :
          accumulatedCNF psi0 o bounds ++ strictImproveCNF o bounds.length omega =
            accumulatedCNF psi0 o (bounds ++ [omega]) :=
        (accumulatedCNF_append_singleton psi0 o bounds omega).symm
      have hlen : bounds.length + 1 = (bounds ++ [omega]).length := by simp
      rw [hacc, hlen] at hret
      have hlat' : ∀ σ₁, some vBase = some σ₁ →
          psi0.eval σ₁ = true ∧
          (∀ b ∈ bounds ++ [omega], fixedPointNat (fun i => σ₁ (o i)) ≤ fixedPointNat b) ∧
          (∃ b ∈ bounds ++ [omega], fixedPointNat b = fixedPointNat (fun i => σ₁ (o i))) := by
        intro σ₁ h1
        cases h1
        refine ⟨hv.1, fun b hb => ?_, omega, by simp, rfl⟩
        rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact le_of_lt (hv.2 b hb)
        · exact le_rfl
      have hres := ih (bounds ++ [omega]) (some vBase) hlat' σ hret
      refine ⟨hres.1, fun σ₀ h0 => ?_⟩
      obtain ⟨_, _, b₀, hb₀, hbe⟩ := hlat σ₀ h0
      have hltStep : fixedPointNat (fun i => vBase (o i)) < fixedPointNat (fun i => σ₀ (o i)) := by
        rw [← hbe]
        exact hv.2 b₀ hb₀
      exact le_trans (hres.2 vBase rfl) (le_of_lt hltStep)

/-- Core inductive optimality invariant: once a feasible incumbent `σ₀` has been found with
`fixedPointNat (σ₀ ∘ o) < fuel`, `linearSearchLoop` terminates in UNSAT and returns a globally
optimal assignment minimizing `fixedPointNat (σ ∘ o)`. -/
private theorem linearSearchLoop_optimal_from_incumbent {V : Type*} {L : ℕ}
    {solve : CNF (SearchVar V L) → Option (SearchVar V L → Bool)}
    (hsolve : IsSoundCompleteSolver solve)
    (psi0 : CNF V) (o : Fin L → V) :
    ∀ (fuel : ℕ) (bounds : List (Fin L → Bool)) (σ₀ : V → Bool),
      psi0.eval σ₀ = true →
      (∀ b ∈ bounds, fixedPointNat (fun i => σ₀ (o i)) ≤ fixedPointNat b) →
      (∃ b ∈ bounds, fixedPointNat b = fixedPointNat (fun i => σ₀ (o i))) →
      fixedPointNat (fun i => σ₀ (o i)) < fuel →
      ∃ σ_opt : V → Bool,
        linearSearchLoop solve o fuel bounds.length (accumulatedCNF psi0 o bounds) (some σ₀) =
          some σ_opt ∧
        psi0.eval σ_opt = true ∧
        ∀ σ : V → Bool, psi0.eval σ = true →
          fixedPointNat (fun i => σ_opt (o i)) ≤ fixedPointNat (fun i => σ (o i)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ hlt
    exact (Nat.not_lt_zero _ hlt).elim
  | succ fuel ih =>
    intro bounds σ₀ hσ₀ hleB hexB hltFuel
    unfold linearSearchLoop
    cases hcall : solve (accumulatedCNF psi0 o bounds) with
    | none =>
      refine ⟨σ₀, rfl, hσ₀, fun σ hσ => ?_⟩
      by_contra hnotle
      have hlt : fixedPointNat (fun i => σ (o i)) < fixedPointNat (fun i => σ₀ (o i)) := by omega
      have hsat : (accumulatedCNF psi0 o bounds).Satisfiable := by
        have hex := (exists_ext_accumulatedCNF_iff psi0 o bounds σ).mpr
          ⟨hσ, fun b hb => lt_of_lt_of_le hlt (hleB b hb)⟩
        rcases hex with ⟨τ, _, hτ⟩
        exact ⟨τ, hτ⟩
      exact hsolve.complete _ hcall hsat
    | some v =>
      dsimp only
      have hv := eval_of_accumulatedCNF (hsolve.sound _ v hcall)
      let vBase : V → Bool := fun x => v (Sum.inl x)
      let omega : Fin L → Bool := fun i => vBase (o i)
      have hacc :
          accumulatedCNF psi0 o bounds ++ strictImproveCNF o bounds.length omega =
            accumulatedCNF psi0 o (bounds ++ [omega]) :=
        (accumulatedCNF_append_singleton psi0 o bounds omega).symm
      have hlen : bounds.length + 1 = (bounds ++ [omega]).length := by simp
      rw [hacc, hlen]
      obtain ⟨b₀, hb₀, hbe⟩ := hexB
      have hltStep : fixedPointNat (fun i => vBase (o i)) < fixedPointNat (fun i => σ₀ (o i)) := by
        rw [← hbe]
        exact hv.2 b₀ hb₀
      refine ih (bounds ++ [omega]) vBase hv.1 ?_ ⟨omega, by simp, rfl⟩ (by omega)
      intro b hb
      rw [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact le_of_lt (hv.2 b hb)
      · exact le_rfl

/-- **Infeasibility Completeness of Algorithm 1** (`main.tex:525`):
`linearSearchOpt` returns `none` if and only if the reduced SAT instance `psi` is unsatisfiable. -/
theorem linearSearchOpt_eq_none_iff {V : Type*} {L : ℕ}
    {solve : CNF (SearchVar V L) → Option (SearchVar V L → Bool)}
    (hsolve : IsSoundCompleteSolver solve) (o : Fin L → V) (psi : CNF V) :
    linearSearchOpt solve o psi = none ↔ ¬ psi.Satisfiable := by
  unfold linearSearchOpt
  rw [← accumulatedCNF_nil psi o]
  unfold linearSearchLoop
  cases hcall : solve (accumulatedCNF psi o []) with
  | none =>
    dsimp only
    simp only [true_iff]
    intro ⟨σ, hσ⟩
    have hex := (exists_ext_accumulatedCNF_iff psi o [] σ).mpr ⟨hσ, by simp⟩
    rcases hex with ⟨τ, _, hτ⟩
    exact hsolve.complete _ hcall ⟨τ, hτ⟩
  | some v =>
    dsimp only
    have hv := eval_of_accumulatedCNF (hsolve.sound _ v hcall)
    let vBase : V → Bool := fun x => v (Sum.inl x)
    let omega : Fin L → Bool := fun i => vBase (o i)
    have hacc :
        accumulatedCNF psi o [] ++ strictImproveCNF o 0 omega =
          accumulatedCNF psi o [omega] := by
      simpa using (accumulatedCNF_append_singleton psi o [] omega).symm
    have hlen : (0 : ℕ) + 1 = ([omega] : List (Fin L → Bool)).length := rfl
    rw [hacc, hlen]
    have hopt := linearSearchLoop_optimal_from_incumbent hsolve psi o (2 ^ L) [omega] vBase hv.1
      (by simp [omega]) ⟨omega, by simp, rfl⟩ (fixedPointNat_lt_two_pow _)
    rcases hopt with ⟨σ_opt, hret, hsatOpt, _⟩
    rw [hret]
    constructor
    · intro h; cases h
    · intro hnsat; exact (hnsat ⟨σ_opt, hsatOpt⟩).elim

/-- **Global Optimality and Theoretical Completeness of Algorithm 1**
(`alg:sat-optimal-solution-search-algorithm`, `main.tex:363, 527`):
for any satisfiable CNF `psi` with `(n, m)`-bit fixed-point objective vector `o` and any sound and
complete SAT solver `solve`, Algorithm 1 terminates within `2 ^ (n + m) + 1` solver calls and
returns a feasible assignment `σ_opt` minimizing `fixedPointVal n m (fun i => σ (o i))` globally
over all satisfying assignments of `psi`. -/
theorem linearSearchOpt_optimal {V : Type*} {n m : ℕ}
    {solve : CNF (SearchVar V (n + m)) → Option (SearchVar V (n + m) → Bool)}
    (hsolve : IsSoundCompleteSolver solve) (o : Fin (n + m) → V) {psi : CNF V}
    (hsat : psi.Satisfiable) :
    ∃ σ_opt : V → Bool,
      linearSearchOpt solve o psi = some σ_opt ∧
      psi.eval σ_opt = true ∧
      ∀ σ : V → Bool, psi.eval σ = true →
        fixedPointVal n m (fun i => σ_opt (o i)) ≤ fixedPointVal n m (fun i => σ (o i)) := by
  unfold linearSearchOpt
  rw [← accumulatedCNF_nil psi o]
  unfold linearSearchLoop
  cases hcall : solve (accumulatedCNF psi o []) with
  | none =>
    rcases hsat with ⟨σ, hσ⟩
    rcases (exists_ext_accumulatedCNF_iff psi o [] σ).mpr ⟨hσ, by simp⟩ with ⟨τ, _, hτ⟩
    exact (hsolve.complete _ hcall ⟨τ, hτ⟩).elim
  | some v =>
    dsimp only
    have hv := eval_of_accumulatedCNF (hsolve.sound _ v hcall)
    let vBase : V → Bool := fun x => v (Sum.inl x)
    let omega : Fin (n + m) → Bool := fun i => vBase (o i)
    have hacc :
        accumulatedCNF psi o [] ++ strictImproveCNF o 0 omega =
          accumulatedCNF psi o [omega] := by
      simpa using (accumulatedCNF_append_singleton psi o [] omega).symm
    have hlen : (0 : ℕ) + 1 = ([omega] : List (Fin (n + m) → Bool)).length := rfl
    rw [hacc, hlen]
    obtain ⟨σ_opt, hret, hsatOpt, hmin⟩ :=
      linearSearchLoop_optimal_from_incumbent hsolve psi o (2 ^ (n + m)) [omega] vBase hv.1
        (by simp [omega]) ⟨omega, by simp, rfl⟩ (fixedPointNat_lt_two_pow _)
    refine ⟨σ_opt, hret, hsatOpt, fun σ hσ => ?_⟩
    rw [fixedPointVal_le_iff_nat]
    exact hmin σ hσ

/-- **Sufficient-Horizon Stabilization**: any fuel budget `fuel ≥ 2 ^ L + 1` guarantees Algorithm 1
terminates in UNSAT with a globally optimal assignment. -/
theorem linearSearchLoop_optimal_of_ge_two_pow {V : Type*} {n m : ℕ}
    {solve : CNF (SearchVar V (n + m)) → Option (SearchVar V (n + m) → Bool)}
    (hsolve : IsSoundCompleteSolver solve) (o : Fin (n + m) → V) {psi : CNF V}
    (hsat : psi.Satisfiable) {fuel : ℕ} (hfuel : 2 ^ (n + m) + 1 ≤ fuel) :
    ∃ σ_opt : V → Bool,
      linearSearchLoop solve o fuel 0 (psi.relabel Sum.inl) none = some σ_opt ∧
      psi.eval σ_opt = true ∧
      ∀ σ : V → Bool, psi.eval σ = true →
        fixedPointVal n m (fun i => σ_opt (o i)) ≤ fixedPointVal n m (fun i => σ (o i)) := by
  rcases Nat.exists_eq_add_of_le hfuel with ⟨d, rfl⟩
  have hsucc : 2 ^ (n + m) + 1 + d = (2 ^ (n + m) + d) + 1 := by omega
  rw [hsucc, ← accumulatedCNF_nil psi o]
  unfold linearSearchLoop
  cases hcall : solve (accumulatedCNF psi o []) with
  | none =>
    rcases hsat with ⟨σ, hσ⟩
    rcases (exists_ext_accumulatedCNF_iff psi o [] σ).mpr ⟨hσ, by simp⟩ with ⟨τ, _, hτ⟩
    exact (hsolve.complete _ hcall ⟨τ, hτ⟩).elim
  | some v =>
    dsimp only
    have hv := eval_of_accumulatedCNF (hsolve.sound _ v hcall)
    let vBase : V → Bool := fun x => v (Sum.inl x)
    let omega : Fin (n + m) → Bool := fun i => vBase (o i)
    have hacc :
        accumulatedCNF psi o [] ++ strictImproveCNF o 0 omega =
          accumulatedCNF psi o [omega] := by
      simpa using (accumulatedCNF_append_singleton psi o [] omega).symm
    have hlen : (0 : ℕ) + 1 = ([omega] : List (Fin (n + m) → Bool)).length := rfl
    rw [hacc, hlen]
    have hlt : fixedPointNat (fun i => vBase (o i)) < 2 ^ (n + m) + d :=
      lt_of_lt_of_le (fixedPointNat_lt_two_pow _) (Nat.le_add_right _ _)
    obtain ⟨σ_opt, hret, hsatOpt, hmin⟩ :=
      linearSearchLoop_optimal_from_incumbent hsolve psi o (2 ^ (n + m) + d) [omega] vBase hv.1
        (by simp [omega]) ⟨omega, by simp, rfl⟩ hlt
    refine ⟨σ_opt, hret, hsatOpt, fun σ hσ => ?_⟩
    rw [fixedPointVal_le_iff_nat]
    exact hmin σ hσ

/-! ### Non-degenerate concrete execution witness -/

/-- Non-degenerate 3-bit (`n = 2, m = 1`) CNF whose satisfying assignments have objective codes
`{3, 5, 6, 7}` (fixed-point values `{1.5, 2.5, 3.0, 3.5}`), with unique minimum `1.5` (`011_2`). -/
private def sampleOptCNF : CNF (Fin 3) :=
  [ [(0, true), (1, true)],
    [(0, true), (2, true)],
    [(1, true), (2, true)] ]

/-- Joint non-vacuity and optimality witness for Algorithm 1: running `linearSearchOpt` with
`exhaustiveSATSolver` on a concrete multi-model 3-bit fixed-point CNF (`n = 2, m = 1`) returns a
feasible assignment achieving the exact global minimum `3 / 2` (`1.5`), strictly below feasible
alternatives such as `3`. -/
theorem optSearch_nonvacuous_witness :
    ∃ (psi : CNF (Fin 3)) (σ_opt : Fin 3 → Bool),
      linearSearchOpt exhaustiveSATSolver id psi = some σ_opt ∧
      psi.eval σ_opt = true ∧
      fixedPointVal 2 1 σ_opt = 3 / 2 ∧
      (∃ σ_sub : Fin 3 → Bool,
        psi.eval σ_sub = true ∧
        fixedPointVal 2 1 σ_opt < fixedPointVal 2 1 σ_sub) := by
  let vec3 : Fin 3 → Bool := fun i => i != 0
  let vec6 : Fin 3 → Bool := fun i => i != 2
  have hsat : sampleOptCNF.Satisfiable :=
    ⟨fun _ => true, by decide⟩
  obtain ⟨σ_opt, hret, hfeas, hmin⟩ :=
    linearSearchOpt_optimal (n := 2) (m := 1) exhaustiveSATSolver_isSoundComplete id hsat
  have h3feas : sampleOptCNF.eval vec3 = true := by decide
  have h6feas : sampleOptCNF.eval vec6 = true := by decide
  have hnat3 : fixedPointNat vec3 = 3 := by
    rw [fixedPointNat_succ, fixedPointNat_succ, fixedPointNat_succ, fixedPointNat_zero_len]
    decide
  have hnat6 : fixedPointNat vec6 = 6 := by
    rw [fixedPointNat_succ, fixedPointNat_succ, fixedPointNat_succ, fixedPointNat_zero_len]
    decide
  have hle3 : fixedPointNat σ_opt ≤ 3 := by
    have h := (fixedPointVal_le_iff_nat 2 1 σ_opt vec3).mp (hmin _ h3feas)
    rwa [hnat3] at h
  have hge3 : 3 ≤ fixedPointNat σ_opt := by
    have hsum :
        fixedPointNat σ_opt =
          (if σ_opt 0 then 4 else 0) + (if σ_opt 1 then 2 else 0) + (if σ_opt 2 then 1 else 0) := by
      rw [fixedPointNat_succ, fixedPointNat_succ, fixedPointNat_succ, fixedPointNat_zero_len]
      change (if σ_opt 0 then 4 else 0) +
          ((if σ_opt 1 then 2 else 0) + ((if σ_opt 2 then 1 else 0) + 0)) = _
      omega
    have hcl :
        (σ_opt 0 = true ∨ σ_opt 1 = true) ∧
        (σ_opt 0 = true ∨ σ_opt 2 = true) ∧
        (σ_opt 1 = true ∨ σ_opt 2 = true) := by
      simp only [sampleOptCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
        Literal.eval_mk, Bool.and_eq_true, Bool.or_eq_true, Bool.and_true, Bool.or_false,
        beq_iff_eq] at hfeas
      exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2⟩
    rw [hsum]
    cases h0 : σ_opt 0 <;> cases h1 : σ_opt 1 <;> cases h2 : σ_opt 2 <;> simp_all
  have heq3 : fixedPointNat σ_opt = 3 := by omega
  have hval : fixedPointVal 2 1 σ_opt = 3 / 2 := by
    rw [fixedPointVal_eq_div, heq3]
    norm_num
  have hval6 : fixedPointVal 2 1 vec6 = 3 := by
    rw [fixedPointVal_eq_div, hnat6]
    norm_num
  exact ⟨sampleOptCNF, σ_opt, hret, hfeas, hval, vec6, h6feas, by linarith⟩

/-! ### General Decoupled SAT Optimization Interface (`main.tex:176-180, 384-395, 497-528`) -/

/-- A sound and complete SAT-based reduction of a constrained optimization problem
`(Feasible, obj)` on solution space `Sol` to a CNF formula `cnf` with an `(n, m)`-bit fixed-point
objective vector `objBits`. -/
structure SATOptReduction (Sol : Type*) (n m : ℕ) (Feasible : Sol → Prop) (obj : Sol → ℝ) where
  /-- Boolean variable universe of the reduced SAT instance. -/
  Var : Type*
  /-- Reduced CNF formula `Ψ`. -/
  cnf : CNF Var
  /-- Objective bit vector `O = (o_1, ..., o_{n+m})` inside `Ψ`. -/
  objBits : Fin (n + m) → Var
  /-- Decoder extracting a candidate problem solution from a truth assignment. -/
  decode : (Var → Bool) → Sol
  /-- Soundness: every satisfying assignment of `Ψ` decodes to a feasible solution whose objective
  equals the encoded fixed-point value of `O`. -/
  sound : ∀ σ : Var → Bool, cnf.eval σ = true →
    Feasible (decode σ) ∧ obj (decode σ) = fixedPointVal n m (fun i => σ (objBits i))
  /-- Completeness: every feasible solution admits a satisfying assignment of `Ψ` decoding to it. -/
  complete : ∀ s : Sol, Feasible s →
    ∃ σ : Var → Bool, cnf.eval σ = true ∧ decode σ = s

/-- **Decoupled Optimality Theorem** (`main.tex:363, 503, 525-527`):
given any `SATOptReduction` and any sound-and-complete SAT solver, running Algorithm 1
(`linearSearchOpt`) on `(red.cnf, red.objBits)` returns `none` iff no feasible solution exists, and
otherwise returns a satisfying assignment whose decoded solution is globally optimal. -/
theorem decoupled_solve_optimality {Sol : Type*} {n m : ℕ} {Feasible : Sol → Prop} {obj : Sol → ℝ}
    (red : SATOptReduction Sol n m Feasible obj)
    {solve : CNF (SearchVar red.Var (n + m)) → Option (SearchVar red.Var (n + m) → Bool)}
    (hsolve : IsSoundCompleteSolver solve) :
    (linearSearchOpt solve red.objBits red.cnf = none ↔ ¬ ∃ s, Feasible s) ∧
    ((∃ s, Feasible s) →
      ∃ σ_opt : red.Var → Bool,
        linearSearchOpt solve red.objBits red.cnf = some σ_opt ∧
        Feasible (red.decode σ_opt) ∧
        ∀ s : Sol, Feasible s → obj (red.decode σ_opt) ≤ obj s) := by
  have hsatIff : red.cnf.Satisfiable ↔ ∃ s, Feasible s := by
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨red.decode σ, (red.sound σ hσ).1⟩
    · rintro ⟨s, hs⟩
      rcases red.complete s hs with ⟨σ, hσ, _⟩
      exact ⟨σ, hσ⟩
  refine ⟨(linearSearchOpt_eq_none_iff hsolve red.objBits red.cnf).trans (not_congr hsatIff), ?_⟩
  intro hfeas
  obtain ⟨σ_opt, hret, hsat, hmin⟩ :=
    linearSearchOpt_optimal hsolve red.objBits (hsatIff.mpr hfeas)
  have hsoundOpt := red.sound σ_opt hsat
  refine ⟨σ_opt, hret, hsoundOpt.1, fun s hs => ?_⟩
  obtain ⟨σ, hσ, hdec⟩ := red.complete s hs
  have hsoundS := red.sound σ hσ
  rw [hdec] at hsoundS
  rw [hsoundOpt.2, hsoundS.2]
  exact hmin σ hσ

/-- **Variant Extension Decoupling Combinator** (`main.tex:227-248, 388-395`):
appending a variant constraint CNF `extraCNF` (over `red.Var ⊕ ExtraVar`) to a base
`SATOptReduction` yields a `SATOptReduction` for `Feasible ∧ Extra` that is solved to global
optimality by the exact same `linearSearchOpt` algorithm without modifying the solver. -/
@[expose] def variantExtensionReduction {Sol : Type*} {n m : ℕ} {Feasible Extra : Sol → Prop}
    {obj : Sol → ℝ} (red : SATOptReduction Sol n m Feasible obj)
    (ExtraVar : Type*) (extraCNF : CNF (red.Var ⊕ ExtraVar))
    (hSound : ∀ τ : red.Var ⊕ ExtraVar → Bool,
      red.cnf.eval (τ ∘ Sum.inl) = true → extraCNF.eval τ = true →
      Extra (red.decode (τ ∘ Sum.inl)))
    (hComplete : ∀ σ : red.Var → Bool,
      red.cnf.eval σ = true → Extra (red.decode σ) →
      ∃ τ : red.Var ⊕ ExtraVar → Bool,
        (∀ v, τ (Sum.inl v) = σ v) ∧ extraCNF.eval τ = true) :
    SATOptReduction Sol n m (fun s => Feasible s ∧ Extra s) obj where
  Var := red.Var ⊕ ExtraVar
  cnf := red.cnf.relabel Sum.inl ++ extraCNF
  objBits := fun i => Sum.inl (red.objBits i)
  decode := fun τ => red.decode (τ ∘ Sum.inl)
  sound := by
    intro τ hτ
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel] at hτ
    have hbase := red.sound (τ ∘ Sum.inl) hτ.1
    exact ⟨⟨hbase.1, hSound τ hτ.1 hτ.2⟩, hbase.2⟩
  complete := by
    rintro s ⟨hfeas, hextra⟩
    obtain ⟨σ, hσ, hdec⟩ := red.complete s hfeas
    have hextra' : Extra (red.decode σ) := hdec.symm ▸ hextra
    obtain ⟨τ, hproj, hext⟩ := hComplete σ hσ hextra'
    have hcomp : τ ∘ Sum.inl = σ := funext hproj
    refine ⟨τ, ?_, by rw [hcomp, hdec]⟩
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel, hcomp]
    exact ⟨hσ, hext⟩

end Papers.arxiv_2604_16489
