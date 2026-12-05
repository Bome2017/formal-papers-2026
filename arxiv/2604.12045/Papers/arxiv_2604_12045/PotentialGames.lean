module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinzenz Thoma, Zebang Shen, Niao He, "On
   the Connectedness of Sublevel Sets in Invex Optimization", arXiv:2604.12045v1,
   https://arxiv.org/abs/2604.12045. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.PotentialGame
public import PaperLib.Topology.Semicontinuity.SetValued.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_12045.Sublevel

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incave Potential Games, Game Carriers, and Economic Shared-Reward Games

Formalization of the $n$-player continuous game carriers, best-response and rationalizability
operators, Section 3.2 incave potential games, and the economic shared-reward counterexample and
repairs from Vinzenz Thoma, Zebang Shen, and Niao He, *On the Connectedness of Sublevel Sets in
Invex Optimization* (`arXiv:2604.12045v1`), on canonical `Mathlib` (`EuclideanSpace ℝ (Fin n)`)
and `PaperLib` (`GameTheory`, `SetValued`, `VariationalAnalysis`) carriers under standard Lean
axioms.

## Main declarations

- `JointAction`, `OpponentProfile`, `pt2`, `piMinus`, `insertAction`, `brAt`, `brOp`, `nashSet`,
  `jointBestResponseMap`, `ratK`, `rationalizableSet`, `nashSet_subset_rationalizableSet`,
  `ratK_antitone_of_subset`: joint Euclidean action spaces, opponent projections, best-response
  maps, Nash equilibria, and iterative rationalizability operators with full `@[simp]`/`_def` APIs.
- `IsIncavePotentialGame`, `isExactPotential_of_isIncavePotentialGame`,
  `nashSet_eq_globalMaxima_of_isIncavePotentialGame`,
  `isConnected_nashSet_of_isIncavePotentialGame`: incave potential games, Monderer–Shapley exact
  potential equivalence via segment integration, and nonemptiness and connectedness of the Nash
  equilibrium set.
- `econUtility`, `econPotential`, `isConnected_nashSet_econ_of_decreasingAtInfinity`,
  `decreasingAtInfinity_econPotential_of_coercive`, `isConnected_nashSet_econ_of_coercive`,
  `econIncaveKernel₁`, `econIncaveKernel`, `econCounterB`, `econCounterC`,
  `econIncaveCounterexample`: economic shared-reward minus individual-cost games, counterexample
  to the literal asymptotic-decrease claim, and
  repaired connectedness theorems.

## Source correspondence (`arXiv:2604.12045v1`)

- `chapters/games.tex:148-186`, `chapters/appendix.tex:79-83`:
  `IsIncavePotentialGame`, `isExactPotential_of_isIncavePotentialGame`,
  `nashSet_eq_globalMaxima_of_isIncavePotentialGame`,
  `isConnected_nashSet_of_isIncavePotentialGame`,
  `econUtility`, `econPotential`, `isConnected_nashSet_econ_of_decreasingAtInfinity`,
  `decreasingAtInfinity_econPotential_of_coercive`, `isConnected_nashSet_econ_of_coercive`,
  `econIncaveCounterexample`.
- `chapters/games.tex:152-156, 222-238`: `JointAction`, `OpponentProfile`, `piMinus`,
  `insertAction`, `brAt`, `brOp`, `nashSet`, `jointBestResponseMap`, `ratK`, `rationalizableSet`,
  `nashSet_subset_rationalizableSet`, `ratK_antitone_of_subset`.

## Formalization Notes

In `\label{ex:econincave}` (`chapters/games.tex:174-185`), incavity and asymptotic decrease of
$b$ together with shared-$\eta$ invexity and asymptotic increase of each $c_i$ do not ensure
that $P(a) = b(a) - \sum_i c_i(a_i)$ is decreasing at infinity, because bounded costs $c_i$
permit horizontal asymptotes along coordinate axes (`econIncaveCounterexample`). The repaired
results `isConnected_nashSet_econ_of_decreasingAtInfinity` (assuming `DecreasingAtInfinity P`)
and `isConnected_nashSet_econ_of_coercive` (assuming coercive individual costs) close this gap.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12045

open Filter Set Topology
open PaperLib

/-! ### Joint action spaces, opponent projections, and best-response correspondences -/

section GameCarriers

/-- Joint Euclidean action space $\mathcal{A} = \prod_{i=0}^{n-1} \mathbb{R}^{d_i}$. -/
abbrev JointAction {n : ℕ} (d : Fin n → ℕ) : Type :=
  ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i))

/-- Opponent action profile space $\prod_{j \neq i} \mathbb{R}^{d_j}$ for player $i$. -/
abbrev OpponentProfile {n : ℕ} (d : Fin n → ℕ) (i : Fin n) : Type :=
  ∀ j : {j : Fin n // j ≠ i}, EuclideanSpace ℝ (Fin (d j.1))

/-- Canonical point `(x, y)` in the two-player one-dimensional action space. -/
def pt2 (x y : ℝ) : JointAction (fun _ : Fin 2 ↦ 1) :=
  ![WithLp.toLp 2 ![x], WithLp.toLp 2 ![y]]

/-- Definitional equality for `pt2`. -/
theorem pt2_def (x y : ℝ) : pt2 x y = ![WithLp.toLp 2 ![x], WithLp.toLp 2 ![y]] := by rfl

@[simp, grind =]
theorem pt2_zero (x y : ℝ) : pt2 x y 0 0 = x := by rfl

@[simp, grind =]
theorem pt2_one (x y : ℝ) : pt2 x y 1 0 = y := by rfl

@[simp]
theorem pt2_zero_zero : pt2 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Projection $\pi_{-i}$ mapping a joint action profile to all opponents' actions. -/
def piMinus {n : ℕ} (d : Fin n → ℕ) (i : Fin n) (a : JointAction d) : OpponentProfile d i :=
  fun j ↦ a j.1

/-- Definitional equality for `piMinus`. -/
theorem piMinus_def {n : ℕ} (d : Fin n → ℕ) (i : Fin n) (a : JointAction d) :
    piMinus d i a = fun j : {j : Fin n // j ≠ i} ↦ a j.1 := by rfl

@[simp, grind =]
theorem piMinus_apply {n : ℕ} (d : Fin n → ℕ) (i : Fin n) (a : JointAction d)
    (j : {j : Fin n // j ≠ i}) : piMinus d i a j = a j.1 := by rfl

/-- Continuity of the opponent projection `piMinus d i`. -/
theorem continuous_piMinus {n : ℕ} (d : Fin n → ℕ) (i : Fin n) : Continuous (piMinus d i) :=
  continuous_pi fun j ↦ continuous_apply j.1

/-- Assembles a joint profile `(x, a_{-i})` from player $i$'s action $x$ and opponent profile
`aMinus`. -/
def insertAction {n : ℕ} {d : Fin n → ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin (d i)))
    (aMinus : OpponentProfile d i) : JointAction d :=
  Function.update (fun j ↦ if h : j = i then 0 else aMinus ⟨j, h⟩) i x

/-- Definitional equality for `insertAction`. -/
theorem insertAction_def {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (d i))) (aMinus : OpponentProfile d i) :
    insertAction i x aMinus =
      Function.update (fun j ↦ if h : j = i then 0 else aMinus ⟨j, h⟩) i x := by rfl

@[simp, grind =]
theorem insertAction_self {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (d i))) (aMinus : OpponentProfile d i) :
    insertAction i x aMinus i = x := by simp [insertAction]

@[simp, grind =]
theorem insertAction_of_ne {n : ℕ} {d : Fin n → ℕ} {i j : Fin n} (hji : j ≠ i)
    (x : EuclideanSpace ℝ (Fin (d i))) (aMinus : OpponentProfile d i) :
    insertAction i x aMinus j = aMinus ⟨j, hji⟩ := by simp [insertAction, hji]

@[simp]
theorem insertAction_apply_piMinus {n : ℕ} {d : Fin n → ℕ} (i : Fin n) (a : JointAction d) :
    insertAction i (a i) (piMinus d i a) = a := by
  ext j; by_cases hji : j = i; · subst hji; simp
  simp [hji]

@[simp]
theorem piMinus_insertAction {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (d i))) (aMinus : OpponentProfile d i) :
    piMinus d i (insertAction i x aMinus) = aMinus := by
  ext ⟨j, hji⟩ k; simp [hji]

/-- Expresses `Function.update a i y` as `insertAction i y (piMinus d i a)`. -/
theorem update_eq_insertAction {n : ℕ} {d : Fin n → ℕ} (a : JointAction d) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin (d i))) :
    Function.update a i y = insertAction i y (piMinus d i a) := by
  ext j; by_cases hji : j = i; · subst hji; simp
  simp [hji]

/-- Joint continuity of `(x, aMinus) ↦ insertAction i x aMinus`. -/
theorem continuous_insertAction {n : ℕ} {d : Fin n → ℕ} (i : Fin n) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (d i)) × OpponentProfile d i ↦
      insertAction i p.1 p.2) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa only [insertAction_self] using continuous_fst
  · simp only [insertAction_of_ne hji]
    exact (continuous_apply (⟨j, hji⟩ : {k : Fin n // k ≠ i})).comp continuous_snd

/-- Continuity of `x ↦ insertAction i x aMinus` for fixed opponents `aMinus`. -/
theorem continuous_insertAction_fst {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (aMinus : OpponentProfile d i) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (d i)) ↦ insertAction i x aMinus) :=
  (continuous_insertAction i).comp (continuous_id.prodMk continuous_const)

/-- Best-response set of player $i$ against profile $a$, reusing `GameTheory.IsBestResponse`. -/
def brAt {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) (i : Fin n)
    (a : JointAction d) : Set (EuclideanSpace ℝ (Fin (d i))) :=
  {b | GameTheory.IsBestResponse u i a b}

/-- Definitional equality for `brAt`. -/
theorem brAt_def {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) (i : Fin n)
    (a : JointAction d) : brAt u i a = {b | GameTheory.IsBestResponse u i a b} := by rfl

@[simp, grind =]
theorem mem_brAt_iff {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ} {i : Fin n}
    {a : JointAction d} {b : EuclideanSpace ℝ (Fin (d i))} :
    b ∈ brAt u i a ↔ GameTheory.IsBestResponse u i a b := by exact Iff.rfl

/-- Best-response correspondence $\mathrm{BR}_i(a_{-i})$ as a set-valued map on
`OpponentProfile d i`. -/
def brOp {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) (i : Fin n)
    (aMinus : OpponentProfile d i) : Set (EuclideanSpace ℝ (Fin (d i))) :=
  {b | IsMaxOn (fun x ↦ u i (insertAction i x aMinus)) Set.univ b}

/-- Definitional equality for `brOp`. -/
theorem brOp_def {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) (i : Fin n)
    (aMinus : OpponentProfile d i) :
    brOp u i aMinus = {b | IsMaxOn (fun x ↦ u i (insertAction i x aMinus)) Set.univ b} := by rfl

@[simp, grind =]
theorem mem_brOp_iff {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ} {i : Fin n}
    {aMinus : OpponentProfile d i} {b : EuclideanSpace ℝ (Fin (d i))} :
    b ∈ brOp u i aMinus ↔ ∀ z, u i (insertAction i z aMinus) ≤ u i (insertAction i b aMinus) := by
  simp only [brOp, Set.mem_ofPred_eq, isMaxOn_iff, Set.mem_univ, forall_true_left]

@[simp]
theorem brOp_piMinus_eq_brAt {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) (i : Fin n)
    (a : JointAction d) : brOp u i (piMinus d i a) = brAt u i a := by
  ext b
  simp only [mem_brOp_iff, mem_brAt_iff, GameTheory.isBestResponse_iff, update_eq_insertAction]

/-- Set of pure Nash equilibria of `u`, defined via `GameTheory.IsNashEquilibrium`. -/
def nashSet {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) : Set (JointAction d) :=
  {a | GameTheory.IsNashEquilibrium u a}

/-- Definitional equality for `nashSet`. -/
theorem nashSet_def {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) :
    nashSet u = {a | GameTheory.IsNashEquilibrium u a} := by rfl

@[simp, grind =]
theorem mem_nashSet_iff {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    {a : JointAction d} : a ∈ nashSet u ↔ GameTheory.IsNashEquilibrium u a := by exact Iff.rfl

/-- Joint best-response set map $\lambda(S) = \prod_i \bigcup_{a \in S} \mathrm{BR}_i(\pi_{-i}(a))$
built on `SetValued.imageOn`. -/
def jointBestResponseMap {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    (S : Set (JointAction d)) : Set (JointAction d) :=
  Set.pi Set.univ fun i : Fin n ↦ SetValued.imageOn (piMinus d i '' S) (brOp u i)

/-- Definitional equality for `jointBestResponseMap`. -/
theorem jointBestResponseMap_def {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    (S : Set (JointAction d)) :
    jointBestResponseMap u S =
      Set.pi Set.univ fun i : Fin n ↦ SetValued.imageOn (piMinus d i '' S) (brOp u i) := by
  rfl

@[simp, grind =]
theorem mem_jointBestResponseMap_iff {n : ℕ} {d : Fin n → ℕ}
    {u : Fin n → JointAction d → ℝ} {S : Set (JointAction d)} {b : JointAction d} :
    b ∈ jointBestResponseMap u S ↔ ∀ i : Fin n, ∃ a ∈ S, b i ∈ brOp u i (piMinus d i a) := by
  simp only [jointBestResponseMap, Set.mem_pi, Set.mem_univ, forall_true_left,
    SetValued.mem_imageOn_iff, Set.mem_image]
  exact forall_congr' fun _ ↦
    ⟨fun ⟨_, ⟨a, ha, rfl⟩, hba⟩ ↦ ⟨a, ha, hba⟩,
      fun ⟨a, ha, hba⟩ ↦ ⟨piMinus d _ a, ⟨a, ha, rfl⟩, hba⟩⟩

/-- Monotonicity of `jointBestResponseMap u` under set inclusion. -/
theorem jointBestResponseMap_mono {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    {S T : Set (JointAction d)} (hST : S ⊆ T) :
    jointBestResponseMap u S ⊆ jointBestResponseMap u T := fun b hb ↦ by
  rw [mem_jointBestResponseMap_iff] at hb ⊢
  exact fun i ↦ let ⟨a, haS, hba⟩ := hb i; ⟨a, hST haS, hba⟩

/-- Set $\lambda^k(S)$ of $(S, k)$-rationalizable action profiles. -/
def ratK {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) (k : ℕ)
    (S : Set (JointAction d)) : Set (JointAction d) :=
  (jointBestResponseMap u)^[k] S

/-- Definitional equality for `ratK`. -/
theorem ratK_def {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) (k : ℕ)
    (S : Set (JointAction d)) : ratK u k S = (jointBestResponseMap u)^[k] S := by rfl

@[simp]
theorem ratK_zero {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    (S : Set (JointAction d)) : ratK u 0 S = S := by rfl

@[simp]
theorem ratK_succ {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) (k : ℕ)
    (S : Set (JointAction d)) :
    ratK u (k + 1) S = jointBestResponseMap u (ratK u k S) :=
  Function.iterate_succ_apply' (jointBestResponseMap u) k S

/-- Monotonicity of `ratK u k` with respect to the seed set. -/
theorem ratK_mono {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ) (k : ℕ)
    {S T : Set (JointAction d)} (hST : S ⊆ T) : ratK u k S ⊆ ratK u k T := by
  induction k with
  | zero => exact hST
  | succ k ih => simpa only [ratK_succ] using jointBestResponseMap_mono u ih

/-- Antitonicity of `k ↦ ratK u k K` whenever `jointBestResponseMap u K ⊆ K`. -/
theorem ratK_antitone_of_subset {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    {K : Set (JointAction d)} (hK : jointBestResponseMap u K ⊆ K) :
    Antitone (fun k ↦ ratK u k K) :=
  antitone_nat_of_succ_le fun k ↦ by
    induction k with
    | zero => simpa only [ratK_succ, ratK_zero] using hK
    | succ k ih => simpa only [ratK_succ] using jointBestResponseMap_mono u ih

/-- Set $R(S) = \bigcap_{k=1}^{\infty} \lambda^k(S)$ of $S$-rationalizable action profiles. -/
def rationalizableSet {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    (S : Set (JointAction d)) : Set (JointAction d) :=
  ⋂ k : ℕ, ratK u (k + 1) S

/-- Definitional equality for `rationalizableSet`. -/
theorem rationalizableSet_def {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    (S : Set (JointAction d)) : rationalizableSet u S = ⋂ k : ℕ, ratK u (k + 1) S := by rfl

@[simp, grind =]
theorem mem_rationalizableSet_iff {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    {S : Set (JointAction d)} {a : JointAction d} :
    a ∈ rationalizableSet u S ↔ ∀ k : ℕ, a ∈ ratK u (k + 1) S :=
  Set.mem_iInter

/-- Every Nash equilibrium lying in a seed set $S$ survives all iterations of rationalizability
starting from $S$. -/
theorem nashSet_subset_rationalizableSet {n : ℕ} {d : Fin n → ℕ}
    {u : Fin n → JointAction d → ℝ} {S : Set (JointAction d)} (hsub : nashSet u ⊆ S) :
    nashSet u ⊆ rationalizableSet u S := by
  have hall : ∀ k : ℕ, nashSet u ⊆ ratK u k S := fun k ↦ by
    induction k with
    | zero => exact hsub
    | succ k ih =>
      intro a ha; rw [ratK_succ, mem_jointBestResponseMap_iff]
      refine fun i ↦ ⟨a, ih ha, ?_⟩
      rw [brOp_piMinus_eq_brAt, mem_brAt_iff]
      exact GameTheory.isNashEquilibrium_iff_forall_isBestResponse.mp ha i
  intro a ha; rw [mem_rationalizableSet_iff]; exact fun k ↦ hall (k + 1) ha

end GameCarriers

/-! ### Incave potential games and the economic counterexample -/

section PotentialGames

/-- An $n$-player game `u` is an *incave potential game* with potential `P` if each `u i` and `P`
are $C^1$, `P` is differentiably incave and decreasing at infinity on `JointAction d`, and partial
derivatives agree: $\partial u_i / \partial a_i = \partial P / \partial a_i$. -/
def IsIncavePotentialGame {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    (P : JointAction d → ℝ) : Prop :=
  (∀ i, ContDiff ℝ 1 (u i)) ∧ ContDiff ℝ 1 P ∧
  VariationalAnalysis.IsDiffIncave P ∧ VariationalAnalysis.DecreasingAtInfinity P ∧
  ∀ (i : Fin n) (a : JointAction d),
    fderiv ℝ (fun y ↦ u i (Function.update a i y)) (a i) =
      fderiv ℝ (fun y ↦ P (Function.update a i y)) (a i)

/-- Definitional equality for `IsIncavePotentialGame`. -/
theorem isIncavePotentialGame_def {n : ℕ} {d : Fin n → ℕ} (u : Fin n → JointAction d → ℝ)
    (P : JointAction d → ℝ) :
    IsIncavePotentialGame u P =
      ((∀ i, ContDiff ℝ 1 (u i)) ∧ ContDiff ℝ 1 P ∧
      VariationalAnalysis.IsDiffIncave P ∧ VariationalAnalysis.DecreasingAtInfinity P ∧
      ∀ (i : Fin n) (a : JointAction d),
        fderiv ℝ (fun y ↦ u i (Function.update a i y)) (a i) =
          fderiv ℝ (fun y ↦ P (Function.update a i y)) (a i)) := by rfl

@[simp, grind =]
theorem isIncavePotentialGame_iff {n : ℕ} {d : Fin n → ℕ} {u : Fin n → JointAction d → ℝ}
    {P : JointAction d → ℝ} :
    IsIncavePotentialGame u P ↔
      (∀ i, ContDiff ℝ 1 (u i)) ∧ ContDiff ℝ 1 P ∧
      VariationalAnalysis.IsDiffIncave P ∧ VariationalAnalysis.DecreasingAtInfinity P ∧
      ∀ (i : Fin n) (a : JointAction d),
        fderiv ℝ (fun y ↦ u i (Function.update a i y)) (a i) =
          fderiv ℝ (fun y ↦ P (Function.update a i y)) (a i) := by exact Iff.rfl

private lemma differentiable_update {n : ℕ} {d : Fin n → ℕ} (a : JointAction d) (i : Fin n) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin (d i)) ↦ Function.update a i y) := by
  rw [differentiable_pi]
  intro j; by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact differentiable_id
  · simpa only [Function.update_of_ne hji] using differentiable_const (a j)

/-- Partial-derivative agreement on a $C^1$ game yields an exact Monderer–Shapley potential via
the fundamental theorem of calculus along unilateral segments. -/
theorem isExactPotential_of_isIncavePotentialGame {n : ℕ} {d : Fin n → ℕ}
    {u : Fin n → JointAction d → ℝ} {P : JointAction d → ℝ}
    (hpot : IsIncavePotentialGame u P) :
    GameTheory.IsExactPotential u P := by
  obtain ⟨hu_cd, hP_cd, -, -, hderiv⟩ := hpot
  rw [GameTheory.isExactPotential_iff]
  intro a i y
  let diffSlice : EuclideanSpace ℝ (Fin (d i)) → ℝ :=
    fun z ↦ P (Function.update a i z) - u i (Function.update a i z)
  have hP_diff : Differentiable ℝ (fun z ↦ P (Function.update a i z)) :=
    (hP_cd.differentiable one_ne_zero).comp (differentiable_update a i)
  have hu_diff : Differentiable ℝ (fun z ↦ u i (Function.update a i z)) :=
    ((hu_cd i).differentiable one_ne_zero).comp (differentiable_update a i)
  have hslice_diff : Differentiable ℝ diffSlice := hP_diff.sub hu_diff
  have hslice_deriv_zero : ∀ z, fderiv ℝ diffSlice z = 0 := by
    intro z
    let a' : JointAction d := Function.update a i z
    have hupd : (fun w ↦ Function.update a i w) = fun w ↦ Function.update a' i w := by
      ext w j; by_cases hji : j = i <;> simp [a', hji]
    have hfa' : fderiv ℝ (fun w ↦ u i (Function.update a i w)) z =
        fderiv ℝ (fun w ↦ P (Function.update a i w)) z := by
      have h := hderiv i a'
      rw [show a' i = z from Function.update_self i z a] at h
      convert h using 2
      · exact congrArg (fun g ↦ u i ∘ g) hupd
      · exact congrArg (fun g ↦ P ∘ g) hupd
    change fderiv ℝ ((fun w ↦ P (Function.update a i w)) -
      fun w ↦ u i (Function.update a i w)) z = 0
    rw [fderiv_sub (hP_diff z) (hu_diff z), hfa', sub_self]
  let line : ℝ → EuclideanSpace ℝ (Fin (d i)) := fun t ↦ a i + t • (y - a i)
  have hline_diff : Differentiable ℝ line :=
    (differentiable_const (a i)).add (differentiable_id.smul_const (y - a i))
  have hcomp_deriv : ∀ t : ℝ, deriv (diffSlice ∘ line) t = 0 := fun t ↦ by
    have hline_at : HasDerivAt line (y - a i) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - a i)).const_add (a i)
    have hf : HasFDerivAt diffSlice (0 : EuclideanSpace ℝ (Fin (d i)) →L[ℝ] ℝ) (line t) := by
      rw [← hslice_deriv_zero (line t)]; exact (hslice_diff (line t)).hasFDerivAt
    exact (by simpa only [zero_apply] using hf.comp_hasDerivAt t hline_at :
      HasDerivAt (diffSlice ∘ line) 0 t).deriv
  have hconst := is_const_of_deriv_eq_zero (hslice_diff.comp hline_diff) hcomp_deriv 1 0
  have hline1 : line 1 = y := by simp only [line, one_smul]; abel
  have hline0 : line 0 = a i := by simp only [line, zero_smul, add_zero]
  simp only [Function.comp_def, hline1, hline0, diffSlice, Function.update_eq_self] at hconst
  linarith

/-- In an incave potential game, the Nash equilibrium set coincides with the set of global
maximizers of the potential function `P`. -/
theorem nashSet_eq_globalMaxima_of_isIncavePotentialGame {n : ℕ} {d : Fin n → ℕ}
    {u : Fin n → JointAction d → ℝ} {P : JointAction d → ℝ}
    (hpot : IsIncavePotentialGame u P) :
    nashSet u = {a : JointAction d | IsMaxOn P Set.univ a} := by
  have hexact := isExactPotential_of_isIncavePotentialGame hpot
  obtain ⟨-, hP_cd, hP_inc, -, -⟩ := hpot
  have hP_diff := hP_cd.differentiable one_ne_zero
  ext a
  rw [mem_nashSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hne ↦ hP_inc.isMaxOn_of_fderiv_eq_zero ?_, fun hmax ↦ ?_⟩
  · ext v
    have hcoord : ∀ i : Fin n,
        fderiv ℝ P a (Function.update (0 : JointAction d) i (v i)) = 0 := by
      intro i
      let ei : JointAction d := Function.update (0 : JointAction d) i (v i)
      let sliceP : EuclideanSpace ℝ (Fin (d i)) → ℝ := fun y ↦ P (Function.update a i y)
      have hslice_max : IsMaxOn sliceP Set.univ (a i) := fun y _ ↦ by
        have hsub := hexact a i y
        have hle := (GameTheory.isNashEquilibrium_iff.mp hne) i y
        change P (Function.update a i y) ≤ P (Function.update a i (a i))
        rw [Function.update_eq_self i a]; linarith
      have hslice_crit := IsLocalMax.fderiv_eq_zero (hslice_max.isLocalMax univ_mem)
      let g : ℝ → ℝ := fun t ↦ P (a + t • ei)
      have hg_eq : g = fun t ↦ sliceP (a i + t • v i) := by
        ext t; dsimp only [g, sliceP]; congr 1; ext j
        by_cases hji : j = i; · subst hji; simp [ei]
        simp [ei, hji]
      have hd1 : HasDerivAt g (fderiv ℝ P a ei) 0 := by
        have hray : HasDerivAt (fun t : ℝ ↦ a + t • ei) ei 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ei).const_add a
        have hf0 : HasFDerivAt P (fderiv ℝ P a) (a + (0 : ℝ) • ei) := by
          simpa only [zero_smul, add_zero] using (hP_diff a).hasFDerivAt
        exact hf0.comp_hasDerivAt 0 hray
      have hd2 : HasDerivAt g 0 0 := by
        rw [hg_eq]
        have hray : HasDerivAt (fun t : ℝ ↦ a i + t • v i) (v i) 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v i)).const_add (a i)
        have hslice_diff_at : DifferentiableAt ℝ sliceP (a i) :=
          (hP_diff (Function.update a i (a i))).comp (a i) ((differentiable_update a i) (a i))
        have hf0 : HasFDerivAt sliceP (0 : EuclideanSpace ℝ (Fin (d i)) →L[ℝ] ℝ)
            (a i + (0 : ℝ) • v i) := by
          simpa only [zero_smul, add_zero, hslice_crit] using hslice_diff_at.hasFDerivAt
        exact (by simpa only [zero_apply] using hf0.comp_hasDerivAt 0 hray :
          HasDerivAt (sliceP ∘ fun t : ℝ ↦ a i + t • v i) 0 0)
      exact hd1.unique hd2
    have hv_sum : v = ∑ i : Fin n, Function.update (0 : JointAction d) i (v i) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
    conv_lhs => rw [hv_sum]
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ hcoord i
  · exact GameTheory.isNashEquilibriumOn_univ_iff.mp
      ((hexact.isExactPotentialOn (fun _ ↦ Set.univ)).isNashEquilibriumOn_of_isMaxOn
        (fun _ _ ↦ trivial) (by simpa only [Set.pi_univ] using hmax))

/-- An incave potential game possesses a nonempty, connected set of Nash equilibria. -/
theorem isConnected_nashSet_of_isIncavePotentialGame {n : ℕ} {d : Fin n → ℕ}
    {u : Fin n → JointAction d → ℝ} {P : JointAction d → ℝ}
    (hpot : IsIncavePotentialGame u P) :
    (nashSet u).Nonempty ∧ IsConnected (nashSet u) := by
  rw [nashSet_eq_globalMaxima_of_isIncavePotentialGame hpot]
  obtain ⟨-, hP_cd, hP_inc, hP_dec, -⟩ := hpot
  have hconn := isConnected_globalMaxima_of_isDiffIncave hP_cd hP_inc hP_dec
  exact ⟨hconn.nonempty, hconn⟩

/-- Economic shared-reward minus individual-cost utility $u_i(a) = b(a) - c_i(a_i)$. -/
def econUtility {n : ℕ} {d : Fin n → ℕ} (b : JointAction d → ℝ)
    (c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ) (i : Fin n) (a : JointAction d) : ℝ :=
  b a - c i (a i)

/-- Definitional equality for `econUtility`. -/
theorem econUtility_def {n : ℕ} {d : Fin n → ℕ} (b : JointAction d → ℝ)
    (c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ) (i : Fin n) (a : JointAction d) :
    econUtility b c i a = b a - c i (a i) := by rfl

@[simp, grind =]
theorem econUtility_apply {n : ℕ} {d : Fin n → ℕ} (b : JointAction d → ℝ)
    (c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ) (i : Fin n) (a : JointAction d) :
    econUtility b c i a = b a - c i (a i) := by rfl

/-- Potential $P(a) = b(a) - \sum_{i} c_i(a_i)$ for an economic shared-reward game. -/
def econPotential {n : ℕ} {d : Fin n → ℕ} (b : JointAction d → ℝ)
    (c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ) (a : JointAction d) : ℝ :=
  b a - ∑ i : Fin n, c i (a i)

/-- Definitional equality for `econPotential`. -/
theorem econPotential_def {n : ℕ} {d : Fin n → ℕ} (b : JointAction d → ℝ)
    (c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ) (a : JointAction d) :
    econPotential b c a = b a - ∑ i : Fin n, c i (a i) := by rfl

@[simp, grind =]
theorem econPotential_apply {n : ℕ} {d : Fin n → ℕ} (b : JointAction d → ℝ)
    (c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ) (a : JointAction d) :
    econPotential b c a = b a - ∑ i : Fin n, c i (a i) := by rfl

private lemma econUtility_isIncavePotentialGame_of_decreasingAtInfinity {n : ℕ} {d : Fin n → ℕ}
    {b : JointAction d → ℝ} {c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hb_cd : ContDiff ℝ 1 b) (hc_cd : ∀ i, ContDiff ℝ 1 (c i))
    {η : JointAction d → JointAction d → JointAction d}
    (hb_inc : ∀ a y, b y ≤ b a + fderiv ℝ b a (η a y))
    (hc_inv : ∀ i a y, c i (a i) + fderiv ℝ (c i) (a i) (η a y i) ≤ c i (y i))
    (hP_dec : VariationalAnalysis.DecreasingAtInfinity (econPotential b c)) :
    IsIncavePotentialGame (econUtility b c) (econPotential b c) := by
  have hc_comp_cd : ∀ i : Fin n, ContDiff ℝ 1 (fun a : JointAction d ↦ c i (a i)) := fun i ↦
    (hc_cd i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦
      EuclideanSpace ℝ (Fin (d j))) i).contDiff
  have hP_cd : ContDiff ℝ 1 (econPotential b c) :=
    hb_cd.sub (ContDiff.sum fun i _ ↦ hc_comp_cd i)
  have hc_comp_fderiv : ∀ (i : Fin n) (a v : JointAction d),
      fderiv ℝ (fun z : JointAction d ↦ c i (z i)) a v = fderiv ℝ (c i) (a i) (v i) := by
    intro i a v
    let q : JointAction d →L[ℝ] EuclideanSpace ℝ (Fin (d i)) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ EuclideanSpace ℝ (Fin (d j))) i
    have hcomp := (((hc_cd i).differentiable one_ne_zero (a i)).hasFDerivAt).comp a q.hasFDerivAt
    change (fderiv ℝ (c i ∘ q) a) v = fderiv ℝ (c i) (a i) (q v)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hP_inc : VariationalAnalysis.IsDiffIncave (econPotential b c) := by
    rw [VariationalAnalysis.isDiffIncave_iff_exists_bifun]
    refine ⟨hP_cd.differentiable one_ne_zero, η, fun a y ↦ ?_⟩
    have hsum_fn : (fun z : JointAction d ↦ ∑ i : Fin n, c i (z i)) =
        ∑ i : Fin n, fun z : JointAction d ↦ c i (z i) := by ext z; simp
    have hsum_diff : DifferentiableAt ℝ (fun z : JointAction d ↦ ∑ i : Fin n, c i (z i)) a := by
      rw [hsum_fn]; exact DifferentiableAt.sum fun i _ ↦ (hc_comp_cd i).differentiable one_ne_zero a
    have hfderiv_P : fderiv ℝ (econPotential b c) a (η a y) =
        fderiv ℝ b a (η a y) - ∑ i : Fin n, fderiv ℝ (c i) (a i) (η a y i) := by
      change fderiv ℝ (b - fun z : JointAction d ↦ ∑ i : Fin n, c i (z i)) a (η a y) = _
      rw [fderiv_sub (hb_cd.differentiable one_ne_zero a) hsum_diff, sub_apply, hsum_fn,
        fderiv_sum (fun i _ ↦ ((hc_comp_cd i).differentiable one_ne_zero a)),
        FunLike.coe_sum, Finset.sum_apply]
      exact congrArg (fderiv ℝ b a (η a y) - ·)
        (Finset.sum_congr rfl fun i _ ↦ hc_comp_fderiv i a (η a y))
    simp only [econPotential_apply, hfderiv_P]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hc_inv i a y
    rw [Finset.sum_add_distrib] at hsum_le; linarith [hb_inc a y]
  refine ⟨fun i ↦ hb_cd.sub (hc_comp_cd i), hP_cd, hP_inc, hP_dec, fun i a ↦ ?_⟩
  let constRest : ℝ := ∑ j ∈ Finset.univ.erase i, c j (a j)
  have hslice_eq : (fun y ↦ econPotential b c (Function.update a i y)) =
      fun y ↦ econUtility b c i (Function.update a i y) - constRest := by
    ext y; simp only [econPotential_apply, econUtility_apply, Function.update_self]
    have hsplit : ∑ j : Fin n, c j (Function.update a i y j) =
        c i y + ∑ j ∈ Finset.univ.erase i, c j (a j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg (c i y + ·)
        (Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])
    rw [hsplit]; ring
  rw [hslice_eq, fderiv_sub_const]

/-- Repaired economic shared-reward potential game: assuming shared-kernel incavity of $b$ and
invexity of each $c_i$ together with `DecreasingAtInfinity (econPotential b c)`, the Nash
equilibrium set is nonempty and connected. -/
theorem isConnected_nashSet_econ_of_decreasingAtInfinity {n : ℕ} {d : Fin n → ℕ}
    {b : JointAction d → ℝ} {c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hb_cd : ContDiff ℝ 1 b) (hc_cd : ∀ i, ContDiff ℝ 1 (c i))
    {η : JointAction d → JointAction d → JointAction d}
    (hb_inc : ∀ a y, b y ≤ b a + fderiv ℝ b a (η a y))
    (hc_inv : ∀ i a y, c i (a i) + fderiv ℝ (c i) (a i) (η a y i) ≤ c i (y i))
    (hP_dec : VariationalAnalysis.DecreasingAtInfinity (econPotential b c)) :
    (nashSet (econUtility b c)).Nonempty ∧ IsConnected (nashSet (econUtility b c)) :=
  isConnected_nashSet_of_isIncavePotentialGame
    (econUtility_isIncavePotentialGame_of_decreasingAtInfinity hb_cd hc_cd hb_inc hc_inv hP_dec)

/-- If $b$ is bounded above (in particular, continuous and decreasing at infinity) and each cost
$c_i$ is continuous and coercive, then `econPotential b c` is decreasing at infinity. -/
theorem decreasingAtInfinity_econPotential_of_coercive {n : ℕ} {d : Fin n → ℕ}
    {b : JointAction d → ℝ} {c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hb_bdd : BddAbove (Set.range b)) (hc_cont : ∀ i, Continuous (c i))
    (hc_coercive : ∀ i (R : ℝ), ∃ M : ℝ, ∀ x, M < ‖x‖ → R < c i x) :
    VariationalAnalysis.DecreasingAtInfinity (econPotential b c) := by
  classical
  have hc_inf : ∀ i, VariationalAnalysis.IncreasingAtInfinity (c i) := fun i x ↦ by
    obtain ⟨M, hM⟩ := hc_coercive i (c i x)
    refine ⟨Metric.closedBall 0 M, isCompact_closedBall 0 M, fun z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hM z hz
  obtain ⟨B, hB⟩ := hb_bdd
  choose m hm using fun i ↦
    VariationalAnalysis.bddBelow_range_of_increasingAtInfinity (hc_cont i) (hc_inf i)
  rw [VariationalAnalysis.decreasingAtInfinity_iff_increasingAtInfinity_neg,
    VariationalAnalysis.increasingAtInfinity_iff_forall_exists_norm_lt]
  intro a₀
  let M_sum : ℝ := ∑ j : Fin n, m j
  choose Rvec hRvec using fun i : Fin n ↦
    hc_coercive i (B - (M_sum - m i) - econPotential b c a₀)
  by_cases hn : n = 0
  · refine ⟨0, fun z hz ↦ False.elim ?_⟩
    have hnorm0 : ‖z‖ = 0 := by subst hn; simp [Pi.norm_def]
    linarith [hnorm0 ▸ hz]
  · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let R_all : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ max (Rvec i) 0)
    have hR_nn : 0 ≤ R_all :=
      (le_max_right (Rvec i₀) 0).trans
        (Finset.le_sup' (fun i ↦ max (Rvec i) 0) (Finset.mem_univ i₀))
    refine ⟨R_all, fun z hz ↦ ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin n, R_all < ‖z i‖ := by
      by_contra! hall; linarith [(pi_norm_le_iff_of_nonneg hR_nn).mpr hall]
    have hRi : Rvec i ≤ R_all :=
      (le_max_left (Rvec i) 0).trans (Finset.le_sup' (fun j ↦ max (Rvec j) 0) (Finset.mem_univ i))
    have hci : B - (M_sum - m i) - (b a₀ - ∑ j : Fin n, c j (a₀ j)) < c i (z i) := by
      simpa only [econPotential_apply] using hRvec i (z i) (hRi.trans_lt hi)
    have hrest : M_sum - m i ≤ ∑ j ∈ Finset.univ.erase i, c j (z j) := by
      have hm_rest : M_sum - m i = ∑ j ∈ Finset.univ.erase i, m j := by
        rw [sub_eq_iff_eq_add, add_comm]
        exact (Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)).symm
      rw [hm_rest]; exact Finset.sum_le_sum fun j _ ↦ hm j (Set.mem_range_self (z j))
    have hsum_eq := (Finset.add_sum_erase Finset.univ (fun j ↦ c j (z j)) (Finset.mem_univ i)).symm
    simp only [Pi.neg_apply, neg_lt_neg_iff, econPotential_apply]
    linarith [hB (Set.mem_range_self z)]

/-- Repaired economic shared-reward potential game under coercive individual costs and
decreasing-at-infinity shared reward $b$. -/
theorem isConnected_nashSet_econ_of_coercive {n : ℕ} {d : Fin n → ℕ}
    {b : JointAction d → ℝ} {c : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hb_cd : ContDiff ℝ 1 b) (hb_dec : VariationalAnalysis.DecreasingAtInfinity b)
    (hc_cd : ∀ i, ContDiff ℝ 1 (c i))
    {η : JointAction d → JointAction d → JointAction d}
    (hb_inc : ∀ a y, b y ≤ b a + fderiv ℝ b a (η a y))
    (hc_inv : ∀ i a y, c i (a i) + fderiv ℝ (c i) (a i) (η a y i) ≤ c i (y i))
    (hc_coercive : ∀ i (R : ℝ), ∃ M : ℝ, ∀ x, M < ‖x‖ → R < c i x) :
    (nashSet (econUtility b c)).Nonempty ∧ IsConnected (nashSet (econUtility b c)) :=
  isConnected_nashSet_econ_of_decreasingAtInfinity hb_cd hc_cd hb_inc hc_inv
    (decreasingAtInfinity_econPotential_of_coercive
      (VariationalAnalysis.bddAbove_range_of_decreasingAtInfinity hb_cd.continuous hb_dec)
      (fun i ↦ (hc_cd i).continuous) hc_coercive)

/-- Shared one-dimensional kernel for the economic counterexample, defined so that
$2 x \eta_1(x, y) = \frac{1}{2}(1 - \exp(2(x^2 - y^2)))$ when $x \neq 0$. -/
def econIncaveKernel₁ (x y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  if x 0 = 0 then 0
  else ((1 - Real.exp (2 * (x 0 ^ 2 - y 0 ^ 2))) / (4 * x 0)) • WithLp.toLp 2 ![1]

/-- Definitional equality for `econIncaveKernel₁`. -/
theorem econIncaveKernel₁_def (x y : EuclideanSpace ℝ (Fin 1)) :
    econIncaveKernel₁ x y =
      if x 0 = 0 then 0
      else ((1 - Real.exp (2 * (x 0 ^ 2 - y 0 ^ 2))) / (4 * x 0)) • WithLp.toLp 2 ![1] := by
  rfl

/-- Product kernel $\eta(a, y)_i = \eta_1(a_i, y_i)$ on `JointAction (fun _ : Fin 2 ↦ 1)`. -/
def econIncaveKernel (a y : JointAction (fun _ : Fin 2 ↦ 1)) :
    JointAction (fun _ : Fin 2 ↦ 1) :=
  fun i ↦ econIncaveKernel₁ (a i) (y i)

/-- Definitional equality for `econIncaveKernel`. -/
theorem econIncaveKernel_def (a y : JointAction (fun _ : Fin 2 ↦ 1)) :
    econIncaveKernel a y = fun i ↦ econIncaveKernel₁ (a i) (y i) := by rfl

@[simp, grind =]
theorem econIncaveKernel_apply (a y : JointAction (fun _ : Fin 2 ↦ 1)) (i : Fin 2) :
    econIncaveKernel a y i = econIncaveKernel₁ (a i) (y i) := by rfl

/-- Shared reward $b(x_1, x_2) = \exp(-(x_1^2 + x_2^2))$ in the economic counterexample. -/
def econCounterB (a : JointAction (fun _ : Fin 2 ↦ 1)) : ℝ :=
  Real.exp (-((a 0 0) ^ 2 + (a 1 0) ^ 2))

/-- Definitional equality for `econCounterB`. -/
theorem econCounterB_def (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    econCounterB a = Real.exp (-((a 0 0) ^ 2 + (a 1 0) ^ 2)) := by rfl

@[simp, grind =]
theorem econCounterB_apply (a : JointAction (fun _ : Fin 2 ↦ 1)) :
    econCounterB a = Real.exp (-((a 0 0) ^ 2 + (a 1 0) ^ 2)) := by rfl

/-- Individual cost $c_i(x) = 1 - \exp(-x^2)$ in the economic counterexample. -/
def econCounterC (_ : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 - Real.exp (-(x 0) ^ 2)

/-- Definitional equality for `econCounterC`. -/
theorem econCounterC_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    econCounterC i x = 1 - Real.exp (-(x 0) ^ 2) := by rfl

@[simp, grind =]
theorem econCounterC_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    econCounterC i x = 1 - Real.exp (-(x 0) ^ 2) := by rfl

private lemma fderiv_econCounterC (i : Fin 2) (x w : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (econCounterC i) x w = 2 * x 0 * Real.exp (-(x 0) ^ 2) * w 0 := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(t ^ 2)))
      (2 * x 0 * Real.exp (-(x 0) ^ 2)) (p0 x) := by
    have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * p0 x)) (p0 x) := by
      simpa using (hasDerivAt_pow 2 (p0 x)).fun_neg
    exact ((hasDerivAt_const (p0 x) (1 : ℝ)).sub hsq.exp).congr_deriv (by simp [p0]; ring)
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.exp (-(p0 z ^ 2)))
      ((2 * x 0 * Real.exp (-(x 0) ^ 2)) • p0) x :=
    hd.comp_hasFDerivAt x p0.hasFDerivAt
  have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.exp (-(p0 z ^ 2))) =
      econCounterC i := by ext z; rfl
  rw [hfun] at hf; rw [hf.fderiv]; simp [p0]

private def proj2 (i : Fin 2) : JointAction (fun _ : Fin 2 ↦ 1) →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) i)

private lemma fderiv_econCounterB (a v : JointAction (fun _ : Fin 2 ↦ 1)) :
    fderiv ℝ econCounterB a v =
      -(2 * a 0 0 * v 0 0 + 2 * a 1 0 * v 1 0) * Real.exp (-((a 0 0) ^ 2 + (a 1 0) ^ 2)) := by
  let q0 := proj2 0
  let q1 := proj2 1
  have harg : HasFDerivAt (fun z : JointAction (fun _ : Fin 2 ↦ 1) ↦
      -((q0 z) ^ 2 + (q1 z) ^ 2)) (-(((2 * q0 a) • q0) + ((2 * q1 a) • q1))) a := by
    have h0 : HasFDerivAt (fun z : JointAction (fun _ : Fin 2 ↦ 1) ↦ (q0 z) ^ 2)
        ((2 * q0 a) • q0) a :=
      ((hasDerivAt_pow 2 (q0 a)).congr_deriv (by ring)).comp_hasFDerivAt a q0.hasFDerivAt
    have h1 : HasFDerivAt (fun z : JointAction (fun _ : Fin 2 ↦ 1) ↦ (q1 z) ^ 2)
        ((2 * q1 a) • q1) a :=
      ((hasDerivAt_pow 2 (q1 a)).congr_deriv (by ring)).comp_hasFDerivAt a q1.hasFDerivAt
    exact (h0.add h1).neg
  have hf : HasFDerivAt econCounterB
      (Real.exp (-((q0 a) ^ 2 + (q1 a) ^ 2)) •
        (-(((2 * q0 a) • q0) + ((2 * q1 a) • q1)))) a :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt a harg
  rw [hf.fderiv]
  simp only [smul_apply, neg_apply, add_apply, smul_eq_mul, q0, q1, proj2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, PiLp.proj_apply]
  ring

private lemma kernel1_mul_le (x y : EuclideanSpace ℝ (Fin 1)) :
    2 * x 0 * econIncaveKernel₁ x y 0 ≤
      (1 - Real.exp (x 0 ^ 2 - y 0 ^ 2) ^ 2) / 2 := by
  by_cases hx : x 0 = 0
  · simp only [econIncaveKernel₁, hx, ↓reduceIte, PiLp.zero_apply, mul_zero]
    rw [zero_pow two_ne_zero, zero_sub]
    have hexp : Real.exp (-(y 0 ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    nlinarith [Real.exp_pos (-(y 0 ^ 2))]
  · have hexp : Real.exp (2 * (x 0 ^ 2 - y 0 ^ 2)) = Real.exp (x 0 ^ 2 - y 0 ^ 2) ^ 2 := by
      rw [two_mul, Real.exp_add, ← pow_two]
    simp only [econIncaveKernel₁, hx, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    rw [hexp]; field_simp; linarith

/-- Counterexample showing that `ex:econincave` fails without `DecreasingAtInfinity P`:
`econCounterB` is $C^1$, incave wrt `econIncaveKernel`, and decreasing at infinity, while each
`econCounterC i` is $C^1$, invex wrt `econIncaveKernel₁` (and `econIncaveKernel`), and increasing
at infinity on $\mathbb{R}$, yet `econPotential econCounterB econCounterC` is not decreasing at
infinity. -/
theorem econIncaveCounterexample :
    ContDiff ℝ 1 econCounterB ∧
    (∀ i, ContDiff ℝ 1 (econCounterC i)) ∧
    VariationalAnalysis.DecreasingAtInfinity econCounterB ∧
    (∀ a y, econCounterB y ≤ econCounterB a + fderiv ℝ econCounterB a (econIncaveKernel a y)) ∧
    (∀ i, VariationalAnalysis.IncreasingAtInfinity (econCounterC i)) ∧
    (∀ i (x y : EuclideanSpace ℝ (Fin 1)),
      econCounterC i x + fderiv ℝ (econCounterC i) x (econIncaveKernel₁ x y) ≤ econCounterC i y) ∧
    (∀ i a y, econCounterC i (a i) +
      fderiv ℝ (econCounterC i) (a i) (econIncaveKernel a y i) ≤ econCounterC i (y i)) ∧
    ¬ VariationalAnalysis.DecreasingAtInfinity (econPotential econCounterB econCounterC) := by
  have hnorm1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hb_cd : ContDiff ℝ 1 econCounterB :=
    Real.contDiff_exp.comp ((((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)).neg)
  have hc_cd : ∀ i, ContDiff ℝ 1 (econCounterC i) := fun _ ↦
    contDiff_const.sub (Real.contDiff_exp.comp
      (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).pow 2).neg)
  have hb_dec : VariationalAnalysis.DecreasingAtInfinity econCounterB := by
    rw [VariationalAnalysis.decreasingAtInfinity_iff]
    intro a₀
    let r : ℝ := |a₀ 0 0| + |a₀ 1 0|
    refine ⟨Metric.closedBall 0 r, isCompact_closedBall 0 r, fun z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hlt_coord : r < |z 0 0| ∨ r < |z 1 0| := by
      by_contra! hall
      have hle_pi : ∀ i : Fin 2, ‖z i‖ ≤ r := fun i ↦ by
        fin_cases i <;> simp [hnorm1, hall.1, hall.2]
      linarith [(pi_norm_le_iff_of_nonneg (by positivity)).mpr hle_pi]
    have ha0 : (a₀ 0 0) ^ 2 = |a₀ 0 0| ^ 2 := (sq_abs _).symm
    have ha1 : (a₀ 1 0) ^ 2 = |a₀ 1 0| ^ 2 := (sq_abs _).symm
    simp only [econCounterB_apply, Real.exp_lt_exp, neg_lt_neg_iff]
    rcases hlt_coord with h0 | h1
    · nlinarith [sq_abs (z 0 0), sq_nonneg (z 1 0), abs_nonneg (a₀ 0 0), abs_nonneg (a₀ 1 0)]
    · nlinarith [sq_abs (z 1 0), sq_nonneg (z 0 0), abs_nonneg (a₀ 0 0), abs_nonneg (a₀ 1 0)]
  have hb_inc : ∀ a y,
      econCounterB y ≤ econCounterB a + fderiv ℝ econCounterB a (econIncaveKernel a y) := by
    intro a y
    rw [fderiv_econCounterB]; simp only [econCounterB_apply, econIncaveKernel_apply]
    let u0 : ℝ := Real.exp (a 0 0 ^ 2 - y 0 0 ^ 2)
    let u1 : ℝ := Real.exp (a 1 0 ^ 2 - y 1 0 ^ 2)
    have hprod_exp : Real.exp (-((y 0 0) ^ 2 + (y 1 0) ^ 2)) =
        Real.exp (-((a 0 0) ^ 2 + (a 1 0) ^ 2)) * (u0 * u1) := by
      dsimp only [u0, u1]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hfactor : Real.exp (-((a 0 0) ^ 2 + (a 1 0) ^ 2)) > 0 := Real.exp_pos _
    have hk0 := kernel1_mul_le (a 0) (y 0)
    have hk1 := kernel1_mul_le (a 1) (y 1)
    rw [hprod_exp]; nlinarith [sq_nonneg (u0 - u1)]
  have hc_inf : ∀ i, VariationalAnalysis.IncreasingAtInfinity (econCounterC i) := fun _ x ↦ by
    refine ⟨Metric.closedBall 0 (|x 0| + 1), isCompact_closedBall 0 (|x 0| + 1), fun z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, not_le, hnorm1] at hz
    have hsq : x 0 ^ 2 < z 0 ^ 2 := sq_lt_sq.mpr (by linarith [abs_nonneg (x 0)])
    simp only [econCounterC_apply, sub_lt_sub_iff_left, Real.exp_lt_exp, neg_lt_neg_iff]; exact hsq
  have hc_inv1 : ∀ i (x y : EuclideanSpace ℝ (Fin 1)),
      econCounterC i x + fderiv ℝ (econCounterC i) x (econIncaveKernel₁ x y) ≤
        econCounterC i y := by
    intro i x y; rw [fderiv_econCounterC]; simp only [econCounterC_apply]
    let u : ℝ := Real.exp (x 0 ^ 2 - y 0 ^ 2)
    have hux : Real.exp (-(y 0 ^ 2)) = Real.exp (-(x 0 ^ 2)) * u := by
      dsimp only [u]; rw [← Real.exp_add]; congr 1; ring
    have hexp_pos : 0 < Real.exp (-(x 0 ^ 2)) := Real.exp_pos _
    have hmul : Real.exp (-(x 0 ^ 2)) * (2 * x 0 * econIncaveKernel₁ x y 0) ≤
        Real.exp (-(x 0 ^ 2)) * ((1 - u ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left (kernel1_mul_le x y) hexp_pos.le
    rw [hux]; nlinarith [sq_nonneg (u - 1)]
  have hnot_dec : ¬ VariationalAnalysis.DecreasingAtInfinity
      (econPotential econCounterB econCounterC) := by
    rw [VariationalAnalysis.decreasingAtInfinity_iff]; push Not
    refine ⟨pt2 2 2, fun K hK ↦ ?_⟩
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : JointAction (fun _ : Fin 2 ↦ 1))
    let z : JointAction (fun _ : Fin 2 ↦ 1) := pt2 0 (max R 0 + 1)
    have hzK : z ∉ K := fun hzmem ↦ by
      have hpos : 0 < max R 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right R 0) one_pos
      have hz1 : R < ‖z 1‖ := by
        simpa [z, abs_of_pos hpos, hnorm1] using lt_add_of_le_of_pos (le_max_left R 0) one_pos
      have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hzmem
      linarith [hz1.trans_le (norm_le_pi_norm z 1)]
    refine ⟨z, hzK, ?_⟩
    have h4_lt : Real.exp (-4) < 1 / 5 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num)
        (by linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)])
    have h8_lt : Real.exp (-8) < 1 / 9 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num)
        (by linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)])
    have hx0_eval : econPotential econCounterB econCounterC (pt2 2 2) =
        Real.exp (-8) + 2 * Real.exp (-4) - 2 := by
      simp [econPotential_apply, econCounterB_apply, econCounterC_apply, Fin.sum_univ_two]
      norm_num; ring
    have hz_eval : econPotential econCounterB econCounterC z =
        2 * Real.exp (-((max R 0 + 1) ^ 2)) - 1 := by
      simp [econPotential_apply, econCounterB_apply, econCounterC_apply, Fin.sum_univ_two, z]; ring
    rw [hx0_eval, hz_eval]; linarith [Real.exp_pos (-((max R 0 + 1) ^ 2))]
  exact ⟨hb_cd, hc_cd, hb_dec, hb_inc, hc_inf, hc_inv1,
    fun i a y ↦ hc_inv1 i (a i) (y i), hnot_dec⟩

end PotentialGames

end Papers.arxiv_2604_12045

end

end
