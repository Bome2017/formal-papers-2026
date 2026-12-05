module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01018.CNFAugmentation

/-!
# Bilevel IP Decision Variables and Constraint Predicates (`arXiv:2604.01018`)

Formalizes the lower-level (`LLP`), subproblem, and upper-level (`ULP`) integer programming
decision variables (`LLPVars`), binary domain conditions, and constraint predicates for the
synchronous attractor control problem (`SACP(Tmax)`) from Section 2.2 and
Section 3 of Kyungduk Moon, Kangbok Lee, and Loïc Paulevé,
*A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Decision variables**: `LLPVars`, `LLPVars.stateAt`, `LLPVars.IsBinary`.
- **Constraint and optimality predicates**: `IsLLPCtrlConstraints`, `IsLLPBaseConstraints`,
  `IsLLPFeasible`, `IsLLPOptimal`, `IsSubproblemFeasible`, `IsSubproblemOptimal`, `IsULPFeasible`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 2.2 (`\label{sec:model}`, lines 900–1031):
  - Lower-level problem (`\label{eq:llp-obj}` through `\label{eq:llp-domain}`): `LLPVars`,
    `LLPVars.stateAt`, `LLPVars.IsBinary`, `IsLLPCtrlConstraints`, `IsLLPBaseConstraints`,
    `IsLLPFeasible`, `IsLLPOptimal`.
  - Upper-level problem (`\label{eq:ulp-objective}` through `\label{eq:ulp-llp-opt}`):
    `IsULPFeasible`.
- Section 3 (`\label{sec:benders-algorithm}`, lines 1038–1057): `IsSubproblemFeasible`,
  `IsSubproblemOptimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Lower-Level Decision Variables (`LLPVars`) -/

section Variables

/-- Decision variables `(x, y, w, p)` of the lower-level problem `LLP^{Tmax}(d)` over CNF
Boolean network `N` and maximum attractor length `Tmax`. -/
@[ext]
structure LLPVars {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    (N : CNFBooleanNetwork Gene) (Tmax : ℕ) where
  /-- Gene activation variables `x_{i,t}` (`t : Fin Tmax` corresponds to `1`-based time `t + 1`). -/
  x : Gene → Fin Tmax → ℝ
  /-- Clause truth variables `y_{c,t}` (`t = 0` is the wrap-around slot; `t.succ` is `t + 1`). -/
  y : {c : CNFClause Gene // c ∈ N.posClauseSet} → Fin (Tmax + 1) → ℝ
  /-- Attractor-length selector variables `w_t` (`t : Fin Tmax` selects length `t + 1`). -/
  w : Fin Tmax → ℝ
  /-- Phenotype satisfaction indicator `p`. -/
  p : ℝ

namespace LLPVars

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene] {N : CNFBooleanNetwork Gene} {Tmax : ℕ}

/-- Boolean network state encoded by `sol.x` at time index `t : Fin Tmax`. -/
noncomputable def stateAt (sol : LLPVars N Tmax) (t : Fin Tmax) (i : Gene) : Bool :=
  decide (sol.x i t = 1)

lemma stateAt_def (sol : LLPVars N Tmax) :
    sol.stateAt = fun t i ↦ decide (sol.x i t = 1) := rfl

lemma stateAt_apply (sol : LLPVars N Tmax) (t : Fin Tmax) (i : Gene) :
    sol.stateAt t i = decide (sol.x i t = 1) := rfl

@[simp, grind =]
lemma stateAt_eq_true_iff {sol : LLPVars N Tmax} {t : Fin Tmax} {i : Gene} :
    sol.stateAt t i = true ↔ sol.x i t = 1 := decide_eq_true_iff

@[simp, grind =]
lemma stateAt_eq_false_iff {sol : LLPVars N Tmax} {t : Fin Tmax} {i : Gene} :
    sol.stateAt t i = false ↔ sol.x i t ≠ 1 := by simp [stateAt_apply]

lemma stateAt_eq_false_iff_eq_zero {sol : LLPVars N Tmax} {i : Gene} {t : Fin Tmax}
    (hx : Optimization.IsBinary (sol.x i t)) :
    sol.stateAt t i = false ↔ sol.x i t = 0 := by
  rw [stateAt_eq_false_iff]
  rcases (Optimization.isBinary_iff _).mp hx with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Binary domain condition (`eq:llp-domain`) requiring all variables of `sol` to lie in `{0, 1}`.
-/
def IsBinary (sol : LLPVars N Tmax) : Prop :=
  (∀ i t, Optimization.IsBinary (sol.x i t)) ∧ (∀ c t, Optimization.IsBinary (sol.y c t)) ∧
    (∀ t, Optimization.IsBinary (sol.w t)) ∧ Optimization.IsBinary sol.p

lemma isBinary_def (sol : LLPVars N Tmax) :
    sol.IsBinary = ((∀ i t, Optimization.IsBinary (sol.x i t)) ∧
      (∀ c t, Optimization.IsBinary (sol.y c t)) ∧
      (∀ t, Optimization.IsBinary (sol.w t)) ∧ Optimization.IsBinary sol.p) := rfl

@[simp, grind =]
lemma isBinary_iff {sol : LLPVars N Tmax} :
    sol.IsBinary ↔ (∀ i t, Optimization.IsBinary (sol.x i t)) ∧
      (∀ c t, Optimization.IsBinary (sol.y c t)) ∧
      (∀ t, Optimization.IsBinary (sol.w t)) ∧ Optimization.IsBinary sol.p := Iff.rfl

lemma IsBinary.x {sol : LLPVars N Tmax} (h : sol.IsBinary) (i : Gene) (t : Fin Tmax) :
    Optimization.IsBinary (sol.x i t) := h.1 i t
lemma IsBinary.y {sol : LLPVars N Tmax} (h : sol.IsBinary)
    (c : {c : CNFClause Gene // c ∈ N.posClauseSet}) (t : Fin (Tmax + 1)) :
    Optimization.IsBinary (sol.y c t) := h.2.1 c t
lemma IsBinary.w {sol : LLPVars N Tmax} (h : sol.IsBinary) (t : Fin Tmax) :
    Optimization.IsBinary (sol.w t) := h.2.2.1 t
lemma IsBinary.p {sol : LLPVars N Tmax} (h : sol.IsBinary) :
    Optimization.IsBinary sol.p := h.2.2.2

end LLPVars

end Variables

/-! ### LLP, Subproblem, and ULP Constraint Predicates -/

section ModelDefinitions

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

/-- Control-dependent LLP transition constraints (`eq:llp-fix`, `eq:llp-con-1`, `eq:llp-con-2`)
for controllable genes `j ∈ N.ctrl` under control `d`. -/
def IsLLPCtrlConstraints (N : CNFBooleanNetwork Gene) {Tmax : ℕ}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (sol : LLPVars N Tmax) : Prop :=
  (∀ j t, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ∧
    (∀ j c (hc : c ∈ N.posClauses j.1) t, sol.x j.1 t ≤
      sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc +
        (d j false + d j true)) ∧
    (∀ j t, 1 - (∑ c ∈ (N.posClauses j.1).attach,
      (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)) -
      (d j false + d j true) ≤ sol.x j.1 t)

lemma isLLPCtrlConstraints_def (N : CNFBooleanNetwork Gene) {Tmax : ℕ}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (sol : LLPVars N Tmax) :
    IsLLPCtrlConstraints N d sol =
      ((∀ j t, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ∧
        (∀ j c (hc : c ∈ N.posClauses j.1) t, sol.x j.1 t ≤
          sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc +
            (d j false + d j true)) ∧
        (∀ j t, 1 - (∑ c ∈ (N.posClauses j.1).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)) -
          (d j false + d j true) ≤ sol.x j.1 t)) := rfl

@[grind =]
lemma isLLPCtrlConstraints_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax} :
    IsLLPCtrlConstraints N d sol ↔
      (∀ j t, sol.x j.1 t ≤ 1 - d j false ∧ d j true ≤ sol.x j.1 t) ∧
        (∀ j c (hc : c ∈ N.posClauses j.1) t, sol.x j.1 t ≤
          sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc +
            (d j false + d j true)) ∧
        (∀ j t, 1 - (∑ c ∈ (N.posClauses j.1).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc)) -
          (d j false + d j true) ≤ sol.x j.1 t) := Iff.rfl

/-- Control-independent LLP constraints (`eq:llp-uncontrollable-1` through `eq:llp-domain`):
uncontrollable transitions, clause literal synchronization, attractor length selection and wrap,
phenotype indicator constraints, and binary variable domains. -/
def IsLLPBaseConstraints (N : CNFBooleanNetwork Gene) {Tmax : ℕ} (sol : LLPVars N Tmax) : Prop :=
  (∀ i ∉ N.ctrl, ∀ c (hc : c ∈ N.posClauses i), ∀ t : Fin Tmax,
      sol.x i t ≤ sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t.castSucc) ∧
    (∀ i ∉ N.ctrl, ∀ t : Fin Tmax, 1 - ∑ c ∈ (N.posClauses i).attach,
      (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t.castSucc) ≤
      sol.x i t) ∧
    (∀ c : {c // c ∈ N.posClauseSet}, ∀ l ∈ c.1.pos, ∀ t : Fin Tmax,
      sol.x l t ≤ sol.y c t.succ) ∧
    (∀ c : {c // c ∈ N.posClauseSet}, ∀ l ∈ c.1.neg, ∀ t : Fin Tmax,
      1 - sol.x l t ≤ sol.y c t.succ) ∧
    (∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax,
      sol.y c t.succ ≤ (∑ l ∈ c.1.pos, sol.x l t) + ∑ l ∈ c.1.neg, (1 - sol.x l t)) ∧
    (∑ t : Fin Tmax, sol.w t = 1) ∧
    (∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax, -(1 - sol.w t) ≤
      sol.y c 0 - sol.y c t.succ ∧ sol.y c 0 - sol.y c t.succ ≤ 1 - sol.w t) ∧
    (∀ t : Fin Tmax, sol.p ≤ sol.x N.phenGene t) ∧
    (1 - ∑ t : Fin Tmax, (1 - sol.x N.phenGene t) ≤ sol.p) ∧ sol.IsBinary

lemma isLLPBaseConstraints_def (N : CNFBooleanNetwork Gene) {Tmax : ℕ} (sol : LLPVars N Tmax) :
    IsLLPBaseConstraints N sol =
      ((∀ i ∉ N.ctrl, ∀ c (hc : c ∈ N.posClauses i), ∀ t : Fin Tmax,
          sol.x i t ≤ sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t.castSucc) ∧
        (∀ i ∉ N.ctrl, ∀ t : Fin Tmax, 1 - ∑ c ∈ (N.posClauses i).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t.castSucc) ≤
          sol.x i t) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ l ∈ c.1.pos, ∀ t : Fin Tmax,
          sol.x l t ≤ sol.y c t.succ) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ l ∈ c.1.neg, ∀ t : Fin Tmax,
          1 - sol.x l t ≤ sol.y c t.succ) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax,
          sol.y c t.succ ≤ (∑ l ∈ c.1.pos, sol.x l t) + ∑ l ∈ c.1.neg, (1 - sol.x l t)) ∧
        (∑ t : Fin Tmax, sol.w t = 1) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax, -(1 - sol.w t) ≤
          sol.y c 0 - sol.y c t.succ ∧ sol.y c 0 - sol.y c t.succ ≤ 1 - sol.w t) ∧
        (∀ t : Fin Tmax, sol.p ≤ sol.x N.phenGene t) ∧
        (1 - ∑ t : Fin Tmax, (1 - sol.x N.phenGene t) ≤ sol.p) ∧ sol.IsBinary) := rfl

@[grind =]
lemma isLLPBaseConstraints_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {sol : LLPVars N Tmax} :
    IsLLPBaseConstraints N sol ↔
      (∀ i ∉ N.ctrl, ∀ c (hc : c ∈ N.posClauses i), ∀ t : Fin Tmax,
          sol.x i t ≤ sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t.castSucc) ∧
        (∀ i ∉ N.ctrl, ∀ t : Fin Tmax, 1 - ∑ c ∈ (N.posClauses i).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t.castSucc) ≤
          sol.x i t) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ l ∈ c.1.pos, ∀ t : Fin Tmax,
          sol.x l t ≤ sol.y c t.succ) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ l ∈ c.1.neg, ∀ t : Fin Tmax,
          1 - sol.x l t ≤ sol.y c t.succ) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax,
          sol.y c t.succ ≤ (∑ l ∈ c.1.pos, sol.x l t) + ∑ l ∈ c.1.neg, (1 - sol.x l t)) ∧
        (∑ t : Fin Tmax, sol.w t = 1) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax, -(1 - sol.w t) ≤
          sol.y c 0 - sol.y c t.succ ∧ sol.y c 0 - sol.y c t.succ ≤ 1 - sol.w t) ∧
        (∀ t : Fin Tmax, sol.p ≤ sol.x N.phenGene t) ∧
        (1 - ∑ t : Fin Tmax, (1 - sol.x N.phenGene t) ≤ sol.p) ∧ sol.IsBinary := Iff.rfl

/-- Feasibility of `sol` for `LLP^{Tmax}(d)`. -/
def IsLLPFeasible (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (sol : LLPVars N Tmax) : Prop :=
  IsLLPCtrlConstraints N d sol ∧ IsLLPBaseConstraints N sol

lemma isLLPFeasible_def (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (sol : LLPVars N Tmax) :
    IsLLPFeasible N Tmax d sol = (IsLLPCtrlConstraints N d sol ∧ IsLLPBaseConstraints N sol) :=
  rfl

@[simp, grind =]
lemma isLLPFeasible_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax} :
    IsLLPFeasible N Tmax d sol ↔ IsLLPCtrlConstraints N d sol ∧ IsLLPBaseConstraints N sol :=
  Iff.rfl

lemma IsLLPFeasible.ctrl {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (h : IsLLPFeasible N Tmax d sol) : IsLLPCtrlConstraints N d sol := h.1
lemma IsLLPFeasible.base {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (h : IsLLPFeasible N Tmax d sol) : IsLLPBaseConstraints N sol := h.2
lemma IsLLPFeasible.isBinary {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (h : IsLLPFeasible N Tmax d sol) : sol.IsBinary := h.2.2.2.2.2.2.2.2.2.2

/-- Optimality of `sol` for `LLP^{Tmax}(d)` minimizing `p` (`eq:llp-obj`). -/
def IsLLPOptimal (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (sol : LLPVars N Tmax) : Prop :=
  IsLLPFeasible N Tmax d sol ∧ ∀ sol', IsLLPFeasible N Tmax d sol' → sol.p ≤ sol'.p

lemma isLLPOptimal_def (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (sol : LLPVars N Tmax) :
    IsLLPOptimal N Tmax d sol = (IsLLPFeasible N Tmax d sol ∧
      ∀ sol', IsLLPFeasible N Tmax d sol' → sol.p ≤ sol'.p) := rfl

@[simp, grind =]
lemma isLLPOptimal_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax} :
    IsLLPOptimal N Tmax d sol ↔ IsLLPFeasible N Tmax d sol ∧
      ∀ sol', IsLLPFeasible N Tmax d sol' → sol.p ≤ sol'.p := Iff.rfl

/-- Feasibility of `sol` for the `T`-th decomposed subproblem fixing `w_T = 1` within
`LLP^{Tmax}(d)`. -/
def IsSubproblemFeasible (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (T : Fin Tmax) (sol : LLPVars N Tmax) : Prop :=
  IsLLPFeasible N Tmax d sol ∧ sol.w T = 1

lemma isSubproblemFeasible_def (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (T : Fin Tmax) (sol : LLPVars N Tmax) :
    IsSubproblemFeasible N Tmax d T sol = (IsLLPFeasible N Tmax d sol ∧ sol.w T = 1) := rfl

@[simp, grind =]
lemma isSubproblemFeasible_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {T : Fin Tmax} {sol : LLPVars N Tmax} :
    IsSubproblemFeasible N Tmax d T sol ↔ IsLLPFeasible N Tmax d sol ∧ sol.w T = 1 := Iff.rfl

/-- Optimality of `sol` for the `T`-th decomposed subproblem minimizing `p`. -/
def IsSubproblemOptimal (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (T : Fin Tmax) (sol : LLPVars N Tmax) : Prop :=
  IsSubproblemFeasible N Tmax d T sol ∧
    ∀ sol', IsSubproblemFeasible N Tmax d T sol' → sol.p ≤ sol'.p

lemma isSubproblemOptimal_def (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (T : Fin Tmax) (sol : LLPVars N Tmax) :
    IsSubproblemOptimal N Tmax d T sol = (IsSubproblemFeasible N Tmax d T sol ∧
      ∀ sol', IsSubproblemFeasible N Tmax d T sol' → sol.p ≤ sol'.p) := rfl

@[simp, grind =]
lemma isSubproblemOptimal_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {T : Fin Tmax} {sol : LLPVars N Tmax} :
    IsSubproblemOptimal N Tmax d T sol ↔ IsSubproblemFeasible N Tmax d T sol ∧
      ∀ sol', IsSubproblemFeasible N Tmax d T sol' → sol.p ≤ sol'.p := Iff.rfl

/-- Feasibility of `(d, p)` for the upper-level problem `U(targetSize, prevControls)`
(`eq:ulp-objective` through `eq:ulp-llp-opt`). -/
def IsULPFeasible (N : CNFBooleanNetwork Gene) (Tmax targetSize : ℕ)
    (prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ))
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (p : ℝ) : Prop :=
  IsControl d ∧ Optimization.IsBinary p ∧ controlSize d = (targetSize : ℝ) ∧
    (∀ dHat ∈ prevControls, 1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl},
      ∑ k : Bool, dHat j k * (1 - d j k)) ∧
    p = 1 ∧ ∃ sol : LLPVars N Tmax, IsLLPOptimal N Tmax d sol ∧ sol.p = p

lemma isULPFeasible_def (N : CNFBooleanNetwork Gene) (Tmax targetSize : ℕ)
    (prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ))
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (p : ℝ) :
    IsULPFeasible N Tmax targetSize prevControls d p =
      (IsControl d ∧ Optimization.IsBinary p ∧ controlSize d = (targetSize : ℝ) ∧
        (∀ dHat ∈ prevControls, 1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl},
          ∑ k : Bool, dHat j k * (1 - d j k)) ∧
        p = 1 ∧ ∃ sol : LLPVars N Tmax, IsLLPOptimal N Tmax d sol ∧ sol.p = p) := rfl

@[simp, grind =]
lemma isULPFeasible_iff {N : CNFBooleanNetwork Gene} {Tmax targetSize : ℕ}
    {prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {p : ℝ} :
    IsULPFeasible N Tmax targetSize prevControls d p ↔
      IsControl d ∧ Optimization.IsBinary p ∧ controlSize d = (targetSize : ℝ) ∧
        (∀ dHat ∈ prevControls, 1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl},
          ∑ k : Bool, dHat j k * (1 - d j k)) ∧
        p = 1 ∧ ∃ sol : LLPVars N Tmax, IsLLPOptimal N Tmax d sol ∧ sol.p = p := Iff.rfl

end ModelDefinitions

end Papers.arxiv_2604_01018
