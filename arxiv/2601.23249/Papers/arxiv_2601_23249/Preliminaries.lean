module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "Theoretical
   Challenges in Learning for Branch-and-Cut", arXiv:2601.23249 (v1),
   https://arxiv.org/abs/2601.23249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.SplitCuts.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries: MILP Instances, Cutting Planes, Score-Based Policies, and Strong Branching

This module formalizes the foundational mixed-integer linear programming (MILP) objects, root
cutting planes, LP bound improvements, proxy scores, branch-and-bound subproblem nodes, score-based
decision rules, and strong branching from Section 2 of Hongyu Cheng and Amitabh Basu, *Theoretical
Challenges in Learning for Branch-and-Cut* (`arXiv:2601.23249v1`), under standard Lean axioms:

- Mixed-integer linear programming instances `MILPInstance m n` ($I = (A, \mathbf{b}, \mathbf{c},
  n_1)$), their LP relaxations $P = \{\mathbf{x} \in \mathbb{R}^n : A\mathbf{x} \le \mathbf{b}\}$,
  mixed-integer feasible sets $P_I$, $0$--$1$ and pure binary MILP specializations, and
  mixed-integer optimal objective values $\mathrm{OPT}(I)$.
- Linear inequalities and root cutting planes `LinearCut n` ($\boldsymbol{\alpha}^\top \mathbf{x}
  \le \beta$), cut-strengthened root relaxations $z_{\mathrm{LP}}(I; \mathcal{C})$, LP bound
  improvements $z_{\mathrm{LP}}(I) - z_{\mathrm{LP}}(I; \mathcal{C})$, integrality-gap closure
  fractions, proxy scores (efficacy $\phi_{\mathrm{eff}}$, objective parallelism
  $\phi_{\mathrm{par}}$, and convex combinations), and top-$k$ subset selection uniqueness.
- Branch-and-bound subproblem nodes `BBNode n`, node LP values $z(N) \in \mathbb{R} \cup \{-\infty,
  +\infty\}$ (`EReal`), optimal LP solution sets, candidate fractional integer branching variables
  $\mathcal{A}(N)$, canonical split bounds $\lfloor x_j^* \rfloor$, child LP improvements
  $\Delta^{(0)}(N, j)$ and $\Delta^{(1)}(N, j)$, tie-breaking rules, score-based branching policies
  $\pi_{\mathrm{Score}, \tau}$, and the strong branching product rule $\mathrm{Score}_{\mathrm{SB}}$
  and policy $\pi_{\mathrm{SB}}$.

## Main declarations

- `Papers.arxiv_2601_23249.MILPInstance`, `MILPInstance.lpRegion`, `MILPInstance.mipRegion`,
  `MILPInstance.IsZeroOneMILP`, `MILPInstance.IsBinaryMILP`, `MILPInstance.mipOptVal`: MILP
  formulation and optimal objective value.
- `Papers.arxiv_2601_23249.LinearCut`, `MILPInstance.cutRegion`, `MILPInstance.lpOptVal`,
  `MILPInstance.rootLPVal`, `MILPInstance.lpBoundImprovement`, `LinearCut.efficacy`,
  `LinearCut.parallelism`, `LinearCut.proxyScore`, `IsUniqueTopKSubset`, `IsTopKSubset`: cutting
  planes, LP bound improvements, proxy scores, and top-$k$ selection.
- `Papers.arxiv_2601_23249.BBNode`, `BBNode.lpVal`, `BBNode.lpOptSet`, `BBNode.candidateVars`,
  `BBNode.lpImprovement0`, `BBNode.lpImprovement1`, `scoreBasedPolicy`, `scoreSB`, `policySB`:
  branch-and-bound subproblems, score-based policies, and strong branching.

## Source correspondence

- : `MILPInstance`, `MILPInstance.lpRegion`, `MILPInstance.mipRegion`,
  `MILPInstance.IsZeroOneMILP`, `MILPInstance.IsBinaryMILP`, `MILPInstance.mipOptVal`,
  `LinearCut`, `MILPInstance.cutRegion`, `BBNode`, `BBNode.region`, `BBNode.lpVal`.
- : `BBNode.childLPVal0`, `BBNode.childLPVal1`,
  `BBNode.lpImprovement0`, `BBNode.lpImprovement1`.
- , : `TieBreaker`, `IsValidTieBreaker`,
  `minIndexTieBreaker`, `argmaxFinset`, `scoreBasedPolicy`, `LinearCut.efficacy`,
  `LinearCut.parallelism`, `LinearCut.proxyScore`, `MILPInstance.lpBoundImprovement`.
- : `scoreSB`, `scoreSBReal`, `policySB`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2601_23249

/-! ### 1. Mixed-Integer Linear Programming Instances -/

/-- A mixed-integer linear programming maximization instance $I = (A, \mathbf{b}, \mathbf{c}, n_1)$
with $m$ linear inequality constraints and $n$ decision variables, where variables of index
$< n_1$ are constrained to be integers. -/
@[ext]
structure MILPInstance (m n : ℕ) where
  /-- Constraint matrix $A \in \mathbb{R}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Right-hand side vector $\mathbf{b} \in \mathbb{R}^m$. -/
  b : Fin m → ℝ
  /-- Objective vector $\mathbf{c} \in \mathbb{R}^n$ for maximizing $\mathbf{c}^\top \mathbf{x}$. -/
  c : Fin n → ℝ
  /-- Number of leading coordinates constrained to take integer values. -/
  n₁ : ℕ

namespace MILPInstance

variable {m n : ℕ}

/-- The subset $\{j \in \mathrm{Fin}\,n \mid j < n_1\}$ of integer-constrained variable indices. -/
def intVarSet (I : MILPInstance m n) : Set (Fin n) :=
  {j | j.val < I.n₁}

lemma intVarSet_def (I : MILPInstance m n) :
    I.intVarSet = {j | j.val < I.n₁} :=
  rfl

@[simp, grind =]
lemma mem_intVarSet_iff {I : MILPInstance m n} {j : Fin n} :
    j ∈ I.intVarSet ↔ j.val < I.n₁ :=
  Iff.rfl

lemma intVarSet_eq_univ_of_le {I : MILPInstance m n} (hn : n ≤ I.n₁) :
    I.intVarSet = Set.univ := by
  ext j
  simp only [mem_intVarSet_iff, Set.mem_univ, iff_true]
  exact lt_of_lt_of_le j.isLt hn

/-- The LP relaxation feasible polyhedron $P = \{\mathbf{x} \in \mathbb{R}^n \mid A\mathbf{x} \le
\mathbf{b}\}$. -/
def lpRegion (I : MILPInstance m n) : Set (Fin n → ℝ) :=
  I.A.halfspacePolyhedron I.b

lemma lpRegion_def (I : MILPInstance m n) :
    I.lpRegion = I.A.halfspacePolyhedron I.b :=
  rfl

@[simp, grind =]
lemma mem_lpRegion_iff {I : MILPInstance m n} {x : Fin n → ℝ} :
    x ∈ I.lpRegion ↔ I.A *ᵥ x ≤ I.b :=
  Iff.rfl

/-- The LP relaxation feasible region of any MILP instance is closed. -/
theorem isClosed_lpRegion (I : MILPInstance m n) : IsClosed I.lpRegion :=
  I.A.isClosed_halfspacePolyhedron I.b

/-- The LP relaxation feasible region of any MILP instance is convex. -/
theorem convex_lpRegion (I : MILPInstance m n) : Convex ℝ I.lpRegion :=
  I.A.convex_halfspacePolyhedron I.b

/-- The mixed-integer feasible set $P_I = P \cap (\mathbb{Z}^{n_1} \times \mathbb{R}^{n - n_1})$. -/
def mipRegion (I : MILPInstance m n) : Set (Fin n → ℝ) :=
  I.lpRegion ∩ mixedIntPoints I.intVarSet

lemma mipRegion_def (I : MILPInstance m n) :
    I.mipRegion = I.lpRegion ∩ mixedIntPoints I.intVarSet :=
  rfl

@[simp, grind =]
lemma mem_mipRegion_iff {I : MILPInstance m n} {x : Fin n → ℝ} :
    x ∈ I.mipRegion ↔ x ∈ I.lpRegion ∧ x ∈ mixedIntPoints I.intVarSet :=
  Iff.rfl

/-- Every mixed-integer feasible point is LP feasible. -/
theorem mipRegion_subset_lpRegion (I : MILPInstance m n) :
    I.mipRegion ⊆ I.lpRegion :=
  Set.inter_subset_left

/-- A MILP instance is a $0$--$1$ MILP if every integer-constrained coordinate lies in $[0, 1]$
across the LP relaxation feasible region. -/
def IsZeroOneMILP (I : MILPInstance m n) : Prop :=
  ∀ x ∈ I.lpRegion, ∀ j ∈ I.intVarSet, 0 ≤ x j ∧ x j ≤ 1

lemma isZeroOneMILP_def (I : MILPInstance m n) :
    I.IsZeroOneMILP = (∀ x ∈ I.lpRegion, ∀ j ∈ I.intVarSet, 0 ≤ x j ∧ x j ≤ 1) :=
  rfl

@[simp, grind =]
lemma isZeroOneMILP_iff {I : MILPInstance m n} :
    I.IsZeroOneMILP ↔ ∀ x ∈ I.lpRegion, ∀ j ∈ I.intVarSet, 0 ≤ x j ∧ x j ≤ 1 :=
  Iff.rfl

/-- On a $0$--$1$ MILP, every integer-constrained coordinate of a mixed-integer feasible point takes
a binary value in $\{0, 1\}$. -/
theorem IsZeroOneMILP.isBinary_of_mem_mipRegion {I : MILPInstance m n}
    (hZO : I.IsZeroOneMILP) {x : Fin n → ℝ} (hx : x ∈ I.mipRegion) {j : Fin n}
    (hj : j ∈ I.intVarSet) : Optimization.IsBinary (x j) := by
  obtain ⟨z, hz⟩ := hx.2 j hj
  obtain ⟨h0, h1⟩ := hZO x hx.1 j hj
  rw [← hz] at h0 h1 ⊢
  have hz0 : 0 ≤ z := by exact_mod_cast h0
  have hz1 : z ≤ 1 := by exact_mod_cast h1
  have hcases : z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl <;> simp

/-- A MILP instance is a pure binary ($0$--$1$) MILP if all $n$ variables are integer-constrained
(`I.n₁ = n`) and the LP relaxation lies in $[0, 1]^n$. -/
def IsBinaryMILP (I : MILPInstance m n) : Prop :=
  I.n₁ = n ∧ ∀ x ∈ I.lpRegion, Optimization.IsUnitIntervalVec x

lemma isBinaryMILP_def (I : MILPInstance m n) :
    I.IsBinaryMILP = (I.n₁ = n ∧ ∀ x ∈ I.lpRegion, Optimization.IsUnitIntervalVec x) :=
  rfl

@[simp, grind =]
lemma isBinaryMILP_iff {I : MILPInstance m n} :
    I.IsBinaryMILP ↔ I.n₁ = n ∧ ∀ x ∈ I.lpRegion, Optimization.IsUnitIntervalVec x :=
  Iff.rfl

/-- Every pure binary MILP is a $0$--$1$ MILP. -/
theorem IsBinaryMILP.isZeroOneMILP {I : MILPInstance m n} (hBin : I.IsBinaryMILP) :
    I.IsZeroOneMILP :=
  fun x hx j _ ↦ hBin.2 x hx j

theorem IsBinaryMILP.intVarSet_eq_univ {I : MILPInstance m n} (hBin : I.IsBinaryMILP) :
    I.intVarSet = Set.univ :=
  I.intVarSet_eq_univ_of_le hBin.1.ge

theorem IsBinaryMILP.lpRegion_subset_Icc {I : MILPInstance m n} (hBin : I.IsBinaryMILP) :
    I.lpRegion ⊆ Set.Icc 0 1 :=
  fun x hx ↦ ⟨fun i ↦ (hBin.2 x hx i).1, fun i ↦ (hBin.2 x hx i).2⟩

/-- The LP relaxation of a pure binary MILP is bounded. -/
theorem IsBinaryMILP.isBounded_lpRegion {I : MILPInstance m n} (hBin : I.IsBinaryMILP) :
    Bornology.IsBounded I.lpRegion :=
  isCompact_Icc.isBounded.subset hBin.lpRegion_subset_Icc

/-- The LP relaxation of a pure binary MILP is compact. -/
theorem IsBinaryMILP.isCompact_lpRegion {I : MILPInstance m n} (hBin : I.IsBinaryMILP) :
    IsCompact I.lpRegion :=
  IsCompact.of_isClosed_subset isCompact_Icc I.isClosed_lpRegion hBin.lpRegion_subset_Icc

/-- For a pure binary MILP, `I.mipRegion` consists precisely of the binary vectors in
`I.lpRegion`. -/
theorem IsBinaryMILP.mem_mipRegion_iff_isBinaryVec {I : MILPInstance m n}
    (hBin : I.IsBinaryMILP) {x : Fin n → ℝ} :
    x ∈ I.mipRegion ↔ x ∈ I.lpRegion ∧ Optimization.IsBinaryVec x := by
  refine ⟨fun hx ↦ ⟨hx.1, fun j ↦ ?_⟩, fun ⟨hxLP, hxBin⟩ ↦ ⟨hxLP, fun j _ ↦ ?_⟩⟩
  · refine hBin.isZeroOneMILP.isBinary_of_mem_mipRegion hx ?_
    rw [hBin.intVarSet_eq_univ]
    exact Set.mem_univ j
  · rcases hxBin j with hj | hj
    · exact ⟨0, by simp [hj]⟩
    · exact ⟨1, by simp [hj]⟩

end MILPInstance

/-! ### Boundedness and compactness helpers on `Fin n → ℝ` -/

/-- Every bounded subset of `Fin n → ℝ` is contained in an integer box `[ℓ_ℝ, u_ℝ]`. -/
theorem exists_int_box_of_isBounded {n : ℕ} {S : Set (Fin n → ℝ)}
    (hBdd : Bornology.IsBounded S) :
    ∃ ℓ u : Fin n → ℤ, ℓ ≤ u ∧ S ⊆ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ) |>.mp hBdd
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  refine ⟨fun _ ↦ ⌊-R'⌋, fun _ ↦ ⌈R'⌉, fun _ ↦ ?_, fun x hx ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have h1 : ⌊-R'⌋ ≤ 0 := Int.floor_nonpos (by linarith)
    have h2 : (0 : ℤ) ≤ ⌈R'⌉ := Int.ceil_nonneg hR'0
    exact h1.trans h2
  · have hnorm : ‖x‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
    have hxi : |x i| ≤ R' := (norm_le_pi_norm x i).trans hnorm
    exact (Int.floor_le (-R')).trans (neg_le_of_abs_le hxi)
  · have hnorm : ‖x‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
    have hxi : |x i| ≤ R' := (norm_le_pi_norm x i).trans hnorm
    exact (le_of_abs_le hxi).trans (Int.le_ceil R')

theorem isCompact_of_isClosed_of_isBounded_pi {n : ℕ} {S : Set (Fin n → ℝ)}
    (hClosed : IsClosed S) (hBdd : Bornology.IsBounded S) : IsCompact S := by
  obtain ⟨ℓ, u, _, hSub⟩ := exists_int_box_of_isBounded hBdd
  exact IsCompact.of_isClosed_subset isCompact_Icc hClosed hSub

theorem continuous_dotProduct_const {n : ℕ} (c : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ c ⬝ᵥ x) := by
  let ℓ : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j : Fin n, c j • ContinuousLinearMap.proj j
  have hℓ : (fun x : Fin n → ℝ ↦ c ⬝ᵥ x) = ℓ := by ext x; simp [ℓ, dotProduct]
  exact hℓ ▸ ℓ.continuous

theorem bddAbove_dotProduct_image_of_isBounded {n : ℕ} (c : Fin n → ℝ)
    {S : Set (Fin n → ℝ)} (hBdd : Bornology.IsBounded S) :
    BddAbove ((fun x ↦ c ⬝ᵥ x) '' S) := by
  obtain ⟨ℓ, u, _, hSub⟩ := exists_int_box_of_isBounded hBdd
  exact (isCompact_Icc.image (continuous_dotProduct_const c)).bddAbove.mono (Set.image_mono hSub)

namespace MILPInstance

variable {m n : ℕ}

/-- The mixed-integer optimal objective value $\mathrm{OPT}(I) = \sup \{\mathbf{c}^\top \mathbf{x}
\mid \mathbf{x} \in P_I\}$. -/
noncomputable def mipOptVal (I : MILPInstance m n) : ℝ :=
  sSup ((fun x ↦ I.c ⬝ᵥ x) '' I.mipRegion)

lemma mipOptVal_def (I : MILPInstance m n) :
    I.mipOptVal = sSup ((fun x ↦ I.c ⬝ᵥ x) '' I.mipRegion) :=
  rfl

/-- Every mixed-integer feasible point achieves objective at most `I.mipOptVal` when the objective
image is bounded above. -/
theorem le_mipOptVal_of_mem_mipRegion {I : MILPInstance m n}
    (hBdd : BddAbove ((fun x ↦ I.c ⬝ᵥ x) '' I.mipRegion)) {x : Fin n → ℝ}
    (hx : x ∈ I.mipRegion) : I.c ⬝ᵥ x ≤ I.mipOptVal :=
  le_csSup hBdd ⟨x, hx, rfl⟩

/-- Exact characterization of `I.mipOptVal` from a mixed-integer feasible point attaining an upper
bound `v`. -/
theorem mipOptVal_eq_of_mem_of_forall_le {I : MILPInstance m n} {xStar : Fin n → ℝ} {v : ℝ}
    (hxStar : xStar ∈ I.mipRegion) (hle : ∀ x ∈ I.mipRegion, I.c ⬝ᵥ x ≤ v)
    (hv : I.c ⬝ᵥ xStar = v) : I.mipOptVal = v := by
  apply le_antisymm
  · exact csSup_le ⟨I.c ⬝ᵥ xStar, xStar, hxStar, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)
  · rw [← hv]
    exact le_csSup ⟨v, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ ⟨xStar, hxStar, rfl⟩

end MILPInstance

/-! ### 2. Cutting Planes, Root Cut Sets, LP Bound Improvement, and Proxy Scores -/

/-- A linear inequality $\boldsymbol{\alpha}^\top \mathbf{x} \le \beta$ in $\mathbb{R}^n$. -/
@[ext]
structure LinearCut (n : ℕ) where
  /-- Normal vector $\boldsymbol{\alpha} \in \mathbb{R}^n$. -/
  α : Fin n → ℝ
  /-- Right-hand side scalar $\beta \in \mathbb{R}$. -/
  β : ℝ

namespace LinearCut

variable {m n : ℕ}

/-- Closed half-space $\{\mathbf{x} \in \mathbb{R}^n \mid \boldsymbol{\alpha}^\top \mathbf{x} \le
\beta\}$ defined by `cut`. -/
def halfspace (cut : LinearCut n) : Set (Fin n → ℝ) :=
  {x | cut.α ⬝ᵥ x ≤ cut.β}

lemma halfspace_def (cut : LinearCut n) :
    cut.halfspace = {x | cut.α ⬝ᵥ x ≤ cut.β} :=
  rfl

@[simp, grind =]
lemma mem_halfspace_iff {cut : LinearCut n} {x : Fin n → ℝ} :
    x ∈ cut.halfspace ↔ cut.α ⬝ᵥ x ≤ cut.β :=
  Iff.rfl

/-- The half-space defined by a linear cut is closed. -/
theorem isClosed_halfspace (cut : LinearCut n) : IsClosed cut.halfspace :=
  isClosed_le (continuous_dotProduct_const cut.α) continuous_const

/-- The half-space defined by a linear cut is convex. -/
theorem convex_halfspace (cut : LinearCut n) : Convex ℝ cut.halfspace :=
  PaperLib.Optimization.SplitCuts.convex_halfspace_le cut.α cut.β

/-- A linear inequality `cut` is valid for a MILP instance `I` if every mixed-integer feasible
point of `I` satisfies `cut.α ⬝ᵥ x ≤ cut.β`. -/
def IsValidFor (cut : LinearCut n) (I : MILPInstance m n) : Prop :=
  PaperLib.Optimization.SplitCuts.ValidHalfspaceIneq I.mipRegion cut.α cut.β

lemma isValidFor_def (cut : LinearCut n) (I : MILPInstance m n) :
    cut.IsValidFor I =
      PaperLib.Optimization.SplitCuts.ValidHalfspaceIneq I.mipRegion cut.α cut.β :=
  rfl

@[simp, grind =]
lemma isValidFor_iff {cut : LinearCut n} {I : MILPInstance m n} :
    cut.IsValidFor I ↔ ∀ x ∈ I.mipRegion, cut.α ⬝ᵥ x ≤ cut.β :=
  PaperLib.Optimization.SplitCuts.validHalfspaceIneq_iff

/-- A linear inequality `cut` is a cutting plane at `xLP` for `I` if it is valid for `I.mipRegion`
and strictly violated by `xLP` (`cut.β < cut.α ⬝ᵥ xLP`). -/
def IsCuttingPlaneAt (cut : LinearCut n) (I : MILPInstance m n) (xLP : Fin n → ℝ) : Prop :=
  PaperLib.Optimization.SplitCuts.IsCut I.mipRegion xLP cut.α cut.β

lemma isCuttingPlaneAt_def (cut : LinearCut n) (I : MILPInstance m n) (xLP : Fin n → ℝ) :
    cut.IsCuttingPlaneAt I xLP =
      PaperLib.Optimization.SplitCuts.IsCut I.mipRegion xLP cut.α cut.β :=
  rfl

@[simp, grind =]
lemma isCuttingPlaneAt_iff {cut : LinearCut n} {I : MILPInstance m n} {xLP : Fin n → ℝ} :
    cut.IsCuttingPlaneAt I xLP ↔ cut.IsValidFor I ∧ cut.β < cut.α ⬝ᵥ xLP :=
  PaperLib.Optimization.SplitCuts.isCut_iff

end LinearCut

namespace MILPInstance

variable {m n : ℕ}

/-- The root LP relaxation feasible region of `I` after adding a finite set `𝒞` of root cuts. -/
def cutRegion (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) : Set (Fin n → ℝ) :=
  I.lpRegion ∩ ⋂ cut ∈ 𝒞, cut.halfspace

lemma cutRegion_def (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    I.cutRegion 𝒞 = I.lpRegion ∩ ⋂ cut ∈ 𝒞, cut.halfspace :=
  rfl

@[simp, grind =]
lemma mem_cutRegion_iff {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)} {x : Fin n → ℝ} :
    x ∈ I.cutRegion 𝒞 ↔ x ∈ I.lpRegion ∧ ∀ cut ∈ 𝒞, cut.α ⬝ᵥ x ≤ cut.β := by
  simp [cutRegion]

@[simp]
lemma cutRegion_empty (I : MILPInstance m n) :
    I.cutRegion ∅ = I.lpRegion := by
  ext x; simp

theorem cutRegion_subset_lpRegion (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    I.cutRegion 𝒞 ⊆ I.lpRegion :=
  Set.inter_subset_left

theorem cutRegion_anti (I : MILPInstance m n) {𝒞₁ 𝒞₂ : Finset (LinearCut n)}
    (h : 𝒞₁ ⊆ 𝒞₂) : I.cutRegion 𝒞₂ ⊆ I.cutRegion 𝒞₁ :=
  fun _ hx ↦ mem_cutRegion_iff.mpr ⟨(mem_cutRegion_iff.mp hx).1,
    fun cut hcut ↦ (mem_cutRegion_iff.mp hx).2 cut (h hcut)⟩

/-- For any finite root cut set `𝒞`, `I.cutRegion 𝒞` is closed. -/
theorem isClosed_cutRegion (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    IsClosed (I.cutRegion 𝒞) :=
  I.isClosed_lpRegion.inter (isClosed_biInter fun cut _ ↦ cut.isClosed_halfspace)

/-- For any finite root cut set `𝒞`, `I.cutRegion 𝒞` is convex. -/
theorem convex_cutRegion (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    Convex ℝ (I.cutRegion 𝒞) :=
  I.convex_lpRegion.inter (convex_iInter fun cut ↦ convex_iInter fun _ ↦ cut.convex_halfspace)

theorem isBounded_cutRegion_of_isBounded_lpRegion {I : MILPInstance m n}
    (hBdd : Bornology.IsBounded I.lpRegion) (𝒞 : Finset (LinearCut n)) :
    Bornology.IsBounded (I.cutRegion 𝒞) :=
  hBdd.subset (I.cutRegion_subset_lpRegion 𝒞)

theorem IsBinaryMILP.isBounded_cutRegion {I : MILPInstance m n} (hBin : I.IsBinaryMILP)
    (𝒞 : Finset (LinearCut n)) : Bornology.IsBounded (I.cutRegion 𝒞) :=
  I.isBounded_cutRegion_of_isBounded_lpRegion hBin.isBounded_lpRegion 𝒞

/-- Adding valid cuts preserves all mixed-integer feasible points. -/
theorem mipRegion_subset_cutRegion {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) :
    I.mipRegion ⊆ I.cutRegion 𝒞 :=
  fun x hx ↦ mem_cutRegion_iff.mpr
    ⟨hx.1, fun cut hcut ↦ LinearCut.isValidFor_iff.mp (hValid cut hcut) x hx⟩

/-- Adding valid cuts leaves the mixed-integer feasible set unchanged. -/
theorem cutRegion_inter_mixedIntPoints_eq {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) :
    I.cutRegion 𝒞 ∩ mixedIntPoints I.intVarSet = I.mipRegion := by
  apply Set.Subset.antisymm
  · exact fun x ⟨hxCut, hxInt⟩ ↦ ⟨(I.cutRegion_subset_lpRegion 𝒞) hxCut, hxInt⟩
  · exact fun x hx ↦ ⟨I.mipRegion_subset_cutRegion hValid hx, hx.2⟩

/-- Optimal LP value $z_{\mathrm{LP}}(I; \mathcal{C})$ of the root relaxation after adding
$\mathcal{C}$. -/
noncomputable def lpOptVal (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) : ℝ :=
  sSup ((fun x ↦ I.c ⬝ᵥ x) '' I.cutRegion 𝒞)

lemma lpOptVal_def (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    I.lpOptVal 𝒞 = sSup ((fun x ↦ I.c ⬝ᵥ x) '' I.cutRegion 𝒞) :=
  rfl

/-- Uncut root LP relaxation value $z_{\mathrm{LP}}(I) = z_{\mathrm{LP}}(I; \emptyset)$. -/
noncomputable def rootLPVal (I : MILPInstance m n) : ℝ :=
  I.lpOptVal ∅

lemma rootLPVal_def (I : MILPInstance m n) :
    I.rootLPVal = I.lpOptVal ∅ :=
  rfl

/-- Root LP bound improvement $z_{\mathrm{LP}}(I) - z_{\mathrm{LP}}(I; \mathcal{C})$ achieved by a
root cut set $\mathcal{C}$. -/
noncomputable def lpBoundImprovement (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) : ℝ :=
  I.rootLPVal - I.lpOptVal 𝒞

lemma lpBoundImprovement_def (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    I.lpBoundImprovement 𝒞 = I.rootLPVal - I.lpOptVal 𝒞 :=
  rfl

/-- Root LP bound improvement $z_{\mathrm{LP}}(I) - z_{\mathrm{LP}}(I; \{c\})$ of a single cut. -/
noncomputable def singleCutImprovement (I : MILPInstance m n) (cut : LinearCut n) : ℝ :=
  I.lpBoundImprovement {cut}

lemma singleCutImprovement_def (I : MILPInstance m n) (cut : LinearCut n) :
    I.singleCutImprovement cut = I.lpBoundImprovement {cut} :=
  rfl

/-- Fraction $(z_{\mathrm{LP}}(I) - z_{\mathrm{LP}}(I; \mathcal{C})) /
(z_{\mathrm{LP}}(I) - \mathrm{OPT}(I))$ of the root LP integrality gap closed by $\mathcal{C}$. -/
noncomputable def gapClosedFraction (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) : ℝ :=
  (I.rootLPVal - I.lpOptVal 𝒞) / (I.rootLPVal - I.mipOptVal)

lemma gapClosedFraction_def (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    I.gapClosedFraction 𝒞 = (I.rootLPVal - I.lpOptVal 𝒞) / (I.rootLPVal - I.mipOptVal) :=
  rfl

/-- Exact computation of `I.lpOptVal 𝒞` from a feasible point attaining an upper bound `v`. -/
theorem lpOptVal_eq_of_mem_of_forall_le {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {xStar : Fin n → ℝ} {v : ℝ} (hxStar : xStar ∈ I.cutRegion 𝒞)
    (hle : ∀ x ∈ I.cutRegion 𝒞, I.c ⬝ᵥ x ≤ v) (hv : I.c ⬝ᵥ xStar = v) :
    I.lpOptVal 𝒞 = v := by
  apply le_antisymm
  · exact csSup_le ⟨I.c ⬝ᵥ xStar, xStar, hxStar, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)
  · rw [← hv]
    exact le_csSup ⟨v, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ ⟨xStar, hxStar, rfl⟩

/-- Exact computation of `I.rootLPVal` from an LP-feasible point attaining an upper bound `v`. -/
theorem rootLPVal_eq_of_mem_of_forall_le {I : MILPInstance m n} {xStar : Fin n → ℝ} {v : ℝ}
    (hxStar : xStar ∈ I.lpRegion) (hle : ∀ x ∈ I.lpRegion, I.c ⬝ᵥ x ≤ v)
    (hv : I.c ⬝ᵥ xStar = v) : I.rootLPVal = v := by
  refine I.lpOptVal_eq_of_mem_of_forall_le (by simpa using hxStar) ?_ hv
  exact fun x hx ↦ hle x (by simpa using hx)

/-- When `I.cutRegion 𝒞` is bounded, `I.mipRegion` is nonempty, and every cut in `𝒞` is valid,
the mixed-integer optimum is bounded above by `I.lpOptVal 𝒞`. -/
theorem mipOptVal_le_lpOptVal {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hMIP : I.mipRegion.Nonempty)
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) :
    I.mipOptVal ≤ I.lpOptVal 𝒞 :=
  csSup_le_csSup (bddAbove_dotProduct_image_of_isBounded I.c hBdd) (hMIP.image _)
    (Set.image_mono (I.mipRegion_subset_cutRegion hValid))

end MILPInstance

/-- Euclidean $\ell_2$ norm $\|\mathbf{v}\|_2$ on `Fin n → ℝ`. -/
noncomputable def eucNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

lemma eucNorm_def {n : ℕ} (v : Fin n → ℝ) :
    eucNorm v = ‖WithLp.toLp 2 v‖ :=
  rfl

theorem eucNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ eucNorm v :=
  norm_nonneg _

@[simp]
theorem eucNorm_eq_zero_iff {n : ℕ} {v : Fin n → ℝ} :
    eucNorm v = 0 ↔ v = 0 := by
  rw [eucNorm_def, norm_eq_zero]
  exact WithLp.toLp_eq_zero 2

/-- Explicit sum-of-squares formula $\|\mathbf{v}\|_2 = \sqrt{\sum_i v_i^2}$ for `eucNorm`. -/
theorem eucNorm_eq_sqrt_sum {n : ℕ} (v : Fin n → ℝ) :
    eucNorm v = Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
  rw [eucNorm_def, PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

namespace LinearCut

variable {n : ℕ}

/-- Efficacy proxy score $\phi_{\mathrm{eff}}(\boldsymbol{\alpha}, \beta) =
(\boldsymbol{\alpha}^\top \mathbf{x}_{\mathrm{LP}} - \beta) / \|\boldsymbol{\alpha}\|_2$. -/
noncomputable def efficacy (cut : LinearCut n) (xLP : Fin n → ℝ) : ℝ :=
  (cut.α ⬝ᵥ xLP - cut.β) / eucNorm cut.α

lemma efficacy_def (cut : LinearCut n) (xLP : Fin n → ℝ) :
    cut.efficacy xLP = (cut.α ⬝ᵥ xLP - cut.β) / eucNorm cut.α :=
  rfl

/-- Objective parallelism proxy score $\phi_{\mathrm{par}}(\boldsymbol{\alpha}) =
|\langle \boldsymbol{\alpha}, \mathbf{c} \rangle| /
(\|\boldsymbol{\alpha}\|_2 \|\mathbf{c}\|_2)$. -/
noncomputable def parallelism (cut : LinearCut n) (c : Fin n → ℝ) : ℝ :=
  |cut.α ⬝ᵥ c| / (eucNorm cut.α * eucNorm c)

lemma parallelism_def (cut : LinearCut n) (c : Fin n → ℝ) :
    cut.parallelism c = |cut.α ⬝ᵥ c| / (eucNorm cut.α * eucNorm c) :=
  rfl

/-- Convex-combination proxy score $\lambda \phi_{\mathrm{eff}} + (1 - \lambda)
\phi_{\mathrm{par}}$. -/
noncomputable def proxyScore (lam : ℝ) (cut : LinearCut n) (xLP c : Fin n → ℝ) : ℝ :=
  lam * cut.efficacy xLP + (1 - lam) * cut.parallelism c

lemma proxyScore_def (lam : ℝ) (cut : LinearCut n) (xLP c : Fin n → ℝ) :
    cut.proxyScore lam xLP c = lam * cut.efficacy xLP + (1 - lam) * cut.parallelism c :=
  rfl

/-- Perturbing only the right-hand side $\beta$ leaves objective parallelism unchanged. -/
theorem parallelism_shift_rhs (α : Fin n → ℝ) (β δ : ℝ) (c : Fin n → ℝ) :
    (⟨α, β⟩ : LinearCut n).parallelism c = (⟨α, β + δ⟩ : LinearCut n).parallelism c :=
  rfl

/-- Shifting the right-hand side by $\delta$ changes efficacy by
$|\delta| / \|\boldsymbol{\alpha}\|_2$. -/
theorem abs_efficacy_sub_shift_rhs (α : Fin n → ℝ) (β δ : ℝ) (xLP : Fin n → ℝ) :
    |(⟨α, β⟩ : LinearCut n).efficacy xLP - (⟨α, β + δ⟩ : LinearCut n).efficacy xLP| =
      |δ| / eucNorm α := by
  simp only [efficacy_def]
  have hsub : (α ⬝ᵥ xLP - β) / eucNorm α - (α ⬝ᵥ xLP - (β + δ)) / eucNorm α = δ / eucNorm α := by
    ring
  rw [hsub, abs_div, abs_of_nonneg (eucNorm_nonneg α)]

/-- Shifting the right-hand side by $\delta$ changes `proxyScore lam` by
$|\lambda| |\delta| / \|\boldsymbol{\alpha}\|_2$. -/
theorem abs_proxyScore_sub_shift_rhs (lam : ℝ) (α : Fin n → ℝ) (β δ : ℝ) (xLP c : Fin n → ℝ) :
    |(⟨α, β⟩ : LinearCut n).proxyScore lam xLP c -
      (⟨α, β + δ⟩ : LinearCut n).proxyScore lam xLP c| =
      |lam| * |δ| / eucNorm α := by
  simp only [proxyScore_def, parallelism_shift_rhs α β δ c]
  have hsub : lam * (⟨α, β⟩ : LinearCut n).efficacy xLP +
        (1 - lam) * (⟨α, β + δ⟩ : LinearCut n).parallelism c -
      (lam * (⟨α, β + δ⟩ : LinearCut n).efficacy xLP +
        (1 - lam) * (⟨α, β + δ⟩ : LinearCut n).parallelism c) =
      lam * ((⟨α, β⟩ : LinearCut n).efficacy xLP - (⟨α, β + δ⟩ : LinearCut n).efficacy xLP) := by
    ring
  rw [hsub, abs_mul, abs_efficacy_sub_shift_rhs, mul_div_assoc]

end LinearCut

/-- `S` is a top-$k$ subset of `pool` under `score` if $|S| = k$, $S \subseteq \mathrm{pool}$, and
every element of `S` scores at least as high as every element outside `S`. -/
def IsTopKSubset {α : Type*} [DecidableEq α] (pool : Finset α) (k : ℕ) (score : α → ℝ)
    (S : Finset α) : Prop :=
  S ⊆ pool ∧ S.card = k ∧ ∀ a ∈ S, ∀ b ∈ pool \ S, score b ≤ score a

lemma isTopKSubset_def {α : Type*} [DecidableEq α] (pool : Finset α) (k : ℕ) (score : α → ℝ)
    (S : Finset α) :
    IsTopKSubset pool k score S =
      (S ⊆ pool ∧ S.card = k ∧ ∀ a ∈ S, ∀ b ∈ pool \ S, score b ≤ score a) :=
  rfl

/-- `S` is the unique strict top-$k$ subset of `pool` under `score` if $|S| = k$,
$S \subseteq \mathrm{pool}$, and every element of `S` scores strictly higher than every element of
`pool \ S`. -/
def IsUniqueTopKSubset {α : Type*} [DecidableEq α] (pool : Finset α) (k : ℕ) (score : α → ℝ)
    (S : Finset α) : Prop :=
  S ⊆ pool ∧ S.card = k ∧ ∀ a ∈ S, ∀ b ∈ pool \ S, score b < score a

lemma isUniqueTopKSubset_def {α : Type*} [DecidableEq α] (pool : Finset α) (k : ℕ)
    (score : α → ℝ) (S : Finset α) :
    IsUniqueTopKSubset pool k score S =
      (S ⊆ pool ∧ S.card = k ∧ ∀ a ∈ S, ∀ b ∈ pool \ S, score b < score a) :=
  rfl

theorem IsUniqueTopKSubset.isTopKSubset {α : Type*} [DecidableEq α] {pool : Finset α} {k : ℕ}
    {score : α → ℝ} {S : Finset α} (hS : IsUniqueTopKSubset pool k score S) :
    IsTopKSubset pool k score S :=
  ⟨hS.1, hS.2.1, fun a ha b hb ↦ (hS.2.2 a ha b hb).le⟩

/-- Any top-$k$ subset `T` of `pool` coincides with the strict top-$k$ subset `S` whenever one
exists. -/
theorem eq_of_isTopKSubset_of_isUniqueTopKSubset {α : Type*} [DecidableEq α] {pool : Finset α}
    {k : ℕ} {score : α → ℝ} {S T : Finset α}
    (hS : IsUniqueTopKSubset pool k score S) (hT : IsTopKSubset pool k score T) :
    T = S := by
  by_contra hne
  have hnotTS : ¬ T ⊆ S := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hS.2.1, hT.2.1]))
  have hnotST : ¬ S ⊆ T := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hT.2.1, hS.2.1])).symm
  obtain ⟨b, hbT, hbNotS⟩ := Finset.not_subset.mp hnotTS
  obtain ⟨a, haS, haNotT⟩ := Finset.not_subset.mp hnotST
  have hlt : score b < score a := hS.2.2 a haS b (Finset.mem_sdiff.mpr ⟨hT.1 hbT, hbNotS⟩)
  have hle : score a ≤ score b := hT.2.2 b hbT a (Finset.mem_sdiff.mpr ⟨hS.1 haS, haNotT⟩)
  exact lt_irrefl _ (hlt.trans_le hle)

/-! ### 3. Branch-and-Bound Nodes, LP Improvements, Score-Based Policies, and Strong Branching -/

/-- Predicate asserting that a real scalar `r` belongs to the image of `ℤ` in `ℝ`. -/
def IsIntVal (r : ℝ) : Prop :=
  ∃ z : ℤ, (z : ℝ) = r

lemma isIntVal_def (r : ℝ) :
    IsIntVal r = (∃ z : ℤ, (z : ℝ) = r) :=
  rfl

@[grind =]
lemma isIntVal_iff {r : ℝ} :
    IsIntVal r ↔ ∃ z : ℤ, (z : ℝ) = r :=
  Iff.rfl

@[simp]
lemma isIntVal_intCast (z : ℤ) : IsIntVal (z : ℝ) := ⟨z, rfl⟩

@[simp]
lemma isIntVal_natCast (k : ℕ) : IsIntVal (k : ℝ) := ⟨k, by simp⟩

@[simp]
lemma isIntVal_zero : IsIntVal 0 := ⟨0, by simp⟩

@[simp]
lemma isIntVal_one : IsIntVal 1 := ⟨1, by simp⟩

theorem not_isIntVal_of_mem_Ioo {r : ℝ} {z : ℤ} (h : (z : ℝ) < r ∧ r < (z : ℝ) + 1) :
    ¬ IsIntVal r := by
  rintro ⟨w, rfl⟩
  have h1 : z < w := by exact_mod_cast h.1
  have h2 : w < z + 1 := by exact_mod_cast h.2
  omega

theorem not_isIntVal_of_mem_Ioo_zero_one {r : ℝ} (h : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsIntVal r :=
  not_isIntVal_of_mem_Ioo (z := 0) (by simpa using h)

theorem floor_eq_zero_of_mem_Icc_of_not_isIntVal {r : ℝ} (hIcc : r ∈ Set.Icc (0 : ℝ) 1)
    (hni : ¬ IsIntVal r) : ⌊r⌋ = 0 := by
  have hne1 : r ≠ 1 := fun h1 ↦ hni (h1 ▸ isIntVal_one)
  have hlt1 : r < 1 := lt_of_le_of_ne hIcc.2 hne1
  have h0 : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hIcc.1
  have h1 : ⌊r⌋ < 1 := Int.floor_lt.mpr (by norm_num; exact hlt1)
  omega

theorem mem_mixedIntPoints_iff_forall_isIntVal {ι : Type*} {S : Set ι} {x : ι → ℝ} :
    x ∈ mixedIntPoints S ↔ ∀ j ∈ S, IsIntVal (x j) :=
  Iff.rfl

/-- A node in a branch-and-bound tree on `n` variables, represented by the chronological list of
variable-bound branching decisions `(j, dir, k)` from the root, where `dir = false` imposes
$x_j \le k$ and `dir = true` imposes $x_j \ge k + 1$. -/
@[ext]
structure BBNode (n : ℕ) where
  /-- Sequence of branching decisions `(j, dir, k)` applied along the path from the root. -/
  history : List (Fin n × Bool × ℤ)

/-- Decidable equality on `BBNode n` inherited from `history`. -/
instance instDecidableEqBBNode {n : ℕ} : DecidableEq (BBNode n) :=
  fun N₁ N₂ ↦ decidable_of_iff (N₁.history = N₂.history) BBNode.ext_iff.symm

namespace BBNode

variable {m n : ℕ}

/-- Root B&B node with no branching constraints. -/
def root : BBNode n := ⟨[]⟩

lemma root_def : (root : BBNode n) = ⟨[]⟩ := rfl

@[simp]
lemma root_history : (root : BBNode n).history = [] := rfl

/-- Depth of a B&B node, equal to the number of branchings from the root. -/
def depth (N : BBNode n) : ℕ := N.history.length

lemma depth_def (N : BBNode n) : N.depth = N.history.length := rfl

@[simp]
lemma depth_root : (root : BBNode n).depth = 0 := rfl

/-- Child of `N` along direction `dir` on coordinate `j` with split threshold `k`. -/
def child (N : BBNode n) (j : Fin n) (dir : Bool) (k : ℤ) : BBNode n :=
  ⟨N.history ++ [(j, dir, k)]⟩

/-- Left (`0`-branch) child $N^{(0)}$ imposing $x_j \le k$. -/
def child0 (N : BBNode n) (j : Fin n) (k : ℤ) : BBNode n :=
  N.child j false k

/-- Right (`1`-branch) child $N^{(1)}$ imposing $x_j \ge k + 1$. -/
def child1 (N : BBNode n) (j : Fin n) (k : ℤ) : BBNode n :=
  N.child j true k

lemma child0_def (N : BBNode n) (j : Fin n) (k : ℤ) : N.child0 j k = N.child j false k := rfl

lemma child1_def (N : BBNode n) (j : Fin n) (k : ℤ) : N.child1 j k = N.child j true k := rfl

@[simp]
lemma child_history (N : BBNode n) (j : Fin n) (dir : Bool) (k : ℤ) :
    (N.child j dir k).history = N.history ++ [(j, dir, k)] := rfl

@[simp]
lemma child0_history (N : BBNode n) (j : Fin n) (k : ℤ) :
    (N.child0 j k).history = N.history ++ [(j, false, k)] := rfl

@[simp]
lemma child1_history (N : BBNode n) (j : Fin n) (k : ℤ) :
    (N.child1 j k).history = N.history ++ [(j, true, k)] := rfl

@[simp]
lemma depth_child (N : BBNode n) (j : Fin n) (dir : Bool) (k : ℤ) :
    (N.child j dir k).depth = N.depth + 1 := by
  simp [depth]

@[simp]
lemma depth_child0 (N : BBNode n) (j : Fin n) (k : ℤ) :
    (N.child0 j k).depth = N.depth + 1 :=
  N.depth_child j false k

@[simp]
lemma depth_child1 (N : BBNode n) (j : Fin n) (k : ℤ) :
    (N.child1 j k).depth = N.depth + 1 :=
  N.depth_child j true k

theorem ne_of_depth_ne {N₁ N₂ : BBNode n} (h : N₁.depth ≠ N₂.depth) : N₁ ≠ N₂ :=
  fun heq ↦ h (heq ▸ rfl)

theorem child0_ne_child1 (N : BBNode n) (j₁ j₂ : Fin n) (k₁ k₂ : ℤ) :
    N.child0 j₁ k₁ ≠ N.child1 j₂ k₂ := by
  intro h
  have hhist := congr_arg BBNode.history h
  simp only [child0_history, child1_history, List.append_cancel_left_eq, List.cons.injEq,
    Prod.mk.injEq, Bool.false_eq_true, false_and, and_false] at hhist

theorem child_inj {N₁ N₂ : BBNode n} {j₁ j₂ : Fin n} {d₁ d₂ : Bool} {k₁ k₂ : ℤ} :
    N₁.child j₁ d₁ k₁ = N₂.child j₂ d₂ k₂ ↔
      N₁ = N₂ ∧ j₁ = j₂ ∧ d₁ = d₂ ∧ k₁ = k₂ := by
  constructor
  · intro h
    have hhist := congr_arg BBNode.history h
    obtain ⟨hN, hlast⟩ := List.append_inj' hhist (by simp)
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hlast
    exact ⟨BBNode.ext hN, hlast.1, hlast.2.1, hlast.2.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Finite set of variable indices branched on along `N.history`. -/
def fixedVars (N : BBNode n) : Finset (Fin n) :=
  (N.history.map Prod.fst).toFinset

@[simp]
lemma fixedVars_root : (root : BBNode n).fixedVars = ∅ := rfl

@[simp]
lemma mem_fixedVars_iff {N : BBNode n} {j : Fin n} :
    j ∈ N.fixedVars ↔ ∃ dir k, (j, dir, k) ∈ N.history := by
  simp [fixedVars]

@[simp]
lemma fixedVars_child (N : BBNode n) (j : Fin n) (dir : Bool) (k : ℤ) :
    (N.child j dir k).fixedVars = insert j N.fixedVars := by
  ext i
  simp only [mem_fixedVars_iff, child_history, List.mem_append, List.mem_singleton,
    Prod.mk.injEq, Finset.mem_insert]
  constructor
  · rintro ⟨d, m, h | ⟨rfl, rfl, rfl⟩⟩
    · exact Or.inr ⟨d, m, h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨d, m, h⟩)
    · exact ⟨dir, k, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨d, m, Or.inl h⟩

@[simp]
lemma fixedVars_child0 (N : BBNode n) (j : Fin n) (k : ℤ) :
    (N.child0 j k).fixedVars = insert j N.fixedVars :=
  N.fixedVars_child j false k

@[simp]
lemma fixedVars_child1 (N : BBNode n) (j : Fin n) (k : ℤ) :
    (N.child1 j k).fixedVars = insert j N.fixedVars :=
  N.fixedVars_child j true k

theorem card_fixedVars_le_depth (N : BBNode n) : N.fixedVars.card ≤ N.depth := by
  simpa [fixedVars, depth] using List.toFinset_card_le (N.history.map Prod.fst)

theorem card_fixedVars_eq_depth_of_nodup {N : BBNode n}
    (hnd : (N.history.map Prod.fst).Nodup) : N.fixedVars.card = N.depth := by
  rw [fixedVars, List.toFinset_card_of_nodup hnd, List.length_map, depth]

/-- Single branching constraint half-space associated with `(j, dir, k)`. -/
def stepConstraint (step : Fin n × Bool × ℤ) : Set (Fin n → ℝ) :=
  match step with
  | (j, false, k) => {x | x j ≤ (k : ℝ)}
  | (j, true, k) => {x | (k : ℝ) + 1 ≤ x j}

lemma stepConstraint_def (step : Fin n × Bool × ℤ) :
    stepConstraint step =
      match step with
      | (j, false, k) => {x | x j ≤ (k : ℝ)}
      | (j, true, k) => {x | (k : ℝ) + 1 ≤ x j} := rfl

@[simp]
lemma mem_stepConstraint_false (j : Fin n) (k : ℤ) (x : Fin n → ℝ) :
    x ∈ stepConstraint (j, false, k) ↔ x j ≤ (k : ℝ) := Iff.rfl

@[simp]
lemma mem_stepConstraint_true (j : Fin n) (k : ℤ) (x : Fin n → ℝ) :
    x ∈ stepConstraint (j, true, k) ↔ (k : ℝ) + 1 ≤ x j := Iff.rfl

/-- Intersection of all branching half-spaces recorded in `hist`. -/
def historyRegion (hist : List (Fin n × Bool × ℤ)) : Set (Fin n → ℝ) :=
  {x | ∀ step ∈ hist, x ∈ stepConstraint step}

lemma historyRegion_def (hist : List (Fin n × Bool × ℤ)) :
    historyRegion hist = {x | ∀ step ∈ hist, x ∈ stepConstraint step} := rfl

@[simp, grind =]
lemma mem_historyRegion_iff {hist : List (Fin n × Bool × ℤ)} {x : Fin n → ℝ} :
    x ∈ historyRegion hist ↔ ∀ step ∈ hist, x ∈ stepConstraint step := Iff.rfl

@[simp]
lemma historyRegion_nil : historyRegion ([] : List (Fin n × Bool × ℤ)) = Set.univ := by
  ext x; simp [historyRegion]

@[simp]
lemma historyRegion_append (h₁ h₂ : List (Fin n × Bool × ℤ)) :
    historyRegion (h₁ ++ h₂) = historyRegion h₁ ∩ historyRegion h₂ := by
  ext x
  simp only [historyRegion, List.mem_append, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩,
    fun ⟨h1, h2⟩ s hs ↦ hs.elim (h1 s) (h2 s)⟩

/-- Subproblem region cut out from an arbitrary base set `P` by `N.history`. -/
def rawRegion (P : Set (Fin n → ℝ)) (N : BBNode n) : Set (Fin n → ℝ) :=
  P ∩ historyRegion N.history

@[simp]
lemma rawRegion_root (P : Set (Fin n → ℝ)) :
    rawRegion P (root : BBNode n) = P := by
  simp [rawRegion]

lemma rawRegion_child0 (P : Set (Fin n → ℝ)) (N : BBNode n) (j : Fin n) (k : ℤ) :
    rawRegion P (N.child0 j k) = {x ∈ rawRegion P N | x j ≤ (k : ℝ)} := by
  ext x
  simp only [rawRegion, child0_history, historyRegion_append, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hxP, hxN, hxS⟩ ↦ ⟨⟨hxP, hxN⟩, ?_⟩, fun ⟨⟨hxP, hxN⟩, hxk⟩ ↦ ⟨hxP, hxN, ?_⟩⟩
  · exact hxS (j, false, k) (by simp)
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact hxk

lemma rawRegion_child1 (P : Set (Fin n → ℝ)) (N : BBNode n) (j : Fin n) (k : ℤ) :
    rawRegion P (N.child1 j k) = {x ∈ rawRegion P N | (k : ℝ) + 1 ≤ x j} := by
  ext x
  simp only [rawRegion, child1_history, historyRegion_append, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hxP, hxN, hxS⟩ ↦ ⟨⟨hxP, hxN⟩, ?_⟩, fun ⟨⟨hxP, hxN⟩, hxk⟩ ↦ ⟨hxP, hxN, ?_⟩⟩
  · exact hxS (j, true, k) (by simp)
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact hxk

/-- Node LP feasible region of `N` on instance `I` with root cut set `𝒞`. -/
def region (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) : Set (Fin n → ℝ) :=
  rawRegion (I.cutRegion 𝒞) N

lemma region_def (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    N.region I 𝒞 = I.cutRegion 𝒞 ∩ historyRegion N.history :=
  rfl

@[simp]
lemma region_root (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    (root : BBNode n).region I 𝒞 = I.cutRegion 𝒞 :=
  rawRegion_root (I.cutRegion 𝒞)

lemma region_child0 (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) (k : ℤ) :
    (N.child0 j k).region I 𝒞 = {x ∈ N.region I 𝒞 | x j ≤ (k : ℝ)} :=
  rawRegion_child0 (I.cutRegion 𝒞) N j k

lemma region_child1 (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) (k : ℤ) :
    (N.child1 j k).region I 𝒞 = {x ∈ N.region I 𝒞 | (k : ℝ) + 1 ≤ x j} :=
  rawRegion_child1 (I.cutRegion 𝒞) N j k

theorem region_subset_cutRegion (N : BBNode n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : N.region I 𝒞 ⊆ I.cutRegion 𝒞 :=
  Set.inter_subset_left

theorem region_subset_of_isPrefix {N₁ N₂ : BBNode n} (h : N₁.history <+: N₂.history)
    (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    N₂.region I 𝒞 ⊆ N₁.region I 𝒞 := by
  obtain ⟨tail, htail⟩ := h
  intro x hx
  refine ⟨hx.1, fun step hstep ↦ hx.2 step ?_⟩
  rw [← htail]
  exact List.mem_append_left tail hstep

theorem region_child_subset (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) (dir : Bool) (k : ℤ) :
    (N.child j dir k).region I 𝒞 ⊆ N.region I 𝒞 :=
  region_subset_of_isPrefix ⟨[(j, dir, k)], rfl⟩ I 𝒞

private lemma isClosed_historyRegion :
    ∀ hist : List (Fin n × Bool × ℤ), IsClosed (historyRegion hist)
  | [] => by simp
  | step :: rest => by
      have heq : historyRegion (step :: rest) = stepConstraint step ∩ historyRegion rest := by
        ext x
        simp only [historyRegion, List.mem_cons, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h step (Or.inl rfl), fun s hs ↦ h s (Or.inr hs)⟩,
          fun ⟨h0, hr⟩ s hs ↦ hs.elim (fun hEq ↦ hEq ▸ h0) (hr s)⟩
      rw [heq]
      refine IsClosed.inter ?_ (isClosed_historyRegion rest)
      rcases step with ⟨j, _ | _, k⟩
      · exact isClosed_le (continuous_apply j) continuous_const
      · exact isClosed_le continuous_const (continuous_apply j)

/-- Every B&B node region is closed. -/
theorem isClosed_region (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    IsClosed (N.region I 𝒞) :=
  (I.isClosed_cutRegion 𝒞).inter (isClosed_historyRegion N.history)

/-- Every B&B node region is convex. -/
theorem convex_region (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    Convex ℝ (N.region I 𝒞) := by
  refine (I.convex_cutRegion 𝒞).inter ?_
  intro x hx y hy a b ha hb hab step hstep
  have hxs := hx step hstep
  have hys := hy step hstep
  rcases step with ⟨j, _ | _, k⟩
  · simp only [stepConstraint, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hxs hys ⊢
    have h1 := mul_le_mul_of_nonneg_left hxs ha
    have h2 := mul_le_mul_of_nonneg_left hys hb
    linarith [show a * (k : ℝ) + b * (k : ℝ) = (k : ℝ) by linear_combination (k : ℝ) * hab]
  · simp only [stepConstraint, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hxs hys ⊢
    have h1 := mul_le_mul_of_nonneg_left hxs ha
    have h2 := mul_le_mul_of_nonneg_left hys hb
    linarith [show a * ((k : ℝ) + 1) + b * ((k : ℝ) + 1) = (k : ℝ) + 1 by
      linear_combination ((k : ℝ) + 1) * hab]

theorem isBounded_region (N : BBNode n) {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) :
    Bornology.IsBounded (N.region I 𝒞) :=
  hBdd.subset (N.region_subset_cutRegion I 𝒞)

theorem isCompact_region (N : BBNode n) {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) :
    IsCompact (N.region I 𝒞) :=
  isCompact_of_isClosed_of_isBounded_pi (N.isClosed_region I 𝒞) (N.isBounded_region hBdd)

/-- The two child subproblem regions `child0` and `child1` are always disjoint. -/
theorem disjoint_region_child0_child1 (N : BBNode n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (j : Fin n) (k : ℤ) :
    Disjoint ((N.child0 j k).region I 𝒞) ((N.child1 j k).region I 𝒞) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  rw [region_child0] at hx0
  rw [region_child1] at hx1
  linarith [hx0.2, hx1.2]

/-- Branching on any integer-constrained coordinate `j ∈ I.intVarSet` partitions the mixed-integer
points of `N.region I 𝒞` between `child0` and `child1`. -/
theorem region_child0_union_child1_inter_mixedIntPoints (N : BBNode n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) {j : Fin n} (hj : j ∈ I.intVarSet) (k : ℤ) :
    ((N.child0 j k).region I 𝒞 ∪ (N.child1 j k).region I 𝒞) ∩ mixedIntPoints I.intVarSet =
      N.region I 𝒞 ∩ mixedIntPoints I.intVarSet := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, region_child0, region_child1, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h, hxInt⟩ ↦ ⟨h.elim And.left And.left, hxInt⟩, fun ⟨hxN, hxInt⟩ ↦ ⟨?_, hxInt⟩⟩
  obtain ⟨z, hz⟩ := hxInt j hj
  rcases le_or_gt z k with hle | hgt
  · exact Or.inl ⟨hxN, by rw [← hz]; exact_mod_cast hle⟩
  · have hge : k + 1 ≤ z := by omega
    exact Or.inr ⟨hxN, by rw [← hz]; exact_mod_cast hge⟩

/-- Optimal LP value $z(N) \in \mathbb{R} \cup \{-\infty, +\infty\}$ of node $N$, equal to $-\infty$
(`⊥`) when `N.region I 𝒞` is empty. -/
noncomputable def lpVal (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) : EReal :=
  sSup ((fun x ↦ ((I.c ⬝ᵥ x : ℝ) : EReal)) '' N.region I 𝒞)

lemma lpVal_def (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    N.lpVal I 𝒞 = sSup ((fun x ↦ ((I.c ⬝ᵥ x : ℝ) : EReal)) '' N.region I 𝒞) :=
  rfl

/-- Unconditional characterization: `N.lpVal I 𝒞 = ⊥` if and only if `N` is LP-infeasible
(`N.region I 𝒞 = ∅`). -/
@[simp]
theorem lpVal_eq_bot_iff {N : BBNode n} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)} :
    N.lpVal I 𝒞 = ⊥ ↔ N.region I 𝒞 = ∅ := by
  rw [lpVal_def, sSup_eq_bot]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    EReal.coe_ne_bot, imp_false]
  exact Set.eq_empty_iff_forall_notMem.symm

theorem le_lpVal_of_mem_region {N : BBNode n} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {x : Fin n → ℝ} (hx : x ∈ N.region I 𝒞) :
    ((I.c ⬝ᵥ x : ℝ) : EReal) ≤ N.lpVal I 𝒞 :=
  le_sSup ⟨x, hx, rfl⟩

theorem lpVal_mono_of_isPrefix {N₁ N₂ : BBNode n} (h : N₁.history <+: N₂.history)
    (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    N₂.lpVal I 𝒞 ≤ N₁.lpVal I 𝒞 :=
  sSup_le_sSup (Set.image_mono (region_subset_of_isPrefix h I 𝒞))

/-- Set of optimal solutions to the node LP relaxation of `N`. -/
def lpOptSet (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    Set (Fin n → ℝ) :=
  {x ∈ N.region I 𝒞 | ∀ y ∈ N.region I 𝒞, I.c ⬝ᵥ y ≤ I.c ⬝ᵥ x}

lemma lpOptSet_def (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    N.lpOptSet I 𝒞 = {x ∈ N.region I 𝒞 | ∀ y ∈ N.region I 𝒞, I.c ⬝ᵥ y ≤ I.c ⬝ᵥ x} :=
  rfl

@[simp, grind =]
lemma mem_lpOptSet_iff {N : BBNode n} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {x : Fin n → ℝ} :
    x ∈ N.lpOptSet I 𝒞 ↔ x ∈ N.region I 𝒞 ∧ ∀ y ∈ N.region I 𝒞, I.c ⬝ᵥ y ≤ I.c ⬝ᵥ x :=
  Iff.rfl

theorem lpOptSet_subset_region (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    N.lpOptSet I 𝒞 ⊆ N.region I 𝒞 :=
  fun _ hx ↦ hx.1

/-- Whenever `xStar ∈ N.lpOptSet I 𝒞`, the extended-real LP value of `N` equals
`((I.c ⬝ᵥ xStar : ℝ) : EReal)`. -/
theorem lpVal_eq_coe_of_mem_lpOptSet {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {xStar : Fin n → ℝ} (hx : xStar ∈ N.lpOptSet I 𝒞) :
    N.lpVal I 𝒞 = ((I.c ⬝ᵥ xStar : ℝ) : EReal) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hx.2 y hy)
  · exact le_lpVal_of_mem_region hx.1

/-- Exact certification of `N.lpVal I 𝒞 = (v : EReal)` and `xStar ∈ N.lpOptSet I 𝒞` from a
feasible point `xStar` attaining an upper bound `v`. -/
theorem lpVal_eq_coe_of_mem_of_forall_le {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {xStar : Fin n → ℝ} {v : ℝ}
    (hxStar : xStar ∈ N.region I 𝒞) (hle : ∀ y ∈ N.region I 𝒞, I.c ⬝ᵥ y ≤ v)
    (hv : I.c ⬝ᵥ xStar = v) :
    N.lpVal I 𝒞 = (v : EReal) ∧ xStar ∈ N.lpOptSet I 𝒞 := by
  have hmem : xStar ∈ N.lpOptSet I 𝒞 := ⟨hxStar, fun y hy ↦ hv ▸ hle y hy⟩
  exact ⟨hv ▸ lpVal_eq_coe_of_mem_lpOptSet hmem, hmem⟩

/-- Uniqueness of the node LP optimizer when `I.c ⬝ᵥ y < v` for all `y ∈ N.region I 𝒞` with
`y ≠ xStar`. -/
theorem lpOptSet_eq_singleton_of_strict_max {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {xStar : Fin n → ℝ} {v : ℝ}
    (hxStar : xStar ∈ N.region I 𝒞) (hv : I.c ⬝ᵥ xStar = v)
    (hstrict : ∀ y ∈ N.region I 𝒞, y ≠ xStar → I.c ⬝ᵥ y < v) :
    N.lpOptSet I 𝒞 = {xStar} := by
  ext y
  simp only [mem_lpOptSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hy, hmax⟩ ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hne
    exact lt_irrefl _ ((hstrict y hy hne).trans_le (hv ▸ hmax xStar hxStar))
  · subst hy
    exact ⟨hxStar, fun z hz ↦ by
      by_cases hzx : z = y
      · subst hzx; exact le_rfl
      · exact (hstrict z hz hzx).le.trans hv.symm.le⟩

/-- When `I.cutRegion 𝒞` is bounded and `N.region I 𝒞` is nonempty, the node LP relaxation attains
its maximum (`(N.lpOptSet I 𝒞).Nonempty`). -/
theorem nonempty_lpOptSet_of_isBounded {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hne : (N.region I 𝒞).Nonempty) :
    (N.lpOptSet I 𝒞).Nonempty := by
  obtain ⟨xStar, hxStar, hmax⟩ :=
    (N.isCompact_region hBdd).exists_isMaxOn hne (continuous_dotProduct_const I.c).continuousOn
  exact ⟨xStar, hxStar, fun y hy ↦ isMaxOn_iff.mp hmax y hy⟩

/-- When `I.cutRegion 𝒞` is bounded and nonempty, `(BBNode.root).lpVal I 𝒞` agrees with the real
root LP value `I.lpOptVal 𝒞`. -/
theorem lpVal_root_eq_coe_lpOptVal {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hne : (I.cutRegion 𝒞).Nonempty) :
    (root : BBNode n).lpVal I 𝒞 = ((I.lpOptVal 𝒞 : ℝ) : EReal) := by
  obtain ⟨xStar, hxStar⟩ :=
    nonempty_lpOptSet_of_isBounded (N := root) hBdd (by simpa using hne)
  rw [lpVal_eq_coe_of_mem_lpOptSet hxStar]
  congr 1
  exact (I.lpOptVal_eq_of_mem_of_forall_le (by simpa using hxStar.1)
    (fun y hy ↦ hxStar.2 y (by simpa using hy)) rfl).symm

/-- Predicate asserting that `N` admits an optimal LP solution that is mixed-integer feasible. -/
def hasIntegralLPOpt (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) : Prop :=
  ∃ x ∈ N.lpOptSet I 𝒞, x ∈ mixedIntPoints I.intVarSet

lemma hasIntegralLPOpt_def (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    N.hasIntegralLPOpt I 𝒞 = (∃ x ∈ N.lpOptSet I 𝒞, x ∈ mixedIntPoints I.intVarSet) :=
  rfl

theorem hasIntegralLPOpt_nonempty_region {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hInt : N.hasIntegralLPOpt I 𝒞) :
    (N.region I 𝒞).Nonempty := by
  obtain ⟨x, hx, _⟩ := hInt
  exact ⟨x, hx.1⟩

/-- Any integral LP optimum at `N` certifies `I.mipRegion.Nonempty` and bounds `N.lpVal I 𝒞` by
`I.mipOptVal` when `I.cutRegion 𝒞` is bounded and `𝒞` consists of valid cuts. -/
theorem lpVal_le_mipOptVal_of_hasIntegralLPOpt {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) (hInt : N.hasIntegralLPOpt I 𝒞) :
    I.mipRegion.Nonempty ∧ N.lpVal I 𝒞 ≤ ((I.mipOptVal : ℝ) : EReal) := by
  obtain ⟨xStar, hxOpt, hxInt⟩ := hInt
  have hxMIP : xStar ∈ I.mipRegion :=
    ⟨(I.cutRegion_subset_lpRegion 𝒞) ((N.region_subset_cutRegion I 𝒞) hxOpt.1), hxInt⟩
  have hBddMIP : BddAbove ((fun x ↦ I.c ⬝ᵥ x) '' I.mipRegion) :=
    bddAbove_dotProduct_image_of_isBounded I.c (hBdd.subset (I.mipRegion_subset_cutRegion hValid))
  refine ⟨⟨xStar, hxMIP⟩, ?_⟩
  rw [lpVal_eq_coe_of_mem_lpOptSet hxOpt, EReal.coe_le_coe_iff]
  exact I.le_mipOptVal_of_mem_mipRegion hBddMIP hxMIP

/-- Candidate branching variable set $\mathcal{A}(N)$: integer-constrained variable indices `j`
that take a non-integral value in at least one optimal LP solution at `N`. -/
noncomputable def candidateVars (N : BBNode n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ j ∈ I.intVarSet ∧ ∃ x ∈ N.lpOptSet I 𝒞, ¬ IsIntVal (x j))
    (Classical.decPred _) Finset.univ

lemma candidateVars_def (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    N.candidateVars I 𝒞 =
      @Finset.filter (Fin n) (fun j ↦ j ∈ I.intVarSet ∧ ∃ x ∈ N.lpOptSet I 𝒞, ¬ IsIntVal (x j))
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
lemma mem_candidateVars_iff {N : BBNode n} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {j : Fin n} :
    j ∈ N.candidateVars I 𝒞 ↔ j ∈ I.intVarSet ∧ ∃ x ∈ N.lpOptSet I 𝒞, ¬ IsIntVal (x j) := by
  simp [candidateVars]

/-- When `N` has a unique LP optimum `xStar`, `j ∈ N.candidateVars I 𝒞` iff `j ∈ I.intVarSet` and
`xStar j` is fractional. -/
theorem mem_candidateVars_iff_of_unique {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {xStar : Fin n → ℝ} (huniq : N.lpOptSet I 𝒞 = {xStar})
    {j : Fin n} :
    j ∈ N.candidateVars I 𝒞 ↔ j ∈ I.intVarSet ∧ ¬ IsIntVal (xStar j) := by
  simp [huniq]

/-- Any bounded, feasible node without an integral LP optimum has at least one candidate branching
variable. -/
theorem nonempty_candidateVars {N : BBNode n} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hne : (N.region I 𝒞).Nonempty)
    (hNotInt : ¬ N.hasIntegralLPOpt I 𝒞) :
    (N.candidateVars I 𝒞).Nonempty := by
  obtain ⟨xStar, hxStar⟩ := nonempty_lpOptSet_of_isBounded hBdd hne
  have hnotMIP : xStar ∉ mixedIntPoints I.intVarSet := fun hxInt ↦ hNotInt ⟨xStar, hxStar, hxInt⟩
  rw [mem_mixedIntPoints_iff_forall_isIntVal] at hnotMIP
  push Not at hnotMIP
  obtain ⟨j, hjInt, hjFrac⟩ := hnotMIP
  exact ⟨j, mem_candidateVars_iff.mpr ⟨hjInt, xStar, hxStar, hjFrac⟩⟩

/-- On a unit-interval coordinate where a `0`-split decision `(j, dir, 0)` already appears in
`N.history`, coordinate `j` is forced to `0` or `1` across `N.region I 𝒞` and hence cannot belong
to `N.candidateVars I 𝒞`. -/
theorem notMem_candidateVars_of_zero_split_mem_history {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {j : Fin n} {dir : Bool}
    (hunit : ∀ x ∈ I.cutRegion 𝒞, 0 ≤ x j ∧ x j ≤ 1)
    (hmem : (j, dir, (0 : ℤ)) ∈ N.history) :
    j ∉ N.candidateVars I 𝒞 := by
  rw [mem_candidateVars_iff]
  rintro ⟨_, x, hxOpt, hni⟩
  have hxCut : x ∈ I.cutRegion 𝒞 := N.region_subset_cutRegion I 𝒞 hxOpt.1
  obtain ⟨h0, h1⟩ := hunit x hxCut
  have hstep := hxOpt.1.2 (j, dir, 0) hmem
  cases dir with
  | false =>
    simp only [stepConstraint, Int.cast_zero, Set.mem_ofPred_eq] at hstep
    have hxj : x j = 0 := le_antisymm hstep h0
    exact hni (hxj ▸ isIntVal_zero)
  | true =>
    simp only [stepConstraint, Int.cast_zero, zero_add, Set.mem_ofPred_eq] at hstep
    have hxj : x j = 1 := le_antisymm h1 hstep
    exact hni (hxj ▸ isIntVal_one)

/-- Canonical split threshold $\lfloor x_j^* \rfloor$ for branching on variable `j` at node `N`. -/
noncomputable def splitBound (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) : ℤ :=
  @dite _ (∃ x ∈ N.lpOptSet I 𝒞, ¬ IsIntVal (x j)) (Classical.propDecidable _)
    (fun h ↦ ⌊(Classical.choose h) j⌋) (fun _ ↦ 0)

lemma exists_lpOptSet_not_isIntVal_and_splitBound_eq {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {j : Fin n} (hj : j ∈ N.candidateVars I 𝒞) :
    ∃ x ∈ N.lpOptSet I 𝒞, ¬ IsIntVal (x j) ∧ N.splitBound I 𝒞 j = ⌊x j⌋ := by
  obtain ⟨_, hex⟩ := mem_candidateVars_iff.mp hj
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
  rw [splitBound, dite_eq_left hex]

/-- Whenever `0 ≤ x j ≤ 1` on `I.cutRegion 𝒞`, the canonical split threshold `N.splitBound I 𝒞 j`
is `0` (so branching imposes $x_j \le 0$ vs. $x_j \ge 1$). -/
theorem splitBound_eq_zero_of_unitInterval (N : BBNode n) {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {j : Fin n}
    (hunit : ∀ x ∈ I.cutRegion 𝒞, 0 ≤ x j ∧ x j ≤ 1) :
    N.splitBound I 𝒞 j = 0 := by
  by_cases h : ∃ x ∈ N.lpOptSet I 𝒞, ¬ IsIntVal (x j)
  · rw [splitBound, dite_eq_left h]
    obtain ⟨hxOpt, hni⟩ := Classical.choose_spec h
    have hxCut := N.region_subset_cutRegion I 𝒞 hxOpt.1
    exact floor_eq_zero_of_mem_Icc_of_not_isIntVal (hunit _ hxCut) hni
  · rw [splitBound, dite_eq_right h]

theorem splitBound_eq_zero_of_isZeroOneMILP (N : BBNode n) {I : MILPInstance m n}
    (hZO : I.IsZeroOneMILP) (𝒞 : Finset (LinearCut n)) {j : Fin n} (hj : j ∈ I.intVarSet) :
    N.splitBound I 𝒞 j = 0 :=
  N.splitBound_eq_zero_of_unitInterval fun x hx ↦
    hZO x (I.cutRegion_subset_lpRegion 𝒞 hx) j hj

/-- LP value $z^{(0)}(N, j) = z(N^{(0)})$ of the left child branching on `j`. -/
noncomputable def childLPVal0 (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) : EReal :=
  (N.child0 j (N.splitBound I 𝒞 j)).lpVal I 𝒞

lemma childLPVal0_def (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) : N.childLPVal0 I 𝒞 j = (N.child0 j (N.splitBound I 𝒞 j)).lpVal I 𝒞 := rfl

/-- LP value $z^{(1)}(N, j) = z(N^{(1)})$ of the right child branching on `j`. -/
noncomputable def childLPVal1 (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) : EReal :=
  (N.child1 j (N.splitBound I 𝒞 j)).lpVal I 𝒞

lemma childLPVal1_def (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) : N.childLPVal1 I 𝒞 j = (N.child1 j (N.splitBound I 𝒞 j)).lpVal I 𝒞 := rfl

/-- Left LP bound improvement $\Delta^{(0)}(N, j) = z(N) - z^{(0)}(N, j)$. -/
noncomputable def lpImprovement0 (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) : EReal :=
  N.lpVal I 𝒞 - N.childLPVal0 I 𝒞 j

/-- Right LP bound improvement $\Delta^{(1)}(N, j) = z(N) - z^{(1)}(N, j)$. -/
noncomputable def lpImprovement1 (N : BBNode n) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (j : Fin n) : EReal :=
  N.lpVal I 𝒞 - N.childLPVal1 I 𝒞 j

theorem lpImprovement0_eq_top_of_infeasible {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {j : Fin n} {z : ℝ} (hz : N.lpVal I 𝒞 = (z : EReal))
    (hinf : (N.child0 j (N.splitBound I 𝒞 j)).region I 𝒞 = ∅) :
    N.lpImprovement0 I 𝒞 j = ⊤ := by
  rw [lpImprovement0, hz, childLPVal0, lpVal_eq_bot_iff.mpr hinf, EReal.coe_sub_bot]

theorem lpImprovement1_eq_top_of_infeasible {N : BBNode n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {j : Fin n} {z : ℝ} (hz : N.lpVal I 𝒞 = (z : EReal))
    (hinf : (N.child1 j (N.splitBound I 𝒞 j)).region I 𝒞 = ∅) :
    N.lpImprovement1 I 𝒞 j = ⊤ := by
  rw [lpImprovement1, hz, childLPVal1, lpVal_eq_bot_iff.mpr hinf, EReal.coe_sub_bot]

theorem lpImprovement0_eq_coe {N : BBNode n} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {j : Fin n} {z z₀ : ℝ} (hz : N.lpVal I 𝒞 = (z : EReal))
    (hz₀ : N.childLPVal0 I 𝒞 j = (z₀ : EReal)) :
    N.lpImprovement0 I 𝒞 j = ((z - z₀ : ℝ) : EReal) := by
  rw [lpImprovement0, hz, hz₀, ← EReal.coe_sub]

theorem lpImprovement1_eq_coe {N : BBNode n} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {j : Fin n} {z z₁ : ℝ} (hz : N.lpVal I 𝒞 = (z : EReal))
    (hz₁ : N.childLPVal1 I 𝒞 j = (z₁ : EReal)) :
    N.lpImprovement1 I 𝒞 j = ((z - z₁ : ℝ) : EReal) := by
  rw [lpImprovement1, hz, hz₁, ← EReal.coe_sub]

end BBNode

/-- A tie-breaking rule on a type `α` maps every nonempty finite set `S : Finset α` to an element
of `α`. -/
abbrev TieBreaker (α : Type*) := (S : Finset α) → S.Nonempty → α

/-- Validity of a tie-breaking rule `τ`: `τ S hS ∈ S` for every nonempty finite set `S`. -/
def IsValidTieBreaker {α : Type*} (τ : TieBreaker α) : Prop :=
  ∀ (S : Finset α) (hS : S.Nonempty), τ S hS ∈ S

/-- Standard smallest-index tie-breaking rule on `Fin n`. -/
def minIndexTieBreaker {n : ℕ} : TieBreaker (Fin n) :=
  fun S hS ↦ S.min' hS

theorem isValidTieBreaker_minIndexTieBreaker {n : ℕ} :
    IsValidTieBreaker (minIndexTieBreaker (n := n)) :=
  fun S hS ↦ Finset.min'_mem S hS

/-- Subset $\arg\max_{a \in S} f(a)$ of maximizers of `f` over a finite set `S`. -/
def argmaxFinset {α β : Type*} [LinearOrder β] (S : Finset α) (f : α → β) : Finset α :=
  S.filter fun a ↦ ∀ b ∈ S, f b ≤ f a

@[simp, grind =]
lemma mem_argmaxFinset_iff {α β : Type*} [LinearOrder β] {S : Finset α} {f : α → β} {a : α} :
    a ∈ argmaxFinset S f ↔ a ∈ S ∧ ∀ b ∈ S, f b ≤ f a :=
  Finset.mem_filter

theorem argmaxFinset_subset {α β : Type*} [LinearOrder β] (S : Finset α) (f : α → β) :
    argmaxFinset S f ⊆ S :=
  Finset.filter_subset _ S

theorem nonempty_argmaxFinset {α β : Type*} [LinearOrder β] {S : Finset α}
    (hS : S.Nonempty) (f : α → β) : (argmaxFinset S f).Nonempty := by
  obtain ⟨a, haS, hmax⟩ := S.exists_max_image f hS
  exact ⟨a, mem_argmaxFinset_iff.mpr ⟨haS, hmax⟩⟩

@[simp]
theorem argmaxFinset_coe_ereal {α : Type*} (S : Finset α) (f : α → ℝ) :
    argmaxFinset S (fun a ↦ ((f a : ℝ) : EReal)) = argmaxFinset S f := by
  ext a; simp [mem_argmaxFinset_iff]

/-- A branching variable selection policy maps a B&B node `N` to a selected variable index (or
`none` when no candidate exists). -/
abbrev BranchingPolicy (n : ℕ) := BBNode n → Option (Fin n)

/-- A branching policy `π` is valid for `(I, 𝒞)` if at every node `N` with nonempty candidate set
`N.candidateVars I 𝒞`, `π N` selects a variable in `N.candidateVars I 𝒞`. -/
def IsValidBranchingPolicy {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : Prop :=
  ∀ N : BBNode n, (N.candidateVars I 𝒞).Nonempty → ∃ j ∈ N.candidateVars I 𝒞, π N = some j

/-- Score-based branching policy $\pi_{\mathrm{Score}, \tau}(N) = \tau(\arg\max_{a \in
\mathcal{A}(N)} \mathrm{Score}(N, a))$. -/
noncomputable def scoreBasedPolicy {m n : ℕ} {β : Type*} [LinearOrder β]
    (score : BBNode n → Fin n → β) (τ : TieBreaker (Fin n)) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : BranchingPolicy n :=
  fun N ↦
    @dite _ ((N.candidateVars I 𝒞).Nonempty) (Classical.propDecidable _)
      (fun h ↦
        some (τ (argmaxFinset (N.candidateVars I 𝒞) (score N)) (nonempty_argmaxFinset h (score N))))
      (fun _ ↦ none)

theorem scoreBasedPolicy_eq_some_of_nonempty {m n : ℕ} {β : Type*} [LinearOrder β]
    (score : BBNode n → Fin n → β) (τ : TieBreaker (Fin n)) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) {N : BBNode n} (h : (N.candidateVars I 𝒞).Nonempty) :
    scoreBasedPolicy score τ I 𝒞 N =
      some (τ (argmaxFinset (N.candidateVars I 𝒞) (score N))
        (nonempty_argmaxFinset h (score N))) :=
  dite_eq_left h

/-- Every score-based policy with a valid tie-breaker is a valid branching policy. -/
theorem isValidBranchingPolicy_scoreBasedPolicy {m n : ℕ} {β : Type*} [LinearOrder β]
    (score : BBNode n → Fin n → β) {τ : TieBreaker (Fin n)} (hτ : IsValidTieBreaker τ)
    (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) :
    IsValidBranchingPolicy (scoreBasedPolicy score τ I 𝒞) I 𝒞 := by
  intro N hCand
  refine ⟨τ (argmaxFinset (N.candidateVars I 𝒞) (score N))
    (nonempty_argmaxFinset hCand (score N)), ?_,
    scoreBasedPolicy_eq_some_of_nonempty _ _ _ _ hCand⟩
  exact argmaxFinset_subset _ _ (hτ _ _)

/-- If `jStar ∈ N.candidateVars I 𝒞` strictly beats every other candidate under `score N`, then
every valid tie-breaker's `scoreBasedPolicy` selects `jStar`. -/
theorem scoreBasedPolicy_eq_some_of_strict_max {m n : ℕ} {β : Type*} [LinearOrder β]
    (score : BBNode n → Fin n → β) {τ : TieBreaker (Fin n)} (hτ : IsValidTieBreaker τ)
    {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)} {N : BBNode n} {jStar : Fin n}
    (hj : jStar ∈ N.candidateVars I 𝒞)
    (hstrict : ∀ j ∈ N.candidateVars I 𝒞, j ≠ jStar → score N j < score N jStar) :
    scoreBasedPolicy score τ I 𝒞 N = some jStar := by
  have hCand : (N.candidateVars I 𝒞).Nonempty := ⟨jStar, hj⟩
  rw [scoreBasedPolicy_eq_some_of_nonempty score τ I 𝒞 hCand]
  congr 1
  have hmem := hτ (argmaxFinset (N.candidateVars I 𝒞) (score N)) (nonempty_argmaxFinset hCand _)
  obtain ⟨hmemCand, hmax⟩ := mem_argmaxFinset_iff.mp hmem
  by_contra hne
  exact lt_irrefl _ ((hstrict _ hmemCand hne).trans_le (hmax jStar hj))

/-- Strong branching product score $\mathrm{Score}_{\mathrm{SB}}(N, j) =
\max(\Delta^{(0)}(N, j), \eta_{\mathrm{SB}}) \cdot \max(\Delta^{(1)}(N, j), \eta_{\mathrm{SB}})$
valued in `EReal` (`⊤` when either child is infeasible and $\eta_{\mathrm{SB}} > 0$). -/
noncomputable def scoreSB {m n : ℕ} (ηSB : ℝ) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (N : BBNode n) (j : Fin n) : EReal :=
  max (N.lpImprovement0 I 𝒞 j) (ηSB : EReal) * max (N.lpImprovement1 I 𝒞 j) (ηSB : EReal)

lemma scoreSB_def {m n : ℕ} (ηSB : ℝ) (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (N : BBNode n) (j : Fin n) :
    scoreSB ηSB I 𝒞 N j =
      max (N.lpImprovement0 I 𝒞 j) (ηSB : EReal) * max (N.lpImprovement1 I 𝒞 j) (ηSB : EReal) :=
  rfl

/-- Real projection `(scoreSB ηSB I 𝒞 N j).toReal` for nodes whose children are both feasible. -/
noncomputable def scoreSBReal {m n : ℕ} (ηSB : ℝ) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (N : BBNode n) (j : Fin n) : ℝ :=
  (scoreSB ηSB I 𝒞 N j).toReal

/-- Strong branching policy $\pi_{\mathrm{SB}}$ induced by `scoreSB` and smallest-index
tie-breaking. -/
noncomputable def policySB {m n : ℕ} (ηSB : ℝ) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : BranchingPolicy n :=
  scoreBasedPolicy (scoreSB ηSB I 𝒞) minIndexTieBreaker I 𝒞

theorem isValidBranchingPolicy_policySB {m n : ℕ} (ηSB : ℝ) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) :
    IsValidBranchingPolicy (policySB ηSB I 𝒞) I 𝒞 :=
  isValidBranchingPolicy_scoreBasedPolicy _ isValidTieBreaker_minIndexTieBreaker I 𝒞

/-- When both children of `N` on variable `j` have finite LP values `z₀` and `z₁` and `N` has LP
value `z`, `scoreSB` equals `((max (z - z₀) ηSB * max (z - z₁) ηSB : ℝ) : EReal)`. -/
theorem scoreSB_eq_coe {m n : ℕ} (ηSB : ℝ) {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {N : BBNode n} {j : Fin n} {z z₀ z₁ : ℝ}
    (hz : N.lpVal I 𝒞 = (z : EReal))
    (hz₀ : N.childLPVal0 I 𝒞 j = (z₀ : EReal))
    (hz₁ : N.childLPVal1 I 𝒞 j = (z₁ : EReal)) :
    scoreSB ηSB I 𝒞 N j = ((max (z - z₀) ηSB * max (z - z₁) ηSB : ℝ) : EReal) := by
  rw [scoreSB_def, N.lpImprovement0_eq_coe hz hz₀, N.lpImprovement1_eq_coe hz hz₁]
  norm_cast

/-- When `0 < ηSB`, `I.cutRegion 𝒞` is bounded, and `N.region I 𝒞` is nonempty, `scoreSB` equals
`⊤` if and only if at least one of the two children on `j` is LP-infeasible. -/
theorem scoreSB_eq_top_iff {m n : ℕ} {ηSB : ℝ} (hη : 0 < ηSB) {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {N : BBNode n} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hne : (N.region I 𝒞).Nonempty) (j : Fin n) :
    scoreSB ηSB I 𝒞 N j = ⊤ ↔
      (N.child0 j (N.splitBound I 𝒞 j)).region I 𝒞 = ∅ ∨
        (N.child1 j (N.splitBound I 𝒞 j)).region I 𝒞 = ∅ := by
  obtain ⟨xStar, hxStar⟩ := N.nonempty_lpOptSet_of_isBounded hBdd hne
  have hz : N.lpVal I 𝒞 = ((I.c ⬝ᵥ xStar : ℝ) : EReal) := N.lpVal_eq_coe_of_mem_lpOptSet hxStar
  have hpos0 : (0 : EReal) < max (N.lpImprovement0 I 𝒞 j) (ηSB : EReal) :=
    (EReal.coe_pos.mpr hη).trans_le (le_max_right _ _)
  have hpos1 : (0 : EReal) < max (N.lpImprovement1 I 𝒞 j) (ηSB : EReal) :=
    (EReal.coe_pos.mpr hη).trans_le (le_max_right _ _)
  constructor
  · intro htop
    by_contra hboth
    push Not at hboth
    obtain ⟨x₀, hx₀⟩ :=
      (N.child0 j (N.splitBound I 𝒞 j)).nonempty_lpOptSet_of_isBounded hBdd hboth.1
    obtain ⟨x₁, hx₁⟩ :=
      (N.child1 j (N.splitBound I 𝒞 j)).nonempty_lpOptSet_of_isBounded hBdd hboth.2
    have hcoe := scoreSB_eq_coe ηSB hz (BBNode.lpVal_eq_coe_of_mem_lpOptSet hx₀)
      (BBNode.lpVal_eq_coe_of_mem_lpOptSet hx₁)
    rw [hcoe] at htop
    exact EReal.coe_ne_top _ htop
  · rintro (h0 | h1)
    · rw [scoreSB_def, N.lpImprovement0_eq_top_of_infeasible hz h0, max_eq_left le_top,
        EReal.top_mul_of_pos hpos1]
    · rw [scoreSB_def, N.lpImprovement1_eq_top_of_infeasible hz h1, max_eq_left le_top,
        EReal.mul_top_of_pos hpos0]

end Papers.arxiv_2601_23249
