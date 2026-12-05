module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Analysis.Convex.Extrema

/-!
# Auxiliary Quadratic Program, Wolfe Duality, and Stationarity Derivation

Formalization of Section 2.1 of Cipolla, Stein, and Zemkoho (`arXiv:2608.17830`):
- Inner Wolfe dual `(D_I(x))` and `(QP)`: `dualObj`, `dualInnerSet`, `dualInnerOptSet`,
  `dualOptimalValue`, `auxQPSet`, `IsAuxQPGlobalOpt`, `IsAuxQPLocalOpt`.
- Weak & strong Wolfe duality (Lemma 2.1):
  `dualObj_sub_obj_eq_of_mem_innerSet_of_mem_dualInnerSet`,
  `obj_le_dualObj_of_mem_innerSet_of_mem_dualInnerSet`,
  `kktISet_nonempty_and_subset_dualInnerOptSet`, `optimalValue_eq_dualOptimalValue`.
- Global & local `(QP)` equivalence (Propositions 2.2–2.3): `isAuxQPGlobalOpt_of_isGlobalOptimal`,
  `isGlobalOptimal_of_isAuxQPGlobalOpt`, `IsDualSolutionInnerSemicontinuous`,
  `isAuxQPLocalOpt_of_isLocalOptimal`, `isLocalOptimal_of_isAuxQPLocalOpt_of_innerSemicontinuous`.
- Decoupled case `A_I = 0`: `optimalValue_convexOn_of_AI_eq_zero`,
  `dualObj_convexOn_of_AI_eq_zero`, `isLocalOptimal_iff_exists_isAuxQPLocalOpt_of_AI_eq_zero`.
- CQ-free KKT necessity (Corollary 2.5) and bi-dual
  remark witness: `isStationaryWith_of_isAuxQPLocalOpt`, `isStationary_of_isLocalOptimal`,
  `runningExample_auxQPOpt_bidual_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

section AuxiliaryQP

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-! ### 1. Inner Wolfe Dual `(D_I(x))` and Auxiliary Problem `(QP)` -/

/-- Objective `q(x, y, λ_I, s_I)` of `(D_I(x))` and `(QP)`. -/
noncomputable def dualObj (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ)
    (_sI : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y ⬝ᵥ (P.Q22 *ᵥ y)) + lamI ⬝ᵥ (P.AI *ᵥ x - P.bI) +
    (1 / 2 : ℝ) * (x ⬝ᵥ (P.Q11 *ᵥ x)) + P.cx ⬝ᵥ x

theorem dualObj_def (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ) (sI : Fin m → ℝ) :
    P.dualObj x y lamI sI = (1 / 2 : ℝ) * (y ⬝ᵥ (P.Q22 *ᵥ y)) +
      lamI ⬝ᵥ (P.AI *ᵥ x - P.bI) + (1 / 2 : ℝ) * (x ⬝ᵥ (P.Q11 *ᵥ x)) + P.cx ⬝ᵥ x := rfl

/-- Feasible set `F(x)` of the inner Wolfe dual problem `(D_I(x))`. -/
def dualInnerSet (x : Fin n → ℝ) : Set ((Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :=
  {t | -(P.Q22 *ᵥ t.1) + P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ t.2.1 + t.2.2 = 0 ∧ ∀ j, 0 ≤ t.2.2 j}

theorem dualInnerSet_def (x : Fin n → ℝ) : P.dualInnerSet x = {t | -(P.Q22 *ᵥ t.1) +
    P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ t.2.1 + t.2.2 = 0 ∧ ∀ j, 0 ≤ t.2.2 j} := rfl

@[simp, grind =] theorem mem_dualInnerSet_iff {x : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} : t ∈ P.dualInnerSet x ↔
      -(P.Q22 *ᵥ t.1) + P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ t.2.1 + t.2.2 = 0 ∧
        ∀ j, 0 ≤ t.2.2 j := Iff.rfl

/-- Dual inner optimal solution set `S_D(x) = argmin_{(y, λ_I, s_I) ∈ F(x)} q(x, y, λ_I, s_I)`. -/
def dualInnerOptSet (x : Fin n → ℝ) : Set ((Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :=
  {t | t ∈ P.dualInnerSet x ∧
    ∀ t' ∈ P.dualInnerSet x, P.dualObj x t.1 t.2.1 t.2.2 ≤ P.dualObj x t'.1 t'.2.1 t'.2.2}

theorem dualInnerOptSet_def (x : Fin n → ℝ) : P.dualInnerOptSet x = {t | t ∈ P.dualInnerSet x ∧
    ∀ t' ∈ P.dualInnerSet x, P.dualObj x t.1 t.2.1 t.2.2 ≤ P.dualObj x t'.1 t'.2.1 t'.2.2} := rfl

@[simp, grind =] theorem mem_dualInnerOptSet_iff {x : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} : t ∈ P.dualInnerOptSet x ↔
      t ∈ P.dualInnerSet x ∧ ∀ t' ∈ P.dualInnerSet x,
        P.dualObj x t.1 t.2.1 t.2.2 ≤ P.dualObj x t'.1 t'.2.1 t'.2.2 := Iff.rfl

theorem mem_dualInnerOptSet_iff_isMinOn {x : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} : t ∈ P.dualInnerOptSet x ↔
      t ∈ P.dualInnerSet x ∧ IsMinOn (fun t' : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦
        P.dualObj x t'.1 t'.2.1 t'.2.2) (P.dualInnerSet x) t := by
  rw [mem_dualInnerOptSet_iff, isMinOn_iff]

/-- Dual inner optimal value function `φ_D(x) = inf_{(y, λ_I, s_I) ∈ F(x)} q(x, y, λ_I, s_I)`. -/
noncomputable def dualOptimalValue (x : Fin n → ℝ) : ℝ :=
  sInf ((fun t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦
    P.dualObj x t.1 t.2.1 t.2.2) '' P.dualInnerSet x)

theorem dualOptimalValue_def (x : Fin n → ℝ) : P.dualOptimalValue x = sInf ((fun t :
    (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦ P.dualObj x t.1 t.2.1 t.2.2) ''
      P.dualInnerSet x) := rfl

/-- Evaluation of `φ_D(x)` at any member of `S_D(x)`. -/
theorem dualOptimalValue_eq_of_mem_dualInnerOptSet {x : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} (ht : t ∈ P.dualInnerOptSet x) :
    P.dualOptimalValue x = P.dualObj x t.1 t.2.1 t.2.2 := by
  rw [P.dualOptimalValue_def]
  have hbd : ∀ v ∈ (fun t' : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦
      P.dualObj x t'.1 t'.2.1 t'.2.2) '' P.dualInnerSet x,
      P.dualObj x t.1 t.2.1 t.2.2 ≤ v := by rintro _ ⟨t', ht', rfl⟩; exact ht.2 t' ht'
  exact le_antisymm (csInf_le ⟨_, hbd⟩ ⟨t, ht.1, rfl⟩) (le_csInf ⟨_, ⟨t, ht.1, rfl⟩⟩ hbd)

/-- Feasible set of the single-level auxiliary quadratic program `(QP)`. -/
def auxQPSet : Set ((Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :=
  {z | z.1 ∈ P.outerSet ∧ z.2 ∈ P.dualInnerSet z.1}

theorem auxQPSet_def : P.auxQPSet = {z | z.1 ∈ P.outerSet ∧ z.2 ∈ P.dualInnerSet z.1} := rfl

@[simp, grind =] theorem mem_auxQPSet_iff
    {z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} :
    z ∈ P.auxQPSet ↔ z.1 ∈ P.outerSet ∧ z.2 ∈ P.dualInnerSet z.1 := Iff.rfl

/-- Global optimal solution `(x̄, ȳ, λ̄_I, s̄_I)` of `(QP)`. -/
def IsAuxQPGlobalOpt (xBar : Fin n → ℝ) (t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) : Prop :=
  (xBar, t) ∈ P.auxQPSet ∧ IsMinOn (fun z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) ×
    (Fin m → ℝ) ↦ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2) P.auxQPSet (xBar, t)

theorem isAuxQPGlobalOpt_def (xBar : Fin n → ℝ) (t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :
    P.IsAuxQPGlobalOpt xBar t = ((xBar, t) ∈ P.auxQPSet ∧ IsMinOn (fun z : (Fin n → ℝ) ×
      (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2)
      P.auxQPSet (xBar, t)) := rfl

@[simp, grind =] theorem isAuxQPGlobalOpt_iff {xBar : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} : P.IsAuxQPGlobalOpt xBar t ↔
      (xBar, t) ∈ P.auxQPSet ∧ IsMinOn (fun z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) ×
        (Fin m → ℝ) ↦ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2) P.auxQPSet (xBar, t) := Iff.rfl

theorem isAuxQPGlobalOpt_iff_forall {xBar : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} : P.IsAuxQPGlobalOpt xBar t ↔
      xBar ∈ P.outerSet ∧ t ∈ P.dualInnerSet xBar ∧ ∀ x ∈ P.outerSet, ∀ t' ∈ P.dualInnerSet x,
        P.dualObj xBar t.1 t.2.1 t.2.2 ≤ P.dualObj x t'.1 t'.2.1 t'.2.2 := by
  rw [isAuxQPGlobalOpt_iff, mem_auxQPSet_iff, isMinOn_iff]
  exact ⟨fun ⟨⟨hx, ht⟩, hm⟩ ↦ ⟨hx, ht, fun x hx' t' ht' ↦ hm (x, t') ⟨hx', ht'⟩⟩,
    fun ⟨hx, ht, hm⟩ ↦ ⟨⟨hx, ht⟩, fun z hz ↦ hm z.1 hz.1 z.2 hz.2⟩⟩

/-- Local optimal solution `(x̄, ȳ, λ̄_I, s̄_I)` of `(QP)`. -/
def IsAuxQPLocalOpt (xBar : Fin n → ℝ) (t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) : Prop :=
  (xBar, t) ∈ P.auxQPSet ∧ IsLocalMinOn (fun z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) ×
    (Fin m → ℝ) ↦ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2) P.auxQPSet (xBar, t)

theorem isAuxQPLocalOpt_def (xBar : Fin n → ℝ) (t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :
    P.IsAuxQPLocalOpt xBar t = ((xBar, t) ∈ P.auxQPSet ∧ IsLocalMinOn (fun z : (Fin n → ℝ) ×
      (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2)
      P.auxQPSet (xBar, t)) := rfl

@[simp, grind =] theorem isAuxQPLocalOpt_iff {xBar : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} : P.IsAuxQPLocalOpt xBar t ↔
      (xBar, t) ∈ P.auxQPSet ∧ IsLocalMinOn (fun z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) ×
        (Fin m → ℝ) ↦ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2) P.auxQPSet (xBar, t) := Iff.rfl

theorem IsAuxQPGlobalOpt.isAuxQPLocalOpt {xBar : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} (h : P.IsAuxQPGlobalOpt xBar t) :
    P.IsAuxQPLocalOpt xBar t := ⟨h.1, h.2.isLocalMinOn⟩

/-! ### 2. Weak and Strong Wolfe Duality (Lemma 2.1) -/

private lemma Q22_dotProduct_comm (u v : Fin m → ℝ) : u ⬝ᵥ (P.Q22 *ᵥ v) = v ⬝ᵥ (P.Q22 *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, P.Q22_isSymm.eq, dotProduct_comm]

/-- Exact weak Wolfe duality gap identity between `dualObj x y' λ_I s_I` for `(y', λ_I, s_I) ∈ F(x)`
and `obj x y` for `y ∈ Y(x)`. -/
theorem dualObj_sub_obj_eq_of_mem_innerSet_of_mem_dualInnerSet {x : Fin n → ℝ} {y y' : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hy : y ∈ P.innerSet x)
    (hy' : (y', lamI, sI) ∈ P.dualInnerSet x) : P.dualObj x y' lamI sI - P.obj x y =
      (1 / 2 : ℝ) * ((y - y') ⬝ᵥ (P.Q22 *ᵥ (y - y'))) + y ⬝ᵥ sI := by
  rw [P.mem_innerSet_iff] at hy; rw [P.mem_dualInnerSet_iff] at hy'
  have hP : P.AI *ᵥ x - P.bI = -(P.BI *ᵥ y) := funext fun i ↦ by
    have hi := congr_fun hy.1 i; simp only [Pi.add_apply] at hi
    simp only [Pi.sub_apply, Pi.neg_apply]; linarith
  have hD : P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ lamI = P.Q22 *ᵥ y' - sI := funext fun j ↦ by
    have hj := congr_fun hy'.1 j; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj
    simp only [Pi.add_apply, Pi.sub_apply]; linarith
  have hAI : lamI ⬝ᵥ (P.AI *ᵥ x - P.bI) = -((P.BIᵀ *ᵥ lamI) ⬝ᵥ y) := by
    rw [hP, dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose]
  have hC : -((P.BIᵀ *ᵥ lamI) ⬝ᵥ y) - x ⬝ᵥ (P.Q12 *ᵥ y) - P.cy ⬝ᵥ y =
      -(y ⬝ᵥ (P.Q22 *ᵥ y')) + y ⬝ᵥ sI := by
    rw [show x ⬝ᵥ (P.Q12 *ᵥ y) = (P.Q12ᵀ *ᵥ x) ⬝ᵥ y by rw [dotProduct_mulVec, ← mulVec_transpose],
      dotProduct_comm _ y, dotProduct_comm (P.Q12ᵀ *ᵥ x) y, dotProduct_comm P.cy y,
      show -(y ⬝ᵥ (P.BIᵀ *ᵥ lamI)) - y ⬝ᵥ (P.Q12ᵀ *ᵥ x) - y ⬝ᵥ P.cy =
        -(y ⬝ᵥ (P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ lamI)) by rw [dotProduct_add, dotProduct_add]; ring,
      hD, dotProduct_sub]; ring
  have hsub : (y - y') ⬝ᵥ (P.Q22 *ᵥ (y - y')) =
      y ⬝ᵥ (P.Q22 *ᵥ y) + y' ⬝ᵥ (P.Q22 *ᵥ y') - 2 * (y ⬝ᵥ (P.Q22 *ᵥ y')) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, P.Q22_dotProduct_comm y' y]
    ring
  rw [P.dualObj_def, P.obj_def, hsub, hAI]; linarith [hC]

/-- Weak Wolfe duality: `f(x, y) ≤ q(x, y', λ_I, s_I)` for `y ∈ Y(x)`, `(y', λ_I, s_I) ∈ F(x)`. -/
theorem obj_le_dualObj_of_mem_innerSet_of_mem_dualInnerSet {x : Fin n → ℝ} {y y' : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hy : y ∈ P.innerSet x)
    (hy' : (y', lamI, sI) ∈ P.dualInnerSet x) : P.obj x y ≤ P.dualObj x y' lamI sI := by
  have hgap := P.dualObj_sub_obj_eq_of_mem_innerSet_of_mem_dualInnerSet hy hy'
  have hq : 0 ≤ (y - y') ⬝ᵥ (P.Q22 *ᵥ (y - y')) := by
    simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg (y - y')
  have hys : 0 ≤ y ⬝ᵥ sI := Finset.sum_nonneg fun j _ ↦
    mul_nonneg ((P.mem_innerSet_iff.mp hy).2 j) ((P.mem_dualInnerSet_iff.mp hy').2 j)
  linarith

/-- Zero duality gap at any inner KKT triple `(y, λ_I, s_I) ∈ KKT_I(x)`. -/
theorem dualObj_eq_obj_of_innerKKT {x : Fin n → ℝ} {y : Fin m → ℝ} {lamI : Fin q → ℝ}
    {sI : Fin m → ℝ} (hkkt : P.InnerKKT x y lamI sI) : P.dualObj x y lamI sI = P.obj x y := by
  rcases hkkt with ⟨hy, hsI, hcomp, hstat⟩
  have hgap := P.dualObj_sub_obj_eq_of_mem_innerSet_of_mem_dualInnerSet hy ⟨hstat, hsI⟩
  have hys : y ⬝ᵥ sI = 0 := Finset.sum_eq_zero fun j _ ↦ hcomp j
  rw [sub_self, mulVec_zero, dotProduct_zero, mul_zero, hys, add_zero] at hgap
  exact sub_eq_zero.mp hgap

/-- Every inner KKT triple belongs to `S_D(x)`. -/
theorem kktISet_subset_dualInnerOptSet (x : Fin n → ℝ) : P.kktISet x ⊆ P.dualInnerOptSet x := by
  rintro ⟨y, lamI, sI⟩ hkkt; rw [P.mem_kktISet_iff] at hkkt
  refine ⟨⟨hkkt.2.2.2, hkkt.2.1⟩, fun t' ht' ↦ ?_⟩
  rw [P.dualObj_eq_obj_of_innerKKT hkkt]
  exact P.obj_le_dualObj_of_mem_innerSet_of_mem_dualInnerSet hkkt.1 ht'

/-- Lemma 2.1(a) (`lem:Wolfe`): `KKT_I(x)` is nonempty and contained in `S_D(x)` for `x ∈ X`. -/
theorem kktISet_nonempty_and_subset_dualInnerOptSet {x : Fin n → ℝ} (hx : x ∈ P.outerSet) :
    (P.kktISet x).Nonempty ∧ P.kktISet x ⊆ P.dualInnerOptSet x :=
  ⟨P.nonempty_kktISet hx, P.kktISet_subset_dualInnerOptSet x⟩

/-- Nonemptiness of `S_D(x)` for every `x ∈ X`. -/
theorem nonempty_dualInnerOptSet {x : Fin n → ℝ} (hx : x ∈ P.outerSet) :
    (P.dualInnerOptSet x).Nonempty :=
  let ⟨t, ht⟩ := P.nonempty_kktISet hx; ⟨t, P.kktISet_subset_dualInnerOptSet x ht⟩

/-- Lower bound `φ_D(x) ≤ q(x, y, λ_I, s_I)` for every `x ∈ X` and `(y, λ_I, s_I) ∈ F(x)`. -/
theorem dualOptimalValue_le_dualObj {x : Fin n → ℝ} (hx : x ∈ P.outerSet)
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} (ht : t ∈ P.dualInnerSet x) :
    P.dualOptimalValue x ≤ P.dualObj x t.1 t.2.1 t.2.2 := by
  obtain ⟨tStar, htStar⟩ := P.nonempty_dualInnerOptSet hx
  rw [P.dualOptimalValue_eq_of_mem_dualInnerOptSet htStar]; exact htStar.2 t ht

/-- Lemma 2.1(b) (`lem:Wolfe`): strong Wolfe duality `φ(x) = φ_D(x)` for every `x ∈ X`. -/
theorem optimalValue_eq_dualOptimalValue {x : Fin n → ℝ} (hx : x ∈ P.outerSet) :
    P.optimalValue x = P.dualOptimalValue x := by
  obtain ⟨⟨y, lamI, sI⟩, hkkt⟩ := P.nonempty_kktISet hx; rw [P.mem_kktISet_iff] at hkkt
  rw [P.optimalValue_eq_of_mem_innerOptSet (P.mem_innerOptSet_of_innerKKT hkkt),
    P.dualOptimalValue_eq_of_mem_dualInnerOptSet
      (P.kktISet_subset_dualInnerOptSet x (P.mem_kktISet_iff.mpr hkkt)),
    P.dualObj_eq_obj_of_innerKKT hkkt]

/-! ### 3. Global and Local Equivalence with `(QP)` (Propositions 2.2 and 2.3) -/

/-- Proposition 2.2(a) (`thm:GlobalRelationshipTo(QP)`): if `x̄` is globally optimal for `(P_O)`,
then `(x̄, t)` is globally optimal for `(QP)` for every `t ∈ S_D(x̄)`. -/
theorem isAuxQPGlobalOpt_of_isGlobalOptimal {xBar : Fin n → ℝ} (hglob : P.IsGlobalOptimal xBar) :
    ∀ t ∈ P.dualInnerOptSet xBar, P.IsAuxQPGlobalOpt xBar t := by
  obtain ⟨hxBar, hmin⟩ := hglob; rw [isMinOn_iff] at hmin
  intro t ht; rw [isAuxQPGlobalOpt_iff, isMinOn_iff]; refine ⟨⟨hxBar, ht.1⟩, fun z hz ↦ ?_⟩
  calc P.dualObj xBar t.1 t.2.1 t.2.2
      = P.dualOptimalValue xBar := (P.dualOptimalValue_eq_of_mem_dualInnerOptSet ht).symm
    _ = P.optimalValue xBar := (P.optimalValue_eq_dualOptimalValue hxBar).symm
    _ ≤ P.optimalValue z.1 := hmin z.1 hz.1
    _ = P.dualOptimalValue z.1 := P.optimalValue_eq_dualOptimalValue hz.1
    _ ≤ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2 := P.dualOptimalValue_le_dualObj hz.1 hz.2

/-- Proposition 2.2(b) (`thm:GlobalRelationshipTo(QP)`): if `(x̄, ȳ, λ̄_I, s̄_I)` is globally
optimal for `(QP)`, then `x̄` is globally optimal for `(P_O)`. -/
theorem isGlobalOptimal_of_isAuxQPGlobalOpt {xBar : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} (hopt : P.IsAuxQPGlobalOpt xBar t) :
    P.IsGlobalOptimal xBar := by
  obtain ⟨⟨hxBar, htF⟩, hmin⟩ := hopt; rw [isMinOn_iff] at hmin
  have htSD : t ∈ P.dualInnerOptSet xBar := ⟨htF, fun t' ht' ↦ hmin (xBar, t') ⟨hxBar, ht'⟩⟩
  refine ⟨hxBar, isMinOn_iff.mpr fun x hx ↦ ?_⟩
  obtain ⟨t', ht'⟩ := P.nonempty_dualInnerOptSet hx
  calc P.optimalValue xBar = P.dualOptimalValue xBar := P.optimalValue_eq_dualOptimalValue hxBar
    _ = P.dualObj xBar t.1 t.2.1 t.2.2 := P.dualOptimalValue_eq_of_mem_dualInnerOptSet htSD
    _ ≤ P.dualObj x t'.1 t'.2.1 t'.2.2 := hmin (x, t') ⟨hx, ht'.1⟩
    _ = P.dualOptimalValue x := (P.dualOptimalValue_eq_of_mem_dualInnerOptSet ht').symm
    _ = P.optimalValue x := (P.optimalValue_eq_dualOptimalValue hx).symm

/-- Global equivalence between `(P_O)` and `(QP)`. -/
theorem isGlobalOptimal_iff_exists_isAuxQPGlobalOpt {xBar : Fin n → ℝ} : P.IsGlobalOptimal xBar ↔
    ∃ t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ), P.IsAuxQPGlobalOpt xBar t :=
  ⟨fun hglob ↦ let ⟨t, ht⟩ := P.nonempty_dualInnerOptSet hglob.1
    ⟨t, P.isAuxQPGlobalOpt_of_isGlobalOptimal hglob t ht⟩,
    fun ⟨_, hopt⟩ ↦ P.isGlobalOptimal_of_isAuxQPGlobalOpt hopt⟩

/-- Inner semicontinuity of `S_D : X ⇉ ℝ^m × ℝ^q × ℝ^m` at `(x̄, ȳ, λ̄_I, s̄_I)`. -/
def IsDualSolutionInnerSemicontinuous (xBar : Fin n → ℝ)
    (tBar : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) : Prop :=
  xBar ∈ P.outerSet ∧ tBar ∈ P.dualInnerOptSet xBar ∧ ∀ xSeq : ℕ → Fin n → ℝ,
    (∀ k, xSeq k ∈ P.outerSet) → Filter.Tendsto xSeq Filter.atTop (𝓝 xBar) →
    ∃ tSeq : ℕ → (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ),
      (∀ k, tSeq k ∈ P.dualInnerOptSet (xSeq k)) ∧ Filter.Tendsto tSeq Filter.atTop (𝓝 tBar)

theorem isDualSolutionInnerSemicontinuous_def (xBar : Fin n → ℝ)
    (tBar : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :
    P.IsDualSolutionInnerSemicontinuous xBar tBar = (xBar ∈ P.outerSet ∧
      tBar ∈ P.dualInnerOptSet xBar ∧ ∀ xSeq : ℕ → Fin n → ℝ, (∀ k, xSeq k ∈ P.outerSet) →
        Filter.Tendsto xSeq Filter.atTop (𝓝 xBar) → ∃ tSeq, (∀ k, tSeq k ∈ P.dualInnerOptSet
          (xSeq k)) ∧ Filter.Tendsto tSeq Filter.atTop (𝓝 tBar)) := rfl

theorem isDualSolutionInnerSemicontinuous_iff {xBar : Fin n → ℝ}
    {tBar : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} :
    P.IsDualSolutionInnerSemicontinuous xBar tBar ↔ xBar ∈ P.outerSet ∧
      tBar ∈ P.dualInnerOptSet xBar ∧ ∀ xSeq : ℕ → Fin n → ℝ, (∀ k, xSeq k ∈ P.outerSet) →
        Filter.Tendsto xSeq Filter.atTop (𝓝 xBar) → ∃ tSeq, (∀ k, tSeq k ∈ P.dualInnerOptSet
          (xSeq k)) ∧ Filter.Tendsto tSeq Filter.atTop (𝓝 tBar) := Iff.rfl

/-- Proposition 2.3(a) (`thm:LocalRelationshipTo(QP)`): if `x̄` is locally optimal for `(P_O)`, then
`(x̄, t)` is locally optimal for `(QP)` for every `t ∈ S_D(x̄)`. -/
theorem isAuxQPLocalOpt_of_isLocalOptimal {xBar : Fin n → ℝ} (hloc : P.IsLocalOptimal xBar) :
    ∀ t ∈ P.dualInnerOptSet xBar, P.IsAuxQPLocalOpt xBar t := by
  obtain ⟨hxBar, hmin⟩ := hloc; intro t ht; refine ⟨⟨hxBar, ht.1⟩, ?_⟩
  change ∀ᶠ z in 𝓝[P.auxQPSet] (xBar, t),
    P.dualObj xBar t.1 t.2.1 t.2.2 ≤ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2
  change ∀ᶠ x in 𝓝[P.outerSet] xBar, P.optimalValue xBar ≤ P.optimalValue x at hmin
  rw [nhdsWithin, Filter.eventually_inf_principal] at hmin ⊢
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hmin] with z hz hzQP
  calc P.dualObj xBar t.1 t.2.1 t.2.2
      = P.dualOptimalValue xBar := (P.dualOptimalValue_eq_of_mem_dualInnerOptSet ht).symm
    _ = P.optimalValue xBar := (P.optimalValue_eq_dualOptimalValue hxBar).symm
    _ ≤ P.optimalValue z.1 := hz hzQP.1
    _ = P.dualOptimalValue z.1 := P.optimalValue_eq_dualOptimalValue hzQP.1
    _ ≤ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2 := P.dualOptimalValue_le_dualObj hzQP.1 hzQP.2

/-- Proposition 2.3(b) (`thm:LocalRelationshipTo(QP)`): if `(x̄, ȳ, λ̄_I, s̄_I)` is locally optimal
for `(QP)` and `S_D` is inner semicontinuous at `(x̄, ȳ, λ̄_I, s̄_I)`, then `x̄` is locally optimal
for `(P_O)`. -/
theorem isLocalOptimal_of_isAuxQPLocalOpt_of_innerSemicontinuous {xBar : Fin n → ℝ}
    {tBar : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} (hloc : P.IsAuxQPLocalOpt xBar tBar)
    (hisc : P.IsDualSolutionInnerSemicontinuous xBar tBar) : P.IsLocalOptimal xBar := by
  obtain ⟨⟨hxBar, _⟩, hminQP⟩ := hloc; refine ⟨hxBar, ?_⟩; by_contra hnot
  change ¬ ∀ᶠ x in 𝓝[P.outerSet] xBar, P.optimalValue xBar ≤ P.optimalValue x at hnot
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hnot; push Not at hnot
  have hseq : ∀ k : ℕ, ∃ x ∈ P.outerSet,
      dist x xBar < 1 / ((k : ℝ) + 1) ∧ P.optimalValue x < P.optimalValue xBar := fun k ↦ by
    obtain ⟨x, ⟨hxB, hxX⟩, hlt⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨x, hxX, hxB, hlt⟩
  choose xSeq hxSeqX hxSeqDist hxSeqLt using hseq
  have hxTend : Filter.Tendsto xSeq Filter.atTop (𝓝 xBar) := tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) fun k ↦ (hxSeqDist k).le
  obtain ⟨tSeq, htSeqSD, htTend⟩ := hisc.2.2 xSeq hxSeqX hxTend
  change ∀ᶠ z in 𝓝[P.auxQPSet] (xBar, tBar),
    P.dualObj xBar tBar.1 tBar.2.1 tBar.2.2 ≤ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2 at hminQP
  rw [nhdsWithin, Filter.eventually_inf_principal] at hminQP
  obtain ⟨k, hk⟩ := ((hxTend.prodMk_nhds htTend).eventually hminQP).exists
  have hle := hk ⟨hxSeqX k, (htSeqSD k).1⟩
  rw [← P.dualOptimalValue_eq_of_mem_dualInnerOptSet hisc.2.1,
    ← P.optimalValue_eq_dualOptimalValue hxBar,
    ← P.dualOptimalValue_eq_of_mem_dualInnerOptSet (htSeqSD k),
    ← P.optimalValue_eq_dualOptimalValue (hxSeqX k)] at hle
  linarith [hxSeqLt k]

/-! ### 4. Quadratic Program Representation of `(QP)` and Decoupled Case `A_I = 0` -/

private def toQPVec (n m q : ℕ) (z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :
    Fin n ⊕ Fin m ⊕ Fin q ⊕ Fin m → ℝ :=
  Sum.elim z.1 (Sum.elim z.2.1 (Sum.elim z.2.2.1 z.2.2.2))

private def ofQPVec (n m q : ℕ) (w : Fin n ⊕ Fin m ⊕ Fin q ⊕ Fin m → ℝ) :
    (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) :=
  (w ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inl,
    w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)

private lemma ofQPVec_toQPVec (n m q : ℕ)
    (z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :
    ofQPVec n m q (toQPVec n m q z) = z := by rcases z with ⟨x, y, lamI, sI⟩; rfl

private lemma toQPVec_ofQPVec (n m q : ℕ) (w : Fin n ⊕ Fin m ⊕ Fin q ⊕ Fin m → ℝ) :
    toQPVec n m q (ofQPVec n m q w) = w := by ext (i | j | k | l) <;> rfl

private lemma continuous_ofQPVec (n m q : ℕ) : Continuous (ofQPVec n m q) :=
  (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
    ((continuous_pi fun j ↦ continuous_apply (Sum.inr (Sum.inl j))).prodMk
      ((continuous_pi fun k ↦ continuous_apply (Sum.inr (Sum.inr (Sum.inl k)))).prodMk
        (continuous_pi fun l ↦ continuous_apply (Sum.inr (Sum.inr (Sum.inr l))))))

private lemma dotProduct_toQPVec (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ)
    (sI : Fin m → ℝ) (v : Fin n ⊕ Fin m ⊕ Fin q ⊕ Fin m → ℝ) :
    toQPVec n m q (x, y, lamI, sI) ⬝ᵥ v = x ⬝ᵥ (v ∘ Sum.inl) + y ⬝ᵥ (v ∘ Sum.inr ∘ Sum.inl) +
      lamI ⬝ᵥ (v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) + sI ⬝ᵥ (v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) := by
  simp only [toQPVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply]; ring

private def auxQPHessian :
    Matrix (Fin n ⊕ Fin m ⊕ Fin q ⊕ Fin m) (Fin n ⊕ Fin m ⊕ Fin q ⊕ Fin m) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl i' => P.Q11 i i' | Sum.inl i, Sum.inr (Sum.inr (Sum.inl k)) => P.AI k i
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => P.Q22 j j'
    | Sum.inr (Sum.inr (Sum.inl k)), Sum.inl i => P.AI k i | _, _ => 0

private def auxQPGrad : (Fin n ⊕ Fin m ⊕ Fin q ⊕ Fin m) → ℝ
  | Sum.inl i => P.cx i | Sum.inr (Sum.inr (Sum.inl k)) => -P.bI k | _ => 0

private def auxQPMat : Matrix ((Fin p ⊕ Fin p) ⊕ Fin n ⊕ (Fin m ⊕ Fin m) ⊕ Fin m)
    (Fin n ⊕ Fin m ⊕ Fin q ⊕ Fin m) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (Sum.inl i), Sum.inl i' => P.AO i i'
    | Sum.inl (Sum.inr i), Sum.inl i' => -P.AO i i'
    | Sum.inr (Sum.inl i), Sum.inl i' => -(1 : Matrix (Fin n) (Fin n) ℝ) i i'
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl j))), Sum.inl i => P.Q12 i j
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl j))), Sum.inr (Sum.inl j') => -P.Q22 j j'
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl j))), Sum.inr (Sum.inr (Sum.inl k)) => P.BI k j
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl j))), Sum.inr (Sum.inr (Sum.inr l)) =>
        (1 : Matrix (Fin m) (Fin m) ℝ) j l
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr j))), Sum.inl i => -P.Q12 i j
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr j))), Sum.inr (Sum.inl j') => P.Q22 j j'
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr j))), Sum.inr (Sum.inr (Sum.inl k)) => -P.BI k j
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr j))), Sum.inr (Sum.inr (Sum.inr l)) =>
        -(1 : Matrix (Fin m) (Fin m) ℝ) j l
    | Sum.inr (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inr l)) =>
        -(1 : Matrix (Fin m) (Fin m) ℝ) j l | _, _ => 0

private def auxQPRhs : ((Fin p ⊕ Fin p) ⊕ Fin n ⊕ (Fin m ⊕ Fin m) ⊕ Fin m) → ℝ
  | Sum.inl (Sum.inl i) => P.bO i | Sum.inl (Sum.inr i) => -P.bO i
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl j))) => -P.cy j
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr j))) => P.cy j | _ => 0

private lemma auxQPHessian_isSymm : P.auxQPHessian.IsSymm := by
  ext (i | j | k | l) (i' | j' | k' | l') <;>
    simp only [auxQPHessian, transpose_apply, Matrix.of_apply]
  · exact (congr_fun (congr_fun P.Q11_isSymm.eq i') i).symm
  · exact (congr_fun (congr_fun P.Q22_isSymm.eq j') j).symm

private lemma auxQPHessian_mulVec (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ)
    (sI : Fin m → ℝ) : let w := toQPVec n m q (x, y, lamI, sI)
    (∀ i, (P.auxQPHessian *ᵥ w) (Sum.inl i) = (P.Q11 *ᵥ x) i + (P.AIᵀ *ᵥ lamI) i) ∧
    (∀ j, (P.auxQPHessian *ᵥ w) (Sum.inr (Sum.inl j)) = (P.Q22 *ᵥ y) j) ∧
    (∀ k, (P.auxQPHessian *ᵥ w) (Sum.inr (Sum.inr (Sum.inl k))) = (P.AI *ᵥ x) k) ∧
    (∀ l, (P.auxQPHessian *ᵥ w) (Sum.inr (Sum.inr (Sum.inr l))) = 0) :=
  ⟨fun _ ↦ by simp [auxQPHessian, toQPVec, mulVec, dotProduct, Fintype.sum_sum_type],
   fun _ ↦ by simp [auxQPHessian, toQPVec, mulVec, dotProduct, Fintype.sum_sum_type],
   fun _ ↦ by simp [auxQPHessian, toQPVec, mulVec, dotProduct, Fintype.sum_sum_type],
   fun _ ↦ by simp [auxQPHessian, toQPVec, mulVec, dotProduct]⟩

private lemma qpObj_auxQP_eq_dualObj (z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)) :
    Optimization.qpObj P.auxQPHessian P.auxQPGrad (toQPVec n m q z) =
      P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  rcases z with ⟨x, y, lamI, sI⟩; obtain ⟨h1, h2, h3, h4⟩ := P.auxQPHessian_mulVec x y lamI sI
  have hg : P.auxQPGrad ⬝ᵥ toQPVec n m q (x, y, lamI, sI) = P.cx ⬝ᵥ x - P.bI ⬝ᵥ lamI := by
    rw [dotProduct_comm, dotProduct_toQPVec]
    change x ⬝ᵥ P.cx + y ⬝ᵥ 0 + lamI ⬝ᵥ (-P.bI) + sI ⬝ᵥ 0 = _
    rw [dotProduct_zero, dotProduct_zero, dotProduct_neg, dotProduct_comm x, dotProduct_comm lamI]
    ring
  have hquad : toQPVec n m q (x, y, lamI, sI) ⬝ᵥ
      (P.auxQPHessian *ᵥ toQPVec n m q (x, y, lamI, sI)) =
      x ⬝ᵥ (P.Q11 *ᵥ x) + y ⬝ᵥ (P.Q22 *ᵥ y) + 2 * (lamI ⬝ᵥ (P.AI *ᵥ x)) := by
    let w := toQPVec n m q (x, y, lamI, sI)
    rw [dotProduct_toQPVec,
      show (P.auxQPHessian *ᵥ w) ∘ Sum.inl = P.Q11 *ᵥ x + P.AIᵀ *ᵥ lamI from funext h1,
      show (P.auxQPHessian *ᵥ w) ∘ Sum.inr ∘ Sum.inl = P.Q22 *ᵥ y from funext h2,
      show (P.auxQPHessian *ᵥ w) ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl = P.AI *ᵥ x from funext h3,
      show (P.auxQPHessian *ᵥ w) ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr = 0 from funext h4,
      dotProduct_zero, add_zero, dotProduct_add,
      show x ⬝ᵥ (P.AIᵀ *ᵥ lamI) = lamI ⬝ᵥ (P.AI *ᵥ x) by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]]
    ring
  rw [Optimization.qpObj_def, P.dualObj_def, hg, hquad, dotProduct_sub, dotProduct_comm lamI P.bI]
  ring

private lemma auxQPMat_mulVec (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ)
    (sI : Fin m → ℝ) : let w := toQPVec n m q (x, y, lamI, sI)
    (∀ i, (P.auxQPMat *ᵥ w) (Sum.inl (Sum.inl i)) = (P.AO *ᵥ x) i) ∧
    (∀ i, (P.auxQPMat *ᵥ w) (Sum.inl (Sum.inr i)) = -(P.AO *ᵥ x) i) ∧
    (∀ i, (P.auxQPMat *ᵥ w) (Sum.inr (Sum.inl i)) = -x i) ∧
    (∀ j, (P.auxQPMat *ᵥ w) (Sum.inr (Sum.inr (Sum.inl (Sum.inl j)))) =
      (-(P.Q22 *ᵥ y) + P.Q12ᵀ *ᵥ x + P.BIᵀ *ᵥ lamI + sI) j) ∧
    (∀ j, (P.auxQPMat *ᵥ w) (Sum.inr (Sum.inr (Sum.inl (Sum.inr j)))) =
      -(-(P.Q22 *ᵥ y) + P.Q12ᵀ *ᵥ x + P.BIᵀ *ᵥ lamI + sI) j) ∧
    (∀ j, (P.auxQPMat *ᵥ w) (Sum.inr (Sum.inr (Sum.inr j))) = -sI j) :=
  ⟨fun _ ↦ by simp [auxQPMat, toQPVec, mulVec, dotProduct, Fintype.sum_sum_type],
   fun _ ↦ by simp [auxQPMat, toQPVec, mulVec, dotProduct, Fintype.sum_sum_type,
     Finset.sum_neg_distrib],
   fun _ ↦ by simp [auxQPMat, toQPVec, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply],
   fun _ ↦ by simp [auxQPMat, toQPVec, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
     Finset.sum_neg_distrib]; ring,
   fun _ ↦ by simp [auxQPMat, toQPVec, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
     Finset.sum_neg_distrib]; ring,
   fun _ ↦ by simp [auxQPMat, toQPVec, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]⟩

private lemma isQPFeasible_auxQP_iff
    {z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} :
    Optimization.IsQPFeasible P.auxQPMat P.auxQPRhs (toQPVec n m q z) ↔ z ∈ P.auxQPSet := by
  rcases z with ⟨x, y, lamI, sI⟩; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.auxQPMat_mulVec x y lamI sI
  rw [Optimization.isQPFeasible_iff, P.mem_auxQPSet_iff, P.mem_outerSet_iff, P.mem_dualInnerSet_iff]
  refine ⟨fun hk ↦ ⟨⟨funext fun i ↦ ?_, fun i ↦ ?_⟩, ⟨funext fun j ↦ ?_, fun j ↦ ?_⟩⟩,
    fun ⟨⟨hO, hx⟩, ⟨hI, hsI⟩⟩ r ↦ ?_⟩
  · have := hk (Sum.inl (Sum.inl i)); have := hk (Sum.inl (Sum.inr i))
    rw [h1 i] at *; rw [h2 i] at *; simp only [auxQPRhs] at *; linarith
  · have := hk (Sum.inr (Sum.inl i)); rw [h3 i] at *; simp only [auxQPRhs] at *; linarith
  · have := hk (Sum.inr (Sum.inr (Sum.inl (Sum.inl j))))
    have := hk (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
    rw [h4 j] at *; rw [h5 j] at *; simp only [auxQPRhs, Pi.add_apply, Pi.neg_apply] at *
    simp only [Pi.zero_apply]; linarith
  · have := hk (Sum.inr (Sum.inr (Sum.inr j))); rw [h6 j] at *; simp only [auxQPRhs] at *; linarith
  · rcases r with (i | i) | i | ((j | j) | j)
    · rw [h1 i]; exact (congr_fun hO i).le
    · rw [h2 i]; exact neg_le_neg (congr_fun hO i).ge
    · rw [h3 i]; exact neg_nonpos.mpr (hx i)
    · have hj := congr_fun hI j; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj
      rw [h4 j]; simp only [auxQPRhs, Pi.add_apply, Pi.neg_apply]; linarith
    · have hj := congr_fun hI j; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj
      rw [h5 j]; simp only [auxQPRhs, Pi.add_apply, Pi.neg_apply]; linarith
    · rw [h6 j]; exact neg_nonpos.mpr (hsI j)

/-- Convexity of the outer feasible set `X`. -/
theorem convex_outerSet : Convex ℝ P.outerSet := by
  intro x hx y hy a b ha hb hab; rw [P.mem_outerSet_iff] at hx hy ⊢
  exact ⟨by rw [mulVec_add, mulVec_smul, mulVec_smul, hx.1, hy.1, ← add_smul, hab, one_smul],
    fun i ↦ add_nonneg (mul_nonneg ha (hx.2 i)) (mul_nonneg hb (hy.2 i))⟩

/-- Convexity of the feasible set of `(QP)`. -/
theorem convex_auxQPSet : Convex ℝ P.auxQPSet := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hfeas := Optimization.convex_qpFeasibleSet P.auxQPMat P.auxQPRhs
    (P.isQPFeasible_auxQP_iff.mpr hz₁) (P.isQPFeasible_auxQP_iff.mpr hz₂) ha hb hab
  have hlin : toQPVec n m q (a • z₁ + b • z₂) = a • toQPVec n m q z₁ + b • toQPVec n m q z₂ :=
    by ext (i | j | k | l) <;> rfl
  rwa [Optimization.mem_qpFeasibleSet_iff, ← hlin, P.isQPFeasible_auxQP_iff] at hfeas

/-- Remark 2.4 (`rem:AI=0`): when `A_I = 0`, the optimal value function `φ` is convex on `X`. -/
theorem optimalValue_convexOn_of_AI_eq_zero (hAI : P.AI = 0) :
    ConvexOn ℝ P.outerSet P.optimalValue := by
  refine ⟨P.convex_outerSet, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨yStar, hyStar⟩ := P.nonempty_innerOptSet (P.convex_outerSet hx₁ hx₂ ha hb hab)
  have hyStar1 : yStar ∈ P.innerSet x₁ := by
    have hf := hyStar.1; rw [P.mem_innerSet_iff] at hf ⊢; simpa [hAI] using hf
  have hyStar2 : yStar ∈ P.innerSet x₂ := by
    have hf := hyStar.1; rw [P.mem_innerSet_iff] at hf ⊢; simpa [hAI] using hf
  have hconv : ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ P.obj x yStar) := by
    have hfun : (fun x : Fin n → ℝ ↦ P.obj x yStar) = fun x ↦
        Optimization.qpObj P.Q11 (P.Q12 *ᵥ yStar + P.cx) x +
          (P.cy ⬝ᵥ yStar - (1 / 2 : ℝ) * (yStar ⬝ᵥ (P.Q22 *ᵥ yStar))) := by
      ext x
      rw [P.obj_def, Optimization.qpObj_def, add_dotProduct, dotProduct_comm (P.Q12 *ᵥ yStar)]
      ring
    rw [hfun]; exact (Optimization.convexOn_qpObj_of_posSemidef P.Q11_posSemidef _).add_const _
  have h1 := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  calc P.optimalValue (a • x₁ + b • x₂)
      = P.obj (a • x₁ + b • x₂) yStar := P.optimalValue_eq_of_mem_innerOptSet hyStar
    _ ≤ a * P.obj x₁ yStar + b * P.obj x₂ yStar := h1
    _ ≤ a * P.optimalValue x₁ + b * P.optimalValue x₂ := add_le_add
        (mul_le_mul_of_nonneg_left (P.obj_le_optimalValue hx₁ hyStar1) ha)
        (mul_le_mul_of_nonneg_left (P.obj_le_optimalValue hx₂ hyStar2) hb)

/-- Remark 2.4 (`rem:AI=0`): when `A_I = 0`, `φ_D` is convex on `X`. -/
theorem dualOptimalValue_convexOn_of_AI_eq_zero (hAI : P.AI = 0) :
    ConvexOn ℝ P.outerSet P.dualOptimalValue :=
  (P.optimalValue_convexOn_of_AI_eq_zero hAI).congr fun _ hx ↦ P.optimalValue_eq_dualOptimalValue hx

/-- Remark 2.4 (`rem:AI=0`): when `A_I = 0`, `(QP)` is a convex QP with convex objective
`dualObj` on the affine polyhedron `auxQPSet`. -/
theorem dualObj_convexOn_of_AI_eq_zero (hAI : P.AI = 0) : ConvexOn ℝ P.auxQPSet
    (fun z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦
      P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hf1 : ConvexOn ℝ Set.univ (fun z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦
      Optimization.qpObj P.Q11 P.cx z.1) := ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
    simpa using (Optimization.convexOn_qpObj_of_posSemidef P.Q11_posSemidef P.cx).2
      (Set.mem_univ z₁.1) (Set.mem_univ z₂.1) ha hb hab⟩
  have hf2 : ConvexOn ℝ Set.univ (fun z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦
      Optimization.qpObj P.Q22 0 z.2.1) := ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
    simpa using (Optimization.convexOn_qpObj_of_posSemidef P.Q22_posSemidef 0).2
      (Set.mem_univ z₁.2.1) (Set.mem_univ z₂.2.1) ha hb hab⟩
  have hf3 : ConvexOn ℝ Set.univ (fun z : (Fin n → ℝ) × (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) ↦
      (-P.bI) ⬝ᵥ z.2.2.1) := ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ _ ↦ le_of_eq <| by
    simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, dotProduct_add,
      dotProduct_smul, smul_eq_mul]⟩
  refine ((hf1.add hf2).add hf3).subset (Set.subset_univ _) P.convex_auxQPSet |>.congr
    fun z _ ↦ ?_
  simp only [Pi.add_apply, P.dualObj_def, Optimization.qpObj_def, hAI, Matrix.zero_mulVec,
    zero_sub, dotProduct_neg, zero_dotProduct, zero_add, neg_dotProduct,
    dotProduct_comm z.2.2.1 P.bI]; ring

/-- Remark 2.4 (`rem:AI=0`): when `A_I = 0`, local and global optimality coincide for `(P_O)`. -/
theorem isLocalOptimal_iff_isGlobalOptimal_of_AI_eq_zero (hAI : P.AI = 0) {xBar : Fin n → ℝ} :
    P.IsLocalOptimal xBar ↔ P.IsGlobalOptimal xBar :=
  ⟨fun ⟨hx, hloc⟩ ↦
    ⟨hx, IsMinOn.of_isLocalMinOn_of_convexOn hx hloc (P.optimalValue_convexOn_of_AI_eq_zero hAI)⟩,
    fun h ↦ h.isLocalOptimal⟩

/-- Remark 2.4 (`rem:AI=0`): when `A_I = 0`, local and global optimality coincide for `(QP)`. -/
theorem isAuxQPLocalOpt_iff_isAuxQPGlobalOpt_of_AI_eq_zero (hAI : P.AI = 0)
    {xBar : Fin n → ℝ} {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} :
    P.IsAuxQPLocalOpt xBar t ↔ P.IsAuxQPGlobalOpt xBar t :=
  ⟨fun ⟨hz, hloc⟩ ↦
    ⟨hz, IsMinOn.of_isLocalMinOn_of_convexOn hz hloc (P.dualObj_convexOn_of_AI_eq_zero hAI)⟩,
    fun h ↦ h.isAuxQPLocalOpt⟩

/-- Remark 2.4 (`rem:AI=0`): when `A_I = 0`, local optimality for `(QP)` implies local optimality
for `(P_O)` without requiring inner semicontinuity of `S_D`. -/
theorem isLocalOptimal_of_isAuxQPLocalOpt_of_AI_eq_zero (hAI : P.AI = 0)
    {xBar : Fin n → ℝ} {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)}
    (hloc : P.IsAuxQPLocalOpt xBar t) : P.IsLocalOptimal xBar :=
  (P.isGlobalOptimal_of_isAuxQPGlobalOpt
    ((P.isAuxQPLocalOpt_iff_isAuxQPGlobalOpt_of_AI_eq_zero hAI).mp hloc)).isLocalOptimal

/-- Remark 2.4 (`rem:AI=0`): when `A_I = 0`, `(P_O)` and `(QP)` are locally equivalent without
requiring inner semicontinuity of `S_D`. -/
theorem isLocalOptimal_iff_exists_isAuxQPLocalOpt_of_AI_eq_zero (hAI : P.AI = 0)
    {xBar : Fin n → ℝ} : P.IsLocalOptimal xBar ↔
      ∃ t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ), P.IsAuxQPLocalOpt xBar t :=
  ⟨fun hloc ↦ let ⟨t, ht⟩ := P.nonempty_dualInnerOptSet hloc.1
    ⟨t, P.isAuxQPLocalOpt_of_isLocalOptimal hloc t ht⟩,
    fun ⟨_, hloc⟩ ↦ P.isLocalOptimal_of_isAuxQPLocalOpt_of_AI_eq_zero hAI hloc⟩

/-! ### 5. KKT Stationarity Derivation Without CQ (Corollary 2.5) -/

private lemma auxQPMat_transpose_mulVec
    (lam : ((Fin p ⊕ Fin p) ⊕ Fin n ⊕ (Fin m ⊕ Fin m) ⊕ Fin m) → ℝ) :
    let lamO : Fin p → ℝ := fun r ↦ lam (Sum.inl (Sum.inl r)) - lam (Sum.inl (Sum.inr r))
    let sO : Fin n → ℝ := fun i ↦ lam (Sum.inr (Sum.inl i))
    let gamma : Fin m → ℝ := fun j ↦ lam (Sum.inr (Sum.inr (Sum.inl (Sum.inl j)))) -
      lam (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
    let tau : Fin m → ℝ := fun l ↦ lam (Sum.inr (Sum.inr (Sum.inr l)))
    (∀ i, (P.auxQPMatᵀ *ᵥ lam) (Sum.inl i) = (P.AOᵀ *ᵥ lamO) i - sO i + (P.Q12 *ᵥ gamma) i) ∧
    (∀ j, (P.auxQPMatᵀ *ᵥ lam) (Sum.inr (Sum.inl j)) = -(P.Q22 *ᵥ gamma) j) ∧
    (∀ k, (P.auxQPMatᵀ *ᵥ lam) (Sum.inr (Sum.inr (Sum.inl k))) = (P.BI *ᵥ gamma) k) ∧
    (∀ l, (P.auxQPMatᵀ *ᵥ lam) (Sum.inr (Sum.inr (Sum.inr l))) = gamma l - tau l) := by
  intro lamO sO gamma tau; refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, fun l ↦ ?_⟩
  · simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, auxQPMat, of_apply,
      zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply]
    simp [lamO, sO, gamma, mul_sub, Finset.sum_sub_distrib]; ring
  · simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, auxQPMat, of_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j' _ ↦ by
      rw [← congr_fun (congr_fun P.Q22_isSymm.eq j') j]; dsimp [gamma]; ring
  · simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, auxQPMat, of_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [gamma]; ring
  · simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, auxQPMat, of_apply,
      zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply]
    simp [gamma, tau, sub_eq_add_neg]

/-- Any local optimal solution `(x̄, ȳ, λ̄_I, s̄_I)` of `(QP)` yields a joint KKT point
`(x̄, γ, λ_O, s_O, λ̄_I, s̄_I)` where the bi-dual multiplier `γ` satisfies `Q_22 ȳ = Q_22 γ` and
`γ ∈ S(x̄)` (hence `P.IsStationaryWith x̄ γ`). -/
theorem isStationaryWith_of_isAuxQPLocalOpt {xBar : Fin n → ℝ}
    {t : (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ)} (hloc : P.IsAuxQPLocalOpt xBar t) :
    ∃ gamma : Fin m → ℝ, P.IsStationaryWith xBar gamma ∧ P.Q22 *ᵥ t.1 = P.Q22 *ᵥ gamma ∧
      ∃ lamO sO, P.JointKKT xBar gamma lamO sO t.2.1 t.2.2 := by
  rcases t with ⟨yBar, lamIBar, sIBar⟩; obtain ⟨hzQP, hmin⟩ := hloc
  let wBar := toQPVec n m q (xBar, yBar, lamIBar, sIBar)
  have hwFeas := P.isQPFeasible_auxQP_iff.mpr hzQP
  have hwMin : IsLocalMinOn (Optimization.qpObj P.auxQPHessian P.auxQPGrad)
      (Optimization.qpFeasibleSet P.auxQPMat P.auxQPRhs) wBar := by
    change ∀ᶠ z in 𝓝[P.auxQPSet] (xBar, yBar, lamIBar, sIBar),
      P.dualObj xBar yBar lamIBar sIBar ≤ P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2 at hmin
    change ∀ᶠ w in 𝓝[Optimization.qpFeasibleSet P.auxQPMat P.auxQPRhs] wBar,
      Optimization.qpObj P.auxQPHessian P.auxQPGrad wBar ≤
        Optimization.qpObj P.auxQPHessian P.auxQPGrad w
    rw [nhdsWithin, Filter.eventually_inf_principal] at hmin ⊢
    have hpre0 : {z | z ∈ P.auxQPSet → P.dualObj xBar yBar lamIBar sIBar ≤
        P.dualObj z.1 z.2.1 z.2.2.1 z.2.2.2} ∈ 𝓝 (ofQPVec n m q wBar) := by
      rw [ofQPVec_toQPVec]; exact hmin
    filter_upwards [(continuous_ofQPVec n m q).continuousAt.preimage_mem_nhds hpre0] with w hw hf
    rw [Optimization.mem_qpFeasibleSet_iff, ← toQPVec_ofQPVec n m q w,
      P.isQPFeasible_auxQP_iff] at hf
    have hle := hw hf
    rwa [← toQPVec_ofQPVec n m q w, P.qpObj_auxQP_eq_dualObj, P.qpObj_auxQP_eq_dualObj]
  obtain ⟨lam, hkkt⟩ :=
    Optimization.exists_isQPKKT_of_isLocalMinOn P.auxQPHessian_isSymm hwFeas hwMin
  let lamO : Fin p → ℝ := fun r ↦ lam (Sum.inl (Sum.inl r)) - lam (Sum.inl (Sum.inr r))
  let sO : Fin n → ℝ := fun i ↦ lam (Sum.inr (Sum.inl i))
  let gamma : Fin m → ℝ := fun j ↦ lam (Sum.inr (Sum.inr (Sum.inl (Sum.inl j)))) -
    lam (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
  let tau : Fin m → ℝ := fun l ↦ lam (Sum.inr (Sum.inr (Sum.inr l)))
  obtain ⟨hH1, hH2, hH3, hH4⟩ := P.auxQPHessian_mulVec xBar yBar lamIBar sIBar
  obtain ⟨hA1, hA2, hA3, hA4⟩ := P.auxQPMat_transpose_mulVec lam
  obtain ⟨_, _, hM3, _, _, hM6⟩ := P.auxQPMat_mulVec xBar yBar lamIBar sIBar
  have hstat := hkkt.stationarity
  have hQ22 : P.Q22 *ᵥ yBar = P.Q22 *ᵥ gamma := funext fun j ↦ by
    have hj := congr_fun hstat (Sum.inr (Sum.inl j))
    simp only [Pi.add_apply, Pi.zero_apply, auxQPGrad] at hj; rw [hH2 j, hA2 j] at hj; linarith
  have hgt : gamma = tau := funext fun l ↦ by
    have hl := congr_fun hstat (Sum.inr (Sum.inr (Sum.inr l)))
    simp only [Pi.add_apply, Pi.zero_apply, auxQPGrad] at hl; rw [hH4 l, hA4 l] at hl; linarith
  have hInnerFeas : gamma ∈ P.innerSet xBar := ⟨funext fun k ↦ by
    have hk := congr_fun hstat (Sum.inr (Sum.inr (Sum.inl k)))
    simp only [Pi.add_apply, Pi.zero_apply, auxQPGrad] at hk; rw [hH3 k, hA3 k] at hk
    simp only [Pi.add_apply]; linarith,
    fun j ↦ by rw [hgt]; exact hkkt.lam_nonneg (Sum.inr (Sum.inr (Sum.inr j)))⟩
  have hInn : P.InnerKKT xBar gamma lamIBar sIBar := ⟨hInnerFeas, hzQP.2.2, fun j ↦ by
    have hc := hkkt.comp_slack (Sum.inr (Sum.inr (Sum.inr j)))
    rw [hM6 j] at hc; simp only [auxQPRhs, sub_zero, mul_neg, neg_eq_zero] at hc
    rw [hgt]; linarith,
    funext fun j ↦ by
      have hyStat := congr_fun hzQP.2.1 j; have hQ := congr_fun hQ22 j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hyStat ⊢; linarith⟩
  have hOut : P.OuterKKT xBar gamma lamO sO lamIBar :=
    ⟨hzQP.1, fun i ↦ hkkt.lam_nonneg (Sum.inr (Sum.inl i)), fun i ↦ by
      have hc := hkkt.comp_slack (Sum.inr (Sum.inl i))
      rw [hM3 i] at hc; simp only [auxQPRhs, sub_zero, mul_neg, neg_eq_zero] at hc; linarith,
      funext fun i ↦ by
        have hi := congr_fun hstat (Sum.inl i)
        simp only [Pi.add_apply, Pi.zero_apply, auxQPGrad] at hi; rw [hH1 i, hA1 i] at hi
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; linarith⟩
  exact ⟨gamma, ⟨P.mem_innerOptSet_of_innerKKT hInn, lamO, sO, lamIBar, sIBar, hOut, hInn⟩,
    hQ22, lamO, sO, hOut, hInn⟩

/-- Corollary 2.5 (`theo:NecessaryOptCond-withoutCQ`): every local optimal solution `x̄` of `(P_O)`
is stationary in the sense of Definition 1.2, without any constraint qualification. -/
theorem isStationary_of_isLocalOptimal {xBar : Fin n → ℝ} (hloc : P.IsLocalOptimal xBar) :
    P.IsStationary xBar := by
  obtain ⟨t, ht⟩ := P.nonempty_dualInnerOptSet hloc.1
  obtain ⟨gamma, hstat, _⟩ :=
    P.isStationaryWith_of_isAuxQPLocalOpt (P.isAuxQPLocalOpt_of_isLocalOptimal hloc t ht)
  exact ⟨gamma, hstat⟩

/-- Concrete witness of the concluding remark of Section 2.1 on `runningExample 3`:
for `x̄ = (4, 0)`, `ȳ = (4, -1, -1)` yields an optimal `(QP)` point `(x̄, ȳ, λ̄_I, s̄_I)` with
`ȳ ∉ Y(x̄)`, whereas the bi-dual multiplier `γ = (4, 0, 1)` satisfies `Q_22 ȳ = Q_22 γ`,
`γ ∈ S(x̄)`, and `IsStationaryWith x̄ γ`. -/
theorem runningExample_auxQPOpt_bidual_witness :
    let P := runningExample 3
    let xBar : Fin 2 → ℝ := ![4, 0]; let yBar : Fin 3 → ℝ := ![4, -1, -1]
    let lamIBar : Fin 2 → ℝ := ![-8 / 3, 0]; let sIBar : Fin 3 → ℝ := ![0, 8 / 3, 0]
    let gamma : Fin 3 → ℝ := ![4, 0, 1]
    P.IsAuxQPGlobalOpt xBar (yBar, lamIBar, sIBar) ∧ yBar ∉ P.innerSet xBar ∧
      ¬ P.IsStationaryWith xBar yBar ∧ gamma ∈ P.innerOptSet xBar ∧
      P.IsStationaryWith xBar gamma ∧ P.Q22 *ᵥ yBar = P.Q22 *ᵥ gamma := by
  intro P xBar yBar lamIBar sIBar gamma
  have hQ11 : P.Q11 = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := rfl
  have hQ22 : P.Q22 = Matrix.of ![![(4 / 3 : ℝ), 0, 0], ![0, 0, 0], ![0, 0, 0]] := rfl
  have hQ12 : P.Q12 = 0 := rfl; have hcx : P.cx = ![(-3 : ℝ), 0] := rfl
  have hcy : P.cy = ![(8 / 3 : ℝ), 0, 0] := rfl; have hAO : P.AO = Matrix.of ![![(1 : ℝ), 1]] := rfl
  have hbO : P.bO = fun _ ↦ 4 := rfl; have hAI : P.AI = Matrix.of ![![(1 : ℝ), 0], ![-1, 0]] := rfl
  have hBI : P.BI = Matrix.of ![![(-1 : ℝ), 1, 0], ![1, 0, 1]] := rfl
  have hbI : P.bI = ![(0 : ℝ), 1] := rfl
  have hxBar : xBar ∈ P.outerSet := ⟨funext fun i ↦ by
    fin_cases i; simp only [hAO, hbO, xBar, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num,
    fun i ↦ by fin_cases i <;> norm_num [xBar]⟩
  have hdual_eval : ∀ x y' lamI sI, P.dualObj x y' lamI sI =
      (2 / 3 : ℝ) * (y' 0) ^ 2 + (lamI 0 - lamI 1) * x 0 - lamI 1 +
        (1 / 2 : ℝ) * (x 0) ^ 2 - 3 * x 0 := fun x y' lamI sI ↦ by
    simp only [P.dualObj_def, hQ22, hAI, hbI, hQ11, hcx, Pi.sub_apply, mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have htFeas : (yBar, lamIBar, sIBar) ∈ P.dualInnerSet xBar := ⟨funext fun j ↦ by
    fin_cases j <;>
      simp only [hQ22, hQ12, hcy, hBI, yBar, lamIBar, sIBar, Pi.add_apply, Pi.neg_apply,
        Matrix.transpose_zero, Matrix.zero_mulVec, Matrix.transpose_apply, mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num,
    fun j ↦ by fin_cases j <;> norm_num [sIBar]⟩
  have hval : P.dualObj xBar yBar lamIBar sIBar = -4 := by
    rw [hdual_eval]; norm_num [xBar, yBar, lamIBar]
  have hglob : P.IsAuxQPGlobalOpt xBar (yBar, lamIBar, sIBar) :=
    P.isAuxQPGlobalOpt_iff_forall.mpr ⟨hxBar, htFeas, fun x ⟨hxEq, hxnn⟩ y' ⟨hstat, hsInn⟩ ↦ by
      have hxSum : x 0 + x 1 = 4 := by
        simpa only [hAO, hbO, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] using congr_fun hxEq 0
      have hx0 : 0 ≤ x 0 := hxnn 0; have hx1 : 0 ≤ x 1 := hxnn 1
      have h0 := congr_fun hstat 0; have h1 := congr_fun hstat 1; have h2 := congr_fun hstat 2
      simp only [hQ22, hQ12, hcy, hBI, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
        Matrix.transpose_zero, Matrix.zero_mulVec, Matrix.transpose_apply, mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      have hlam1 : y'.2.1 1 = -y'.2.2 2 := by linarith
      have hdiff : y'.2.1 0 - y'.2.1 1 = -(4 / 3 : ℝ) * y'.1 0 + 8 / 3 + y'.2.2 0 := by linarith
      have hobj : P.dualObj x y'.1 y'.2.1 y'.2.2 = (2 / 3 : ℝ) * (y'.1 0 - x 0) ^ 2 +
          y'.2.2 0 * x 0 + y'.2.2 2 + (1 / 6 : ℝ) * (4 - x 0) * (x 0 + 6) - 4 := by
        rw [hdual_eval, hdiff, hlam1]; ring
      rw [hval, hobj]
      linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) * (y'.1 0 - x 0) ^ 2 by positivity,
        mul_nonneg (hsInn 0) hx0, hsInn 2,
        show (0 : ℝ) ≤ (1 / 6 : ℝ) * (4 - x 0) * (x 0 + 6) by nlinarith]⟩
  have hyNotIn : yBar ∉ P.innerSet xBar := fun hy ↦ by have h1 := hy.2 1; norm_num [yBar] at h1
  have hstatGamma : P.IsStationaryWith xBar gamma :=
    runningExample_stationary (by norm_num : (4 / 3 : ℝ) < 3)
  have hQ22eq : P.Q22 *ᵥ yBar = P.Q22 *ᵥ gamma := by
    ext j; fin_cases j <;>
      simp only [hQ22, yBar, gamma, mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
  exact ⟨hglob, hyNotIn, fun h ↦ hyNotIn h.1.1, hstatGamma.1, hstatGamma, hQ22eq⟩

end AuxiliaryQP

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
