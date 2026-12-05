module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Tanınmış, Elisabeth Gaar, Jon
   Lee, Ivana Ljubić, Markus Sinnl, "On solving integer bilevel optimization problems with a
   non-convex quadratic follower objective function using disjunctive cuts", arXiv:2610.01197,
   https://arxiv.org/abs/2610.01197v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01197.BilevelFreeSets

import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Improving-Direction Disjunctive Cuts, Node Relaxations, and CGLP Formulations

This module formalizes the linear disjuncts derived from `T⁺(Δŷ)`, branch-and-cut node relaxations,
and the primal and dual cut generating linear programs (both on arbitrary active disjunct subsets
and on the full disjunct index set) from Sections 2.4, 2.5, and 4.3 of Tanınmış, Gaar, Lee,
Ljubić, and Sinnl (`arXiv:2610.01197`).

## Main declarations

- `DisjunctIdx`, `card_disjunctIdx`: unified disjunct index type of cardinality `m₂ + 2 n₂ + 1`.
- `ILPQILP.disjunctRowG`, `ILPQILP.disjunctRowH`, `ILPQILP.disjunctRhs`, `ILPQILP.disjunctObj`,
  `ILPQILP.disjunctFollower`, `ILPQILP.disjunctLo`, `ILPQILP.disjunctHi`, `ILPQILP.disjunct`,
  `ILPQILP.disjunctSetFollower`, `ILPQILP.disjunctSetLo`, `ILPQILP.disjunctSetHi`: unified linear
  disjunct representations `G_k x + H_k y - s_k ≥ 0` and disjunct families.
- `ILPQILP.feasibleSet_subset_iUnion_disjunct`,
  `ILPQILP.not_mem_disjunct_of_mem_interior_tPlus_of_mem_slrRel`: bilevel-feasible coverage by the
  union of disjuncts and exclusion of `int(T⁺(Δŷ)) ∩ ccrSLR` from every disjunct.
- `CGLPCut`, `NodeRelaxation`, `NodeRelaxation.carrier`, `NodeRelaxation.addCut`,
  `ILPQILP.rootNodeRelaxation`: cut hyperplanes and branch-and-cut node relaxations `P ⊆ ccrSLR`.
- `CGLPPrimalSol`, `CGLPDualMult`, `NodeRelaxation.IsCGLPPrimalFeasibleOn`,
  `NodeRelaxation.IsCGLPPrimalFeasible`, `NodeRelaxation.IsCGLPDualFeasibleOn`,
  `NodeRelaxation.IsCGLPDualFeasible`, `NodeRelaxation.IsCGLPNormFeasibleOn`,
  `NodeRelaxation.IsCGLPNormFeasible`: primal extended formulation and unnormalized /
  `L₁`-normalized dual CGLP feasibility predicates.
- `NodeRelaxation.IsCGLPDualFeasibleOn.valid_on_convexHull`,
  `NodeRelaxation.IsCGLPDualFeasible.valid_on_convexHull`,
  `NodeRelaxation.IsCGLPDualFeasible.valid_on_feasibleSet_inter`,
  `NodeRelaxation.cglp_weak_duality_on`, `NodeRelaxation.cglp_weak_duality`,
  `NodeRelaxation.not_mem_convexHull_disjunct_of_extremePoint_on`,
  `NodeRelaxation.not_mem_convexHull_disjunct_of_extremePoint`: cut validity, weak LP duality, and
  extreme-point separation from the disjunctive convex hull.

## Source correspondence

- `\label{sec:CGLP}`, and `\label{tab:disjunction_mapping}` (`arxiv.tex`
  lines 411–462): `DisjunctIdx`, `card_disjunctIdx`, `ILPQILP.disjunctRowG`,
  `ILPQILP.disjunctRowH`, `ILPQILP.disjunctRhs`, `ILPQILP.disjunctObj`,
  `ILPQILP.disjunctFollower`, `ILPQILP.disjunctLo`, `ILPQILP.disjunctHi`, `ILPQILP.disjunct`,
  `ILPQILP.disjunctSetFollower`, `ILPQILP.disjunctSetLo`, `ILPQILP.disjunctSetHi`,
  `ILPQILP.feasibleSet_subset_iUnion_disjunct`.
- `\label{primalcglp}` and `\label{eq:CGLP}` (`arxiv.tex` lines 464–506): `CGLPCut`,
  `CGLPPrimalSol`, `CGLPDualMult`, `NodeRelaxation.IsCGLPPrimalFeasibleOn`,
  `NodeRelaxation.IsCGLPPrimalFeasible`, `NodeRelaxation.IsCGLPDualFeasibleOn`,
  `NodeRelaxation.IsCGLPDualFeasible`, `CGLPDualMult.l1NormOn`, `CGLPDualMult.l1Norm`,
  `NodeRelaxation.IsCGLPNormFeasibleOn`, `NodeRelaxation.IsCGLPNormFeasible`,
  `NodeRelaxation.cglp_weak_duality_on`, `NodeRelaxation.cglp_weak_duality`.
- `\label{sec:BC}` and `\label{previousCuts}` (`arxiv.tex` lines 512–551): `NodeRelaxation`,
  `NodeRelaxation.carrier`, `NodeRelaxation.addCut`, `ILPQILP.rootNodeRelaxation`,
  `NodeRelaxation.not_mem_convexHull_disjunct_of_extremePoint_on`,
  `NodeRelaxation.not_mem_convexHull_disjunct_of_extremePoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01197

open scoped Matrix
open Set

/-! ### Disjunct index type and unified linear disjuncts -/

/-- Unified disjunct index type covering the objective disjunct, `m₂` lower-level constraint
disjuncts, `n₂` lower-bound disjuncts, and `n₂` upper-bound disjuncts. -/
inductive DisjunctIdx (m₂ n₂ : ℕ) : Type
  /-- Objective comparison disjunct index. -/
  | obj : DisjunctIdx m₂ n₂
  /-- Lower-level linear constraint disjunct index `i : Fin m₂`. -/
  | follower (i : Fin m₂) : DisjunctIdx m₂ n₂
  /-- Follower variable lower-bound disjunct index `j : Fin n₂`. -/
  | lo (j : Fin n₂) : DisjunctIdx m₂ n₂
  /-- Follower variable upper-bound disjunct index `j : Fin n₂`. -/
  | hi (j : Fin n₂) : DisjunctIdx m₂ n₂
  deriving DecidableEq

/-- Finite enumeration of `DisjunctIdx m₂ n₂`. -/
instance instFintypeDisjunctIdx (m₂ n₂ : ℕ) : Fintype (DisjunctIdx m₂ n₂) where
  elems :=
    let s0 : Finset (DisjunctIdx m₂ n₂) := {DisjunctIdx.obj}
    let s1 : Finset (DisjunctIdx m₂ n₂) := Finset.univ.image DisjunctIdx.follower
    let s2 : Finset (DisjunctIdx m₂ n₂) := Finset.univ.image DisjunctIdx.lo
    let s3 : Finset (DisjunctIdx m₂ n₂) := Finset.univ.image DisjunctIdx.hi
    s0 ∪ s1 ∪ s2 ∪ s3
  complete k := by
    cases k <;> simp

/-- `DisjunctIdx m₂ n₂` is always inhabited by the objective disjunct `.obj`. -/
instance instNonemptyDisjunctIdx (m₂ n₂ : ℕ) : Nonempty (DisjunctIdx m₂ n₂) := ⟨.obj⟩

/-- The total number of disjuncts in `DisjunctIdx m₂ n₂` is `m₂ + 2 * n₂ + 1`. -/
@[simp]
theorem card_disjunctIdx (m₂ n₂ : ℕ) :
    Fintype.card (DisjunctIdx m₂ n₂) = m₂ + 2 * n₂ + 1 := by
  let e : DisjunctIdx m₂ n₂ ≃ Unit ⊕ Fin m₂ ⊕ Fin n₂ ⊕ Fin n₂ :=
    { toFun := fun
        | .obj => Sum.inl ()
        | .follower i => Sum.inr (Sum.inl i)
        | .lo j => Sum.inr (Sum.inr (Sum.inl j))
        | .hi j => Sum.inr (Sum.inr (Sum.inr j))
      invFun := fun
        | Sum.inl () => .obj
        | Sum.inr (Sum.inl i) => .follower i
        | Sum.inr (Sum.inr (Sum.inl j)) => .lo j
        | Sum.inr (Sum.inr (Sum.inr j)) => .hi j
      left_inv k := by cases k <;> rfl
      right_inv x := by rcases x with ⟨⟩ | i | j | j <;> rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum]
  ring

section DisjunctDefs

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

/-- Leader-variable coefficient row `G_k ∈ ℝ^{n₁}` for disjunct `k`. -/
def ILPQILP.disjunctRowG (k : DisjunctIdx m₂ n₂) : Fin n₁ → ℝ :=
  match k with
  | .obj => 0
  | .follower i => fun j ↦ -(P.A i j : ℝ)
  | .lo _ => 0
  | .hi _ => 0

@[simp]
lemma ILPQILP.disjunctRowG_obj : P.disjunctRowG .obj = 0 := by rfl

@[simp]
lemma ILPQILP.disjunctRowG_follower (i : Fin m₂) :
    P.disjunctRowG (.follower i) = fun j ↦ -(P.A i j : ℝ) := by rfl

@[simp]
lemma ILPQILP.disjunctRowG_lo (j : Fin n₂) : P.disjunctRowG (.lo j) = 0 := by rfl

@[simp]
lemma ILPQILP.disjunctRowG_hi (j : Fin n₂) : P.disjunctRowG (.hi j) = 0 := by rfl

/-- Follower-variable coefficient row `H_k ∈ ℝ^{n₂}` for disjunct `k` and direction `Δŷ`. -/
def ILPQILP.disjunctRowH (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) : Fin n₂ → ℝ :=
  match k with
  | .obj => (2 : ℝ) • ((P.R.map Int.cast) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
  | .follower i => fun j ↦ -(P.B i j : ℝ)
  | .lo j => Pi.single j (-1 : ℝ)
  | .hi j => Pi.single j (1 : ℝ)

@[simp]
lemma ILPQILP.disjunctRowH_obj (Δŷ : Fin n₂ → ℤ) :
    P.disjunctRowH Δŷ .obj =
      (2 : ℝ) • ((P.R.map Int.cast) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) := by rfl

@[simp]
lemma ILPQILP.disjunctRowH_follower (Δŷ : Fin n₂ → ℤ) (i : Fin m₂) :
    P.disjunctRowH Δŷ (.follower i) = fun j ↦ -(P.B i j : ℝ) := by rfl

@[simp]
lemma ILPQILP.disjunctRowH_lo (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) :
    P.disjunctRowH Δŷ (.lo j) = Pi.single j (-1 : ℝ) := by rfl

@[simp]
lemma ILPQILP.disjunctRowH_hi (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) :
    P.disjunctRowH Δŷ (.hi j) = Pi.single j (1 : ℝ) := by rfl

/-- Right-hand side scalar `s_k ∈ ℝ` for disjunct `k` and direction `Δŷ`. -/
def ILPQILP.disjunctRhs (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) : ℝ :=
  match k with
  | .obj =>
      -((Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ
          ((P.R.map Int.cast) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) +
        (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
  | .follower i =>
      -(P.f i : ℝ) + (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) i + 1
  | .lo j => -(P.ℓ j : ℝ) + (Δŷ j : ℝ) + 1
  | .hi j => (P.u j : ℝ) - (Δŷ j : ℝ) + 1

@[simp]
lemma ILPQILP.disjunctRhs_obj (Δŷ : Fin n₂ → ℤ) :
    P.disjunctRhs Δŷ .obj =
      -((Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ
          ((P.R.map Int.cast) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) +
        (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) := by rfl

@[simp]
lemma ILPQILP.disjunctRhs_follower (Δŷ : Fin n₂ → ℤ) (i : Fin m₂) :
    P.disjunctRhs Δŷ (.follower i) =
      -(P.f i : ℝ) + (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) i + 1 := by rfl

@[simp]
lemma ILPQILP.disjunctRhs_lo (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) :
    P.disjunctRhs Δŷ (.lo j) = -(P.ℓ j : ℝ) + (Δŷ j : ℝ) + 1 := by rfl

@[simp]
lemma ILPQILP.disjunctRhs_hi (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) :
    P.disjunctRhs Δŷ (.hi j) = (P.u j : ℝ) - (Δŷ j : ℝ) + 1 := by rfl

/-- Objective linear disjunct `D₀(Δŷ) = {(x, y) | 2 Δŷᵀ R y ≥ -Δŷᵀ R Δŷ - gᵀ Δŷ}`. -/
def ILPQILP.disjunctObj (Δŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | P.disjunctRhs Δŷ .obj ≤ P.disjunctRowH Δŷ .obj ⬝ᵥ z.2}

/-- Lower-level linear disjunct `Dᵢ(Δŷ) = {(x, y) | -Aᵢ x - Bᵢ y ≥ -fᵢ + Bᵢ Δŷ + 1}`. -/
def ILPQILP.disjunctFollower (Δŷ : Fin n₂ → ℤ) (i : Fin m₂) :
    Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | -(P.f i : ℝ) + (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) i + 1 ≤
      -(P.A.map Int.cast *ᵥ z.1) i - (P.B.map Int.cast *ᵥ z.2) i}

/-- Lower-bound linear disjunct `D_j^ℓ(Δŷ) = {(x, y) | -y_j ≥ -ℓ_j + Δŷ_j + 1}`. -/
def ILPQILP.disjunctLo (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | -(P.ℓ j : ℝ) + (Δŷ j : ℝ) + 1 ≤ -z.2 j}

/-- Upper-bound linear disjunct `D_j^u(Δŷ) = {(x, y) | y_j ≥ u_j - Δŷ_j + 1}`. -/
def ILPQILP.disjunctHi (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | (P.u j : ℝ) - (Δŷ j : ℝ) + 1 ≤ z.2 j}

/-- Union `D(Δŷ) = ⋃ᵢ Dᵢ(Δŷ)` of lower-level constraint disjuncts. -/
def ILPQILP.disjunctSetFollower (Δŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  ⋃ i : Fin m₂, P.disjunctFollower Δŷ i

/-- Union `D^ℓ(Δŷ) = ⋃ⱼ D_j^ℓ(Δŷ)` of lower-bound disjuncts. -/
def ILPQILP.disjunctSetLo (Δŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  ⋃ j : Fin n₂, P.disjunctLo Δŷ j

/-- Union `D^u(Δŷ) = ⋃ⱼ D_j^u(Δŷ)` of upper-bound disjuncts. -/
def ILPQILP.disjunctSetHi (Δŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  ⋃ j : Fin n₂, P.disjunctHi Δŷ j

/-- Unified half-space disjunct `D_k(Δŷ) = {(x, y) | G_k x + H_k y - s_k ≥ 0}`. -/
def ILPQILP.disjunct (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) :
    Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | P.disjunctRhs Δŷ k ≤ P.disjunctRowG k ⬝ᵥ z.1 + P.disjunctRowH Δŷ k ⬝ᵥ z.2}

lemma ILPQILP.disjunct_def (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) :
    P.disjunct Δŷ k =
      {z | P.disjunctRhs Δŷ k ≤ P.disjunctRowG k ⬝ᵥ z.1 + P.disjunctRowH Δŷ k ⬝ᵥ z.2} := by
  rfl

@[simp]
lemma ILPQILP.mem_disjunct_iff {Δŷ : Fin n₂ → ℤ} {k : DisjunctIdx m₂ n₂}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.disjunct Δŷ k ↔
      P.disjunctRhs Δŷ k ≤ P.disjunctRowG k ⬝ᵥ z.1 + P.disjunctRowH Δŷ k ⬝ᵥ z.2 := by
  rfl

@[simp]
lemma ILPQILP.disjunct_obj_eq (Δŷ : Fin n₂ → ℤ) :
    P.disjunct Δŷ .obj = P.disjunctObj Δŷ := by
  ext z
  simp [disjunct, disjunctObj]

@[simp]
lemma ILPQILP.disjunct_follower_eq (Δŷ : Fin n₂ → ℤ) (i : Fin m₂) :
    P.disjunct Δŷ (.follower i) = P.disjunctFollower Δŷ i := by
  ext z
  simp only [mem_disjunct_iff, disjunctFollower, mem_ofPred_eq, disjunctRowG_follower,
    disjunctRowH_follower, disjunctRhs_follower, Matrix.mulVec, dotProduct, Matrix.map_apply,
    neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

@[simp]
lemma ILPQILP.disjunct_lo_eq (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) :
    P.disjunct Δŷ (.lo j) = P.disjunctLo Δŷ j := by
  ext z
  simp [disjunct, disjunctLo, single_dotProduct]

@[simp]
lemma ILPQILP.disjunct_hi_eq (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) :
    P.disjunct Δŷ (.hi j) = P.disjunctHi Δŷ j := by
  ext z
  simp [disjunct, disjunctHi, single_dotProduct]

/-- Every disjunct `D_k(Δŷ)` is convex. -/
theorem ILPQILP.convex_disjunct (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) :
    Convex ℝ (P.disjunct Δŷ k) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_disjunct_iff] at hz₁ hz₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hz₁ ha
  have h2 := mul_le_mul_of_nonneg_left hz₂ hb
  have h3 : a * P.disjunctRhs Δŷ k + b * P.disjunctRhs Δŷ k = P.disjunctRhs Δŷ k := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Union over `DisjunctIdx m₂ n₂` equals `D₀(Δŷ) ∪ D(Δŷ) ∪ D^ℓ(Δŷ) ∪ D^u(Δŷ)`. -/
theorem ILPQILP.iUnion_disjunct_eq (Δŷ : Fin n₂ → ℤ) :
    (⋃ k : DisjunctIdx m₂ n₂, P.disjunct Δŷ k) =
      P.disjunctObj Δŷ ∪ P.disjunctSetFollower Δŷ ∪
        P.disjunctSetLo Δŷ ∪ P.disjunctSetHi Δŷ := by
  ext z
  simp only [mem_iUnion, mem_union, disjunctSetFollower, disjunctSetLo, disjunctSetHi]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | obj => left; left; left; simpa using hk
    | follower i => left; left; right; exact ⟨i, by simpa using hk⟩
    | lo j => left; right; exact ⟨j, by simpa using hk⟩
    | hi j => right; exact ⟨j, by simpa using hk⟩
  · rintro (((h0 | ⟨i, hi⟩) | ⟨j, hj⟩) | ⟨j, hj⟩)
    · exact ⟨.obj, by simpa using h0⟩
    · exact ⟨.follower i, by simpa using hi⟩
    · exact ⟨.lo j, by simpa using hj⟩
    · exact ⟨.hi j, by simpa using hj⟩

/-- Membership in `D₀(Δŷ)` is equivalent to `q(y) ≤ q(y + Δŷ)`. -/
theorem ILPQILP.disjunct_obj_iff_q {Δŷ : Fin n₂ → ℤ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.disjunct Δŷ .obj ↔ P.q z.2 ≤ P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) := by
  have hsymm : (P.R.map (Int.cast : ℤ → ℝ))ᵀ = P.R.map (Int.cast : ℤ → ℝ) := by
    ext a b
    have hab := congr_fun (congr_fun P.R_symm a) b
    simpa using congrArg (Int.cast : ℤ → ℝ) hab
  have hcross : (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ
      ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ z.2) =
      ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
    calc
      (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ z.2) =
          ((Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ᵥ* (P.R.map (Int.cast : ℤ → ℝ))) ⬝ᵥ z.2 :=
        Matrix.dotProduct_mulVec _ _ _
      _ = ((P.R.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
        rw [Matrix.mulVec_transpose]
      _ = ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
        rw [hsymm]
  have hq := P.q_add_sub_q z.2 (Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
  rw [mem_disjunct_iff]
  simp only [disjunctRowG_obj, zero_dotProduct, zero_add, disjunctRowH_obj, smul_dotProduct,
    smul_eq_mul, disjunctRhs_obj]
  rw [← hcross]
  constructor <;> intro h <;> linarith

/-- Membership in `Dᵢ(Δŷ)` is equivalent to `Aᵢ x + Bᵢ(y + Δŷ) ≤ fᵢ - 1`. -/
theorem ILPQILP.disjunct_follower_iff {Δŷ : Fin n₂ → ℤ} {i : Fin m₂}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.disjunct Δŷ (.follower i) ↔
      (P.A.map Int.cast *ᵥ z.1) i +
        (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i ≤ (P.f i : ℝ) - 1 := by
  rw [disjunct_follower_eq]
  simp only [disjunctFollower, mem_ofPred_eq, Matrix.mulVec_add, Pi.add_apply]
  constructor <;> intro h <;> linarith

/-- Membership in `D_j^ℓ(Δŷ)` is equivalent to `y_j + Δŷ_j ≤ ℓ_j - 1`. -/
theorem ILPQILP.disjunct_lo_iff {Δŷ : Fin n₂ → ℤ} {j : Fin n₂}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.disjunct Δŷ (.lo j) ↔ z.2 j + (Δŷ j : ℝ) ≤ (P.ℓ j : ℝ) - 1 := by
  rw [disjunct_lo_eq]
  simp only [disjunctLo, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Membership in `D_j^u(Δŷ)` is equivalent to `u_j + 1 ≤ y_j + Δŷ_j`. -/
theorem ILPQILP.disjunct_hi_iff {Δŷ : Fin n₂ → ℤ} {j : Fin n₂}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.disjunct Δŷ (.hi j) ↔ (P.u j : ℝ) + 1 ≤ z.2 j + (Δŷ j : ℝ) := by
  rw [disjunct_hi_eq]
  simp only [disjunctHi, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Equivalence between `∀ k, z ∉ D_k(Δŷ)` and strict satisfaction of all defining inequalities of
`T⁺(Δŷ)`. -/
theorem ILPQILP.not_mem_disjunct_iff_strict {Δŷ : Fin n₂ → ℤ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    (∀ k, z ∉ P.disjunct Δŷ k) ↔
      (∀ i, (P.f i : ℝ) - 1 < (P.A.map Int.cast *ᵥ z.1) i +
        (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i) ∧
      (∀ j, (P.ℓ j : ℝ) - 1 < z.2 j + (Δŷ j : ℝ) ∧ z.2 j + (Δŷ j : ℝ) < (P.u j : ℝ) + 1) ∧
      P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) < P.q z.2 := by
  constructor
  · intro hk
    refine ⟨fun i ↦ not_le.mp (mt P.disjunct_follower_iff.mpr (hk (.follower i))),
      fun j ↦ ⟨not_le.mp (mt P.disjunct_lo_iff.mpr (hk (.lo j))),
        not_le.mp (mt P.disjunct_hi_iff.mpr (hk (.hi j)))⟩,
      not_le.mp (mt P.disjunct_obj_iff_q.mpr (hk .obj))⟩
  · rintro ⟨hF, hB, hq⟩ k
    cases k with
    | obj => rw [P.disjunct_obj_iff_q]; exact not_le_of_gt hq
    | follower i => rw [P.disjunct_follower_iff]; exact not_le_of_gt (hF i)
    | lo j => rw [P.disjunct_lo_iff]; exact not_le_of_gt (hB j).1
    | hi j => rw [P.disjunct_hi_iff]; exact not_le_of_gt (hB j).2

/-- For any `Δŷ ∈ ℤ^{n₂}` with `R Δŷ ≠ 0` or `gᵀ Δŷ < 0`, every bilevel-feasible solution lies in
the union `⋃ k, D_k(Δŷ)`. -/
theorem ILPQILP.feasibleSet_subset_iUnion_disjunct {Δŷ : Fin n₂ → ℤ}
    (hdir : P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0) :
    P.feasibleSet ⊆ ⋃ k : DisjunctIdx m₂ n₂, P.disjunct Δŷ k := by
  intro z hzFeas
  rw [mem_iUnion]
  by_contra hnot
  push Not at hnot
  obtain ⟨x, y, rfl, _, _⟩ := P.mem_feasibleSet_iff.mp hzFeas
  have hzInt : (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∈
      intProd n₁ n₂ := mem_intProd_iff.mpr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  have hzT : (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∈
      P.tSet Δŷ := by
    obtain ⟨hF, hB, hq⟩ := P.not_mem_disjunct_iff_strict.mp hnot
    rw [P.mem_tSet_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩, hq⟩
    · have hi := hF i
      have hcast : ∃ m : ℤ, (m : ℝ) = (P.A.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₁) x) i +
          (P.B.map Int.cast *ᵥ (Pi.intCastAddMonoidHom (Fin n₂) y +
            Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i := by
        refine ⟨(P.A *ᵥ x) i + (P.B *ᵥ (y + Δŷ)) i, ?_⟩
        simp [Matrix.mulVec, dotProduct, Pi.intCastAddMonoidHom_apply]
      obtain ⟨m, hm⟩ := hcast
      rw [← hm] at hi ⊢
      have hm' : P.f i - 1 < m := by exact_mod_cast hi
      exact_mod_cast (show P.f i ≤ m by omega)
    · have hj := (hB j).1
      have hcast : ((y j + Δŷ j : ℤ) : ℝ) =
          Pi.intCastAddMonoidHom (Fin n₂) y j + (Δŷ j : ℝ) := by
        simp [Pi.intCastAddMonoidHom_apply]
      rw [← hcast] at hj ⊢
      have hj' : P.ℓ j - 1 < y j + Δŷ j := by exact_mod_cast hj
      exact_mod_cast (show P.ℓ j ≤ y j + Δŷ j by omega)
    · have hj := (hB j).2
      have hcast : ((y j + Δŷ j : ℤ) : ℝ) =
          Pi.intCastAddMonoidHom (Fin n₂) y j + (Δŷ j : ℝ) := by
        simp [Pi.intCastAddMonoidHom_apply]
      rw [← hcast] at hj ⊢
      have hj' : y j + Δŷ j < P.u j + 1 := by exact_mod_cast hj
      exact_mod_cast (show y j + Δŷ j ≤ P.u j by omega)
  have hzIntPlus : (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∈
      interior (P.tPlus Δŷ) :=
    (P.tSet_inter_int_subset_interior_tPlus hdir ⟨hzT, hzInt⟩).1
  exact P.isBilevelFree_iff.mp (P.isBilevelFree_interior_tPlus hdir) _ hzIntPlus hzFeas

/-- Every point `z ∈ int(T⁺(Δŷ)) ∩ ccrSLR` with `R Δŷ ≠ 0` or `gᵀ Δŷ < 0` violates all disjuncts
`D_k(Δŷ)`. -/
theorem ILPQILP.not_mem_disjunct_of_mem_interior_tPlus_of_mem_slrRel {Δŷ : Fin n₂ → ℤ}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hdir : P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0)
    (hzInt : z ∈ interior (P.tPlus Δŷ))
    (hzSLR : z ∈ P.slrRel) :
    ∀ k : DisjunctIdx m₂ n₂, z ∉ P.disjunct Δŷ k := by
  intro k hk
  have hzPlus := P.mem_tPlus_iff.mp (interior_subset hzInt)
  have hzSLR' := P.followerConstrReal_iff.mp (P.mem_slrRel_iff.mp hzSLR).2
  have hnhds : P.tPlus Δŷ ∈ nhds z := mem_interior_iff_mem_nhds.mp hzInt
  obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hperturb : ∀ (v : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)), v ≠ 0 →
      ∀ t : ℝ, dist (z + t • v) z < r → z + t • v ∈ P.tPlus Δŷ :=
    fun _ _ _ ht ↦ hrsub ht
  cases k with
  | obj =>
    have hq_ge := P.disjunct_obj_iff_q.mp hk
    have hq_le := hzPlus.2.2
    have hq_eq : P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) - P.q z.2 = 0 := by linarith
    by_cases hR0 : P.R *ᵥ Δŷ = 0
    · have hg : P.g ⬝ᵥ Δŷ < 0 := hdir.resolve_left (not_not.mpr hR0)
      have hR0' : (P.R.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ = 0 := by
        ext a
        have ha := congr_fun hR0 a
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply,
          Pi.zero_apply] at ha ⊢
        exact_mod_cast ha
      have hsymm : (P.R.map (Int.cast : ℤ → ℝ))ᵀ = P.R.map (Int.cast : ℤ → ℝ) := by
        ext a b
        have hab := congr_fun (congr_fun P.R_symm a) b
        simpa using congrArg (Int.cast : ℤ → ℝ) hab
      have hcross : (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ
          ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ z.2) = 0 := by
        calc
          (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ z.2) =
              ((Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ᵥ* (P.R.map (Int.cast : ℤ → ℝ))) ⬝ᵥ z.2 :=
            Matrix.dotProduct_mulVec _ _ _
          _ = ((P.R.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
            rw [Matrix.mulVec_transpose]
          _ = ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
            rw [hsymm]
          _ = 0 := by rw [hR0', zero_dotProduct]
      have hd0 : (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ
          ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) = 0 := by
        rw [hR0', dotProduct_zero]
      have hdiff := P.q_add_sub_q z.2 (Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
      rw [hcross, hd0] at hdiff
      have hg_real : (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ
          Pi.intCastAddMonoidHom (Fin n₂) Δŷ < 0 := by
        have hg' : ((P.g ⬝ᵥ Δŷ : ℤ) : ℝ) < 0 := by exact_mod_cast hg
        simpa [dotProduct, Pi.intCastAddMonoidHom_apply] using hg'
      linarith
    · let w : Fin n₂ → ℝ := (P.R.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ
      have hw0 : w ≠ 0 := by
        intro hw
        apply hR0
        ext j
        have hj := congr_fun hw j
        simp only [w, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply,
          Pi.zero_apply] at hj ⊢
        exact_mod_cast hj
      let v : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := (0, w)
      have hv0 : v ≠ 0 := fun h ↦ hw0 (congrArg Prod.snd h)
      have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let t : ℝ := r / (2 * ‖v‖)
      have htpos : 0 < t := div_pos hrpos (mul_pos two_pos hnorm)
      have hdist : dist (z + t • v) z < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
        have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
        rw [this]
        linarith
      have hmem := (P.mem_tPlus_iff.mp (hperturb v hv0 t hdist)).2.2
      have hq1 := P.q_add_sub_q z.2 (Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
      have hq2 := P.q_add_sub_q (z.2 + t • w) (Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
      have hsymm : (P.R.map (Int.cast : ℤ → ℝ))ᵀ = P.R.map (Int.cast : ℤ → ℝ) := by
        ext a b
        have hab := congr_fun (congr_fun P.R_symm a) b
        simpa using congrArg (Int.cast : ℤ → ℝ) hab
      have hcross (y' : Fin n₂ → ℝ) :
          (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ y') =
            w ⬝ᵥ y' := by
        calc
          (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ y') =
              ((Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ᵥ* (P.R.map (Int.cast : ℤ → ℝ))) ⬝ᵥ y' :=
            Matrix.dotProduct_mulVec _ _ _
          _ = ((P.R.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ y' := by
            rw [Matrix.mulVec_transpose]
          _ = w ⬝ᵥ y' := by rw [hsymm]
      have hw_dot : 0 < w ⬝ᵥ w := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
        have hposj : 0 < w j * w j := mul_self_pos.mpr hj
        have hsum : 0 < ∑ i : Fin n₂, w i * w i :=
          Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w i)) ⟨j, Finset.mem_univ j, hposj⟩
        simpa [dotProduct] using hsum
      rw [hcross] at hq1 hq2
      have hzv : (z + t • v).2 = z.2 + t • w := rfl
      rw [hzv] at hmem
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hq2
      have hpos_prod : 0 < 2 * t * (w ⬝ᵥ w) := mul_pos (mul_pos two_pos htpos) hw_dot
      linarith
  | follower i =>
    have hf1 := P.disjunct_follower_iff.mp hk
    have hf2 := hzPlus.1 i
    have hfeq : (P.A.map Int.cast *ᵥ z.1) i +
        (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i = (P.f i : ℝ) - 1 :=
      le_antisymm hf1 hf2
    by_cases hAB0 : (fun j ↦ (P.A i j : ℝ)) = 0 ∧ (fun j ↦ (P.B i j : ℝ)) = 0
    · have hzero : (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i = 0 := by
        simp [Matrix.mulVec, dotProduct, Matrix.map_apply, congr_fun hAB0.1, congr_fun hAB0.2]
      have hzero' : (P.A.map Int.cast *ᵥ z.1) i + (P.B.map Int.cast *ᵥ z.2) i = 0 := by
        simp [Matrix.mulVec, dotProduct, Matrix.map_apply, congr_fun hAB0.1, congr_fun hAB0.2]
      have hslr := hzSLR'.1 i
      rw [hzero'] at hslr
      rw [hzero] at hfeq
      linarith
    · let v : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := (fun j ↦ -(P.A i j : ℝ), fun j ↦ -(P.B i j : ℝ))
      have hv0 : v ≠ 0 := by
        intro hv
        apply hAB0
        refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
        · have hj := congr_fun (congrArg Prod.fst hv) j
          exact neg_eq_zero.mp (by simpa [v] using hj)
        · have hj := congr_fun (congrArg Prod.snd hv) j
          exact neg_eq_zero.mp (by simpa [v] using hj)
      have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let t : ℝ := r / (2 * ‖v‖)
      have htpos : 0 < t := div_pos hrpos (mul_pos two_pos hnorm)
      have hdist : dist (z + t • v) z < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
        have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
        rw [this]
        linarith
      have hmem := (P.mem_tPlus_iff.mp (hperturb v hv0 t hdist)).1 i
      have hdot_pos : 0 < ∑ j : Fin n₁, (P.A i j : ℝ) ^ 2 + ∑ j : Fin n₂, (P.B i j : ℝ) ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : 0 ≤ ∑ j : Fin n₁, (P.A i j : ℝ) ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∑ j : Fin n₂, (P.B i j : ℝ) ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        have hs1 : ∑ j : Fin n₁, (P.A i j : ℝ) ^ 2 = 0 := by linarith
        have hs2 : ∑ j : Fin n₂, (P.B i j : ℝ) ^ 2 = 0 := by linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hs1 hs2
        apply hAB0
        exact ⟨funext fun j ↦ sq_eq_zero_iff.mp (hs1 j (Finset.mem_univ j)),
          funext fun j ↦ sq_eq_zero_iff.mp (hs2 j (Finset.mem_univ j))⟩
      have hexpand :
          (P.A.map Int.cast *ᵥ (z + t • v).1) i +
            (P.B.map Int.cast *ᵥ ((z + t • v).2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i =
          ((P.A.map Int.cast *ᵥ z.1) i +
            (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i) -
            t * (∑ j : Fin n₁, (P.A i j : ℝ) ^ 2 + ∑ j : Fin n₂, (P.B i j : ℝ) ^ 2) := by
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, v, Matrix.mulVec,
          dotProduct, Matrix.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have sA : (∑ j : Fin n₁, (P.A i j : ℝ) * (z.1 j + t * -(P.A i j : ℝ))) =
            (∑ j : Fin n₁, (P.A i j : ℝ) * z.1 j) - t * ∑ j : Fin n₁, (P.A i j : ℝ) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have sB : (∑ j : Fin n₂, (P.B i j : ℝ) * (z.2 j + t * -(P.B i j : ℝ) +
              Pi.intCastAddMonoidHom (Fin n₂) Δŷ j)) =
            (∑ j : Fin n₂, (P.B i j : ℝ) * (z.2 j + Pi.intCastAddMonoidHom (Fin n₂) Δŷ j)) -
              t * ∑ j : Fin n₂, (P.B i j : ℝ) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [sA, sB]
        ring
      rw [hexpand, hfeq] at hmem
      have hpos_prod : 0 < t * (∑ j : Fin n₁, (P.A i j : ℝ) ^ 2 +
          ∑ j : Fin n₂, (P.B i j : ℝ) ^ 2) := mul_pos htpos hdot_pos
      linarith
  | lo j =>
    have hb1 := P.disjunct_lo_iff.mp hk
    have hb2 := (hzPlus.2.1 j).1
    have hbeq : z.2 j + (Δŷ j : ℝ) = (P.ℓ j : ℝ) - 1 := le_antisymm hb1 hb2
    let v : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := (0, Pi.single j (-1 : ℝ))
    have hv0 : v ≠ 0 := by
      intro hv
      have h1 := congr_fun (congrArg Prod.snd hv) j
      simp [v] at h1
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let t : ℝ := r / (2 * ‖v‖)
    have htpos : 0 < t := div_pos hrpos (mul_pos two_pos hnorm)
    have hdist : dist (z + t • v) z < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
      have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
      rw [this]
      linarith
    have hmem := ((P.mem_tPlus_iff.mp (hperturb v hv0 t hdist)).2.1 j).1
    have hvj : (z + t • v).2 j = z.2 j - t := by simp [v, sub_eq_add_neg]
    rw [hvj] at hmem
    linarith
  | hi j =>
    have hb1 := P.disjunct_hi_iff.mp hk
    have hb2 := (hzPlus.2.1 j).2
    have hbeq : z.2 j + (Δŷ j : ℝ) = (P.u j : ℝ) + 1 := le_antisymm hb2 hb1
    let v : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := (0, Pi.single j (1 : ℝ))
    have hv0 : v ≠ 0 := by
      intro hv
      have h1 := congr_fun (congrArg Prod.snd hv) j
      simp [v] at h1
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let t : ℝ := r / (2 * ‖v‖)
    have htpos : 0 < t := div_pos hrpos (mul_pos two_pos hnorm)
    have hdist : dist (z + t • v) z < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
      have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
      rw [this]
      linarith
    have hmem := ((P.mem_tPlus_iff.mp (hperturb v hv0 t hdist)).2.1 j).2
    have hvj : (z + t • v).2 j = z.2 j + t := by simp [v]
    rw [hvj] at hmem
    linarith

end DisjunctDefs

/-! ### Cut hyperplanes and branch-and-cut node relaxations -/

/-- Linear cut coefficients `(α, β, γ)` representing the half-space inequality
`αᵀ x + βᵀ y + γ ≤ 0`. -/
@[ext]
structure CGLPCut (n₁ n₂ : ℕ) where
  /-- Leader-variable cut coefficients `α ∈ ℝ^{n₁}`. -/
  α : Fin n₁ → ℝ
  /-- Follower-variable cut coefficients `β ∈ ℝ^{n₂}`. -/
  β : Fin n₂ → ℝ
  /-- Constant cut term `γ ∈ ℝ`. -/
  γ : ℝ

/-- Evaluate a cut `(α, β, γ)` at `z = (x, y)`: `αᵀ x + βᵀ y + γ`. -/
def CGLPCut.eval {n₁ n₂ : ℕ} (cut : CGLPCut n₁ n₂) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : ℝ :=
  cut.α ⬝ᵥ z.1 + cut.β ⬝ᵥ z.2 + cut.γ

lemma CGLPCut.eval_def {n₁ n₂ : ℕ} (cut : CGLPCut n₁ n₂) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    cut.eval z = cut.α ⬝ᵥ z.1 + cut.β ⬝ᵥ z.2 + cut.γ := by
  rfl

@[simp]
lemma CGLPCut.eval_apply {n₁ n₂ : ℕ} (cut : CGLPCut n₁ n₂) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    cut.eval z = cut.α ⬝ᵥ z.1 + cut.β ⬝ᵥ z.2 + cut.γ := by
  rfl

/-- Branch-and-cut node relaxation `P` augmenting `ccrSLR` with `mCut` accumulated disjunctive cuts
and local variable bounds `Pcut x + Qcut y ≥ rcut`. -/
structure NodeRelaxation (n₁ n₂ m₁ m₂ mCut : ℕ) where
  /-- Underlying optimistic `ILPQILP` problem data. -/
  prob : ILPQILP n₁ n₂ m₁ m₂
  /-- Accumulated cut and branching matrix on leader variables `x`. -/
  Pcut : Matrix (Fin mCut) (Fin n₁) ℝ
  /-- Accumulated cut and branching matrix on follower variables `y`. -/
  Qcut : Matrix (Fin mCut) (Fin n₂) ℝ
  /-- Accumulated cut and branching right-hand side vector `r`. -/
  rcut : Fin mCut → ℝ

section NodeRelaxationProps

variable {n₁ n₂ m₁ m₂ mCut : ℕ} (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)

/-- Node relaxation feasible region `P = ccrSLR ∩ {(x, y) | Pcut x + Qcut y ≥ rcut}`. -/
def NodeRelaxation.carrier : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | z ∈ Rnode.prob.slrRel ∧ ∀ i, Rnode.rcut i ≤ (Rnode.Pcut *ᵥ z.1) i + (Rnode.Qcut *ᵥ z.2) i}

lemma NodeRelaxation.carrier_def :
    Rnode.carrier =
      {z | z ∈ Rnode.prob.slrRel ∧
        ∀ i, Rnode.rcut i ≤ (Rnode.Pcut *ᵥ z.1) i + (Rnode.Qcut *ᵥ z.2) i} := by
  rfl

@[simp]
lemma NodeRelaxation.mem_carrier_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ Rnode.carrier ↔
      z ∈ Rnode.prob.slrRel ∧
        ∀ i, Rnode.rcut i ≤ (Rnode.Pcut *ᵥ z.1) i + (Rnode.Qcut *ᵥ z.2) i := by
  rfl

/-- Every node relaxation `P` is contained in `ccrSLR`. -/
theorem NodeRelaxation.carrier_subset_slrRel :
    Rnode.carrier ⊆ Rnode.prob.slrRel :=
  fun _ hz ↦ (Rnode.mem_carrier_iff.mp hz).1

private noncomputable def nodeCutAff {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → ℝ) (w₂ : Fin n₂ → ℝ) (c₀ : ℝ) :
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →ᴬ[ℝ] ℝ :=
  let L : ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →L[ℝ] ℝ :=
    (∑ j, w₁ j • (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) +
      (∑ j, w₂ j • (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))
  L.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ c₀

private lemma nodeCutAff_apply {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → ℝ) (w₂ : Fin n₂ → ℝ) (c₀ : ℝ) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    nodeCutAff w₁ w₂ c₀ z = w₁ ⬝ᵥ z.1 + w₂ ⬝ᵥ z.2 + c₀ := by
  simp only [nodeCutAff, ContinuousAffineMap.coe_add, Pi.add_apply,
    ContinuousAffineMap.coe_const, Function.const_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, add_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

/-- Every node relaxation `P` is a convex polyhedron. -/
theorem NodeRelaxation.isConvexPolyhedron_carrier :
    TauCeti.IsConvexPolyhedron Rnode.carrier := by
  let gC (i : Fin mCut) := nodeCutAff (-Rnode.Pcut i) (-Rnode.Qcut i) (Rnode.rcut i)
  have hcuts : TauCeti.IsConvexPolyhedron
      {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) |
        ∀ i, Rnode.rcut i ≤ (Rnode.Pcut *ᵥ z.1) i + (Rnode.Qcut *ᵥ z.2) i} := by
    have heq :
        {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) |
          ∀ i, Rnode.rcut i ≤ (Rnode.Pcut *ᵥ z.1) i + (Rnode.Qcut *ᵥ z.2) i} =
        {z | ∀ i, gC i z ≤ 0} := by
      ext z
      simp only [mem_ofPred_eq, gC, nodeCutAff_apply, neg_dotProduct, Matrix.mulVec]
      exact forall_congr' fun i ↦ by constructor <;> intro h <;> linarith
    rw [heq]
    exact TauCeti.isConvexPolyhedron_setOf_forall gC
  have hinter : Rnode.carrier = Rnode.prob.slrRel ∩
      {z | ∀ i, Rnode.rcut i ≤ (Rnode.Pcut *ᵥ z.1) i + (Rnode.Qcut *ᵥ z.2) i} := by
    ext z; simp
  rw [hinter]
  exact Rnode.prob.isConvexPolyhedron_slrRel.inter hcuts

/-- Every node relaxation `P` is convex. -/
theorem NodeRelaxation.convex_carrier : Convex ℝ Rnode.carrier :=
  Rnode.isConvexPolyhedron_carrier.convex

/-- Every node relaxation `P` is closed. -/
theorem NodeRelaxation.isClosed_carrier : IsClosed Rnode.carrier :=
  Rnode.isConvexPolyhedron_carrier.isClosed

/-- Under `IsBoundedSLR`, every node relaxation `P` is compact. -/
theorem NodeRelaxation.isCompact_carrier_of_isBoundedSLR (hbdd : Rnode.prob.IsBoundedSLR) :
    IsCompact Rnode.carrier :=
  Metric.isCompact_of_isClosed_isBounded Rnode.isClosed_carrier
    (Rnode.prob.isBoundedSLR_iff.mp hbdd |>.subset Rnode.carrier_subset_slrRel)

/-- Under `IsBoundedSLR`, every node relaxation `P` contains only finitely many integer points. -/
theorem NodeRelaxation.finite_carrier_inter_intProd_of_isBoundedSLR
    (hbdd : Rnode.prob.IsBoundedSLR) :
    (Rnode.carrier ∩ intProd n₁ n₂).Finite := by
  refine (Rnode.prob.finite_slr hbdd).subset ?_
  intro z ⟨hzC, hzI⟩
  exact Rnode.prob.mem_slr_iff.mpr ⟨Rnode.carrier_subset_slrRel hzC, hzI⟩

/-- Append a single linear inequality `cut.eval z ≤ 0` (encoded as `-αᵀ x - βᵀ y ≥ γ`) to a node
relaxation. -/
def NodeRelaxation.addCut (cut : CGLPCut n₁ n₂) : NodeRelaxation n₁ n₂ m₁ m₂ (mCut + 1) where
  prob := Rnode.prob
  Pcut := Matrix.of (Fin.snoc Rnode.Pcut (-cut.α))
  Qcut := Matrix.of (Fin.snoc Rnode.Qcut (-cut.β))
  rcut := Fin.snoc Rnode.rcut cut.γ

@[simp]
lemma NodeRelaxation.addCut_prob (cut : CGLPCut n₁ n₂) : (Rnode.addCut cut).prob = Rnode.prob := by
  rfl

/-- Membership in `(Rnode.addCut cut).carrier` is equivalent to membership in `Rnode.carrier`
together with `cut.eval z ≤ 0`. -/
theorem NodeRelaxation.mem_addCut_carrier_iff {cut : CGLPCut n₁ n₂}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ (Rnode.addCut cut).carrier ↔ z ∈ Rnode.carrier ∧ cut.eval z ≤ 0 := by
  rw [mem_carrier_iff, mem_carrier_iff, addCut_prob]
  constructor
  · rintro ⟨hzRel, hall⟩
    refine ⟨⟨hzRel, fun i ↦ ?_⟩, ?_⟩
    · have hi := hall i.castSucc
      have hP : (Rnode.addCut cut).Pcut i.castSucc = Rnode.Pcut i := by
        ext j; simp only [addCut, Matrix.of_apply]; exact congr_fun (Fin.snoc_castSucc _ _ _) j
      have hQ : (Rnode.addCut cut).Qcut i.castSucc = Rnode.Qcut i := by
        ext j; simp only [addCut, Matrix.of_apply]; exact congr_fun (Fin.snoc_castSucc _ _ _) j
      have hr : (Rnode.addCut cut).rcut i.castSucc = Rnode.rcut i := by simp [addCut]
      simp only [Matrix.mulVec] at hi ⊢
      rw [hP, hQ, hr] at hi
      exact hi
    · have hlast := hall (Fin.last mCut)
      have hP : (Rnode.addCut cut).Pcut (Fin.last mCut) = -cut.α := by
        ext j; simp only [addCut, Matrix.of_apply]; exact congr_fun (Fin.snoc_last _ _) j
      have hQ : (Rnode.addCut cut).Qcut (Fin.last mCut) = -cut.β := by
        ext j; simp only [addCut, Matrix.of_apply]; exact congr_fun (Fin.snoc_last _ _) j
      have hr : (Rnode.addCut cut).rcut (Fin.last mCut) = cut.γ := by simp [addCut]
      simp only [Matrix.mulVec] at hlast
      rw [hP, hQ, hr, neg_dotProduct, neg_dotProduct] at hlast
      rw [CGLPCut.eval_apply]
      linarith
  · rintro ⟨⟨hzRel, hall⟩, hcut⟩
    refine ⟨hzRel, Fin.lastCases ?_ fun i ↦ ?_⟩
    · have hP : (Rnode.addCut cut).Pcut (Fin.last mCut) = -cut.α := by
        ext j; simp only [addCut, Matrix.of_apply]; exact congr_fun (Fin.snoc_last _ _) j
      have hQ : (Rnode.addCut cut).Qcut (Fin.last mCut) = -cut.β := by
        ext j; simp only [addCut, Matrix.of_apply]; exact congr_fun (Fin.snoc_last _ _) j
      have hr : (Rnode.addCut cut).rcut (Fin.last mCut) = cut.γ := by simp [addCut]
      simp only [Matrix.mulVec]
      rw [hP, hQ, hr, neg_dotProduct, neg_dotProduct]
      rw [CGLPCut.eval_apply] at hcut
      linarith
    · have hP : (Rnode.addCut cut).Pcut i.castSucc = Rnode.Pcut i := by
        ext j; simp only [addCut, Matrix.of_apply]; exact congr_fun (Fin.snoc_castSucc _ _ _) j
      have hQ : (Rnode.addCut cut).Qcut i.castSucc = Rnode.Qcut i := by
        ext j; simp only [addCut, Matrix.of_apply]; exact congr_fun (Fin.snoc_castSucc _ _ _) j
      have hr : (Rnode.addCut cut).rcut i.castSucc = Rnode.rcut i := by simp [addCut]
      have hi := hall i
      simp only [Matrix.mulVec] at hi ⊢
      rw [hP, hQ, hr]
      exact hi

/-- Appending `cut` intersects `Rnode.carrier` with the half-space `{z | cut.eval z ≤ 0}`. -/
@[simp]
theorem NodeRelaxation.addCut_carrier (cut : CGLPCut n₁ n₂) :
    (Rnode.addCut cut).carrier = Rnode.carrier ∩ {z | cut.eval z ≤ 0} := by
  ext z
  exact Rnode.mem_addCut_carrier_iff

/-- Root node relaxation `ccrSLR` with zero accumulated cuts (`mCut = 0`). -/
def ILPQILP.rootNodeRelaxation (P : ILPQILP n₁ n₂ m₁ m₂) : NodeRelaxation n₁ n₂ m₁ m₂ 0 where
  prob := P
  Pcut := 0
  Qcut := 0
  rcut := Fin.elim0

@[simp]
lemma ILPQILP.rootNodeRelaxation_prob (P : ILPQILP n₁ n₂ m₁ m₂) :
    P.rootNodeRelaxation.prob = P := by
  rfl

@[simp]
lemma ILPQILP.rootNodeRelaxation_carrier (P : ILPQILP n₁ n₂ m₁ m₂) :
    P.rootNodeRelaxation.carrier = P.slrRel := by
  ext z
  simp [NodeRelaxation.mem_carrier_iff, rootNodeRelaxation]

end NodeRelaxationProps

/-! ### Primal and dual CGLP formulations, cut validity, and weak LP duality -/

/-- Primal perspective extended-formulation variables `(x^k, y^k, λ_k)_{k ∈ K}`. -/
@[ext]
structure CGLPPrimalSol (n₁ n₂ m₂ : ℕ) where
  /-- Disjunct copy leader vectors `x^k ∈ ℝ^{n₁}`. -/
  xCopy : DisjunctIdx m₂ n₂ → (Fin n₁ → ℝ)
  /-- Disjunct copy follower vectors `y^k ∈ ℝ^{n₂}`. -/
  yCopy : DisjunctIdx m₂ n₂ → (Fin n₂ → ℝ)
  /-- Nonnegative convex combination weights `λ_k ∈ ℝ`. -/
  lam : DisjunctIdx m₂ n₂ → ℝ

/-- Dual CGLP multiplier vectors `(ρ^k, μ^k, η^k, ζ^k, χ^k, θ_k)_{k ∈ K}` on node relaxation `P`. -/
@[ext]
structure CGLPDualMult (m₁ m₂ n₂ mCut : ℕ) where
  /-- Nonnegative dual multipliers `ρ^k` on upper-level constraints `M x + N y ≥ h`. -/
  ρ : DisjunctIdx m₂ n₂ → (Fin m₁ → ℝ)
  /-- Nonnegative dual multipliers `μ^k` on lower-level constraints `A x + B y ≥ f`. -/
  μ : DisjunctIdx m₂ n₂ → (Fin m₂ → ℝ)
  /-- Nonnegative dual multipliers `η^k` on lower-bound constraints `y ≥ ℓ`. -/
  η : DisjunctIdx m₂ n₂ → (Fin n₂ → ℝ)
  /-- Nonnegative dual multipliers `ζ^k` on upper-bound constraints `-y ≥ -u`. -/
  ζ : DisjunctIdx m₂ n₂ → (Fin n₂ → ℝ)
  /-- Nonnegative dual multipliers `χ^k` on node cuts and local bounds `Pcut x + Qcut y ≥ rcut`. -/
  χ : DisjunctIdx m₂ n₂ → (Fin mCut → ℝ)
  /-- Nonnegative dual multipliers `θ_k` on disjunct inequalities `G_k x + H_k y ≥ s_k`. -/
  θ : DisjunctIdx m₂ n₂ → ℝ

section CGLPDefs

variable {n₁ n₂ m₁ m₂ mCut : ℕ}

/-- Primal extended-formulation feasibility over an active disjunct subset
`active : Finset (DisjunctIdx m₂ n₂)`. -/
def NodeRelaxation.IsCGLPPrimalFeasibleOn (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ)
    (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) (u : CGLPPrimalSol n₁ n₂ m₂) : Prop :=
  (∑ k ∈ active, u.xCopy k = zStar.1) ∧
  (∑ k ∈ active, u.yCopy k = zStar.2) ∧
  (∑ k ∈ active, u.lam k = 1) ∧
  (∀ k ∈ active,
    (∀ i, u.lam k * Rnode.prob.h i ≤
        (Rnode.prob.M *ᵥ u.xCopy k) i + (Rnode.prob.N *ᵥ u.yCopy k) i) ∧
    (∀ i, u.lam k * (Rnode.prob.f i : ℝ) ≤
        (Rnode.prob.A.map Int.cast *ᵥ u.xCopy k) i +
          (Rnode.prob.B.map Int.cast *ᵥ u.yCopy k) i) ∧
    (∀ j, u.lam k * (Rnode.prob.ℓ j : ℝ) ≤ u.yCopy k j) ∧
    (∀ j, u.yCopy k j ≤ u.lam k * (Rnode.prob.u j : ℝ)) ∧
    (∀ i, u.lam k * Rnode.rcut i ≤
        (Rnode.Pcut *ᵥ u.xCopy k) i + (Rnode.Qcut *ᵥ u.yCopy k) i) ∧
    (u.lam k * Rnode.prob.disjunctRhs Δŷ k ≤
        Rnode.prob.disjunctRowG k ⬝ᵥ u.xCopy k + Rnode.prob.disjunctRowH Δŷ k ⬝ᵥ u.yCopy k) ∧
    0 ≤ u.lam k)

lemma NodeRelaxation.isCGLPPrimalFeasibleOn_def (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ)
    (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) (u : CGLPPrimalSol n₁ n₂ m₂) :
    Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u =
      ((∑ k ∈ active, u.xCopy k = zStar.1) ∧
      (∑ k ∈ active, u.yCopy k = zStar.2) ∧
      (∑ k ∈ active, u.lam k = 1) ∧
      (∀ k ∈ active,
        (∀ i, u.lam k * Rnode.prob.h i ≤
            (Rnode.prob.M *ᵥ u.xCopy k) i + (Rnode.prob.N *ᵥ u.yCopy k) i) ∧
        (∀ i, u.lam k * (Rnode.prob.f i : ℝ) ≤
            (Rnode.prob.A.map Int.cast *ᵥ u.xCopy k) i +
              (Rnode.prob.B.map Int.cast *ᵥ u.yCopy k) i) ∧
        (∀ j, u.lam k * (Rnode.prob.ℓ j : ℝ) ≤ u.yCopy k j) ∧
        (∀ j, u.yCopy k j ≤ u.lam k * (Rnode.prob.u j : ℝ)) ∧
        (∀ i, u.lam k * Rnode.rcut i ≤
            (Rnode.Pcut *ᵥ u.xCopy k) i + (Rnode.Qcut *ᵥ u.yCopy k) i) ∧
        (u.lam k * Rnode.prob.disjunctRhs Δŷ k ≤
            Rnode.prob.disjunctRowG k ⬝ᵥ u.xCopy k +
              Rnode.prob.disjunctRowH Δŷ k ⬝ᵥ u.yCopy k) ∧
        0 ≤ u.lam k)) := by
  rfl

/-- Primal extended-formulation feasibility over the full disjunct index set `DisjunctIdx m₂ n₂`. -/
def NodeRelaxation.IsCGLPPrimalFeasible (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) (u : CGLPPrimalSol n₁ n₂ m₂) :
    Prop :=
  Rnode.IsCGLPPrimalFeasibleOn Finset.univ Δŷ zStar u

@[simp]
lemma NodeRelaxation.isCGLPPrimalFeasible_iff_univ (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) (u : CGLPPrimalSol n₁ n₂ m₂) :
    Rnode.IsCGLPPrimalFeasible Δŷ zStar u ↔
      Rnode.IsCGLPPrimalFeasibleOn Finset.univ Δŷ zStar u := by
  rfl

/-- Unnormalized dual CGLP feasibility of `(cut, mult)` over an active disjunct subset `active`. -/
def NodeRelaxation.IsCGLPDualFeasibleOn (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ)
    (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) : Prop :=
  ∀ k ∈ active,
    (cut.α + Rnode.prob.Mᵀ *ᵥ mult.ρ k + (Rnode.prob.A.map Int.cast)ᵀ *ᵥ mult.μ k +
        Rnode.Pcutᵀ *ᵥ mult.χ k + mult.θ k • Rnode.prob.disjunctRowG k = 0) ∧
    (cut.β + Rnode.prob.Nᵀ *ᵥ mult.ρ k + (Rnode.prob.B.map Int.cast)ᵀ *ᵥ mult.μ k +
        mult.η k - mult.ζ k + Rnode.Qcutᵀ *ᵥ mult.χ k +
        mult.θ k • Rnode.prob.disjunctRowH Δŷ k = 0) ∧
    (cut.γ - Rnode.prob.h ⬝ᵥ mult.ρ k - (fun i ↦ (Rnode.prob.f i : ℝ)) ⬝ᵥ mult.μ k -
        (fun j ↦ (Rnode.prob.ℓ j : ℝ)) ⬝ᵥ mult.η k +
        (fun j ↦ (Rnode.prob.u j : ℝ)) ⬝ᵥ mult.ζ k -
        Rnode.rcut ⬝ᵥ mult.χ k - Rnode.prob.disjunctRhs Δŷ k * mult.θ k ≤ 0) ∧
    (∀ i, 0 ≤ mult.ρ k i) ∧
    (∀ i, 0 ≤ mult.μ k i) ∧
    (∀ j, 0 ≤ mult.η k j) ∧
    (∀ j, 0 ≤ mult.ζ k j) ∧
    (∀ i, 0 ≤ mult.χ k i) ∧
    0 ≤ mult.θ k

lemma NodeRelaxation.isCGLPDualFeasibleOn_def (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ)
    (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) :
    Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult =
      (∀ k ∈ active,
        (cut.α + Rnode.prob.Mᵀ *ᵥ mult.ρ k + (Rnode.prob.A.map Int.cast)ᵀ *ᵥ mult.μ k +
            Rnode.Pcutᵀ *ᵥ mult.χ k + mult.θ k • Rnode.prob.disjunctRowG k = 0) ∧
        (cut.β + Rnode.prob.Nᵀ *ᵥ mult.ρ k + (Rnode.prob.B.map Int.cast)ᵀ *ᵥ mult.μ k +
            mult.η k - mult.ζ k + Rnode.Qcutᵀ *ᵥ mult.χ k +
            mult.θ k • Rnode.prob.disjunctRowH Δŷ k = 0) ∧
        (cut.γ - Rnode.prob.h ⬝ᵥ mult.ρ k - (fun i ↦ (Rnode.prob.f i : ℝ)) ⬝ᵥ mult.μ k -
            (fun j ↦ (Rnode.prob.ℓ j : ℝ)) ⬝ᵥ mult.η k +
            (fun j ↦ (Rnode.prob.u j : ℝ)) ⬝ᵥ mult.ζ k -
            Rnode.rcut ⬝ᵥ mult.χ k - Rnode.prob.disjunctRhs Δŷ k * mult.θ k ≤ 0) ∧
        (∀ i, 0 ≤ mult.ρ k i) ∧
        (∀ i, 0 ≤ mult.μ k i) ∧
        (∀ j, 0 ≤ mult.η k j) ∧
        (∀ j, 0 ≤ mult.ζ k j) ∧
        (∀ i, 0 ≤ mult.χ k i) ∧
        0 ≤ mult.θ k) := by
  rfl

/-- Unnormalized dual CGLP feasibility over the full disjunct index set `DisjunctIdx m₂ n₂`. -/
def NodeRelaxation.IsCGLPDualFeasible (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) : Prop :=
  Rnode.IsCGLPDualFeasibleOn Finset.univ Δŷ cut mult

@[simp]
lemma NodeRelaxation.isCGLPDualFeasible_iff_univ (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) :
    Rnode.IsCGLPDualFeasible Δŷ cut mult ↔
      Rnode.IsCGLPDualFeasibleOn Finset.univ Δŷ cut mult := by
  rfl

/-- `L₁`-norm of dual CGLP multipliers summed over an active disjunct subset `active`. -/
def CGLPDualMult.l1NormOn (active : Finset (DisjunctIdx m₂ n₂))
    (mult : CGLPDualMult m₁ m₂ n₂ mCut) : ℝ :=
  ∑ k ∈ active,
    ((∑ i, mult.ρ k i) + (∑ i, mult.μ k i) + (∑ j, mult.η k j) + (∑ j, mult.ζ k j) +
      (∑ i, mult.χ k i) + mult.θ k)

lemma CGLPDualMult.l1NormOn_def (active : Finset (DisjunctIdx m₂ n₂))
    (mult : CGLPDualMult m₁ m₂ n₂ mCut) :
    mult.l1NormOn active =
      ∑ k ∈ active,
        ((∑ i, mult.ρ k i) + (∑ i, mult.μ k i) + (∑ j, mult.η k j) + (∑ j, mult.ζ k j) +
          (∑ i, mult.χ k i) + mult.θ k) := by
  rfl

/-- `L₁`-norm of dual CGLP multipliers summed over all `k : DisjunctIdx m₂ n₂`. -/
def CGLPDualMult.l1Norm (mult : CGLPDualMult m₁ m₂ n₂ mCut) : ℝ :=
  mult.l1NormOn Finset.univ

@[simp]
lemma CGLPDualMult.l1Norm_eq_univ (mult : CGLPDualMult m₁ m₂ n₂ mCut) :
    mult.l1Norm = mult.l1NormOn Finset.univ := by
  rfl

/-- `L₁`-normalized dual CGLP feasibility over an active disjunct subset `active`. -/
def NodeRelaxation.IsCGLPNormFeasibleOn (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ)
    (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) : Prop :=
  Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult ∧ mult.l1NormOn active ≤ 1

@[simp]
lemma NodeRelaxation.isCGLPNormFeasibleOn_iff (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (active : Finset (DisjunctIdx m₂ n₂)) (Δŷ : Fin n₂ → ℤ)
    (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) :
    Rnode.IsCGLPNormFeasibleOn active Δŷ cut mult ↔
      Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult ∧ mult.l1NormOn active ≤ 1 := by
  rfl

/-- `L₁`-normalized dual CGLP feasibility over the full disjunct index set `DisjunctIdx m₂ n₂`. -/
def NodeRelaxation.IsCGLPNormFeasible (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) : Prop :=
  Rnode.IsCGLPNormFeasibleOn Finset.univ Δŷ cut mult

@[simp]
lemma NodeRelaxation.isCGLPNormFeasible_iff_univ (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (Δŷ : Fin n₂ → ℤ) (cut : CGLPCut n₁ n₂) (mult : CGLPDualMult m₁ m₂ n₂ mCut) :
    Rnode.IsCGLPNormFeasible Δŷ cut mult ↔
      Rnode.IsCGLPNormFeasibleOn Finset.univ Δŷ cut mult := by
  rfl

/-- Nonnegativity of `mult.l1NormOn active` for any dual-feasible `(cut, mult)`. -/
theorem CGLPDualMult.l1NormOn_nonneg {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut}
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hdual : Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult) :
    0 ≤ mult.l1NormOn active := by
  rw [l1NormOn_def]
  refine Finset.sum_nonneg fun k hk_mem ↦ ?_
  have hk := (Rnode.isCGLPDualFeasibleOn_def active Δŷ cut mult ▸ hdual) k hk_mem
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg (Finset.sum_nonneg fun i _ ↦ hk.2.2.2.1 i)
            (Finset.sum_nonneg fun i _ ↦ hk.2.2.2.2.1 i))
          (Finset.sum_nonneg fun j _ ↦ hk.2.2.2.2.2.1 j))
        (Finset.sum_nonneg fun j _ ↦ hk.2.2.2.2.2.2.1 j))
      (Finset.sum_nonneg fun i _ ↦ hk.2.2.2.2.2.2.2.1 i))
    hk.2.2.2.2.2.2.2.2

/-- Any dual-feasible cut `(α, β, γ)` on `active` satisfies `αᵀ x + βᵀ y + γ ≤ 0` at every point
of `P ∩ D_k(Δŷ)` for every `k ∈ active`. -/
theorem NodeRelaxation.IsCGLPDualFeasibleOn.eval_le_zero_of_mem_inter_disjunct
    {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut} {active : Finset (DisjunctIdx m₂ n₂)}
    {Δŷ : Fin n₂ → ℤ} {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hdual : Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult)
    {k : DisjunctIdx m₂ n₂} (hk : k ∈ active) {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hzP : z ∈ Rnode.carrier) (hzD : z ∈ Rnode.prob.disjunct Δŷ k) :
    cut.eval z ≤ 0 := by
  rw [Rnode.isCGLPDualFeasibleOn_def] at hdual
  obtain ⟨hα, hβ, hγ, hρ, hμ, hη, hζ, hχ, hθ⟩ := hdual k hk
  obtain ⟨hzSLR, hzCut⟩ := Rnode.mem_carrier_iff.mp hzP
  obtain ⟨hzL, hzF⟩ := Rnode.prob.mem_slrRel_iff.mp hzSLR
  have hzL' := Rnode.prob.leaderConstr_iff.mp hzL
  obtain ⟨hzF1, hzF2⟩ := Rnode.prob.followerConstrReal_iff.mp hzF
  have hzD' := Rnode.prob.mem_disjunct_iff.mp hzD
  have h1 : cut.α = -(Rnode.prob.Mᵀ *ᵥ mult.ρ k + (Rnode.prob.A.map Int.cast)ᵀ *ᵥ mult.μ k +
      Rnode.Pcutᵀ *ᵥ mult.χ k + mult.θ k • Rnode.prob.disjunctRowG k) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hα)
  have h2 : cut.β = -(Rnode.prob.Nᵀ *ᵥ mult.ρ k + (Rnode.prob.B.map Int.cast)ᵀ *ᵥ mult.μ k +
      mult.η k - mult.ζ k + Rnode.Qcutᵀ *ᵥ mult.χ k + mult.θ k • Rnode.prob.disjunctRowH Δŷ k) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc, sub_eq_add_neg] using hβ)
  have hM : (Rnode.prob.Mᵀ *ᵥ mult.ρ k) ⬝ᵥ z.1 + (Rnode.prob.Nᵀ *ᵥ mult.ρ k) ⬝ᵥ z.2 =
      mult.ρ k ⬝ᵥ (Rnode.prob.M *ᵥ z.1 + Rnode.prob.N *ᵥ z.2) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_add]
  have hA : ((Rnode.prob.A.map Int.cast)ᵀ *ᵥ mult.μ k) ⬝ᵥ z.1 +
        ((Rnode.prob.B.map Int.cast)ᵀ *ᵥ mult.μ k) ⬝ᵥ z.2 =
      mult.μ k ⬝ᵥ (Rnode.prob.A.map Int.cast *ᵥ z.1 + Rnode.prob.B.map Int.cast *ᵥ z.2) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_add]
  have hP : (Rnode.Pcutᵀ *ᵥ mult.χ k) ⬝ᵥ z.1 + (Rnode.Qcutᵀ *ᵥ mult.χ k) ⬝ᵥ z.2 =
      mult.χ k ⬝ᵥ (Rnode.Pcut *ᵥ z.1 + Rnode.Qcut *ᵥ z.2) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_add]
  have hp1 : Rnode.prob.h ⬝ᵥ mult.ρ k ≤
      mult.ρ k ⬝ᵥ (Rnode.prob.M *ᵥ z.1 + Rnode.prob.N *ᵥ z.2) := by
    rw [dotProduct_comm Rnode.prob.h (mult.ρ k)]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hzL' i) (hρ i)
  have hp2 : (fun i ↦ (Rnode.prob.f i : ℝ)) ⬝ᵥ mult.μ k ≤
      mult.μ k ⬝ᵥ (Rnode.prob.A.map Int.cast *ᵥ z.1 + Rnode.prob.B.map Int.cast *ᵥ z.2) := by
    rw [dotProduct_comm (fun i ↦ (Rnode.prob.f i : ℝ)) (mult.μ k)]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hzF1 i) (hμ i)
  have hp3 : (fun j ↦ (Rnode.prob.ℓ j : ℝ)) ⬝ᵥ mult.η k ≤ mult.η k ⬝ᵥ z.2 := by
    rw [dotProduct_comm (fun j ↦ (Rnode.prob.ℓ j : ℝ)) (mult.η k)]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hzF2 j).1 (hη j)
  have hp4 : mult.ζ k ⬝ᵥ z.2 ≤ (fun j ↦ (Rnode.prob.u j : ℝ)) ⬝ᵥ mult.ζ k := by
    rw [dotProduct_comm (fun j ↦ (Rnode.prob.u j : ℝ)) (mult.ζ k)]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hzF2 j).2 (hζ j)
  have hp5 : Rnode.rcut ⬝ᵥ mult.χ k ≤ mult.χ k ⬝ᵥ (Rnode.Pcut *ᵥ z.1 + Rnode.Qcut *ᵥ z.2) := by
    rw [dotProduct_comm Rnode.rcut (mult.χ k)]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hzCut i) (hχ i)
  have hp6 : Rnode.prob.disjunctRhs Δŷ k * mult.θ k ≤
      mult.θ k * (Rnode.prob.disjunctRowG k ⬝ᵥ z.1 + Rnode.prob.disjunctRowH Δŷ k ⬝ᵥ z.2) := by
    rw [mul_comm (Rnode.prob.disjunctRhs Δŷ k) (mult.θ k)]
    exact mul_le_mul_of_nonneg_left hzD' hθ
  have heval : cut.eval z =
      cut.γ - (mult.ρ k ⬝ᵥ (Rnode.prob.M *ᵥ z.1 + Rnode.prob.N *ᵥ z.2) +
        mult.μ k ⬝ᵥ (Rnode.prob.A.map Int.cast *ᵥ z.1 + Rnode.prob.B.map Int.cast *ᵥ z.2) +
        mult.η k ⬝ᵥ z.2 - mult.ζ k ⬝ᵥ z.2 +
        mult.χ k ⬝ᵥ (Rnode.Pcut *ᵥ z.1 + Rnode.Qcut *ᵥ z.2) +
        mult.θ k * (Rnode.prob.disjunctRowG k ⬝ᵥ z.1 + Rnode.prob.disjunctRowH Δŷ k ⬝ᵥ z.2)) := by
    rw [CGLPCut.eval_apply, h1, h2]
    simp only [neg_dotProduct, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [hM, hA, hP]
  rw [heval]
  linarith

/-- Any dual-feasible cut `(α, β, γ)` on `active` is valid on
`conv(⋃ k ∈ active, P ∩ D_k(Δŷ))`. -/
theorem NodeRelaxation.IsCGLPDualFeasibleOn.valid_on_convexHull
    {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut} {active : Finset (DisjunctIdx m₂ n₂)}
    {Δŷ : Fin n₂ → ℤ} {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hdual : Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult) :
    ∀ z ∈ convexHull ℝ (⋃ k ∈ active, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k),
      cut.eval z ≤ 0 := by
  intro z hz
  have hsub : convexHull ℝ (⋃ k ∈ active, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) ⊆
      {w : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) | cut.eval w ≤ 0} := by
    refine convexHull_min ?_ ?_
    · intro w hw
      simp only [mem_iUnion] at hw
      obtain ⟨k, hk, hwP, hwD⟩ := hw
      exact hdual.eval_le_zero_of_mem_inter_disjunct hk hwP hwD
    · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change cut.eval (a • w₁ + b • w₂) ≤ 0
      have hlin : cut.eval (a • w₁ + b • w₂) = a * cut.eval w₁ + b * cut.eval w₂ := by
        simp only [CGLPCut.eval_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith [congrArg (· * cut.γ) hab]
      rw [hlin]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hw₁)
        (mul_nonpos_of_nonneg_of_nonpos hb hw₂)
  exact hsub hz

/-- Any dual-feasible cut `(α, β, γ)` on the full disjunct index set is valid on
`conv(⋃ k, P ∩ D_k(Δŷ))`. -/
theorem NodeRelaxation.IsCGLPDualFeasible.valid_on_convexHull
    {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut} {Δŷ : Fin n₂ → ℤ}
    {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hdual : Rnode.IsCGLPDualFeasible Δŷ cut mult) :
    ∀ z ∈ convexHull ℝ (⋃ k : DisjunctIdx m₂ n₂, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k),
      cut.eval z ≤ 0 := by
  intro z hz
  have heq : (⋃ k : DisjunctIdx m₂ n₂, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) =
      ⋃ k ∈ (Finset.univ : Finset (DisjunctIdx m₂ n₂)),
        Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k := by
    ext w; simp
  rw [heq] at hz
  exact (Rnode.isCGLPDualFeasible_iff_univ Δŷ cut mult |>.mp hdual).valid_on_convexHull z hz

/-- Whenever `R Δŷ ≠ 0` or `gᵀ Δŷ < 0`, every dual-feasible cut `(α, β, γ)` on the full disjunct
index set is valid on `F ∩ P`. -/
theorem NodeRelaxation.IsCGLPDualFeasible.valid_on_feasibleSet_inter
    {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut} {Δŷ : Fin n₂ → ℤ}
    (hdir : Rnode.prob.R *ᵥ Δŷ ≠ 0 ∨ Rnode.prob.g ⬝ᵥ Δŷ < 0)
    {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hdual : Rnode.IsCGLPDualFeasible Δŷ cut mult) :
    ∀ z ∈ Rnode.prob.feasibleSet ∩ Rnode.carrier, cut.eval z ≤ 0 := by
  intro z ⟨hzFeas, hzP⟩
  have hmemU := Rnode.prob.feasibleSet_subset_iUnion_disjunct hdir hzFeas
  rw [mem_iUnion] at hmemU
  obtain ⟨k, hzD⟩ := hmemU
  have hdualU := (Rnode.isCGLPDualFeasible_iff_univ Δŷ cut mult).mp hdual
  exact hdualU.eval_le_zero_of_mem_inter_disjunct (Finset.mem_univ k) hzP hzD

/-- Weak LP duality between primal and dual CGLP over any active disjunct subset `active`: if `u`
is primal feasible for `zStar` and `(cut, mult)` is dual feasible, then `cut.eval zStar ≤ 0`. -/
theorem NodeRelaxation.cglp_weak_duality_on {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut}
    {active : Finset (DisjunctIdx m₂ n₂)} {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} {u : CGLPPrimalSol n₁ n₂ m₂}
    {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hprim : Rnode.IsCGLPPrimalFeasibleOn active Δŷ zStar u)
    (hdual : Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult) :
    cut.eval zStar ≤ 0 := by
  rw [Rnode.isCGLPPrimalFeasibleOn_def] at hprim
  rw [Rnode.isCGLPDualFeasibleOn_def] at hdual
  obtain ⟨hxSum, hySum, hlamSum, hkPrim⟩ := hprim
  have hk_le : ∀ k ∈ active,
      cut.α ⬝ᵥ u.xCopy k + cut.β ⬝ᵥ u.yCopy k + u.lam k * cut.γ ≤ 0 := by
    intro k hk
    obtain ⟨hα, hβ, hγ, hρ, hμ, hη, hζ, hχ, hθ⟩ := hdual k hk
    obtain ⟨hM, hA, hlo, hhi, hC, hD, hlam⟩ := hkPrim k hk
    have h1 : cut.α = -(Rnode.prob.Mᵀ *ᵥ mult.ρ k + (Rnode.prob.A.map Int.cast)ᵀ *ᵥ mult.μ k +
        Rnode.Pcutᵀ *ᵥ mult.χ k + mult.θ k • Rnode.prob.disjunctRowG k) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hα)
    have h2 : cut.β = -(Rnode.prob.Nᵀ *ᵥ mult.ρ k + (Rnode.prob.B.map Int.cast)ᵀ *ᵥ mult.μ k +
        mult.η k - mult.ζ k + Rnode.Qcutᵀ *ᵥ mult.χ k + mult.θ k • Rnode.prob.disjunctRowH Δŷ k) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc, sub_eq_add_neg] using hβ)
    have hM' : (Rnode.prob.Mᵀ *ᵥ mult.ρ k) ⬝ᵥ u.xCopy k +
          (Rnode.prob.Nᵀ *ᵥ mult.ρ k) ⬝ᵥ u.yCopy k =
        mult.ρ k ⬝ᵥ (Rnode.prob.M *ᵥ u.xCopy k + Rnode.prob.N *ᵥ u.yCopy k) := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_add]
    have hA' : ((Rnode.prob.A.map Int.cast)ᵀ *ᵥ mult.μ k) ⬝ᵥ u.xCopy k +
          ((Rnode.prob.B.map Int.cast)ᵀ *ᵥ mult.μ k) ⬝ᵥ u.yCopy k =
        mult.μ k ⬝ᵥ (Rnode.prob.A.map Int.cast *ᵥ u.xCopy k +
          Rnode.prob.B.map Int.cast *ᵥ u.yCopy k) := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_add]
    have hP' : (Rnode.Pcutᵀ *ᵥ mult.χ k) ⬝ᵥ u.xCopy k +
          (Rnode.Qcutᵀ *ᵥ mult.χ k) ⬝ᵥ u.yCopy k =
        mult.χ k ⬝ᵥ (Rnode.Pcut *ᵥ u.xCopy k + Rnode.Qcut *ᵥ u.yCopy k) := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_add]
    have hp1 : u.lam k * (Rnode.prob.h ⬝ᵥ mult.ρ k) ≤
        mult.ρ k ⬝ᵥ (Rnode.prob.M *ᵥ u.xCopy k + Rnode.prob.N *ᵥ u.yCopy k) := by
      have hs : u.lam k * (Rnode.prob.h ⬝ᵥ mult.ρ k) =
          mult.ρ k ⬝ᵥ (fun i ↦ u.lam k * Rnode.prob.h i) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hM i) (hρ i)
    have hp2 : u.lam k * ((fun i ↦ (Rnode.prob.f i : ℝ)) ⬝ᵥ mult.μ k) ≤
        mult.μ k ⬝ᵥ (Rnode.prob.A.map Int.cast *ᵥ u.xCopy k +
          Rnode.prob.B.map Int.cast *ᵥ u.yCopy k) := by
      have hs : u.lam k * ((fun i ↦ (Rnode.prob.f i : ℝ)) ⬝ᵥ mult.μ k) =
          mult.μ k ⬝ᵥ (fun i ↦ u.lam k * (Rnode.prob.f i : ℝ)) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hA i) (hμ i)
    have hp3 : u.lam k * ((fun j ↦ (Rnode.prob.ℓ j : ℝ)) ⬝ᵥ mult.η k) ≤
        mult.η k ⬝ᵥ u.yCopy k := by
      have hs : u.lam k * ((fun j ↦ (Rnode.prob.ℓ j : ℝ)) ⬝ᵥ mult.η k) =
          mult.η k ⬝ᵥ (fun j ↦ u.lam k * (Rnode.prob.ℓ j : ℝ)) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hlo j) (hη j)
    have hp4 : mult.ζ k ⬝ᵥ u.yCopy k ≤
        u.lam k * ((fun j ↦ (Rnode.prob.u j : ℝ)) ⬝ᵥ mult.ζ k) := by
      have hs : u.lam k * ((fun j ↦ (Rnode.prob.u j : ℝ)) ⬝ᵥ mult.ζ k) =
          mult.ζ k ⬝ᵥ (fun j ↦ u.lam k * (Rnode.prob.u j : ℝ)) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hhi j) (hζ j)
    have hp5 : u.lam k * (Rnode.rcut ⬝ᵥ mult.χ k) ≤
        mult.χ k ⬝ᵥ (Rnode.Pcut *ᵥ u.xCopy k + Rnode.Qcut *ᵥ u.yCopy k) := by
      have hs : u.lam k * (Rnode.rcut ⬝ᵥ mult.χ k) =
          mult.χ k ⬝ᵥ (fun i ↦ u.lam k * Rnode.rcut i) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hC i) (hχ i)
    have hp6 : u.lam k * (Rnode.prob.disjunctRhs Δŷ k * mult.θ k) ≤
        mult.θ k * (Rnode.prob.disjunctRowG k ⬝ᵥ u.xCopy k +
          Rnode.prob.disjunctRowH Δŷ k ⬝ᵥ u.yCopy k) := by
      have hs : u.lam k * (Rnode.prob.disjunctRhs Δŷ k * mult.θ k) =
          mult.θ k * (u.lam k * Rnode.prob.disjunctRhs Δŷ k) := by ring
      rw [hs]
      exact mul_le_mul_of_nonneg_left hD hθ
    have hγlam : u.lam k * cut.γ ≤
        u.lam k * (Rnode.prob.h ⬝ᵥ mult.ρ k + (fun i ↦ (Rnode.prob.f i : ℝ)) ⬝ᵥ mult.μ k +
          (fun j ↦ (Rnode.prob.ℓ j : ℝ)) ⬝ᵥ mult.η k -
          (fun j ↦ (Rnode.prob.u j : ℝ)) ⬝ᵥ mult.ζ k +
          Rnode.rcut ⬝ᵥ mult.χ k + Rnode.prob.disjunctRhs Δŷ k * mult.θ k) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam
    have heval : cut.α ⬝ᵥ u.xCopy k + cut.β ⬝ᵥ u.yCopy k + u.lam k * cut.γ =
        u.lam k * cut.γ -
          (mult.ρ k ⬝ᵥ (Rnode.prob.M *ᵥ u.xCopy k + Rnode.prob.N *ᵥ u.yCopy k) +
            mult.μ k ⬝ᵥ (Rnode.prob.A.map Int.cast *ᵥ u.xCopy k +
              Rnode.prob.B.map Int.cast *ᵥ u.yCopy k) +
            mult.η k ⬝ᵥ u.yCopy k - mult.ζ k ⬝ᵥ u.yCopy k +
            mult.χ k ⬝ᵥ (Rnode.Pcut *ᵥ u.xCopy k + Rnode.Qcut *ᵥ u.yCopy k) +
            mult.θ k * (Rnode.prob.disjunctRowG k ⬝ᵥ u.xCopy k +
              Rnode.prob.disjunctRowH Δŷ k ⬝ᵥ u.yCopy k)) := by
      rw [h1, h2]
      simp only [neg_dotProduct, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linarith [hM', hA', hP']
    rw [heval]
    linarith [hγlam]
  have hsum_eq : cut.eval zStar =
      ∑ k ∈ active, (cut.α ⬝ᵥ u.xCopy k + cut.β ⬝ᵥ u.yCopy k + u.lam k * cut.γ) := by
    rw [CGLPCut.eval_apply, ← hxSum, ← hySum, dotProduct_sum, dotProduct_sum]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hlamSum, one_mul]
  rw [hsum_eq]
  exact Finset.sum_nonpos hk_le

/-- Weak LP duality between primal and dual CGLP over the full disjunct index set. -/
theorem NodeRelaxation.cglp_weak_duality {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut}
    {Δŷ : Fin n₂ → ℤ} {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    {u : CGLPPrimalSol n₁ n₂ m₂} {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hprim : Rnode.IsCGLPPrimalFeasible Δŷ zStar u)
    (hdual : Rnode.IsCGLPDualFeasible Δŷ cut mult) :
    cut.eval zStar ≤ 0 :=
  Rnode.cglp_weak_duality_on hprim hdual

/-- Any extreme point `zStar` of `P` lying outside `D_k(Δŷ)` for every `k ∈ active` cannot belong
to `conv(⋃ k ∈ active, P ∩ D_k(Δŷ))`. -/
theorem NodeRelaxation.not_mem_convexHull_disjunct_of_extremePoint_on
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {active : Finset (DisjunctIdx m₂ n₂)}
    {Δŷ : Fin n₂ → ℤ} {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hext : zStar ∈ Set.extremePoints ℝ Rnode.carrier)
    (hnotD : ∀ k ∈ active, zStar ∉ Rnode.prob.disjunct Δŷ k) :
    zStar ∉ convexHull ℝ (⋃ k ∈ active, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) := by
  classical
  intro hconv
  rw [mem_convexHull_iff_exists_fintype] at hconv
  rcases hconv with ⟨ι, _, w, p, hw0, hw1, hp, hsum⟩
  have hex_i₀ : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra hnone
    push Not at hnone
    have hw_zero : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hw0 i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hp_ne : ∀ i : ι, p i ≠ zStar := by
    intro i hi
    have hpi := hp i
    simp only [mem_iUnion] at hpi
    obtain ⟨k, hk, _, hD⟩ := hpi
    exact hnotD k hk (hi ▸ hD)
  have hlt1 : w i₀ < 1 := by
    by_contra hge1
    have hge1' : 1 ≤ w i₀ := not_lt.mp hge1
    have hsplit_w := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
    have hrest : ∑ i ∈ Finset.univ.erase i₀, w i = 0 := by
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, w i := Finset.sum_nonneg fun i _ ↦ hw0 i
      linarith
    have hw_other : ∀ i ∈ Finset.univ.erase i₀, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw0 i).mp hrest
    have hsum_single : ∑ i : ι, w i • p i = w i₀ • p i₀ := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ w i • p i) (Finset.mem_univ i₀)]
      have h0 : ∑ i ∈ Finset.univ.erase i₀, w i • p i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_other i hi, zero_smul]
      rw [h0, add_zero]
    have hw_eq1 : w i₀ = 1 := by linarith
    rw [hsum_single, hw_eq1, one_smul] at hsum
    exact hp_ne i₀ hsum
  let b : ℝ := 1 - w i₀
  have hb_pos : 0 < b := sub_pos.mpr hlt1
  let s : Finset ι := Finset.univ.erase i₀
  let q : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := b⁻¹ • ∑ i ∈ s, w i • p i
  have hsum_w_s : ∑ i ∈ s, w i = b := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
    dsimp [s, b]
    linarith
  have hp_carrier : ∀ i : ι, p i ∈ Rnode.carrier := by
    intro i
    have hpi := hp i
    simp only [mem_iUnion] at hpi
    obtain ⟨_, _, hC, _⟩ := hpi
    exact hC
  have hq_mem : q ∈ Rnode.carrier := by
    have hw_s_nn : ∀ i ∈ s, 0 ≤ b⁻¹ * w i :=
      fun i _ ↦ mul_nonneg (inv_nonneg.mpr hb_pos.le) (hw0 i)
    have hw_s_sum : ∑ i ∈ s, b⁻¹ * w i = 1 := by
      rw [← Finset.mul_sum, hsum_w_s, inv_mul_cancel₀ hb_pos.ne']
    have hq_eq : q = ∑ i ∈ s, (b⁻¹ * w i) • p i := by
      simp only [q, Finset.smul_sum, smul_smul]
    rw [hq_eq]
    exact Rnode.convex_carrier.sum_mem hw_s_nn hw_s_sum fun i _ ↦ hp_carrier i
  have hseg : zStar ∈ openSegment ℝ (p i₀) q := by
    refine ⟨w i₀, b, hi₀, hb_pos, by dsimp [b]; ring, ?_⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ w i • p i) (Finset.mem_univ i₀)
    have hbq : b • q = ∑ i ∈ Finset.univ.erase i₀, w i • p i := by
      dsimp [q, s]
      rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
    rw [hbq, hsplit, hsum]
  have hpeq := (mem_extremePoints_iff_left.mp hext).2 (p i₀) (hp_carrier i₀) q hq_mem hseg
  exact hp_ne i₀ hpeq

/-- Any extreme point `zStar` of `P` lying outside every disjunct `D_k(Δŷ)` cannot belong to
`conv(⋃ k, P ∩ D_k(Δŷ))`. -/
theorem NodeRelaxation.not_mem_convexHull_disjunct_of_extremePoint
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {Δŷ : Fin n₂ → ℤ}
    {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hext : zStar ∈ Set.extremePoints ℝ Rnode.carrier)
    (hnotD : ∀ k : DisjunctIdx m₂ n₂, zStar ∉ Rnode.prob.disjunct Δŷ k) :
    zStar ∉ convexHull ℝ (⋃ k : DisjunctIdx m₂ n₂, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) := by
  have heq : (⋃ k : DisjunctIdx m₂ n₂, Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k) =
      ⋃ k ∈ (Finset.univ : Finset (DisjunctIdx m₂ n₂)),
        Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k := by
    ext w; simp
  rw [heq]
  exact Rnode.not_mem_convexHull_disjunct_of_extremePoint_on hext fun k _ ↦ hnotD k

end CGLPDefs

end Papers.arxiv_2610_01197
