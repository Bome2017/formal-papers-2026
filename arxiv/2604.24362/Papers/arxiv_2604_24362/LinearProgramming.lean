module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, "Practical lower bounds
   for hybrid quantum interior point methods in linear programming", arXiv:2604.24362,
   https://arxiv.org/abs/2604.24362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24362.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Programming Duality, Standard Form, Basis Selection, and NES (`arXiv:2604.24362`)

This module formalizes the linear programming and Normal Equation System (NES) foundations in
Sections 3.1 and 4.3 of `arXiv:2604.24362`:

## Main results

- `weak_duality`, `duality_gap_eq_dotProduct`, `complementary_slackness_iff`, `strong_duality`:
  weak duality, duality-gap identity, complementary slackness, and strong LP duality for
  standard-form linear programs (`equation:LinearProgram`, `equation:DualProgram`,
  `main.tex:161-179`), reusing `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.
- `standardFormReduction_feasible_iff`, `twoSidedBound_slack_iff`: equivalence of general LP
  constraints (inequalities, two-sided bounds, and free variables) with standard form
  (Section 4.3, `main.tex:481`).
- `exists_invertible_column_basis`: every full-row-rank matrix `A` admits a partition of its
  columns into an invertible basic square block `A_B` and non-basic columns `A_N` (`main.tex:220`).
- `nesMatrix_isHermitian`, `nesMatrix_posDef`, `nesMatrix_isUnit`: symmetry, positive definiteness,
  and invertibility of the NES matrix `M = A D² Aᵀ` (`main.tex:207`).
- `nes_exact_iff_newtonSystem`, `nes_inexact_residual_propagation`: exact equivalence between the
  NES and the full Newton system (`equation:NewtonSystem`, `equation:NormalEquationSystem`,
  `equation:NormalEquationSystemUpdates`) and residual propagation exclusively into primal
  feasibility (`main.tex:209-218`).
-/

public section

namespace Papers.arxiv_2604_24362

open Matrix

section LPDuality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Duality-gap identity: for primal equality-feasible `x` and dual equality-feasible `(y, s)`,
the objective gap `cᵀ x - bᵀ y` equals the complementarity inner product `xᵀ s`
(`main.tex:162-179`, `main.tex:273`). -/
theorem duality_gap_eq_dotProduct {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {x : κ → ℝ} {y : ι → ℝ} {s : κ → ℝ}
    (hAx : A *ᵥ x = b) (hAys : Aᵀ *ᵥ y + s = c) :
    c ⬝ᵥ x - b ⬝ᵥ y = x ⬝ᵥ s := by
  have h1 : c ⬝ᵥ x = (Aᵀ *ᵥ y) ⬝ᵥ x + s ⬝ᵥ x := by
    rw [← hAys, add_dotProduct]
  have h2 : (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_mulVec, mulVec_transpose]
  rw [h1, h2, hAx, dotProduct_comm b y, dotProduct_comm s x]
  ring

/-- Weak LP duality: for any primal feasible `x` and dual feasible `(y, s)`,
`bᵀ y ≤ cᵀ x` (`equation:LinearProgram`, `equation:DualProgram`, `main.tex:172`). -/
theorem weak_duality {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {x : κ → ℝ} {y : ι → ℝ} {s : κ → ℝ}
    (hx : PrimalFeasible A b x) (hys : DualFeasible A c y s) :
    b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  have hgap := duality_gap_eq_dotProduct hx.1 hys.1
  have hxs : 0 ≤ x ⬝ᵥ s := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx.2 i) (hys.2 i)
  linarith

/-- Complementary slackness characterization of zero duality gap for primal-dual feasible
points (`equation:LinearProgram`, `equation:DualProgram`, `main.tex:172`, `main.tex:265`). -/
theorem complementary_slackness_iff {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {x : κ → ℝ} {y : ι → ℝ} {s : κ → ℝ}
    (hx : PrimalFeasible A b x) (hys : DualFeasible A c y s) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔ ∀ i : κ, x i * s i = 0 := by
  have hgap := duality_gap_eq_dotProduct hx.1 hys.1
  constructor
  · intro heq i
    have hsum : ∑ j : κ, x j * s j = 0 := by
      change x ⬝ᵥ s = 0
      linarith
    have hnonneg : ∀ j ∈ (Finset.univ : Finset κ), 0 ≤ x j * s j :=
      fun j _ ↦ mul_nonneg (hx.2 j) (hys.2 j)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  · intro hzero
    have hsum : x ⬝ᵥ s = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
    linarith

/-- Strong LP duality for standard-form linear programs (`equation:LinearProgram`,
`equation:DualProgram`, `main.tex:172`): whenever both primal and dual are feasible, their
optimal values exist and coincide. Proved by reducing to
`Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`. -/
theorem strong_duality (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ)
    (hP : ∃ x, PrimalFeasible A b x) (hD : ∃ y s, DualFeasible A c y s) :
    ∃ v : ℝ,
      IsLeast ((c ⬝ᵥ ·) '' {x | PrimalFeasible A b x}) v ∧
      IsGreatest ((b ⬝ᵥ ·) '' {y | ∃ s, DualFeasible A c y s}) v := by
  let A' : Matrix (ι ⊕ ι) κ ℝ := Matrix.of fun idx j ↦
    match idx with
    | .inl i => A i j
    | .inr i => -A i j
  let b' : ι ⊕ ι → ℝ := fun idx ↦
    match idx with
    | .inl i => b i
    | .inr i => -b i
  let c' : κ → ℝ := -c
  have hAx_iff : ∀ x : κ → ℝ, A' *ᵥ x ≤ b' ↔ A *ᵥ x = b := by
    intro x
    constructor
    · intro h
      ext i
      have h1 : (A *ᵥ x) i ≤ b i := h (.inl i)
      have h2 : (A' *ᵥ x) (.inr i) ≤ b' (.inr i) := h (.inr i)
      have h2' : -(A *ᵥ x) i ≤ -b i := by
        simpa [A', b', mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using h2
      linarith
    · intro h idx
      cases idx with
      | inl i => exact le_of_eq (congr_fun h i)
      | inr i =>
        have hi : (A *ᵥ x) i = b i := congr_fun h i
        have hneg : (A' *ᵥ x) (.inr i) = -(A *ᵥ x) i := by
          simp [A', mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
        rw [hneg, hi]
  have hP' : ∃ x, 0 ≤ x ∧ A' *ᵥ x ≤ b' := by
    obtain ⟨x, hx1, hx2⟩ := hP
    exact ⟨x, hx2, (hAx_iff x).mpr hx1⟩
  have hdual_vecMul : ∀ y' : ι ⊕ ι → ℝ,
      y' ᵥ* A' = Aᵀ *ᵥ ((fun i ↦ y' (.inl i)) - (fun i ↦ y' (.inr i))) := by
    intro y'
    ext j
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, mulVec, transpose_apply,
      Pi.sub_apply, A', Matrix.of_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdual_dot : ∀ y' : ι ⊕ ι → ℝ,
      y' ⬝ᵥ b' = b ⬝ᵥ ((fun i ↦ y' (.inl i)) - (fun i ↦ y' (.inr i))) := by
    intro y'
    simp only [dotProduct, Fintype.sum_sum_type, b', Pi.sub_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hD' : ∃ y' : ι ⊕ ι → ℝ, 0 ≤ y' ∧ c' ≤ y' ᵥ* A' := by
    obtain ⟨y, s, hAys, hs⟩ := hD
    let y' : ι ⊕ ι → ℝ := fun idx ↦
      match idx with
      | .inl i => max (-y i) 0
      | .inr i => max (y i) 0
    refine ⟨y', fun idx ↦ ?_, ?_⟩
    · cases idx with
      | inl i => exact le_max_right _ _
      | inr i => exact le_max_right _ _
    · rw [hdual_vecMul]
      have hdiff : (fun i ↦ y' (.inl i)) - (fun i ↦ y' (.inr i)) = -y := by
        ext i
        simp only [Pi.sub_apply, Pi.neg_apply, y']
        rcases le_total (y i) 0 with hy | hy
        · rw [max_eq_left (neg_nonneg.mpr hy), max_eq_right hy]; ring
        · rw [max_eq_right (neg_nonpos.mpr hy), max_eq_left hy]; ring
      rw [hdiff, mulVec_neg]
      intro j
      change -c j ≤ -(Aᵀ *ᵥ y) j
      have hj : (Aᵀ *ᵥ y) j + s j = c j := congr_fun hAys j
      have hsj : 0 ≤ s j := hs j
      linarith
  obtain ⟨v', hvP', hvD'⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A' b' c' hP' hD'
  refine ⟨-v', ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨x, ⟨hx0, hAx'⟩, hcx'⟩ := hvP'.1
    dsimp only at hcx'
    refine ⟨x, ⟨(hAx_iff x).mp hAx', hx0⟩, ?_⟩
    have hneg : c' ⬝ᵥ x = -(c ⬝ᵥ x) := neg_dotProduct c x
    linarith
  · rintro _ ⟨x, ⟨hAx, hx0⟩, rfl⟩
    have hle : c' ⬝ᵥ x ≤ v' := hvP'.2 ⟨x, ⟨hx0, (hAx_iff x).mpr hAx⟩, rfl⟩
    have hneg : c' ⬝ᵥ x = -(c ⬝ᵥ x) := neg_dotProduct c x
    linarith
  · obtain ⟨y', ⟨_, hcy'⟩, hyb'⟩ := hvD'.1
    dsimp only at hyb'
    let y : ι → ℝ := (fun i ↦ y' (.inr i)) - (fun i ↦ y' (.inl i))
    let s : κ → ℝ := c - Aᵀ *ᵥ y
    refine ⟨y, ⟨s, ?_, ?_⟩, ?_⟩
    · simp [s]
    · intro j
      have hj : c' j ≤ (y' ᵥ* A') j := hcy' j
      rw [hdual_vecMul] at hj
      have hneg_y : (fun i ↦ y' (.inl i)) - (fun i ↦ y' (.inr i)) = -y := by
        ext i; simp [y]
      rw [hneg_y, mulVec_neg, Pi.neg_apply] at hj
      change 0 ≤ c j - (Aᵀ *ᵥ y) j
      change -c j ≤ -(Aᵀ *ᵥ y) j at hj
      linarith
    · rw [hdual_dot] at hyb'
      have hneg_y : (fun i ↦ y' (.inl i)) - (fun i ↦ y' (.inr i)) = -y := by
        ext i; simp [y]
      rw [hneg_y, dotProduct_neg] at hyb'
      linarith
  · rintro _ ⟨y, ⟨s, hAys, hs⟩, rfl⟩
    let y' : ι ⊕ ι → ℝ := fun idx ↦
      match idx with
      | .inl i => max (-y i) 0
      | .inr i => max (y i) 0
    have hy'0 : 0 ≤ y' := fun idx ↦ by
      cases idx with
      | inl i => exact le_max_right _ _
      | inr i => exact le_max_right _ _
    have hdiff : (fun i ↦ y' (.inl i)) - (fun i ↦ y' (.inr i)) = -y := by
      ext i
      simp only [Pi.sub_apply, Pi.neg_apply, y']
      rcases le_total (y i) 0 with hy | hy
      · rw [max_eq_left (neg_nonneg.mpr hy), max_eq_right hy]; ring
      · rw [max_eq_right (neg_nonpos.mpr hy), max_eq_left hy]; ring
    have hcy' : c' ≤ y' ᵥ* A' := by
      rw [hdual_vecMul, hdiff, mulVec_neg]
      intro j
      change -c j ≤ -(Aᵀ *ᵥ y) j
      have hj : (Aᵀ *ᵥ y) j + s j = c j := congr_fun hAys j
      have hsj : 0 ≤ s j := hs j
      linarith
    have hge : v' ≤ y' ⬝ᵥ b' := hvD'.2 ⟨y', ⟨hy'0, hcy'⟩, rfl⟩
    rw [hdual_dot, hdiff, dotProduct_neg] at hge
    linarith

end LPDuality

section StandardFormReduction

/-- Splitting free variables `x = x⁺ - x⁻` (`x⁺, x⁻ ≥ 0`) and introducing non-negative slack
and surplus variables converts any general LP with equality, `≤`, and `≥` constraints into
standard form while preserving feasibility and the linear objective value
(Section 4.3, `main.tex:481`). -/
theorem standardFormReduction_feasible_iff {ιEq ιLe ιGe κ : Type*} [Fintype κ]
    (AEq : Matrix ιEq κ ℝ) (bEq : ιEq → ℝ)
    (ALe : Matrix ιLe κ ℝ) (bLe : ιLe → ℝ)
    (AGe : Matrix ιGe κ ℝ) (bGe : ιGe → ℝ)
    (c : κ → ℝ) (x : κ → ℝ) :
    (AEq *ᵥ x = bEq ∧ ALe *ᵥ x ≤ bLe ∧ bGe ≤ AGe *ᵥ x) ↔
      ∃ (xPos xNeg : κ → ℝ) (u : ιLe → ℝ) (v : ιGe → ℝ),
        0 ≤ xPos ∧ 0 ≤ xNeg ∧ 0 ≤ u ∧ 0 ≤ v ∧
        x = xPos - xNeg ∧
        AEq *ᵥ (xPos - xNeg) = bEq ∧
        ALe *ᵥ (xPos - xNeg) + u = bLe ∧
        AGe *ᵥ (xPos - xNeg) - v = bGe ∧
        c ⬝ᵥ xPos - c ⬝ᵥ xNeg = c ⬝ᵥ x := by
  constructor
  · rintro ⟨hEq, hLe, hGe⟩
    have hxsplit : (fun i ↦ max (x i) 0) - (fun i ↦ max (-x i) 0) = x := by
      ext i
      simp only [Pi.sub_apply]
      rcases le_total (x i) 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
    refine ⟨fun i ↦ max (x i) 0, fun i ↦ max (-x i) 0, bLe - ALe *ᵥ x, AGe *ᵥ x - bGe,
      fun i ↦ le_max_right _ _, fun i ↦ le_max_right _ _,
      sub_nonneg.mpr hLe, sub_nonneg.mpr hGe, hxsplit.symm, ?_, ?_, ?_, ?_⟩
    · rw [hxsplit, hEq]
    · rw [hxsplit]; abel
    · rw [hxsplit]; abel
    · rw [← dotProduct_sub, hxsplit]
  · rintro ⟨xPos, xNeg, u, v, _, _, hu, hv, rfl, hEq, hLe, hGe, _⟩
    refine ⟨hEq, ?_, ?_⟩
    · intro i
      have hi : (ALe *ᵥ (xPos - xNeg)) i + u i = bLe i := congr_fun hLe i
      have hui : 0 ≤ u i := hu i
      linarith
    · intro i
      have hi : (AGe *ᵥ (xPos - xNeg)) i - v i = bGe i := congr_fun hGe i
      have hvi : 0 ≤ v i := hv i
      linarith

/-- Two-sided variable bounds `l ≤ x ≤ u` are equivalent to two equality constraints with
non-negative slack variables (`main.tex:481`). -/
theorem twoSidedBound_slack_iff {κ : Type*} (l u x : κ → ℝ) :
    (l ≤ x ∧ x ≤ u) ↔
      ∃ (sLo sHi : κ → ℝ), 0 ≤ sLo ∧ 0 ≤ sHi ∧ x - sLo = l ∧ x + sHi = u := by
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨x - l, u - x, sub_nonneg.mpr hl, sub_nonneg.mpr hu, by abel, by abel⟩
  · rintro ⟨sLo, sHi, hLo, hHi, h1, h2⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi : x i - sLo i = l i := congr_fun h1 i
      have h0 : 0 ≤ sLo i := hLo i
      linarith
    · have hi : x i + sHi i = u i := congr_fun h2 i
      have h0 : 0 ≤ sHi i := hHi i
      linarith

end StandardFormReduction

section FullRowRankAndBasis

/-- Full row rank (`Function.Surjective A.mulVec`) implies injectivity of `Aᵀ *ᵥ ·`. -/
theorem transpose_mulVec_injective_of_surjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hsurj : Function.Surjective A.mulVec) :
    Function.Injective Aᵀ.mulVec := by
  intro y₁ y₂ h
  have hsub : Aᵀ *ᵥ (y₁ - y₂) = 0 := by
    rw [mulVec_sub, h, sub_self]
  obtain ⟨u, hu⟩ := hsurj (y₁ - y₂)
  have hdot : (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by
    calc (y₁ - y₂) ⬝ᵥ (y₁ - y₂)
        = (A *ᵥ u) ⬝ᵥ (y₁ - y₂) := by rw [hu]
      _ = u ⬝ᵥ (Aᵀ *ᵥ (y₁ - y₂)) := by rw [dotProduct_mulVec, vecMul_transpose]
      _ = 0 := by rw [hsub, dotProduct_zero]
  have hzero : y₁ - y₂ = 0 := by
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (y₁ - y₂) j * (y₁ - y₂) j :=
      fun j _ ↦ mul_self_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  exact sub_eq_zero.mp hzero

/-- Every full-row-rank matrix `A : Matrix ι κ ℝ` admits a basis subset `B : Finset κ` of
cardinality `|ι|` and a column-splitting equivalence `e : ι ⊕ {j : κ // j ∉ B} ≃ κ` whose
basic submatrix `basicBlock A e` is invertible (`main.tex:220`). -/
theorem exists_invertible_column_basis {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A : Matrix ι κ ℝ} (hsurj : Function.Surjective A.mulVec) :
    ∃ (B : Finset κ) (e : ι ⊕ {j : κ // j ∉ B} ≃ κ),
      B.card = Fintype.card ι ∧ IsUnit (basicBlock A e) := by
  classical
  have hspan_top : Submodule.span ℝ (Set.range fun j : κ ↦ A.col j) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨u, hu⟩ := hsurj v
    have hmul : v = ∑ j : κ, u j • A.col j := by
      rw [← hu]
      ext i
      simp [mulVec, dotProduct, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨β, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ (fun j : κ ↦ A.col j)
  rw [hspan_top] at hspan
  have hFintypeβ : Fintype β := Fintype.ofInjective a ha_inj
  let b : Module.Basis β ℝ (ι → ℝ) := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hcard : Fintype.card β = Fintype.card ι := by
    have h1 : Module.finrank ℝ (ι → ℝ) = Fintype.card β := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ
    linarith
  let eB : ι ≃ β := (Fintype.equivOfCardEq hcard).symm
  let f : ι → κ := a ∘ eB
  have hf_inj : Function.Injective f := ha_inj.comp eB.injective
  let B : Finset κ := Finset.univ.image f
  have hBcard : B.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  have hf_mem : ∀ i : ι, f i ∈ B := fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)
  let e : ι ⊕ {j : κ // j ∉ B} ≃ κ :=
    Equiv.ofBijective
      (fun x ↦ match x with | .inl i => f i | .inr j => j.1)
      ⟨by
        rintro (i₁ | ⟨j₁, hj₁⟩) (i₂ | ⟨j₂, hj₂⟩) h
        · dsimp only at h
          exact congrArg Sum.inl (hf_inj h)
        · dsimp only at h
          exact absurd (h ▸ hf_mem i₁) hj₂
        · dsimp only at h
          exact absurd (h.symm ▸ hf_mem i₂) hj₁
        · dsimp only at h
          exact congrArg Sum.inr (Subtype.ext h),
       by
        intro k
        by_cases hk : k ∈ B
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk
          exact ⟨.inl i, hi⟩
        · exact ⟨.inr ⟨k, hk⟩, rfl⟩⟩
  refine ⟨B, e, hBcard, ?_⟩
  have hcol_li : LinearIndependent ℝ (basicBlock A e).col := by
    have hcomp : (basicBlock A e).col = (fun j : κ ↦ A.col j) ∘ a ∘ eB := by
      ext i r
      simp [basicBlock_apply, e, f]
    rw [hcomp]
    exact hli.comp eB eB.injective
  rw [Matrix.isUnit_iff_isUnit_det]
  have hker : LinearMap.ker (basicBlock A e).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    have hsum : ∑ i : ι, v i • (basicBlock A e).col i = 0 := by
      ext r
      have hr := congr_fun hv r
      simpa [mulVec, dotProduct, mul_comm] using hr
    exact funext fun i ↦ Fintype.linearIndependent_iff.mp hcol_li v hsum i
  have hdet_ne : (basicBlock A e).det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv_mem : v ∈ LinearMap.ker (basicBlock A e).mulVecLin := by
      simpa [LinearMap.mem_ker, mulVecLin_apply] using hv_ker
    rw [hker, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  exact isUnit_iff_ne_zero.mpr hdet_ne

end FullRowRankAndBasis

section NESTheorems

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The NES matrix `M = A D² Aᵀ` is symmetric (`IsHermitian`) (`main.tex:207`). -/
theorem nesMatrix_isHermitian (A : Matrix ι κ ℝ) (x s : κ → ℝ) :
    (nesMatrix A x s).IsHermitian := by
  rw [nesMatrix_eq_mul, nesScalingSq_eq_diagonal]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The NES matrix `M = A D² Aᵀ` is positive definite whenever `A` has full row rank and
`(x, s) > 0` (`main.tex:207`). -/
theorem nesMatrix_posDef [Finite ι] {A : Matrix ι κ ℝ} {x s : κ → ℝ}
    (hsurj : Function.Surjective A.mulVec)
    (hx : ∀ i : κ, 0 < x i) (hs : ∀ i : κ, 0 < s i) :
    (nesMatrix A x s).PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨nesMatrix_isHermitian A x s, fun v hv ↦ ?_⟩
  have hquad : star v ⬝ᵥ (nesMatrix A x s *ᵥ v) =
      ∑ j : κ, (x j / s j) * (Aᵀ *ᵥ v) j ^ 2 := by
    simp only [nesMatrix_eq_mul, nesScalingSq_eq_diagonal, star_trivial, Matrix.mul_assoc,
      ← mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  have hAtv : Aᵀ *ᵥ v ≠ 0 := by
    intro hzero
    have hinj := transpose_mulVec_injective_of_surjective hsurj
    exact hv (hinj (by simpa using hzero))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : κ, (Aᵀ *ᵥ v) j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hAtv (funext hall)
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (div_nonneg (hx j).le (hs j).le) (sq_nonneg _)) ?_
  refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
  exact mul_pos (div_pos (hx j₀) (hs j₀)) (sq_pos_of_ne_zero hj₀)

/-- The NES matrix `M = A D² Aᵀ` is invertible whenever `A` has full row rank and
`(x, s) > 0` (`main.tex:207`). -/
theorem nesMatrix_isUnit [Fintype ι] [DecidableEq ι] {A : Matrix ι κ ℝ} {x s : κ → ℝ}
    (hsurj : Function.Surjective A.mulVec)
    (hx : ∀ i : κ, 0 < x i) (hs : ∀ i : κ, 0 < s i) :
    IsUnit (nesMatrix A x s) :=
  (nesMatrix_posDef hsurj hx hs).isUnit

/-- Inexact NES residual propagation (`main.tex:218`): for any (possibly inexact) dual step `dy`,
exact postprocessing via `nesDualUpdate` and `nesPrimalUpdate` satisfies the dual equation
(`equation:NewtonSystem2`) and complementarity equation (`equation:NewtonSystem3`) identically,
while the NES residual `M dy - σ` accumulates exclusively in the primal equation
(`equation:NewtonSystem1`). -/
theorem nes_inexact_residual_propagation [Fintype ι] (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ)
    (x : κ → ℝ) (y : ι → ℝ) (s : κ → ℝ) (β μ : ℝ) (hs : ∀ i : κ, s i ≠ 0) (dy : ι → ℝ) :
    let ds := nesDualUpdate A c y s dy
    let dx := nesPrimalUpdate x s β μ ds
    Aᵀ *ᵥ dy + ds = c - Aᵀ *ᵥ y - s ∧
      (∀ i : κ, x i * ds i + s i * dx i = β * μ - x i * s i) ∧
      A *ᵥ dx - (b - A *ᵥ x) = nesMatrix A x s *ᵥ dy - nesRhs A b c x y s β μ := by
  dsimp only
  have h2 : Aᵀ *ᵥ dy + nesDualUpdate A c y s dy = c - Aᵀ *ᵥ y - s := by
    ext i
    simp [nesDualUpdate_eq]
  have h3 : ∀ i : κ, x i * nesDualUpdate A c y s dy i +
      s i * nesPrimalUpdate x s β μ (nesDualUpdate A c y s dy) i = β * μ - x i * s i := by
    intro i
    simp only [nesPrimalUpdate_eq, nesScalingSq_eq_diagonal, Pi.sub_apply, mulVec_diagonal]
    have hsi : s i ≠ 0 := hs i
    field_simp [hsi]
    ring
  have hD2s : nesScalingSq x s *ᵥ s = x := by
    ext i
    simp only [nesScalingSq_eq_diagonal, mulVec_diagonal]
    exact div_mul_cancel₀ (x i) (hs i)
  have h1 : A *ᵥ nesPrimalUpdate x s β μ (nesDualUpdate A c y s dy) - (b - A *ᵥ x) =
      nesMatrix A x s *ᵥ dy - nesRhs A b c x y s β μ := by
    simp only [nesPrimalUpdate_eq, nesDualUpdate_eq, nesRhs_eq, nesMatrix_eq_mul]
    have hsmul : (fun i ↦ β * μ * (s i)⁻¹) = (β * μ) • (fun i ↦ (s i)⁻¹) := by
      ext i; simp
    rw [hsmul, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_sub, mulVec_sub, mulVec_sub,
      mulVec_sub, mulVec_sub, mulVec_sub, hD2s]
    simp only [Matrix.mul_assoc, ← mulVec_mulVec]
    abel
  exact ⟨h2, h3, h1⟩

/-- Exact equivalence between solving the full primal-dual Newton system (`equation:NewtonSystem`)
and solving the NES (`equation:NormalEquationSystem`) followed by the postprocessing updates
(`equation:NormalEquationSystemUpdates`, `main.tex:209-215`). -/
theorem nes_exact_iff_newtonSystem [Fintype ι] (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ)
    (x : κ → ℝ) (y : ι → ℝ) (s : κ → ℝ) (β μ : ℝ) (hs : ∀ i : κ, s i ≠ 0)
    (dx : κ → ℝ) (dy : ι → ℝ) (ds : κ → ℝ) :
    NewtonSystem A b c x y s β μ dx dy ds ↔
      nesMatrix A x s *ᵥ dy = nesRhs A b c x y s β μ ∧
        ds = nesDualUpdate A c y s dy ∧
        dx = nesPrimalUpdate x s β μ ds := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hds : ds = nesDualUpdate A c y s dy := by
      ext i
      have hi := congr_fun h2 i
      simp only [Pi.add_apply, Pi.sub_apply] at hi
      simp only [nesDualUpdate_eq, Pi.sub_apply]
      linarith
    have hdx : dx = nesPrimalUpdate x s β μ ds := by
      ext i
      have hi := h3 i
      simp only [nesPrimalUpdate_eq, nesScalingSq_eq_diagonal, Pi.sub_apply, mulVec_diagonal]
      have hsi : s i ≠ 0 := hs i
      field_simp [hsi]
      linarith
    have hprop := nes_inexact_residual_propagation A b c x y s β μ hs dy
    have hres : nesMatrix A x s *ᵥ dy - nesRhs A b c x y s β μ = 0 := by
      rw [← hprop.2.2, ← hds, ← hdx, h1, sub_self]
    exact ⟨sub_eq_zero.mp hres, hds, hdx⟩
  · rintro ⟨hM, rfl, rfl⟩
    have hprop := nes_inexact_residual_propagation A b c x y s β μ hs dy
    have h1 : A *ᵥ nesPrimalUpdate x s β μ (nesDualUpdate A c y s dy) = b - A *ᵥ x := by
      have h0 : A *ᵥ nesPrimalUpdate x s β μ (nesDualUpdate A c y s dy) - (b - A *ᵥ x) = 0 := by
        rw [hprop.2.2, hM, sub_self]
      exact sub_eq_zero.mp h0
    exact ⟨h1, hprop.1, hprop.2.1⟩

end NESTheorems

end Papers.arxiv_2604_24362

end
