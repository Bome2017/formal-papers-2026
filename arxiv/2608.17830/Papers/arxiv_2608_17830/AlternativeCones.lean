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
public import Papers.arxiv_2608_17830.AuxiliaryQP
public import Papers.arxiv_2608_17830.NonDegeneracy
public import Papers.arxiv_2608_17830.Meaningfulness
public import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Alternative Critical Cones and Second-Order Conditions Without Strict Complementarity

Formalization of the alternative critical cones and second-order sufficient conditions from
Appendix A (`MinMax.tex:2190-2225, 2319-2325, 2442`) of Stefano Cipolla, Oliver Stein, and
Alain Zemkoho, *A single loop method for quadratic minmax optimization* (`arXiv:2608.17830`):

- **Inner critical cone and `(ISOSC')`**: `QuadraticMinMaxProblem.innerCriticalCone`,
  `QuadraticMinMaxProblem.HasISOSCPrime`, `QuadraticMinMaxProblem.HasISOSC.hasISOSCPrime`, and
  `QuadraticMinMaxProblem.unique_innerOptSet_of_hasISOSCPrime`.
- **Outer critical cone and `(OSOSC')`**: `QuadraticMinMaxProblem.outerCriticalConeAlt`,
  `QuadraticMinMaxProblem.outerCriticalConeAlt_eq_outerCriticalCone`,
  `QuadraticMinMaxProblem.innerSecondOrderTangentSet`,
  `QuadraticMinMaxProblem.innerSecondOrderQuadVal`, `QuadraticMinMaxProblem.HasOSOSCPrime`,
  `QuadraticMinMaxProblem.exists_innerSecondOrderTangentSet_opt`, and
  `QuadraticMinMaxProblem.hasOSOSCPrime_iff_innerSecondOrderQuadVal_pos`.
- **Shared quadratic/KKT algebraic helpers**: `QuadraticMinMaxProblem.innerGrad_eq_of_innerKKT`,
  `QuadraticMinMaxProblem.false_of_isZero_innerGrad_dir`, and
  `QuadraticMinMaxProblem.jointQ_elim_expand`.

## Formalization Notes

None.
-/

public section

open Matrix Set Filter
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

section AlternativeCones

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    (Sum.elim a b) ⬝ᵥ (Sum.elim c d) = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma abs_dotProduct_le {k : ℕ} (u v : Fin k → ℝ) :
    |u ⬝ᵥ v| ≤ (k : ℝ) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ v| ≤ ∑ i : Fin k, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
          (abs_nonneg _) (norm_nonneg _)
    _ = (k : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

private lemma sum_ite_eq_mul {k : ℕ} (Q : Prop) [Decidable Q] (j₀ : Fin k) (c : ℝ)
    (v : Fin k → ℝ) :
    (∑ j : Fin k, (if Q ∧ j = j₀ then c else 0) * v j) = if Q then c * v j₀ else 0 := by
  by_cases hQ : Q
  · simp [hQ, ite_mul]
  · simp [hQ]

/-- Inner critical cone `\mathcal{C}_{Y(x̄)}(ȳ)` (`MinMax.tex:2196`). -/
@[expose] def innerCriticalCone (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {d | (P.Q22 *ᵥ yBar - P.Q12ᵀ *ᵥ xBar - P.cy) ⬝ᵥ d = 0 ∧
    P.BI *ᵥ d = 0 ∧ ∀ j ∈ activeY yBar, 0 ≤ d j}

theorem innerCriticalCone_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    P.innerCriticalCone xBar yBar =
      {d | (P.Q22 *ᵥ yBar - P.Q12ᵀ *ᵥ xBar - P.cy) ⬝ᵥ d = 0 ∧
        P.BI *ᵥ d = 0 ∧ ∀ j ∈ activeY yBar, 0 ≤ d j} := rfl

@[simp, grind =]
theorem mem_innerCriticalCone_iff {xBar : Fin n → ℝ} {yBar d : Fin m → ℝ} :
    d ∈ P.innerCriticalCone xBar yBar ↔
      (P.Q22 *ᵥ yBar - P.Q12ᵀ *ᵥ xBar - P.cy) ⬝ᵥ d = 0 ∧
        P.BI *ᵥ d = 0 ∧ ∀ j ∈ activeY yBar, 0 ≤ d j := Iff.rfl

theorem zero_mem_innerCriticalCone (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    (0 : Fin m → ℝ) ∈ P.innerCriticalCone xBar yBar := by simp

/-- Alternative inner second-order sufficient condition `(ISOSC')` (`eq:SecondOrderCond`):
`dᵀ Q_{22} d > 0` for all nonzero `d ∈ \mathcal{C}_{Y(x̄)}(ȳ)`. -/
@[expose] def HasISOSCPrime (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) : Prop :=
  ∀ d ∈ P.innerCriticalCone xBar yBar, d ≠ 0 → 0 < d ⬝ᵥ (P.Q22 *ᵥ d)

theorem hasISOSCPrime_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    P.HasISOSCPrime xBar yBar =
      (∀ d ∈ P.innerCriticalCone xBar yBar, d ≠ 0 → 0 < d ⬝ᵥ (P.Q22 *ᵥ d)) := rfl

theorem hasISOSCPrime_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} :
    P.HasISOSCPrime xBar yBar ↔
      ∀ d ∈ P.innerCriticalCone xBar yBar, d ≠ 0 → 0 < d ⬝ᵥ (P.Q22 *ᵥ d) := Iff.rfl

/-- Inner gradient relation `Q_{22} ȳ - Q_{12}ᵀ x̄ - c_y = B_Iᵀ λ_I + s_I` from `InnerKKT`. -/
theorem innerGrad_eq_of_innerKKT {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI) :
    P.Q22 *ᵥ yBar - P.Q12ᵀ *ᵥ xBar - P.cy = P.BIᵀ *ᵥ lamI + sI := by
  ext j; have hj := congrFun hkkt.2.2.2 j
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢; linarith

/-- Shared `(ISOSC')` recession contradiction: any nonzero `u` with `B_I u = 0`, `u_j ≥ 0` on
active indices `I_{ȳ}`, `s_I ⬝ᵥ u = 0`, and `uᵀ Q_{22} u = 0` contradicts `(ISOSC')`. -/
theorem false_of_isZero_innerGrad_dir {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hISOSC' : P.HasISOSCPrime xBar yBar) {u : Fin m → ℝ} (hu_ne : u ≠ 0)
    (hBI_u : P.BI *ᵥ u = 0) (hu_nn : ∀ j ∈ activeY yBar, 0 ≤ u j)
    (hs_u : sI ⬝ᵥ u = 0) (hQ22_u : u ⬝ᵥ (P.Q22 *ᵥ u) = 0) : False := by
  have hcrit : u ∈ P.innerCriticalCone xBar yBar := by
    refine ⟨?_, hBI_u, hu_nn⟩
    rw [P.innerGrad_eq_of_innerKKT hkkt, add_dotProduct,
      show (P.BIᵀ *ᵥ lamI) ⬝ᵥ u = 0 by
        rw [mulVec_transpose, ← dotProduct_mulVec, hBI_u, dotProduct_zero],
      hs_u, zero_add]
  linarith [P.hasISOSCPrime_iff.mp hISOSC' u hcrit hu_ne]

/-- Block expansion of `[dxᵀ, dyᵀ] Q [dx; dy] = dxᵀ Q_{11} dx + 2 dxᵀ Q_{12} dy - dyᵀ Q_{22} dy`. -/
theorem jointQ_elim_expand (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    (Sum.elim dx dy) ⬝ᵥ (P.jointQ *ᵥ Sum.elim dx dy) =
      dx ⬝ᵥ (P.Q11 *ᵥ dx) + 2 * (dx ⬝ᵥ (P.Q12 *ᵥ dy)) - dy ⬝ᵥ (P.Q22 *ᵥ dy) := by
  have h12 : dy ⬝ᵥ (P.Q12ᵀ *ᵥ dx) = dx ⬝ᵥ (P.Q12 *ᵥ dy) := by
    rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
  rw [P.jointQ_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sum_elim_dotProduct, dotProduct_add, dotProduct_add, Matrix.neg_mulVec,
    dotProduct_neg, h12]; ring

/-- Under inner KKT and `(ISCS)`, the non-degenerate `(ISOSC)` implies `(ISOSC')`. -/
theorem HasISOSC.hasISOSCPrime {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamI : Fin q → ℝ}
    {sI : Fin m → ℝ} (hISOSC : P.HasISOSC yBar) (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hISCS : HasInnerStrictCompl yBar sI) : P.HasISOSCPrime xBar yBar := by
  rw [hasISOSCPrime_iff]
  intro d hd hne
  have hs_dot : sI ⬝ᵥ d = 0 := by
    have h0 := hd.1
    rw [P.innerGrad_eq_of_innerKKT hkkt, add_dotProduct,
      show (P.BIᵀ *ᵥ lamI) ⬝ᵥ d = 0 by
        rw [mulVec_transpose, ← dotProduct_mulVec, hd.2.1, dotProduct_zero], zero_add] at h0
    exact h0
  have hterms : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ sI j * d j := fun j _ ↦ by
    by_cases hj : j ∈ activeY yBar
    · exact mul_nonneg (hkkt.2.1 j) (hd.2.2 j hj)
    · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
      rw [hs0, zero_mul]
  have htan : d ∈ P.tangentI yBar := P.mem_tangentI_iff.mpr ⟨hd.2.1, fun j hj ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hs_dot j (Finset.mem_univ j)
    have hsPos : 0 < sI j := by have hy0 := mem_activeY_iff.mp hj; linarith [hISCS j]
    exact (mul_eq_zero.mp h0).resolve_left hsPos.ne'⟩
  have hlt := hISOSC d htan hne; rw [Matrix.neg_mulVec, dotProduct_neg] at hlt; linarith

/-- Under `InnerKKT` and `(ISOSC')`, `yBar` is the unique inner optimal solution at `xBar`:
`{yBar} = S(xBar)` (`MinMax.tex:2203`). -/
theorem unique_innerOptSet_of_hasISOSCPrime {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hISOSC' : P.HasISOSCPrime xBar yBar) : P.innerOptSet xBar = {yBar} := by
  ext y; simp only [mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ P.mem_innerOptSet_of_innerKKT hkkt⟩
  have hgap := P.dualObj_sub_obj_eq_of_mem_innerSet_of_mem_dualInnerSet hy.1 ⟨hkkt.2.2.2, hkkt.2.1⟩
  have hval : P.obj xBar y = P.obj xBar yBar := by
    rw [← P.optimalValue_eq_of_mem_innerOptSet hy,
      P.optimalValue_eq_of_mem_innerOptSet (P.mem_innerOptSet_of_innerKKT hkkt)]
  rw [P.dualObj_eq_obj_of_innerKKT hkkt, hval, sub_self] at hgap
  have hquadNN : 0 ≤ (y - yBar) ⬝ᵥ (P.Q22 *ᵥ (y - yBar)) := by
    simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg (y - yBar)
  have hysNN : 0 ≤ y ⬝ᵥ sI := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy.1.2 j) (hkkt.2.1 j)
  have hquad0 : (y - yBar) ⬝ᵥ (P.Q22 *ᵥ (y - yBar)) = 0 := by linarith
  have hys0 : y ⬝ᵥ sI = 0 := by linarith
  have hyBars0 : yBar ⬝ᵥ sI = 0 := Finset.sum_eq_zero fun j _ ↦ hkkt.2.2.1 j
  have hBI : P.BI *ᵥ (y - yBar) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]; ext i
    have h1 := congrFun hy.1.1 i; have h2 := congrFun hkkt.1.1 i
    simp only [Pi.add_apply] at h1 h2 ⊢; linarith
  have hcrit : y - yBar ∈ P.innerCriticalCone xBar yBar := by
    refine ⟨?_, hBI, fun j hj ↦ ?_⟩
    · rw [P.innerGrad_eq_of_innerKKT hkkt, add_dotProduct,
        show (P.BIᵀ *ᵥ lamI) ⬝ᵥ (y - yBar) = 0 by
          rw [mulVec_transpose, ← dotProduct_mulVec, hBI, dotProduct_zero],
        dotProduct_comm sI, sub_dotProduct, hys0, hyBars0]; ring
    · simp only [Pi.sub_apply, mem_activeY_iff.mp hj, sub_zero]; exact hy.1.2 j
  by_contra hne; linarith [P.hasISOSCPrime_iff.mp hISOSC' (y - yBar) hcrit (sub_ne_zero.mpr hne)]

/-- Outer critical cone `\mathcal{C}_X(x̄)` (`eq:Outer-Critical-Cone`, `MinMax.tex:2206-2210`). -/
@[expose] def outerCriticalConeAlt (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (lamI : Fin q → ℝ) :
    Set (Fin n → ℝ) :=
  {d | (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d = 0 ∧
    P.AO *ᵥ d = 0 ∧ ∀ i ∈ activeX xBar, 0 ≤ d i}

theorem outerCriticalConeAlt_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (lamI : Fin q → ℝ) :
    P.outerCriticalConeAlt xBar yBar lamI =
      {d | (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d = 0 ∧
        P.AO *ᵥ d = 0 ∧ ∀ i ∈ activeX xBar, 0 ≤ d i} := rfl

@[simp, grind =]
theorem mem_outerCriticalConeAlt_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamI : Fin q → ℝ}
    {d : Fin n → ℝ} :
    d ∈ P.outerCriticalConeAlt xBar yBar lamI ↔
      (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d = 0 ∧
        P.AO *ᵥ d = 0 ∧ ∀ i ∈ activeX xBar, 0 ≤ d i := Iff.rfl

theorem outerCriticalConeAlt_eq_outerCriticalCone (xBar : Fin n → ℝ) (yBar : Fin m → ℝ)
    (lamI : Fin q → ℝ) :
    P.outerCriticalConeAlt xBar yBar lamI = P.outerCriticalCone xBar yBar lamI := by
  ext d; simp [outerCriticalCone_def]

/-- Inner second-order tangent set `\mathcal{Z}_d(x̄, ȳ, s_I, λ_I)` (`MinMax.tex:2319-2323`). -/
@[expose] def innerSecondOrderTangentSet (_xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (sI : Fin m → ℝ)
    (_lamI : Fin q → ℝ) (d : Fin n → ℝ) : Set (Fin m → ℝ) :=
  {e | (∀ j ∈ activeY yBar, 0 < sI j → e j = 0) ∧
    (∀ j ∈ activeY yBar, sI j = 0 → 0 ≤ e j) ∧
    P.AI *ᵥ d + P.BI *ᵥ e = 0}

theorem innerSecondOrderTangentSet_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (sI : Fin m → ℝ)
    (lamI : Fin q → ℝ) (d : Fin n → ℝ) :
    P.innerSecondOrderTangentSet xBar yBar sI lamI d =
      {e | (∀ j ∈ activeY yBar, 0 < sI j → e j = 0) ∧
        (∀ j ∈ activeY yBar, sI j = 0 → 0 ≤ e j) ∧
        P.AI *ᵥ d + P.BI *ᵥ e = 0} := rfl

@[simp, grind =]
theorem mem_innerSecondOrderTangentSet_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {sI : Fin m → ℝ} {lamI : Fin q → ℝ} {d : Fin n → ℝ} {e : Fin m → ℝ} :
    e ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d ↔
      (∀ j ∈ activeY yBar, 0 < sI j → e j = 0) ∧
      (∀ j ∈ activeY yBar, sI j = 0 → 0 ≤ e j) ∧
      P.AI *ᵥ d + P.BI *ᵥ e = 0 := Iff.rfl

/-- Second-order inner tangent supremum `ρ_d = sup_{e ∈ \mathcal{Z}_d} [dᵀ, eᵀ] Q [d; e]`
(`MinMax.tex:2442`). -/
@[expose] noncomputable def innerSecondOrderQuadVal (xBar : Fin n → ℝ) (yBar : Fin m → ℝ)
    (sI : Fin m → ℝ) (lamI : Fin q → ℝ) (d : Fin n → ℝ) : ℝ :=
  sSup ((fun e ↦ (Sum.elim d e) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d e)) ''
    P.innerSecondOrderTangentSet xBar yBar sI lamI d)

theorem innerSecondOrderQuadVal_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ)
    (sI : Fin m → ℝ) (lamI : Fin q → ℝ) (d : Fin n → ℝ) :
    P.innerSecondOrderQuadVal xBar yBar sI lamI d =
      sSup ((fun e ↦ (Sum.elim d e) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d e)) ''
        P.innerSecondOrderTangentSet xBar yBar sI lamI d) := rfl

/-- Alternative outer second-order sufficient condition `(OSOSC')` (`eq:OuterSecondOrderCond`,
`MinMax.tex:2213-2221`): for every nonzero `d ∈ \mathcal{C}_X(x̄)`, there exists
`e ∈ \mathcal{Z}_d(x̄, ȳ, s_I, λ_I)` with `[dᵀ, eᵀ] Q [d; e] > 0`. -/
@[expose] def HasOSOSCPrime (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (sI : Fin m → ℝ)
    (lamI : Fin q → ℝ) : Prop :=
  ∀ d ∈ P.outerCriticalConeAlt xBar yBar lamI, d ≠ 0 →
    ∃ e ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d,
      0 < (Sum.elim d e) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d e)

theorem hasOSOSCPrime_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (sI : Fin m → ℝ)
    (lamI : Fin q → ℝ) :
    P.HasOSOSCPrime xBar yBar sI lamI =
      (∀ d ∈ P.outerCriticalConeAlt xBar yBar lamI, d ≠ 0 →
        ∃ e ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d,
          0 < (Sum.elim d e) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d e)) := rfl

theorem hasOSOSCPrime_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {sI : Fin m → ℝ}
    {lamI : Fin q → ℝ} :
    P.HasOSOSCPrime xBar yBar sI lamI ↔
      ∀ d ∈ P.outerCriticalConeAlt xBar yBar lamI, d ≠ 0 →
        ∃ e ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d,
          0 < (Sum.elim d e) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d e) := Iff.rfl

/-- Under `InnerKKT` and `(ISOSC')`, any nonempty `\mathcal{Z}_d` admits a maximizer of
`e ↦ [dᵀ, eᵀ] Q [d; e]`. -/
theorem exists_innerSecondOrderTangentSet_opt {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hISOSC' : P.HasISOSCPrime xBar yBar) (d : Fin n → ℝ)
    (hne : (P.innerSecondOrderTangentSet xBar yBar sI lamI d).Nonempty) :
    ∃ eOpt ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d,
      ∀ e ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d,
        (Sum.elim d e) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d e) ≤
          (Sum.elim d eOpt) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d eOpt) := by
  classical
  let κ := (Fin q ⊕ Fin q) ⊕ ((Fin m ⊕ Fin m) ⊕ Fin m)
  let AZ : Matrix κ (Fin m) ℝ := Matrix.of fun r j ↦ match r with
    | Sum.inl (Sum.inl i) => P.BI i j
    | Sum.inl (Sum.inr i) => -P.BI i j
    | Sum.inr (Sum.inl (Sum.inl j₀)) =>
        if (j₀ ∈ activeY yBar ∧ 0 < sI j₀) ∧ j = j₀ then 1 else 0
    | Sum.inr (Sum.inl (Sum.inr j₀)) =>
        if (j₀ ∈ activeY yBar ∧ 0 < sI j₀) ∧ j = j₀ then -1 else 0
    | Sum.inr (Sum.inr j₀) =>
        if (j₀ ∈ activeY yBar ∧ sI j₀ = 0) ∧ j = j₀ then -1 else 0
  let bZ : κ → ℝ := fun r ↦ match r with
    | Sum.inl (Sum.inl i) => -(P.AI *ᵥ d) i
    | Sum.inl (Sum.inr i) => (P.AI *ᵥ d) i
    | Sum.inr _ => 0
  have hpoly : AZ.halfspacePolyhedron bZ = P.innerSecondOrderTangentSet xBar yBar sI lamI d := by
    ext e; simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      mem_innerSecondOrderTangentSet_iff, AZ, bZ, mulVec, dotProduct, Matrix.of_apply]
    refine ⟨fun h ↦ ⟨fun j₀ hj₀ hs ↦ ?_, fun j₀ hj₀ hs ↦ ?_, funext fun i ↦ ?_⟩,
      fun ⟨h1, h2, h3⟩ r ↦ ?_⟩
    · have ha := h (Sum.inr (Sum.inl (Sum.inl j₀)))
      have hb := h (Sum.inr (Sum.inl (Sum.inr j₀)))
      dsimp only at ha hb
      rw [sum_ite_eq_mul (j₀ ∈ activeY yBar ∧ 0 < sI j₀) j₀ 1 e] at ha
      simp only [hj₀, hs, and_self, ↓reduceIte] at ha
      rw [sum_ite_eq_mul (j₀ ∈ activeY yBar ∧ 0 < sI j₀) j₀ (-1) e] at hb
      simp only [hj₀, hs, and_self, ↓reduceIte] at hb
      linarith
    · have ha := h (Sum.inr (Sum.inr j₀))
      dsimp only at ha
      rw [sum_ite_eq_mul (j₀ ∈ activeY yBar ∧ sI j₀ = 0) j₀ (-1) e] at ha
      simp only [hj₀, hs, and_self, ↓reduceIte] at ha
      linarith
    · have ha := h (Sum.inl (Sum.inl i)); have hb := h (Sum.inl (Sum.inr i))
      dsimp only at ha hb
      simp only [neg_mul, Finset.sum_neg_distrib] at ha hb
      change (P.AI *ᵥ d) i + (P.BI *ᵥ e) i = 0; simp only [mulVec, dotProduct]; linarith
    · rcases r with (i | i) | ((j₀ | j₀) | j₀) <;> dsimp only
      · have hi := congrFun h3 i; simp only [mulVec, dotProduct, Pi.add_apply, Pi.zero_apply] at hi
        linarith
      · have hi := congrFun h3 i; simp only [mulVec, dotProduct, Pi.add_apply, Pi.zero_apply,
          neg_mul, Finset.sum_neg_distrib] at hi ⊢; linarith
      · rw [sum_ite_eq_mul (j₀ ∈ activeY yBar ∧ 0 < sI j₀) j₀ 1 e]
        split_ifs with hc
        · linarith [h1 j₀ hc.1 hc.2]
        · exact le_rfl
      · rw [sum_ite_eq_mul (j₀ ∈ activeY yBar ∧ 0 < sI j₀) j₀ (-1) e]
        split_ifs with hc
        · linarith [h1 j₀ hc.1 hc.2]
        · exact le_rfl
      · rw [sum_ite_eq_mul (j₀ ∈ activeY yBar ∧ sI j₀ = 0) j₀ (-1) e]
        split_ifs with hc
        · linarith [h2 j₀ hc.1 hc.2]
        · exact le_rfl
  let cZ : Fin m → ℝ := (-2 : ℝ) • (P.Q12ᵀ *ᵥ d)
  have hobj_eq : ∀ e : Fin m → ℝ,
      -((Sum.elim d e) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d e)) =
        -(d ⬝ᵥ (P.Q11 *ᵥ d)) + (e ⬝ᵥ (P.Q22 *ᵥ e) + cZ ⬝ᵥ e) := fun e ↦ by
    rw [P.jointQ_elim_expand]
    have h12 : (P.Q12ᵀ *ᵥ d) ⬝ᵥ e = d ⬝ᵥ (P.Q12 *ᵥ e) := by
      rw [mulVec_transpose, ← dotProduct_mulVec]
    simp only [cZ, smul_dotProduct, smul_eq_mul, h12]; ring
  have hbdd :
      BddBelow ((fun e ↦ e ⬝ᵥ (P.Q22 *ᵥ e) + cZ ⬝ᵥ e) '' AZ.halfspacePolyhedron bZ) := by
    by_contra hnot; rw [bddBelow_def] at hnot; push Not at hnot
    have hex : ∀ k : ℕ, ∃ e ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d,
        e ⬝ᵥ (P.Q22 *ᵥ e) + cZ ⬝ᵥ e < -((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨_, ⟨e, he, rfl⟩, hlt⟩ := hnot (-((k : ℝ) + 1))
      exact ⟨e, hpoly ▸ he, hlt⟩
    choose eSeq heSeq_mem heSeq_lt using hex
    have he_ne : ∀ k, eSeq k ≠ 0 := fun k h0 ↦ by
      have := heSeq_lt k; simp [h0] at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    let uSeq : ℕ → Fin m → ℝ := fun k ↦ ‖eSeq k‖⁻¹ • eSeq k
    obtain ⟨u, hu_mem, φ, hφ_mono, hu_tend⟩ :=
      (isCompact_sphere (0 : Fin m → ℝ) 1).tendsto_subseq (x := uSeq) fun k ↦ by
        simp [uSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (he_ne k))]
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, h0, dist_self] at hu_mem; norm_num at hu_mem
    have he_norm_unbdd : Tendsto (fun k ↦ ‖eSeq (φ k)‖⁻¹) atTop (𝓝 0) := by
      have hquad_nn : ∀ k, 0 ≤ eSeq k ⬝ᵥ (P.Q22 *ᵥ eSeq k) := fun k ↦ by
        simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg (eSeq k)
      rw [Metric.tendsto_atTop]; intro ε hε
      refine ⟨Nat.ceil (((m : ℝ) * ‖cZ‖ + 1) / ε), fun k hk ↦ ?_⟩
      have hφk : ((m : ℝ) * ‖cZ‖ + 1) / ε ≤ (φ k : ℝ) :=
        (Nat.ceil_le.mp hk).trans (Nat.cast_le.mpr (hφ_mono.id_le k))
      have hlt1 := heSeq_lt (φ k); have hq0 := hquad_nn (φ k)
      have hc0 := abs_dotProduct_le (-cZ) (eSeq (φ k))
      rw [norm_neg, neg_dotProduct, abs_le] at hc0
      have hlin1 : (φ k : ℝ) + 1 < -(cZ ⬝ᵥ eSeq (φ k)) := by linarith
      have hmc : 0 < (m : ℝ) * ‖cZ‖ + 1 := by positivity
      have hlin2 : ((m : ℝ) * ‖cZ‖ + 1) / ε < ((m : ℝ) * ‖cZ‖ + 1) * ‖eSeq (φ k)‖ := by
        nlinarith only [norm_nonneg (eSeq (φ k)), hφk, hlin1, hc0.2]
      have hdiv : ((m : ℝ) * ‖cZ‖ + 1) * 1 < ((m : ℝ) * ‖cZ‖ + 1) * (‖eSeq (φ k)‖ * ε) := by
        have := (div_lt_iff₀ hε).mp hlin2; linarith only [this]
      have hnorm_ge : 1 < ‖eSeq (φ k)‖ * ε := (mul_lt_mul_iff_right₀ hmc).mp hdiv
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_lt_comm₀ (norm_pos_iff.mpr (he_ne (φ k))) hε, inv_eq_one_div, div_lt_iff₀ hε]
      exact hnorm_ge
    have hBI_u : P.BI *ᵥ u = 0 := by
      have hc : Tendsto (fun k ↦ P.BI *ᵥ uSeq (φ k)) atTop (𝓝 (P.BI *ᵥ u)) :=
        (P.BI.mulVecLin.toContinuousLinearMap.continuous.tendsto u).comp hu_tend
      have heq :
          (fun k ↦ P.BI *ᵥ uSeq (φ k)) = fun k ↦ -(‖eSeq (φ k)‖⁻¹ • (P.AI *ᵥ d)) := by
        ext k i
        have h1 := congrFun ((heSeq_mem (φ k)).2.2) i
        simp only [uSeq, Matrix.mulVec_smul, Pi.smul_apply, Pi.neg_apply, Pi.add_apply,
          Pi.zero_apply, smul_eq_mul] at h1 ⊢
        rw [show (P.BI *ᵥ eSeq (φ k)) i = -(P.AI *ᵥ d) i by linarith]; ring
      rw [heq] at hc
      exact tendsto_nhds_unique hc (by simpa using (he_norm_unbdd.smul_const (P.AI *ᵥ d)).neg)
    have hu_nn : ∀ j ∈ activeY yBar, 0 ≤ u j := fun j hj ↦
      ge_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hu_tend)
        (Eventually.of_forall fun k ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (by
          have hmem := heSeq_mem (φ k)
          rcases lt_or_eq_of_le (hkkt.2.1 j) with hs | hs
          · rw [hmem.1 j hj hs]
          · exact hmem.2.1 j hj hs.symm))
    have hs_u : sI ⬝ᵥ u = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j ∈ activeY yBar
      · rcases lt_or_eq_of_le (hkkt.2.1 j) with hs | hs
        · have hu0 : u j = 0 := tendsto_nhds_unique
            ((continuous_apply j).continuousAt.tendsto.comp hu_tend)
            ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ by
              simp [uSeq, (heSeq_mem (φ k)).1 j hj hs])
          rw [hu0, mul_zero]
        · rw [← hs, zero_mul]
      · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
        rw [hs0, zero_mul]
    have hq_cont : Continuous fun v : Fin m → ℝ ↦ v ⬝ᵥ (P.Q22 *ᵥ v) :=
      continuous_id.dotProduct P.Q22.mulVecLin.toContinuousLinearMap.continuous
    have hQ22_u : u ⬝ᵥ (P.Q22 *ᵥ u) = 0 := by
      refine le_antisymm ?_ (by simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg u)
      have hlim : Tendsto (fun k ↦ -(‖eSeq (φ k)‖⁻¹ * (cZ ⬝ᵥ uSeq (φ k)))) atTop (𝓝 0) := by
        simpa using (he_norm_unbdd.mul
          (((continuous_const.dotProduct continuous_id).tendsto u).comp hu_tend)).neg
      refine le_of_tendsto_of_tendsto ((hq_cont.tendsto u).comp hu_tend) hlim
        (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      have hinv2 := sq_nonneg ‖eSeq (φ k)‖⁻¹
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt (heSeq_lt (φ k))) hinv2
      have hq22 : uSeq (φ k) ⬝ᵥ (P.Q22 *ᵥ uSeq (φ k)) =
          ‖eSeq (φ k)‖⁻¹ ^ 2 * (eSeq (φ k) ⬝ᵥ (P.Q22 *ᵥ eSeq (φ k))) := by
        simp [uSeq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
      have hc1 : ‖eSeq (φ k)‖⁻¹ * (cZ ⬝ᵥ uSeq (φ k)) =
          ‖eSeq (φ k)‖⁻¹ ^ 2 * (cZ ⬝ᵥ eSeq (φ k)) := by
        simp [uSeq, dotProduct_smul, smul_eq_mul]; ring
      rw [hq22, hc1]; nlinarith [Nat.cast_nonneg (α := ℝ) (φ k)]
    exact P.false_of_isZero_innerGrad_dir hkkt hISOSC' hu_ne hBI_u hu_nn hs_u hQ22_u
  obtain ⟨eOpt, heOpt_mem, heOpt_min⟩ := Optimization.exists_isMinOn_quad_add_linear_of_bddBelow
    P.Q22 cZ AZ bZ (hpoly ▸ hne) hbdd
  rw [hpoly] at heOpt_mem heOpt_min
  refine ⟨eOpt, heOpt_mem, fun e he ↦ ?_⟩
  have h1 : eOpt ⬝ᵥ (P.Q22 *ᵥ eOpt) + cZ ⬝ᵥ eOpt ≤ e ⬝ᵥ (P.Q22 *ᵥ e) + cZ ⬝ᵥ e := heOpt_min he
  linarith only [h1, hobj_eq e, hobj_eq eOpt]

/-- Equivalence between `(OSOSC')` and strict positivity of `innerSecondOrderQuadVal` on
nonzero critical directions (`MinMax.tex:2442`). -/
theorem hasOSOSCPrime_iff_innerSecondOrderQuadVal_pos {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hISOSC' : P.HasISOSCPrime xBar yBar) :
    P.HasOSOSCPrime xBar yBar sI lamI ↔
      ∀ d ∈ P.outerCriticalConeAlt xBar yBar lamI, d ≠ 0 →
        (P.innerSecondOrderTangentSet xBar yBar sI lamI d).Nonempty ∧
        0 < P.innerSecondOrderQuadVal xBar yBar sI lamI d := by
  rw [hasOSOSCPrime_iff]
  refine ⟨fun h d hd hne ↦ ?_, fun h d hd hne ↦ ?_⟩
  · obtain ⟨e₀, he₀, hpos⟩ := h d hd hne
    obtain ⟨eOpt, heOpt, hmax⟩ := P.exists_innerSecondOrderTangentSet_opt hkkt hISOSC' d ⟨e₀, he₀⟩
    have hsup : P.innerSecondOrderQuadVal xBar yBar sI lamI d =
        (Sum.elim d eOpt) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d eOpt) := by
      rw [innerSecondOrderQuadVal_def]
      exact le_antisymm
        (csSup_le (Set.Nonempty.image _ ⟨e₀, he₀⟩) (by rintro _ ⟨e, he, rfl⟩; exact hmax e he))
        (le_csSup ⟨_, by rintro _ ⟨e, he, rfl⟩; exact hmax e he⟩ ⟨eOpt, heOpt, rfl⟩)
    exact ⟨⟨e₀, he₀⟩, hsup ▸ hpos.trans_le (hmax e₀ he₀)⟩
  · obtain ⟨hneZ, hpos⟩ := h d hd hne
    obtain ⟨eOpt, heOpt, hmax⟩ := P.exists_innerSecondOrderTangentSet_opt hkkt hISOSC' d hneZ
    have hsup : P.innerSecondOrderQuadVal xBar yBar sI lamI d =
        (Sum.elim d eOpt) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d eOpt) := by
      rw [innerSecondOrderQuadVal_def]
      exact le_antisymm
        (csSup_le (Set.Nonempty.image _ hneZ) (by rintro _ ⟨e, he, rfl⟩; exact hmax e he))
        (le_csSup ⟨_, by rintro _ ⟨e, he, rfl⟩; exact hmax e he⟩ ⟨eOpt, heOpt, rfl⟩)
    exact ⟨eOpt, heOpt, hsup ▸ hpos⟩

end AlternativeCones

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
