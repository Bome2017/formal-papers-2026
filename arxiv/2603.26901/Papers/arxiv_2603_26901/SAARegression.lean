module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2603_26901.Regression
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Sample Average Approximation, LP, and Sparse MILP Reformulations

This module formalizes Subsections 4.2 and 4.3 of Malandii and Uryasev (`arXiv:2603.26901v1`),
establishing the Sample Average Approximation (SAA) objective for Superexpectation (SE) linear
regression, its exact Linear Programming (LP) equivalence, its bridge to `bmqError` under the
empirical uniform measure on `Fin n`, and the cardinality-constrained (`ℓ₀`) Mixed-Integer Linear
Programming (MILP) reformulation for sparse SE regression under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_26901.saaSEObj`, `Papers.arxiv_2603_26901.saaLPObj`,
  `Papers.arxiv_2603_26901.IsSAA_LPFeasible`, `Papers.arxiv_2603_26901.saaSE_eq_saaLP`,
  `Papers.arxiv_2603_26901.saaSEObj_eq_bmqError_uniformOn`: Subsection 4.2 SAA linear
  programming reformulation and empirical uniform measure bridge (`[NeZero n]`).
* `Papers.arxiv_2603_26901.l0Norm`, `Papers.arxiv_2603_26901.IsSparseSAA_MILPFeasible`,
  `Papers.arxiv_2603_26901.sparseSE_eq_sparseMILP`: Subsection 4.3 cardinality-constrained
  sparse SE regression MILP equivalence.

## Source correspondence

* Subsection 4.2 (`main.tex:1138-1164`, eqs. (4.23)–(4.24)): `saaSEObj`, `saaLPObj`,
  `IsSAA_LPFeasible`, `saaSE_eq_saaLP`, `saaSEObj_eq_bmqError_uniformOn`.
* Subsection 4.3 (`main.tex:1167-1187`, eq. (4.26)): `l0Norm`, `IsSparseSAA_MILPFeasible`,
  `sparseSE_eq_sparseMILP`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2603_26901

/-! ### Subsection 4.2: Sample Average Approximation (SAA) and LP Reformulation -/

section SampleAverageApproximation

/-- Sample Average Approximation (SAA) objective for SE linear regression (`main.tex:1145`):
`max { n⁻¹ ∑ᵢ posPart(yᵢ - c₀ - cᵀ xᵢ), n⁻¹ ∑ᵢ negPart(yᵢ - c₀ - cᵀ xᵢ) }`
(vanishing consistently when `n = 0`). -/
noncomputable def saaSEObj {n d : ℕ} (y : Fin n → ℝ) (x : Fin n → (Fin d → ℝ))
    (c₀ : ℝ) (c : Fin d → ℝ) : ℝ :=
  max ((n : ℝ)⁻¹ * ∑ i : Fin n, posPart (y i - affineFn c₀ c (x i)))
      ((n : ℝ)⁻¹ * ∑ i : Fin n, negPart (y i - affineFn c₀ c (x i)))

/-- Pointwise evaluation of `saaSEObj`. -/
lemma saaSEObj_apply {n d : ℕ} (y : Fin n → ℝ) (x : Fin n → (Fin d → ℝ))
    (c₀ : ℝ) (c : Fin d → ℝ) :
    saaSEObj y x c₀ c =
      max ((n : ℝ)⁻¹ * ∑ i : Fin n, posPart (y i - affineFn c₀ c (x i)))
          ((n : ℝ)⁻¹ * ∑ i : Fin n, negPart (y i - affineFn c₀ c (x i))) := by rfl

/-- Linear programming objective `t` for the SAA LP reformulation (`main.tex:1156`). -/
def saaLPObj {n d : ℕ} (_c₀ : ℝ) (_c : Fin d → ℝ) (t : ℝ) (_u : Fin n → ℝ) : ℝ := t

/-- Evaluation of `saaLPObj`. -/
@[simp, grind =] lemma saaLPObj_apply {n d : ℕ} (c₀ : ℝ) (c : Fin d → ℝ) (t : ℝ) (u : Fin n → ℝ) :
    saaLPObj c₀ c t u = t := by rfl

/-- Feasibility predicate for the SAA linear programming reformulation (`main.tex:1157-1160`). -/
def IsSAA_LPFeasible {n d : ℕ} (y : Fin n → ℝ) (x : Fin n → (Fin d → ℝ))
    (c₀ : ℝ) (c : Fin d → ℝ) (t : ℝ) (u : Fin n → ℝ) : Prop :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, u i ≤ t ∧
  (n : ℝ)⁻¹ * ∑ i : Fin n, u i - (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - affineFn c₀ c (x i)) ≤ t ∧
  (∀ i : Fin n, 0 ≤ u i) ∧
  (∀ i : Fin n, y i - affineFn c₀ c (x i) ≤ u i)

lemma saaSEObj_le_of_isSAA_LPFeasible {n d : ℕ} {y : Fin n → ℝ}
    {x : Fin n → (Fin d → ℝ)} {c₀ : ℝ} {c : Fin d → ℝ} {t : ℝ} {u : Fin n → ℝ}
    (hfeas : IsSAA_LPFeasible y x c₀ c t u) :
    saaSEObj y x c₀ c ≤ t := by
  rcases hfeas with ⟨ht1, ht2, hu0, huz⟩
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hpos_le : (n : ℝ)⁻¹ * ∑ i : Fin n, posPart (y i - affineFn c₀ c (x i)) ≤ t := by
    have hsum : ∑ i : Fin n, posPart (y i - affineFn c₀ c (x i)) ≤ ∑ i : Fin n, u i :=
      Finset.sum_le_sum fun i _ ↦ by rw [posPart_apply]; exact max_le (hu0 i) (huz i)
    exact (mul_le_mul_of_nonneg_left hsum hn_nonneg).trans ht1
  have hneg_le : (n : ℝ)⁻¹ * ∑ i : Fin n, negPart (y i - affineFn c₀ c (x i)) ≤ t := by
    have hsum : ∑ i : Fin n, negPart (y i - affineFn c₀ c (x i)) ≤
        ∑ i : Fin n, u i - ∑ i : Fin n, (y i - affineFn c₀ c (x i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsub := posPart_sub_negPart (y i - affineFn c₀ c (x i))
      have hpi : posPart (y i - affineFn c₀ c (x i)) ≤ u i := by
        rw [posPart_apply]; exact max_le (hu0 i) (huz i)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hn_nonneg
    rw [mul_sub] at hmul
    exact hmul.trans ht2
  exact max_le hpos_le hneg_le

lemma exists_isSAA_LPFeasible_eq {n d : ℕ} (y : Fin n → ℝ) (x : Fin n → (Fin d → ℝ))
    (c₀ : ℝ) (c : Fin d → ℝ) :
    IsSAA_LPFeasible y x c₀ c (saaSEObj y x c₀ c)
      (fun i : Fin n ↦ posPart (y i - affineFn c₀ c (x i))) := by
  refine ⟨le_max_left _ _, ?_, fun i ↦ posPart_nonneg _, fun i ↦ ?_⟩
  · have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, posPart (y i - affineFn c₀ c (x i)) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - affineFn c₀ c (x i)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, negPart (y i - affineFn c₀ c (x i)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 2 with i
      linarith [posPart_sub_negPart (y i - affineFn c₀ c (x i))]
    rw [hsum]
    exact le_max_right _ _
  · dsimp only; rw [posPart_apply]; exact le_max_right 0 _

/-- **SAA Linear Programming Equivalence** (`main.tex:1153-1162`):
1. `(c₀*, c*)` minimizes the piecewise-linear SAA objective `saaSEObj y x` over `(c₀, c)` if
   and only if `(c₀*, c*, saaSEObj y x c₀* c*, u*)` with `u*_i = (y_i - c₀* - c*ᵀ x_i)_+`
   minimizes `t` over all LP-feasible `(c₀, c, t, u)`;
2. Conversely, every LP-optimal tuple `(c₀*, c*, t*, u*)` satisfies `t* = saaSEObj y x c₀* c*`
   and `(c₀*, c*)` minimizes `saaSEObj y x`. -/
theorem saaSE_eq_saaLP {n d : ℕ} (y : Fin n → ℝ) (x : Fin n → (Fin d → ℝ)) :
    (∀ (c₀Star : ℝ) (cStar : Fin d → ℝ),
      (∀ (c₀ : ℝ) (c : Fin d → ℝ), saaSEObj y x c₀Star cStar ≤ saaSEObj y x c₀ c) ↔
        (IsSAA_LPFeasible y x c₀Star cStar (saaSEObj y x c₀Star cStar)
            (fun i ↦ posPart (y i - affineFn c₀Star cStar (x i))) ∧
          ∀ (c₀ : ℝ) (c : Fin d → ℝ) (t : ℝ) (u : Fin n → ℝ),
            IsSAA_LPFeasible y x c₀ c t u →
              saaLPObj c₀Star cStar (saaSEObj y x c₀Star cStar)
                (fun i ↦ posPart (y i - affineFn c₀Star cStar (x i))) ≤
                saaLPObj c₀ c t u)) ∧
    (∀ (c₀Star : ℝ) (cStar : Fin d → ℝ) (tStar : ℝ) (uStar : Fin n → ℝ),
      IsSAA_LPFeasible y x c₀Star cStar tStar uStar →
      (∀ (c₀ : ℝ) (c : Fin d → ℝ) (t : ℝ) (u : Fin n → ℝ),
        IsSAA_LPFeasible y x c₀ c t u →
          saaLPObj c₀Star cStar tStar uStar ≤ saaLPObj c₀ c t u) →
      tStar = saaSEObj y x c₀Star cStar ∧
        ∀ (c₀ : ℝ) (c : Fin d → ℝ), saaSEObj y x c₀Star cStar ≤ saaSEObj y x c₀ c) := by
  let uOf := fun (c₀ : ℝ) (c : Fin d → ℝ) (i : Fin n) ↦ posPart (y i - affineFn c₀ c (x i))
  refine ⟨fun c₀Star cStar ↦ ⟨fun hmin ↦ ?_, fun ⟨_, hlp⟩ c₀ c ↦ ?_⟩,
    fun c₀Star cStar tStar uStar hfeas hlp ↦ ?_⟩
  · refine ⟨exists_isSAA_LPFeasible_eq y x c₀Star cStar, fun c₀ c t u hfeas ↦ ?_⟩
    dsimp only [saaLPObj]
    exact (hmin c₀ c).trans (saaSEObj_le_of_isSAA_LPFeasible hfeas)
  · exact hlp c₀ c (saaSEObj y x c₀ c) (uOf c₀ c) (exists_isSAA_LPFeasible_eq y x c₀ c)
  · have ht_eq : tStar = saaSEObj y x c₀Star cStar :=
      le_antisymm (hlp c₀Star cStar (saaSEObj y x c₀Star cStar) (uOf c₀Star cStar)
        (exists_isSAA_LPFeasible_eq y x c₀Star cStar)) (saaSEObj_le_of_isSAA_LPFeasible hfeas)
    refine ⟨ht_eq, fun c₀ c ↦ ?_⟩
    rw [← ht_eq]
    exact hlp c₀ c (saaSEObj y x c₀ c) (uOf c₀ c) (exists_isSAA_LPFeasible_eq y x c₀ c)

/-- Bridge between the SAA objective `saaSEObj y x c₀ c` and `bmqError P_emp 0` under the
empirical uniform measure `P_emp = uniformOn Set.univ` on `Fin n` (`n > 0`). -/
theorem saaSEObj_eq_bmqError_uniformOn {n d : ℕ} [NeZero n]
    (y : Fin n → ℝ) (x : Fin n → (Fin d → ℝ)) (c₀ : ℝ) (c : Fin d → ℝ) :
    let _ : MeasurableSpace (Fin n) := ⊤
    let Pemp : Measure (Fin n) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))
    have _ : IsProbabilityMeasure Pemp :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let Yemp : Lp ℝ 1 Pemp := (MemLp.of_discrete (p := 1) (μ := Pemp) (f := y)).toLp y
    let hf : MemLp (fun i : Fin n ↦ affineFn c₀ c (x i)) 1 Pemp :=
      MemLp.of_discrete (p := 1) (μ := Pemp)
    saaSEObj y x c₀ c =
      bmqError Pemp 0 (regResidual Pemp Yemp x (affineFn c₀ c) hf) := by
  intro mFin Pemp hProb Yemp hf
  have hres_ae : (regResidual Pemp Yemp x (affineFn c₀ c) hf : Fin n → ℝ) =ᵐ[Pemp]
      fun i : Fin n ↦ y i - affineFn c₀ c (x i) := by
    filter_upwards [regResidual_coeFn Pemp Yemp x (affineFn c₀ c) hf,
      (MemLp.of_discrete (p := 1) (μ := Pemp) (f := y)).coeFn_toLp] with i hr hy
    rw [hr, hy]
  have hpos_eq : l1PosPartMean Pemp (regResidual Pemp Yemp x (affineFn c₀ c) hf) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, posPart (y i - affineFn c₀ c (x i)) := by
    rw [l1PosPartMean_apply, integral_congr_ae (hres_ae.mono fun i hi ↦ by rw [hi]),
      TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
  have hneg_eq : l1NegPartMean Pemp (regResidual Pemp Yemp x (affineFn c₀ c) hf) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, negPart (y i - affineFn c₀ c (x i)) := by
    rw [l1NegPartMean_apply, integral_congr_ae (hres_ae.mono fun i hi ↦ by rw [hi]),
      TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
  rw [saaSEObj, bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero,
    hpos_eq, hneg_eq, max_comm]

end SampleAverageApproximation

/-! ### Subsection 4.3: Sparse Regression and MILP Equivalence -/

section SparseRegression

/-- The `ℓ₀` pseudo-norm `‖c‖₀ = card {j | c_j ≠ 0}` of a coefficient vector `c : Fin d → ℝ`
(`main.tex:1172`). -/
noncomputable def l0Norm {d : ℕ} (c : Fin d → ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin d ↦ c j ≠ 0).card

/-- Evaluation of `l0Norm`. -/
@[simp, grind =] lemma l0Norm_apply {d : ℕ} (c : Fin d → ℝ) :
    l0Norm c = (Finset.univ.filter fun j : Fin d ↦ c j ≠ 0).card := by rfl

/-- Feasibility predicate for the cardinality-constrained SAA MILP reformulation (`main.tex:1183`)
with binary support indicators `z : Fin d → ℕ` (`z_j ∈ {0, 1}`). -/
def IsSparseSAA_MILPFeasible {n d : ℕ} (y : Fin n → ℝ) (x : Fin n → (Fin d → ℝ))
    (k : ℕ) (c₀ : ℝ) (c : Fin d → ℝ) (t : ℝ) (u : Fin n → ℝ) (z : Fin d → ℕ) : Prop :=
  IsSAA_LPFeasible y x c₀ c t u ∧
  (∀ j : Fin d, z j ≤ 1) ∧
  (∀ j : Fin d, z j = 0 → c j = 0) ∧
  (∑ j : Fin d, z j ≤ k)

lemma l0Norm_le_of_isSparseSAA_MILPFeasible {n d : ℕ} {y : Fin n → ℝ}
    {x : Fin n → (Fin d → ℝ)} {k : ℕ} {c₀ : ℝ} {c : Fin d → ℝ} {t : ℝ} {u : Fin n → ℝ}
    {z : Fin d → ℕ} (hfeas : IsSparseSAA_MILPFeasible y x k c₀ c t u z) :
    l0Norm c ≤ k := by
  rcases hfeas with ⟨_, _, hsupp, hcard⟩
  have hsub : (Finset.univ.filter fun j : Fin d ↦ c j ≠ 0) ⊆
      (Finset.univ.filter fun j : Fin d ↦ 0 < z j) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ j, Nat.pos_of_ne_zero fun h0 ↦ hj.2 (hsupp j h0)⟩
  have hsum_ge : (Finset.univ.filter fun j : Fin d ↦ 0 < z j).card ≤ ∑ j : Fin d, z j := by
    rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  exact ((Finset.card_le_card hsub).trans hsum_ge).trans hcard

lemma exists_isSparseSAA_MILPFeasible_eq {n d : ℕ} (y : Fin n → ℝ)
    (x : Fin n → (Fin d → ℝ)) {k : ℕ} {c₀ : ℝ} {c : Fin d → ℝ} (hk : l0Norm c ≤ k) :
    IsSparseSAA_MILPFeasible y x k c₀ c (saaSEObj y x c₀ c)
      (fun i : Fin n ↦ posPart (y i - affineFn c₀ c (x i)))
      (fun j : Fin d ↦ if c j ≠ 0 then 1 else 0) := by
  refine ⟨exists_isSAA_LPFeasible_eq y x c₀ c, fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> decide
  · dsimp only at hj; by_contra hc; simp [hc] at hj
  · have hsum : ∑ j : Fin d, (if c j ≠ 0 then (1 : ℕ) else 0) = l0Norm c := by
      rw [l0Norm, Finset.card_filter]
    rwa [hsum]

/-- **Sparse SE Regression MILP Equivalence** (`main.tex:1183-1186`):
1. `(c₀*, c*)` with `‖c*‖₀ ≤ k` minimizes `saaSEObj y x c₀ c` subject to `‖c‖₀ ≤ k` if and
   only if `(c₀*, c*, saaSEObj y x c₀* c*, u*, z*)` with `u*_i = (y_i - c₀* - c*ᵀ x_i)_+` and
   `z*_j = 1_{c*_j ≠ 0}` minimizes `t` over all MILP-feasible `(c₀, c, t, u, z)`;
2. Conversely, every MILP-optimal tuple `(c₀*, c*, t*, u*, z*)` satisfies `‖c*‖₀ ≤ k`,
   `t* = saaSEObj y x c₀* c*`, and `(c₀*, c*)` minimizes `saaSEObj y x` over `‖c‖₀ ≤ k`. -/
theorem sparseSE_eq_sparseMILP {n d : ℕ} (y : Fin n → ℝ) (x : Fin n → (Fin d → ℝ))
    (k : ℕ) :
    (∀ (c₀Star : ℝ) (cStar : Fin d → ℝ),
      (l0Norm cStar ≤ k ∧
        ∀ (c₀ : ℝ) (c : Fin d → ℝ), l0Norm c ≤ k →
          saaSEObj y x c₀Star cStar ≤ saaSEObj y x c₀ c) ↔
      (IsSparseSAA_MILPFeasible y x k c₀Star cStar (saaSEObj y x c₀Star cStar)
          (fun i ↦ posPart (y i - affineFn c₀Star cStar (x i)))
          (fun j ↦ if cStar j ≠ 0 then 1 else 0) ∧
        ∀ (c₀ : ℝ) (c : Fin d → ℝ) (t : ℝ) (u : Fin n → ℝ) (z : Fin d → ℕ),
          IsSparseSAA_MILPFeasible y x k c₀ c t u z →
            saaLPObj c₀Star cStar (saaSEObj y x c₀Star cStar)
              (fun i ↦ posPart (y i - affineFn c₀Star cStar (x i))) ≤
              saaLPObj c₀ c t u)) ∧
    (∀ (c₀Star : ℝ) (cStar : Fin d → ℝ) (tStar : ℝ) (uStar : Fin n → ℝ) (zStar : Fin d → ℕ),
      IsSparseSAA_MILPFeasible y x k c₀Star cStar tStar uStar zStar →
      (∀ (c₀ : ℝ) (c : Fin d → ℝ) (t : ℝ) (u : Fin n → ℝ) (z : Fin d → ℕ),
        IsSparseSAA_MILPFeasible y x k c₀ c t u z →
          saaLPObj c₀Star cStar tStar uStar ≤ saaLPObj c₀ c t u) →
      l0Norm cStar ≤ k ∧ tStar = saaSEObj y x c₀Star cStar ∧
        ∀ (c₀ : ℝ) (c : Fin d → ℝ), l0Norm c ≤ k →
          saaSEObj y x c₀Star cStar ≤ saaSEObj y x c₀ c) := by
  let uOf := fun (c₀ : ℝ) (c : Fin d → ℝ) (i : Fin n) ↦ posPart (y i - affineFn c₀ c (x i))
  let zOf := fun (c : Fin d → ℝ) (j : Fin d) ↦ if c j ≠ 0 then (1 : ℕ) else 0
  refine ⟨fun c₀Star cStar ↦ ⟨fun ⟨hkStar, hmin⟩ ↦ ?_, fun ⟨hfeasStar, hmilp⟩ ↦ ?_⟩,
    fun c₀Star cStar tStar uStar zStar hfeasStar hmilp ↦ ?_⟩
  · refine ⟨exists_isSparseSAA_MILPFeasible_eq y x hkStar, fun c₀ c t u z hfeas ↦ ?_⟩
    dsimp only [saaLPObj]
    exact (hmin c₀ c (l0Norm_le_of_isSparseSAA_MILPFeasible hfeas)).trans
      (saaSEObj_le_of_isSAA_LPFeasible hfeas.1)
  · refine ⟨l0Norm_le_of_isSparseSAA_MILPFeasible hfeasStar, fun c₀ c hk ↦ ?_⟩
    exact hmilp c₀ c (saaSEObj y x c₀ c) (uOf c₀ c) (zOf c)
      (exists_isSparseSAA_MILPFeasible_eq y x hk)
  · have hkStar : l0Norm cStar ≤ k := l0Norm_le_of_isSparseSAA_MILPFeasible hfeasStar
    have ht_eq : tStar = saaSEObj y x c₀Star cStar :=
      le_antisymm (hmilp c₀Star cStar (saaSEObj y x c₀Star cStar) (uOf c₀Star cStar) (zOf cStar)
        (exists_isSparseSAA_MILPFeasible_eq y x hkStar))
        (saaSEObj_le_of_isSAA_LPFeasible hfeasStar.1)
    refine ⟨hkStar, ht_eq, fun c₀ c hk ↦ ?_⟩
    rw [← ht_eq]
    exact hmilp c₀ c (saaSEObj y x c₀ c) (uOf c₀ c) (zOf c)
      (exists_isSparseSAA_MILPFeasible_eq y x hk)

end SparseRegression

end Papers.arxiv_2603_26901
