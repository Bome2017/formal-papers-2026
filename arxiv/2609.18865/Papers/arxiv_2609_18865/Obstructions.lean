module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18865.DimensionBounds
public import Papers.arxiv_2609_18865.ExactSlice
public import Papers.arxiv_2609_18865.LiftsAndNPA
public import Papers.arxiv_2609_18865.Models
public import Papers.arxiv_2609_18865.QuadraticCurve
public import Papers.arxiv_2609_18865.RussellThreeInput
public import Papers.arxiv_2609_18865.ScenarioTransfer
public import TauCeti.Geometry.RealAnalytic.Semianalytic.Basic
public import TauCeti.Geometry.RealAnalytic.Semianalytic.Real

import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
import PaperLib.ModelTheory.OMinimality.RealClosedField
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Topology.Instances.Irrational

/-!
# Semialgebraic and Semianalytic Obstructions, Tail Intervals, and Scenario Thresholds

Final geometric obstructions for Minbo Gao, Zhengfeng Ji, and Chenghua Liu,
*"Quantum Behaviors Are Not Semialgebraic"* (`arXiv:2609.18865v1`), derived unconditionally under
standard Lean axioms:

1. **Nonsemialgebraicity (`thm:main`, `supp:cor:nonsemi`)**: every set `C` of four-input,
   binary-output bipartite behaviors satisfying `FiniteTensorCorrelations ⊆ C ⊆
   CommutingOperatorCorrelations` is nonsemialgebraic over `ℝ` (in particular `C_q`,
   `MixedPOVMCorrelations`, `C_{qa}`, and `C_{qc}`), because pulling `C ∩ p_((1,2))` back via
   `curvePoly` would make the infinite discrete set `{2 - 2 / m | m ≥ 3}` a finite union of
   points and open intervals.
2. **Failure of semianalyticity at `p_2` (`thm:main`, `supp:prop:analytic`)**: none of `C_q ⊆ C ⊆
   C_{qc}` is semianalytic at the classical Bell-local endpoint `curveBehavior 2` (equivalently, in
   Euclidean coordinates via `behaviorEuclidEquiv` or directly via `TauCeti.SemianalyticAt`, and in
   explicit open-neighborhood + finite real-analytic Boolean combination form).
3. **No finite semialgebraic or SDP lifts (`eq:lift`, `supp:cor:lifts`)**: no `C` with `C_q ⊆ C ⊆
   C_{qc}` is the coordinate projection of a semialgebraic subset of `ℝ^{64 + r}` for any finite
   auxiliary type `τ`, nor does it admit any finite real symmetric or complex Hermitian affine SDP
   representation.
4. **Tail intervals for semialgebraic outer approximations, NPA levels, and the almost-quantum set
   (`cor:tail`, `supp:prop:tail`, `eq:tail`)**: any semialgebraic outer approximation `R ⊇ C_q`
   contains an entire open interval `p_((β, 2))` (`β ∈ (1, 2)`) containing parameters outside
   `C_{qc}`; in particular, this holds for every finite NPA level
   `NPAHierarchyLevel Input4 Input4 ℓ` and `AlmostQuantumCorrelations Input4 Input4`, strictly
   separating every finite NPA level from `C_{qa}` and `C_{qc}`.
5. **Exact four-input threshold in the synchronous binary sector
   (`supp:cor:synchronous-threshold`)**: the synchronous binary sectors of `C_q`,
   `MixedPOVMCorrelations`, `C_{qa}`, and `C_{qc}` are semialgebraic for `n ≤ 3` and
   nonsemialgebraic for all `n ≥ 4`.
6. **Inheritance by larger Bell scenarios (`supp:cor:larger-scenarios`)**: for all `nA, nB ≥ 4` and
   `mA, mB ≥ 2`, `FiniteTensorCorrelations`, `MixedPOVMCorrelations`, `ApproxTensorCorrelations`,
   and `CommutingOperatorCorrelations` (as well as any intermediate set between `C_q` and
   `C_{qc}`) are nonsemialgebraic.

## Main declarations

* `Papers.arxiv_2609_18865.not_isSemialgebraicBehaviorSet_sandwich`,
  `Papers.arxiv_2609_18865.not_isSemialgebraicBehaviorSet_finiteTensor`,
  `Papers.arxiv_2609_18865.not_isSemialgebraicBehaviorSet_mixedPOVM`,
  `Papers.arxiv_2609_18865.not_isSemialgebraicBehaviorSet_approxTensor`,
  `Papers.arxiv_2609_18865.not_isSemialgebraicBehaviorSet_commutingOperator`.
* `Papers.arxiv_2609_18865.not_semianalyticAt_curveBehavior_two_sandwich`,
  `Papers.arxiv_2609_18865.not_semianalyticAt_curveBehavior_two_models`,
  `Papers.arxiv_2609_18865.not_exists_analyticBooleanCombination_near_curveBehavior_two`,
  `Papers.arxiv_2609_18865.not_isSemianalytic_sandwich`,
  `Papers.arxiv_2609_18865.mainTheorem_exactSlice_and_obstructions`.
* `Papers.arxiv_2609_18865.no_finite_semialgebraic_lift_sandwich`,
  `Papers.arxiv_2609_18865.no_finite_realSDPLift_sandwich`,
  `Papers.arxiv_2609_18865.no_finite_complexSDPLift_sandwich`.
* `Papers.arxiv_2609_18865.exists_tail_interval_subset_of_semialgebraic_superset`,
  `Papers.arxiv_2609_18865.exists_tail_interval_and_non_cqc_of_semialgebraic_superset`,
  `Papers.arxiv_2609_18865.exists_tail_interval_npaHierarchyLevel`,
  `Papers.arxiv_2609_18865.npaHierarchyLevel_ne_approxTensor_and_commutingOperator`,
  `Papers.arxiv_2609_18865.exists_tail_interval_almostQuantumCorrelations`,
  `Papers.arxiv_2609_18865.almostQuantumCorrelations_ne_approxTensor_and_commutingOperator`.
* `Papers.arxiv_2609_18865.not_isSemialgebraicBehaviorSet_synchronous_ge_four`,
  `Papers.arxiv_2609_18865.synchronous_binary_semialgebraic_threshold`,
  `Papers.arxiv_2609_18865.not_isSemialgebraicBehaviorSet_larger_scenario_sandwich`,
  `Papers.arxiv_2609_18865.not_isSemialgebraicBehaviorSet_larger_scenarios`.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`:
  - : `mainTheorem_exactSlice_and_obstructions`
  - : `not_isSemialgebraicBehaviorSet_sandwich` and model corollaries
  - : `not_semianalyticAt_curveBehavior_two_sandwich`,
    `not_exists_analyticBooleanCombination_near_curveBehavior_two`
  - , : `no_finite_semialgebraic_lift_sandwich`,
    `no_finite_realSDPLift_sandwich`, `no_finite_complexSDPLift_sandwich`
  - , , :
    `exists_tail_interval_subset_of_semialgebraic_superset`,
    `exists_tail_interval_and_non_cqc_of_semialgebraic_superset`,
    `exists_tail_interval_npaHierarchyLevel`, `exists_tail_interval_almostQuantumCorrelations`,
    `npaHierarchyLevel_ne_approxTensor_and_commutingOperator`
  - : `synchronous_binary_semialgebraic_threshold`
  - : `not_isSemialgebraicBehaviorSet_larger_scenarios`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Topology
open CStarAlgebra Filter Matrix Set

namespace Papers.arxiv_2609_18865

/-! ### 1. Discrete Parameter Helpers and Nonsemialgebraicity (`supp:cor:nonsemi`) -/

private lemma discreteAlpha_injective_ge_three {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂)
    (h : discreteAlpha m₁ = discreteAlpha m₂) : m₁ = m₂ :=
  strictMonoOn_discreteAlpha.injOn (Set.mem_ofPred_eq.mpr (by omega : 1 ≤ m₁))
    (Set.mem_ofPred_eq.mpr (by omega : 1 ≤ m₂)) h

private lemma discreteAlpha_set_infinite :
    ({α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m}).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ discreteAlpha (m + 3))
    (fun m₁ m₂ h ↦ ?_) (fun m ↦ ⟨m + 3, by omega, rfl⟩)
  have heq := discreteAlpha_injective_ge_three (by omega) (by omega) h
  omega

private lemma exists_non_discreteAlpha_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ α ∈ Set.Ioo a b, ¬ ∃ k : ℕ, 3 ≤ k ∧ α = discreteAlpha k := by
  obtain ⟨α, hα_irr, hα_mem⟩ := exists_irrational_btwn hab
  refine ⟨α, hα_mem, ?_⟩
  rintro ⟨k, _, rfl⟩
  exact hα_irr ⟨2 - 2 / (k : ℚ), by push_cast [discreteAlpha_def]; rfl⟩

private lemma exists_discreteAlpha_in_Ioo_left_two {β : ℝ} (hβ : β < 2) :
    ∃ m : ℕ, 3 ≤ m ∧ discreteAlpha m ∈ Set.Ioo β 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (2 - β))
  let m : ℕ := max N 3
  have hm3 : 3 ≤ m := le_max_right N 3
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_gt : 2 / (2 - β) < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 3)
  have hβ_lt : β < discreteAlpha m := by
    rw [discreteAlpha_def]
    have hdiv : 2 / (m : ℝ) < 2 - β := (div_lt_comm₀ (sub_pos.mpr hβ) hm_pos).mp hm_gt
    linarith
  exact ⟨m, hm3, hβ_lt, (discreteAlpha_mem_Ioo (m := m) hm3).2⟩

private lemma isFiniteUnionOfPointsAndIntervals_curve_preimage {R : Set (BipartiteCorrelation
    Input4 Input4 Output2 Output2)} (hR : IsSemialgebraicBehaviorSet R) :
    {α : ℝ | α ∈ Set.Ioo (1 : ℝ) 2 ∧ curveBehavior α ∈ R}.IsFiniteUnionOfPointsAndIntervals := by
  have hsemi : TauCeti.IsSemialgebraic {y : Fin 1 → ℝ | curveBehavior (y 0) ∈ R} := by
    have hpre := ((isSemialgebraicBehaviorSet_def R).mp hR).preimage_eval curvePoly
    convert hpre using 1
    ext y
    have hy : y = (fun _ : Fin 1 ↦ y 0) := by ext i; fin_cases i; rfl
    have hfun : (fun q ↦ MvPolynomial.eval y (curvePoly q)) =
        behaviorFlattenEquiv Input4 Input4 Output2 Output2 (curveBehavior (y 0)) := by
      ext q
      conv_lhs => rw [hy, eval_curvePoly]
    simp only [Set.mem_ofPred, Set.mem_preimage, hfun]
    constructor
    · intro h; exact ⟨curveBehavior (y 0), h, rfl⟩
    · rintro ⟨p, hp, hpq⟩
      have hpeq : p = curveBehavior (y 0) :=
        (behaviorFlattenEquiv Input4 Input4 Output2 Output2).injective hpq
      rwa [← hpeq]
  have hfin1 : {α : ℝ | curveBehavior α ∈ R}.IsFiniteUnionOfPointsAndIntervals := by
    simpa [Set.mem_ofPred] using hsemi.isFiniteUnionOfPointsAndIntervals_fin_one
  have hfin := (Set.IsFiniteUnionOfPointsAndIntervals.Ioo (1 : ℝ) 2).inter hfin1
  simpa [Set.inter_def, Set.mem_ofPred] using hfin

/-- **Nonsemialgebraicity (sandwich form, `thm:main`, `supp:cor:nonsemi`).** Any set `C` of
four-input binary-output behaviors satisfying `FiniteTensorCorrelations ⊆ C ⊆
CommutingOperatorCorrelations` is nonsemialgebraic over `ℝ`. -/
theorem not_isSemialgebraicBehaviorSet_sandwich
    {C : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ C)
    (hCqc : C ⊆ CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :
    ¬ IsSemialgebraicBehaviorSet C := by
  intro hC
  have hfin := isFiniteUnionOfPointsAndIntervals_curve_preimage hC
  have heq : {α : ℝ | α ∈ Set.Ioo (1 : ℝ) 2 ∧ curveBehavior α ∈ C} =
      {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m} :=
    exactSlice_sandwich hCq hCqc
  rw [heq] at hfin
  obtain ⟨a, b, hab, hsub⟩ := hfin.infinite_iff_exists_Ioo_subset.mp discreteAlpha_set_infinite
  obtain ⟨α, hα_mem, hα_not⟩ := exists_non_discreteAlpha_in_Ioo hab
  exact hα_not (hsub hα_mem)

/-- `FiniteTensorCorrelations Input4 Input4 Output2 Output2` ($C_q$) is nonsemialgebraic. -/
theorem not_isSemialgebraicBehaviorSet_finiteTensor :
    ¬ IsSemialgebraicBehaviorSet (FiniteTensorCorrelations Input4 Input4 Output2 Output2) :=
  not_isSemialgebraicBehaviorSet_sandwich Subset.rfl
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _)

/-- `MixedPOVMCorrelations Input4 Input4 Output2 Output2` ($C_q^{\mathrm{povm}}$) is
nonsemialgebraic. -/
theorem not_isSemialgebraicBehaviorSet_mixedPOVM :
    ¬ IsSemialgebraicBehaviorSet (MixedPOVMCorrelations Input4 Input4 Output2 Output2) := by
  rw [mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
  exact not_isSemialgebraicBehaviorSet_finiteTensor

/-- `ApproxTensorCorrelations Input4 Input4 Output2 Output2` ($C_{qa}$) is nonsemialgebraic. -/
theorem not_isSemialgebraicBehaviorSet_approxTensor :
    ¬ IsSemialgebraicBehaviorSet (ApproxTensorCorrelations Input4 Input4 Output2 Output2) := by
  refine not_isSemialgebraicBehaviorSet_sandwich
    (finiteTensorCorrelations_subset_approxTensorCorrelations _ _ _ _) ?_
  rw [approxTensorCorrelations_def, ← mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
  exact approxTensorCorrelations_subset_cqc Input4 Input4

/-- `CommutingOperatorCorrelations Input4 Input4 Output2 Output2` ($C_{qc}$) is nonsemialgebraic.
-/
theorem not_isSemialgebraicBehaviorSet_commutingOperator :
    ¬ IsSemialgebraicBehaviorSet
      (CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :=
  not_isSemialgebraicBehaviorSet_sandwich
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _) Subset.rfl

/-! ### 2. Failure of Semianalyticity at $p_2$ (`thm:main`, `supp:prop:analytic`) -/

private lemma analyticAt_curveBehavior (α : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior t))
      α := by
  have hc : AnalyticAt ℝ (behaviorEuclidEquiv Input4 Input4 Output2 Output2) (curveBehavior α) :=
    ContinuousLinearEquiv.analyticAt (behaviorEuclidEquiv Input4 Input4 Output2 Output2)
      (curveBehavior α)
  have hcurve : AnalyticAt ℝ curveBehavior α := by
    refine AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦
      AnalyticAt.pi fun a ↦ AnalyticAt.pi fun b ↦ ?_
    by_cases hij : i = j
    · subst hij
      fin_cases a <;> fin_cases b
      · simpa only [Fin.zero_eta, Fin.isValue, curveBehavior_diag_zero_zero, id_eq] using
          ((analyticAt_const (𝕜 := ℝ) (v := (1 : ℝ))).fun_sub
            ((analyticAt_id (𝕜 := ℝ) (z := α)).div_const (c := (4 : ℝ))))
      · simpa only [Fin.zero_eta, Fin.mk_one, Fin.isValue, curveBehavior_diag_zero_one] using
          analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ))
      · simpa only [Fin.mk_one, Fin.zero_eta, Fin.isValue, curveBehavior_diag_one_zero] using
          analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ))
      · simpa only [Fin.mk_one, Fin.isValue, curveBehavior_diag_one_one, id_eq] using
          (analyticAt_id (𝕜 := ℝ) (z := α)).div_const (c := (4 : ℝ))
    · fin_cases a <;> fin_cases b
      · simpa only [Fin.zero_eta, Fin.isValue, curveBehavior_offDiag_zero_zero _ hij, id_eq] using
          (((analyticAt_const (𝕜 := ℝ) (v := (3 : ℝ))).fun_sub
              (analyticAt_id (𝕜 := ℝ) (z := α))).fun_mul
            ((analyticAt_const (𝕜 := ℝ) (v := (4 : ℝ))).fun_sub
              (analyticAt_id (𝕜 := ℝ) (z := α)))).div_const (c := (12 : ℝ))
      · simpa only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
          curveBehavior_offDiag_zero_one _ hij, id_eq] using
          ((analyticAt_id (𝕜 := ℝ) (z := α)).fun_mul
            ((analyticAt_const (𝕜 := ℝ) (v := (4 : ℝ))).fun_sub
              (analyticAt_id (𝕜 := ℝ) (z := α)))).div_const (c := (12 : ℝ))
      · simpa only [Fin.mk_one, Fin.zero_eta, Fin.isValue,
          curveBehavior_offDiag_one_zero _ hij, id_eq] using
          ((analyticAt_id (𝕜 := ℝ) (z := α)).fun_mul
            ((analyticAt_const (𝕜 := ℝ) (v := (4 : ℝ))).fun_sub
              (analyticAt_id (𝕜 := ℝ) (z := α)))).div_const (c := (12 : ℝ))
      · simpa only [Fin.mk_one, Fin.isValue, curveBehavior_offDiag_one_one _ hij, id_eq] using
          ((analyticAt_id (𝕜 := ℝ) (z := α)).fun_mul
            ((analyticAt_id (𝕜 := ℝ) (z := α)).fun_sub
              (analyticAt_const (𝕜 := ℝ) (v := (1 : ℝ))))).div_const (c := (12 : ℝ))
  exact hc.comp hcurve

/-- **Failure of local semianalyticity at `p_2` (sandwich form, `thm:main`, `supp:prop:analytic`).**
In the Euclidean space `EuclideanSpace ℝ (Input4 × Input4 × Output2 × Output2)` (via
`behaviorEuclidEquiv`), the image of any `C` with `C_q ⊆ C ⊆ C_{qc}` fails to be semianalytic
(`TauCeti.SemianalyticAt`) at the classical behavior `curveBehavior 2`. -/
theorem not_semianalyticAt_curveBehavior_two_sandwich
    {C : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ C)
    (hCqc : C ⊆ CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :
    ¬ TauCeti.SemianalyticAt
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 '' C)
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2)) := by
  intro hsem
  let Φ : ℝ → EuclideanSpace ℝ (Input4 × Input4 × Output2 × Output2) :=
    fun t ↦ behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior t)
  have hpre : TauCeti.SemianalyticAt
      (Φ ⁻¹' (behaviorEuclidEquiv Input4 Input4 Output2 Output2 '' C)) 2 :=
    hsem.preimage (g := Φ) (x := 2) (analyticAt_curveBehavior 2)
  obtain ⟨a, b, h2_mem, _, Ksign, hsign⟩ :=
    hpre.exists_Ioo_mem_iff_sign_mem (Ioo_mem_nhds (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < 3))
  have hmem_iff (t : ℝ) : Φ t ∈ behaviorEuclidEquiv Input4 Input4 Output2 Output2 '' C ↔
      curveBehavior t ∈ C := by
    constructor
    · rintro ⟨p, hp, hpeq⟩
      have hinj := (behaviorEuclidEquiv Input4 Input4 Output2 Output2).injective hpeq
      rwa [← hinj]
    · intro hp; exact ⟨curveBehavior t, hp, rfl⟩
  have hleft_const : ∀ t₁ ∈ Set.Ioo a 2, ∀ t₂ ∈ Set.Ioo a 2,
      (curveBehavior t₁ ∈ C ↔ curveBehavior t₂ ∈ C) := by
    intro t₁ ht₁ t₂ ht₂
    have ht₁' : t₁ ∈ Set.Ioo a b := ⟨ht₁.1, ht₁.2.trans h2_mem.2⟩
    have ht₂' : t₂ ∈ Set.Ioo a b := ⟨ht₂.1, ht₂.2.trans h2_mem.2⟩
    have hs1 : SignType.sign (t₁ - 2) = -1 := sign_neg (sub_neg.mpr ht₁.2)
    have hs2 : SignType.sign (t₂ - 2) = -1 := sign_neg (sub_neg.mpr ht₂.2)
    rw [← hmem_iff t₁, ← hmem_iff t₂]
    have hm1 : t₁ ∈ Φ ⁻¹' (behaviorEuclidEquiv Input4 Input4 Output2 Output2 '' C) ↔
        SignType.sign (t₁ - 2) ∈ Ksign := hsign t₁ ht₁'
    have hm2 : t₂ ∈ Φ ⁻¹' (behaviorEuclidEquiv Input4 Input4 Output2 Output2 '' C) ↔
        SignType.sign (t₂ - 2) ∈ Ksign := hsign t₂ ht₂'
    simp only [Set.mem_preimage] at hm1 hm2
    rw [hm1, hm2, hs1, hs2]
  let a₀ := max a 1
  have ha₀_lt : a₀ < 2 := max_lt h2_mem.1 (by norm_num)
  have ha₀_ge : 1 ≤ a₀ := le_max_right a 1
  obtain ⟨m, hm3, hm_mem⟩ := exists_discreteAlpha_in_Ioo_left_two ha₀_lt
  obtain ⟨α, hα_mem, hα_not⟩ := exists_non_discreteAlpha_in_Ioo (a := a₀) (b := 2) ha₀_lt
  have hα_Ioo : α ∈ Set.Ioo (1 : ℝ) 2 := ⟨lt_of_le_of_lt ha₀_ge hα_mem.1, hα_mem.2⟩
  have hm_a2 : discreteAlpha m ∈ Set.Ioo a 2 :=
    ⟨lt_of_le_of_lt (le_max_left a 1) hm_mem.1, hm_mem.2⟩
  have hα_a2 : α ∈ Set.Ioo a 2 := ⟨lt_of_le_of_lt (le_max_left a 1) hα_mem.1, hα_mem.2⟩
  have hm_in : curveBehavior (discreteAlpha m) ∈ C :=
    hCq (curveBehavior_discreteAlpha_mem_finiteTensorCorrelations hm3)
  have hα_in : curveBehavior α ∈ C := (hleft_const (discreteAlpha m) hm_a2 α hα_a2).mp hm_in
  have hex := exactSlice_sandwich hCq hCqc
  have hα_slice : α ∈ {t ∈ Set.Ioo (1 : ℝ) 2 | curveBehavior t ∈ C} := ⟨hα_Ioo, hα_in⟩
  rw [hex] at hα_slice
  exact hα_not hα_slice

/-- Failure of semianalyticity at `curveBehavior 2` for each of `C_q`, `MixedPOVMCorrelations`,
`C_{qa}`, and `C_{qc}`. -/
theorem not_semianalyticAt_curveBehavior_two_models :
    (¬ TauCeti.SemianalyticAt
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 ''
        FiniteTensorCorrelations Input4 Input4 Output2 Output2)
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2))) ∧
    (¬ TauCeti.SemianalyticAt
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 ''
        MixedPOVMCorrelations Input4 Input4 Output2 Output2)
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2))) ∧
    (¬ TauCeti.SemianalyticAt
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 ''
        ApproxTensorCorrelations Input4 Input4 Output2 Output2)
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2))) ∧
    (¬ TauCeti.SemianalyticAt
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 ''
        CommutingOperatorCorrelations Input4 Input4 Output2 Output2)
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2))) := by
  refine ⟨not_semianalyticAt_curveBehavior_two_sandwich Subset.rfl
      (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _), ?_, ?_,
    not_semianalyticAt_curveBehavior_two_sandwich
      (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _) Subset.rfl⟩
  · rw [mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
    exact not_semianalyticAt_curveBehavior_two_sandwich Subset.rfl
      (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _)
  · refine not_semianalyticAt_curveBehavior_two_sandwich
      (finiteTensorCorrelations_subset_approxTensorCorrelations _ _ _ _) ?_
    rw [approxTensorCorrelations_def, ← mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
    exact approxTensorCorrelations_subset_cqc Input4 Input4

/-- **Explicit neighborhood Boolean-combination formulation (`supp:prop:analytic`).** There is no
open neighborhood `U` of `curveBehavior 2` (in Euclidean coordinates) and no analytic Boolean
combination `t` on `U` whose intersection with `U` agrees with `(behaviorEuclidEquiv '' C) ∩ U`.
-/
theorem not_exists_analyticBooleanCombination_near_curveBehavior_two
    {C : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ C)
    (hCqc : C ⊆ CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :
    ¬ ∃ (U : Set (EuclideanSpace ℝ (Input4 × Input4 × Output2 × Output2))),
      IsOpen U ∧ behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2) ∈ U ∧
      ∃ t : Set (EuclideanSpace ℝ (Input4 × Input4 × Output2 × Output2)),
        TauCeti.IsAnalyticBooleanCombination U t ∧
        (behaviorEuclidEquiv Input4 Input4 Output2 Output2 '' C) ∩ U = t ∩ U := by
  rintro ⟨U, hU_open, hU_mem, t, ht_comb, hU_eq⟩
  exact not_semianalyticAt_curveBehavior_two_sandwich hCq hCqc
    (TauCeti.semianalyticAt_def.mpr ⟨U, hU_open.mem_nhds hU_mem, t, ht_comb, hU_eq⟩)

/-- **Global non-semianalyticity (`supp:prop:analytic`).** No `C` with `C_q ⊆ C ⊆ C_{qc}` is a
globally semianalytic subset of `EuclideanSpace ℝ (Input4 × Input4 × Output2 × Output2)`. -/
theorem not_isSemianalytic_sandwich
    {C : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ C)
    (hCqc : C ⊆ CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :
    ¬ TauCeti.IsSemianalytic (behaviorEuclidEquiv Input4 Input4 Output2 Output2 '' C) :=
  fun h ↦ not_semianalyticAt_curveBehavior_two_sandwich hCq hCqc
    (h.semianalyticAt (behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2)))

/-- **Main Theorem (`thm:main`, `eq:exact`).** Combines the exact slice identity on `(1, 2)`,
nonsemialgebraicity over `ℝ`, classical Bell locality of `p_2`, and failure of semianalyticity at
`p_2` for `C_q`, `C_{qa}`, and `C_{qc}`. -/
theorem mainTheorem_exactSlice_and_obstructions :
    ({α ∈ Set.Ioo (1 : ℝ) 2 |
        curveBehavior α ∈ FiniteTensorCorrelations Input4 Input4 Output2 Output2} =
        {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m}) ∧
    ({α ∈ Set.Ioo (1 : ℝ) 2 |
        curveBehavior α ∈ ApproxTensorCorrelations Input4 Input4 Output2 Output2} =
        {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m}) ∧
    ({α ∈ Set.Ioo (1 : ℝ) 2 |
        curveBehavior α ∈ CommutingOperatorCorrelations Input4 Input4 Output2 Output2} =
        {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m}) ∧
    ¬ IsSemialgebraicBehaviorSet (FiniteTensorCorrelations Input4 Input4 Output2 Output2) ∧
    ¬ IsSemialgebraicBehaviorSet (ApproxTensorCorrelations Input4 Input4 Output2 Output2) ∧
    ¬ IsSemialgebraicBehaviorSet (CommutingOperatorCorrelations Input4 Input4 Output2 Output2) ∧
    curveBehavior 2 ∈ LocalCorrelations Input4 Input4 Output2 Output2 ∧
    ¬ TauCeti.SemianalyticAt
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 ''
        FiniteTensorCorrelations Input4 Input4 Output2 Output2)
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2)) ∧
    ¬ TauCeti.SemianalyticAt
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 ''
        ApproxTensorCorrelations Input4 Input4 Output2 Output2)
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2)) ∧
    ¬ TauCeti.SemianalyticAt
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 ''
        CommutingOperatorCorrelations Input4 Input4 Output2 Output2)
      (behaviorEuclidEquiv Input4 Input4 Output2 Output2 (curveBehavior 2)) :=
  ⟨exactSlice_finiteTensor, exactSlice_approxTensor, exactSlice_commutingOperator,
    not_isSemialgebraicBehaviorSet_finiteTensor, not_isSemialgebraicBehaviorSet_approxTensor,
    not_isSemialgebraicBehaviorSet_commutingOperator, curveBehavior_two_mem_localCorrelations,
    not_semianalyticAt_curveBehavior_two_models.1,
    not_semianalyticAt_curveBehavior_two_models.2.2.1,
    not_semianalyticAt_curveBehavior_two_models.2.2.2⟩

/-! ### 3. Impossibility of Finite Semialgebraic and SDP Lifts (`eq:lift`, `supp:cor:lifts`) -/

/-- **No finite semialgebraic lifts (`eq:lift`, `supp:cor:lifts`).** No set `C` with `C_q ⊆ C ⊆
C_{qc}` is the coordinate projection of a semialgebraic subset `Z ⊆ ℝ^{64 + |τ|}` for any finite
auxiliary index type `τ`. -/
theorem no_finite_semialgebraic_lift_sandwich
    {C : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ C)
    (hCqc : C ⊆ CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :
    ¬ ∃ (τ : Type) (_ : Finite τ) (Z : Set (((Input4 × Input4 × Output2 × Output2) ⊕ τ) → ℝ)),
      TauCeti.IsSemialgebraic Z ∧
      C = {p : BipartiteCorrelation Input4 Input4 Output2 Output2 |
        ∃ z : τ → ℝ, Sum.elim (behaviorFlattenEquiv Input4 Input4 Output2 Output2 p) z ∈ Z} := by
  rintro ⟨τ, _, Z, hZ, rfl⟩
  exact not_isSemialgebraicBehaviorSet_sandwich hCq hCqc
    (isSemialgebraicBehaviorSet_of_exists_aux hZ)

/-- **No finite real symmetric SDP lifts (`supp:cor:lifts`).** No set `C` with `C_q ⊆ C ⊆ C_{qc}`
admits an exact finite real symmetric semidefinite lift with auxiliary variables and affine
equalities. -/
theorem no_finite_realSDPLift_sandwich
    {C : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ C)
    (hCqc : C ⊆ CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :
    ¬ ∃ (τ κ μ : Type) (_ : Fintype τ) (_ : Finite κ) (_ : Finite μ) (d : κ → ℕ)
      (H₀ : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) ℝ)
      (H : ∀ k : κ, ((Input4 × Input4 × Output2 × Output2) ⊕ τ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
      (c₀ : μ → ℝ) (c : μ → ((Input4 × Input4 × Output2 × Output2) ⊕ τ) → ℝ),
      (∀ k, (H₀ k).IsSymm) ∧ (∀ k l, (H k l).IsSymm) ∧
      C = {p : BipartiteCorrelation Input4 Input4 Output2 Output2 | ∃ z : τ → ℝ,
        (∀ k : κ,
          Sum.elim (behaviorFlattenEquiv Input4 Input4 Output2 Output2 p) z ∈
            Matrix.spectrahedron (H₀ k) (H k)) ∧
        (∀ m : μ,
          c₀ m + ∑ l, Sum.elim (behaviorFlattenEquiv Input4 Input4 Output2 Output2 p) z l *
            c m l = 0)} := by
  rintro ⟨τ, κ, μ, _, _, _, d, H₀, H, c₀, c, hH₀, hH, rfl⟩
  exact not_isSemialgebraicBehaviorSet_sandwich hCq hCqc
    (isSemialgebraicBehaviorSet_of_realSDPLift d H₀ H hH₀ hH c₀ c)

/-- **No finite complex Hermitian SDP lifts (`supp:cor:lifts`).** No set `C` with `C_q ⊆ C ⊆
C_{qc}` admits an exact finite complex Hermitian semidefinite lift with real auxiliary variables
and affine equalities. -/
theorem no_finite_complexSDPLift_sandwich
    {C : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ C)
    (hCqc : C ⊆ CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :
    ¬ ∃ (τ κ μ : Type) (_ : Fintype τ) (_ : Finite κ) (_ : Finite μ) (d : κ → ℕ)
      (H₀ : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
      (H : ∀ k : κ, ((Input4 × Input4 × Output2 × Output2) ⊕ τ) → Matrix (Fin (d k)) (Fin (d k)) ℂ)
      (c₀ : μ → ℝ) (c : μ → ((Input4 × Input4 × Output2 × Output2) ⊕ τ) → ℝ),
      (∀ k, (H₀ k).IsHermitian) ∧ (∀ k l, (H k l).IsHermitian) ∧
      C = {p : BipartiteCorrelation Input4 Input4 Output2 Output2 | ∃ z : τ → ℝ,
        (∀ k : κ, (complexLmiEval (H₀ k) (H k)
          (Sum.elim (behaviorFlattenEquiv Input4 Input4 Output2 Output2 p) z)).PosSemidef) ∧
        (∀ m : μ,
          c₀ m + ∑ l, Sum.elim (behaviorFlattenEquiv Input4 Input4 Output2 Output2 p) z l *
            c m l = 0)} := by
  rintro ⟨τ, κ, μ, _, _, _, d, H₀, H, c₀, c, hH₀, hH, rfl⟩
  exact not_isSemialgebraicBehaviorSet_sandwich hCq hCqc
    (isSemialgebraicBehaviorSet_of_complexSDPLift d H₀ H hH₀ hH c₀ c)

/-! ### 4. Tail Intervals, NPA Levels, and Almost-Quantum Correlations (`cor:tail`, `eq:tail`) -/

private lemma openInterval_below_two_dichotomy {I : Set ℝ} (hI : I.IsOpenIntervalOrRay)
    (h2 : (2 : ℝ) ∉ I) :
    ∃ c : ℝ, c < 2 ∧ ((∀ x ∈ I, x < 2 → x ≤ c) ∨ Set.Ioo c 2 ⊆ I) := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨1, by norm_num, Or.inl fun x hx _ ↦ hx.elim⟩
  · exact (h2 (Set.mem_univ 2)).elim
  · have hb : b ≤ 2 := by
      by_contra hlt
      exact h2 (Set.mem_Iio.mpr (lt_of_not_ge hlt))
    rcases lt_or_eq_of_le hb with hlt | rfl
    · exact ⟨b, hlt, Or.inl fun x hx _ ↦ (Set.mem_Iio.mp hx).le⟩
    · exact ⟨1, by norm_num, Or.inr fun x hx ↦ hx.2⟩
  · have ha : 2 ≤ a := by
      by_contra hlt
      exact h2 (Set.mem_Ioi.mpr (lt_of_not_ge hlt))
    exact ⟨1, by norm_num, Or.inl fun x hx hx2 ↦
      absurd (ha.trans_lt (Set.mem_Ioi.mp hx)) (not_lt.mpr hx2.le)⟩
  · by_cases hba : b ≤ a
    · exact ⟨1, by norm_num, Or.inl fun x hx _ ↦ False.elim (not_lt.mpr hba (hx.1.trans hx.2))⟩
    · have hab : a < b := lt_of_not_ge hba
      by_cases ha2 : 2 ≤ a
      · exact ⟨1, by norm_num, Or.inl fun x hx hx2 ↦
          absurd (ha2.trans_lt hx.1) (not_lt.mpr hx2.le)⟩
      · have ha : a < 2 := lt_of_not_ge ha2
        have hb : b ≤ 2 := by
          by_contra hlt
          exact h2 ⟨ha, lt_of_not_ge hlt⟩
        rcases lt_or_eq_of_le hb with hlt | rfl
        · exact ⟨b, hlt, Or.inl fun x hx _ ↦ hx.2.le⟩
        · refine ⟨max a 1, max_lt ha (by norm_num), Or.inr fun x hx ↦ ?_⟩
          exact ⟨lt_of_le_of_lt (le_max_left a 1) hx.1, hx.2⟩

/-- **Tail-interval obstruction for semialgebraic outer approximations (`cor:tail`,
`supp:prop:tail`).** Any semialgebraic set `R ⊇ FiniteTensorCorrelations` contains an entire open
interval `curveBehavior '' Ioo β 2` for some `β ∈ (1, 2)`. -/
theorem exists_tail_interval_subset_of_semialgebraic_superset
    {R : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hR : IsSemialgebraicBehaviorSet R)
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ R) :
    ∃ β ∈ Set.Ioo (1 : ℝ) 2, ∀ α ∈ Set.Ioo β 2, curveBehavior α ∈ R := by
  classical
  let T : Set ℝ := {α : ℝ | α ∈ Set.Ioo (1 : ℝ) 2 ∧ curveBehavior α ∈ R}
  have hT_fin : T.IsFiniteUnionOfPointsAndIntervals :=
    isFiniteUnionOfPointsAndIntervals_curve_preimage hR
  obtain ⟨P, ℐ, hP, hℐ, hI_open, hT_eq⟩ :=
    Set.isFiniteUnionOfPointsAndIntervals_iff_biUnion.mp hT_fin
  have hP_sub : ∀ p ∈ P, p < 2 := fun p hp ↦ by
    have hpT : p ∈ T := hT_eq ▸ Or.inl hp
    exact hpT.1.2
  have hI_not2 : ∀ I ∈ ℐ, (2 : ℝ) ∉ I := fun I hI h2 ↦ by
    have h2T : (2 : ℝ) ∈ T := hT_eq ▸ Or.inr (Set.mem_biUnion hI h2)
    exact lt_irrefl (2 : ℝ) h2T.1.2
  let cMap (I : {I : Set ℝ // I ∈ ℐ}) : ℝ :=
    Classical.choose (openInterval_below_two_dichotomy (hI_open I.1 I.2) (hI_not2 I.1 I.2))
  have hcMap_spec (I : {I : Set ℝ // I ∈ ℐ}) :
      cMap I < 2 ∧ ((∀ x ∈ I.1, x < 2 → x ≤ cMap I) ∨ Set.Ioo (cMap I) 2 ⊆ I.1) :=
    Classical.choose_spec (openInterval_below_two_dichotomy (hI_open I.1 I.2) (hI_not2 I.1 I.2))
  let S_pts : Finset ℝ := hP.toFinset
  let S_c : Finset ℝ := Finset.image cMap (hℐ.toFinset.attach.image
    fun I ↦ (⟨I.1, hℐ.mem_toFinset.mp I.2⟩ : {I : Set ℝ // I ∈ ℐ}))
  let B : Finset ℝ := insert (3 / 2 : ℝ) (S_pts ∪ S_c)
  let β : ℝ := B.sup' (Finset.insert_nonempty _ _) id
  have hβ_mem : β ∈ Set.Ioo (1 : ℝ) 2 := by
    have h32 : (3 / 2 : ℝ) ≤ β := Finset.le_sup' id (Finset.mem_insert_self _ _)
    have hlt2 : β < 2 := by
      rw [Finset.sup'_lt_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · norm_num
      · rcases Finset.mem_union.mp hx' with hxP | hxC
        · exact hP_sub x (hP.mem_toFinset.mp hxP)
        · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hxC
          exact (hcMap_spec I).1
    exact ⟨lt_of_lt_of_le (by norm_num) h32, hlt2⟩
  obtain ⟨m, hm3, hm_mem⟩ := exists_discreteAlpha_in_Ioo_left_two hβ_mem.2
  have hm_Ioo12 : discreteAlpha m ∈ Set.Ioo (1 : ℝ) 2 := discreteAlpha_mem_Ioo hm3
  have hm_T : discreteAlpha m ∈ T :=
    ⟨hm_Ioo12, hCq (curveBehavior_discreteAlpha_mem_finiteTensorCorrelations hm3)⟩
  have hm_union : discreteAlpha m ∈ P ∪ ⋃ I ∈ ℐ, I := hT_eq ▸ hm_T
  have hm_notP : discreteAlpha m ∉ P := fun hp ↦ by
    have hle : discreteAlpha m ≤ β := Finset.le_sup' id
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hP.mem_toFinset.mpr hp)))
    exact not_lt.mpr hle hm_mem.1
  rcases hm_union with hp | hmI
  · exact (hm_notP hp).elim
  · obtain ⟨I, hI, hmI⟩ := Set.mem_iUnion₂.mp hmI
    let Isub : {J : Set ℝ // J ∈ ℐ} := ⟨I, hI⟩
    have hc_le : cMap Isub ≤ β := by
      refine Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
      refine Finset.mem_image.mpr ⟨Isub, Finset.mem_image.mpr ?_, rfl⟩
      exact ⟨⟨I, hℐ.mem_toFinset.mpr hI⟩, Finset.mem_attach _ _, rfl⟩
    rcases (hcMap_spec Isub).2 with hleft | hright
    · have hle : discreteAlpha m ≤ cMap Isub := hleft (discreteAlpha m) hmI hm_Ioo12.2
      exact absurd (hle.trans hc_le) (not_le.mpr hm_mem.1)
    · refine ⟨β, hβ_mem, fun α hα ↦ ?_⟩
      have hαI : α ∈ I := hright ⟨lt_of_le_of_lt hc_le hα.1, hα.2⟩
      have hαT : α ∈ T := hT_eq ▸ Or.inr (Set.mem_biUnion hI hαI)
      exact hαT.2

/-- Strengthened form of `exists_tail_interval_subset_of_semialgebraic_superset`: every
semialgebraic outer approximation `R ⊇ C_q` contains an open interval `curveBehavior '' Ioo β 2`
together with behaviors outside `C_{qc}` (and hence outside `C_{qa}`). -/
theorem exists_tail_interval_and_non_cqc_of_semialgebraic_superset
    {R : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hR : IsSemialgebraicBehaviorSet R)
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ R) :
    ∃ β ∈ Set.Ioo (1 : ℝ) 2,
      (∀ α ∈ Set.Ioo β 2, curveBehavior α ∈ R) ∧
      ∃ α ∈ Set.Ioo β 2,
        curveBehavior α ∈ R ∧
        curveBehavior α ∉ CommutingOperatorCorrelations Input4 Input4 Output2 Output2 := by
  obtain ⟨β, hβ, hsub⟩ := exists_tail_interval_subset_of_semialgebraic_superset hR hCq
  obtain ⟨α, hα, hα_not⟩ := exists_non_discreteAlpha_in_Ioo hβ.2
  refine ⟨β, hβ, hsub, α, hα, hsub α hα, fun hcqc ↦ ?_⟩
  have hα12 : α ∈ Set.Ioo (1 : ℝ) 2 := ⟨lt_trans hβ.1 hα.1, hα.2⟩
  have hmem : α ∈ {t ∈ Set.Ioo (1 : ℝ) 2 |
      curveBehavior t ∈ CommutingOperatorCorrelations Input4 Input4 Output2 Output2} :=
    ⟨hα12, hcqc⟩
  rw [exactSlice_commutingOperator] at hmem
  exact hα_not hmem

/-- **Tail interval for every finite NPA level (`eq:tail`).** For every level `ℓ : ℕ`, there is
`β ∈ (1, 2)` such that `curveBehavior α ∈ NPAHierarchyLevel Input4 Input4 ℓ` for all `α ∈ (β, 2)`,
while every non-discrete parameter in `(β, 2)` lies outside `C_{qc}`. -/
theorem exists_tail_interval_npaHierarchyLevel (ℓ : ℕ) :
    ∃ β ∈ Set.Ioo (1 : ℝ) 2,
      (∀ α ∈ Set.Ioo β 2, curveBehavior α ∈ NPAHierarchyLevel Input4 Input4 ℓ) ∧
      ∃ α ∈ Set.Ioo β 2,
        curveBehavior α ∈ NPAHierarchyLevel Input4 Input4 ℓ ∧
        curveBehavior α ∉ CommutingOperatorCorrelations Input4 Input4 Output2 Output2 :=
  exists_tail_interval_and_non_cqc_of_semialgebraic_superset
    (isSemialgebraicBehaviorSet_npaHierarchyLevel Input4 Input4 ℓ)
    ((finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _).trans
      (commutingOperatorCorrelations_subset_npaHierarchyLevel Input4 Input4 ℓ))

/-- **Strict separation of every finite NPA level from `C_{qa}` and `C_{qc}` (`L482–485`,
`L1187–1188`).** For every `ℓ : ℕ`, `C_{qc} ⊊ Q_ℓ` and `Q_ℓ ≠ C_{qa}`. -/
theorem npaHierarchyLevel_ne_approxTensor_and_commutingOperator (ℓ : ℕ) :
    NPAHierarchyLevel Input4 Input4 ℓ ≠ ApproxTensorCorrelations Input4 Input4 Output2 Output2 ∧
    NPAHierarchyLevel Input4 Input4 ℓ ≠
      CommutingOperatorCorrelations Input4 Input4 Output2 Output2 := by
  obtain ⟨β, _, _, α, _, hα_npa, hα_not_cqc⟩ := exists_tail_interval_npaHierarchyLevel ℓ
  have hqa_sub_cqc : ApproxTensorCorrelations Input4 Input4 Output2 Output2 ⊆
      CommutingOperatorCorrelations Input4 Input4 Output2 Output2 := by
    rw [approxTensorCorrelations_def, ← mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
    exact approxTensorCorrelations_subset_cqc Input4 Input4
  refine ⟨fun h ↦ hα_not_cqc (hqa_sub_cqc (h ▸ hα_npa)), fun h ↦ hα_not_cqc (h ▸ hα_npa)⟩

/-- **Tail interval for the almost-quantum correlation set (`L487–490`).** There is `β ∈ (1, 2)`
such that `curveBehavior α ∈ AlmostQuantumCorrelations Input4 Input4` for all `α ∈ (β, 2)`, while
non-discrete parameters in `(β, 2)` lie outside `C_{qc}`. -/
theorem exists_tail_interval_almostQuantumCorrelations :
    ∃ β ∈ Set.Ioo (1 : ℝ) 2,
      (∀ α ∈ Set.Ioo β 2, curveBehavior α ∈ AlmostQuantumCorrelations Input4 Input4) ∧
      ∃ α ∈ Set.Ioo β 2,
        curveBehavior α ∈ AlmostQuantumCorrelations Input4 Input4 ∧
        curveBehavior α ∉ CommutingOperatorCorrelations Input4 Input4 Output2 Output2 :=
  exists_tail_interval_and_non_cqc_of_semialgebraic_superset
    (isSemialgebraicBehaviorSet_almostQuantumCorrelations Input4 Input4)
    ((finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _).trans
      (commutingOperatorCorrelations_subset_almostQuantumCorrelations Input4 Input4))

/-- **Strict separation of `AlmostQuantumCorrelations` from `C_{qa}` and `C_{qc}` (`L487–490`).**
-/
theorem almostQuantumCorrelations_ne_approxTensor_and_commutingOperator :
    AlmostQuantumCorrelations Input4 Input4 ≠
      ApproxTensorCorrelations Input4 Input4 Output2 Output2 ∧
    AlmostQuantumCorrelations Input4 Input4 ≠
      CommutingOperatorCorrelations Input4 Input4 Output2 Output2 := by
  obtain ⟨β, _, _, α, _, hα_aq, hα_not_cqc⟩ := exists_tail_interval_almostQuantumCorrelations
  have hqa_sub_cqc : ApproxTensorCorrelations Input4 Input4 Output2 Output2 ⊆
      CommutingOperatorCorrelations Input4 Input4 Output2 Output2 := by
    rw [approxTensorCorrelations_def, ← mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
    exact approxTensorCorrelations_subset_cqc Input4 Input4
  refine ⟨fun h ↦ hα_not_cqc (hqa_sub_cqc (h ▸ hα_aq)), fun h ↦ hα_not_cqc (h ▸ hα_aq)⟩

/-! ### 5. Exact Four-Input Threshold in the Synchronous Binary Sector
(`supp:cor:synchronous-threshold`) -/

private def embedBehaviorPoly (nA nB mA mB : ℕ)
    (q : Fin nA × Fin nB × Fin mA × Fin mB) :
    MvPolynomial (Input4 × Input4 × Output2 × Output2) ℝ :=
  if ha : q.2.2.1.1 < 2 then
    if hb : q.2.2.2.1 < 2 then
      MvPolynomial.X
        (if hi : q.1.1 < 4 then ⟨q.1.1, hi⟩ else 0,
          if hj : q.2.1.1 < 4 then ⟨q.2.1.1, hj⟩ else 0,
          ⟨q.2.2.1.1, ha⟩, ⟨q.2.2.2.1, hb⟩)
    else 0
  else 0

private lemma eval_embedBehaviorPoly (nA nB mA mB : ℕ)
    (p : BipartiteCorrelation Input4 Input4 Output2 Output2) :
    (fun q ↦ MvPolynomial.eval (behaviorFlattenEquiv Input4 Input4 Output2 Output2 p)
        (embedBehaviorPoly nA nB mA mB q)) =
      behaviorFlattenEquiv (Fin nA) (Fin nB) (Fin mA) (Fin mB)
        (embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p) := by
  ext ⟨i, j, a, b⟩
  dsimp only [embedBehaviorPoly]
  rw [behaviorFlattenEquiv_apply, embedBehavior_apply]
  by_cases ha : a.1 < 2
  · by_cases hb : b.1 < 2
    · simp [ha, hb, behaviorFlattenEquiv_apply]
    · simp [ha, hb]
  · simp [ha]

private lemma isSemialgebraicBehaviorSet_preimage_embedBehavior {nA nB mA mB : ℕ}
    {R : Set (BipartiteCorrelation (Fin nA) (Fin nB) (Fin mA) (Fin mB))}
    (hR : IsSemialgebraicBehaviorSet R) :
    IsSemialgebraicBehaviorSet
      (embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) ⁻¹' R) := by
  rw [isSemialgebraicBehaviorSet_iff]
  have hpre := ((isSemialgebraicBehaviorSet_def R).mp hR).preimage_eval
    (embedBehaviorPoly nA nB mA mB)
  convert hpre using 1
  ext v
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hv
    refine ⟨embedBehavior ((behaviorFlattenEquiv Input4 Input4 Output2 Output2).symm v), hv, ?_⟩
    rw [← eval_embedBehaviorPoly]
    have heq : behaviorFlattenEquiv Input4 Input4 Output2 Output2
        ((behaviorFlattenEquiv Input4 Input4 Output2 Output2).symm v) = v := by simp
    simp [heq]
  · rintro ⟨q, hqR, hqeq⟩
    have heq' : behaviorFlattenEquiv (Fin nA) (Fin nB) (Fin mA) (Fin mB)
        (embedBehavior ((behaviorFlattenEquiv Input4 Input4 Output2 Output2).symm v)) =
        behaviorFlattenEquiv (Fin nA) (Fin nB) (Fin mA) (Fin mB) q := by
      have hsym : behaviorFlattenEquiv Input4 Input4 Output2 Output2
          ((behaviorFlattenEquiv Input4 Input4 Output2 Output2).symm v) = v := by simp
      rw [← eval_embedBehaviorPoly, hsym]
      exact hqeq.symm
    have hqeq' : embedBehavior ((behaviorFlattenEquiv Input4 Input4 Output2 Output2).symm v) = q :=
      (behaviorFlattenEquiv (Fin nA) (Fin nB) (Fin mA) (Fin mB)).injective heq'
    rwa [hqeq']

/-- **Nonsemialgebraicity of the synchronous binary sector for `n ≥ 4`
(`supp:cor:synchronous-threshold`).** For any `n ≥ 4` and any `S` sandwiched between
`SynchronousCorrelations (FiniteTensorCorrelations ...)` and
`SynchronousCorrelations (CommutingOperatorCorrelations ...)`, `S` is nonsemialgebraic. -/
theorem not_isSemialgebraicBehaviorSet_synchronous_ge_four {n : ℕ} (hn : 4 ≤ n)
    {S : Set (BipartiteCorrelation (Fin n) (Fin n) Output2 Output2)}
    (hSq : SynchronousCorrelations (FiniteTensorCorrelations (Fin n) (Fin n) Output2 Output2) ⊆ S)
    (hSqc : S ⊆
      SynchronousCorrelations (CommutingOperatorCorrelations (Fin n) (Fin n) Output2 Output2)) :
    ¬ IsSemialgebraicBehaviorSet S := by
  intro hS
  have hpre : IsSemialgebraicBehaviorSet
      (embedBehavior (nA := n) (nB := n) (mA := 2) (mB := 2) ⁻¹' S) :=
    isSemialgebraicBehaviorSet_preimage_embedBehavior hS
  let C : Set (BipartiteCorrelation Input4 Input4 Output2 Output2) :=
    embedBehavior (nA := n) (nB := n) (mA := 2) (mB := 2) ⁻¹' S
  have hfin := isFiniteUnionOfPointsAndIntervals_curve_preimage hpre
  have heq : {α : ℝ | α ∈ Set.Ioo (1 : ℝ) 2 ∧ curveBehavior α ∈ C} =
      {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m} := by
    ext α
    simp only [Set.mem_ofPred, C, Set.mem_preimage]
    constructor
    · rintro ⟨hα, hpC⟩
      have hcqc : embedBehavior (nA := n) (nB := n) (mA := 2) (mB := 2) (curveBehavior α) ∈
          CommutingOperatorCorrelations (Fin n) (Fin n) Output2 Output2 :=
        (mem_synchronousCorrelations_iff.mp (hSqc hpC)).1
      rw [embedBehavior_mem_commutingOperatorCorrelations_iff hn hn (le_refl 2) (le_refl 2)] at hcqc
      have hslice : α ∈ {t ∈ Set.Ioo (1 : ℝ) 2 |
          curveBehavior t ∈ CommutingOperatorCorrelations Input4 Input4 Output2 Output2} :=
        ⟨hα, hcqc⟩
      rwa [exactSlice_commutingOperator] at hslice
    · rintro ⟨m, hm3, rfl⟩
      refine ⟨discreteAlpha_mem_Ioo hm3, hSq ?_⟩
      rw [mem_synchronousCorrelations_iff,
        embedBehavior_mem_finiteTensorCorrelations_iff hn hn (le_refl 2) (le_refl 2)]
      exact ⟨curveBehavior_discreteAlpha_mem_finiteTensorCorrelations hm3,
        isSynchronous_embedBehavior (isSynchronous_curveBehavior (discreteAlpha m))⟩
  rw [heq] at hfin
  obtain ⟨a, b, hab, hsub⟩ := hfin.infinite_iff_exists_Ioo_subset.mp discreteAlpha_set_infinite
  obtain ⟨α, hα_mem, hα_not⟩ := exists_non_discreteAlpha_in_Ioo hab
  exact hα_not (hsub hα_mem)

/-- **Exact four-input threshold in the synchronous binary sector
(`supp:cor:synchronous-threshold`).** For `n ≤ 3`, the synchronous binary sectors of `C_q`,
`MixedPOVMCorrelations`, `C_{qa}`, and `C_{qc}` are all semialgebraic (and coincide); for `n ≥ 4`,
every one of them is nonsemialgebraic. -/
theorem synchronous_binary_semialgebraic_threshold :
    (∀ n : ℕ, n ≤ 3 →
      IsSemialgebraicBehaviorSet
        (SynchronousCorrelations (FiniteTensorCorrelations (Fin n) (Fin n) Output2 Output2)) ∧
      IsSemialgebraicBehaviorSet
        (SynchronousCorrelations (MixedPOVMCorrelations (Fin n) (Fin n) Output2 Output2)) ∧
      IsSemialgebraicBehaviorSet
        (SynchronousCorrelations (ApproxTensorCorrelations (Fin n) (Fin n) Output2 Output2)) ∧
      IsSemialgebraicBehaviorSet
        (SynchronousCorrelations (CommutingOperatorCorrelations (Fin n) (Fin n) Output2 Output2))) ∧
    (∀ n : ℕ, 4 ≤ n →
      ¬ IsSemialgebraicBehaviorSet
          (SynchronousCorrelations (FiniteTensorCorrelations (Fin n) (Fin n) Output2 Output2)) ∧
      ¬ IsSemialgebraicBehaviorSet
          (SynchronousCorrelations (MixedPOVMCorrelations (Fin n) (Fin n) Output2 Output2)) ∧
      ¬ IsSemialgebraicBehaviorSet
          (SynchronousCorrelations (ApproxTensorCorrelations (Fin n) (Fin n) Output2 Output2)) ∧
      ¬ IsSemialgebraicBehaviorSet
          (SynchronousCorrelations
            (CommutingOperatorCorrelations (Fin n) (Fin n) Output2 Output2))) := by
  refine ⟨fun n hn ↦ ⟨isSemialgebraicBehaviorSet_synchronous_quantum_le_three n hn,
      isSemialgebraicBehaviorSet_synchronous_mixedPOVM_le_three n hn,
      isSemialgebraicBehaviorSet_synchronous_approxTensor_le_three n hn,
      isSemialgebraicBehaviorSet_synchronous_commutingOperator_le_three n hn⟩,
    fun n hn ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · refine not_isSemialgebraicBehaviorSet_synchronous_ge_four hn Subset.rfl fun p hp ↦ ?_
    rw [mem_synchronousCorrelations_iff] at hp ⊢
    exact ⟨finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _ hp.1, hp.2⟩
  · rw [mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
    refine not_isSemialgebraicBehaviorSet_synchronous_ge_four hn Subset.rfl fun p hp ↦ ?_
    rw [mem_synchronousCorrelations_iff] at hp ⊢
    exact ⟨finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _ hp.1, hp.2⟩
  · refine not_isSemialgebraicBehaviorSet_synchronous_ge_four hn
      (fun p hp ↦ mem_synchronousCorrelations_iff.mpr
        ⟨finiteTensorCorrelations_subset_approxTensorCorrelations _ _ _ _
          (mem_synchronousCorrelations_iff.mp hp).1,
        (mem_synchronousCorrelations_iff.mp hp).2⟩) ?_
    intro p hp
    rw [mem_synchronousCorrelations_iff] at hp ⊢
    refine ⟨?_, hp.2⟩
    have hp1 := hp.1
    rw [approxTensorCorrelations_def,
      ← mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations] at hp1
    exact approxTensorCorrelations_subset_cqc (Fin n) (Fin n) hp1
  · exact not_isSemialgebraicBehaviorSet_synchronous_ge_four hn
      (fun p hp ↦ mem_synchronousCorrelations_iff.mpr
        ⟨finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _
          (mem_synchronousCorrelations_iff.mp hp).1,
        (mem_synchronousCorrelations_iff.mp hp).2⟩) Subset.rfl

/-! ### 6. Inheritance by Larger Bell Scenarios (`supp:cor:larger-scenarios`) -/

/-- **Nonsemialgebraicity in all larger Bell scenarios (sandwich form,
`supp:cor:larger-scenarios`).** For every `nA, nB ≥ 4` and `mA, mB ≥ 2`, any set `D` sandwiched
between `FiniteTensorCorrelations` and `CommutingOperatorCorrelations` on `(Fin nA, Fin nB,
Fin mA, Fin mB)` is nonsemialgebraic. -/
theorem not_isSemialgebraicBehaviorSet_larger_scenario_sandwich
    {nA nB mA mB : ℕ} (hnA : 4 ≤ nA) (hnB : 4 ≤ nB) (hmA : 2 ≤ mA) (hmB : 2 ≤ mB)
    {D : Set (BipartiteCorrelation (Fin nA) (Fin nB) (Fin mA) (Fin mB))}
    (hDq : FiniteTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB) ⊆ D)
    (hDqc : D ⊆ CommutingOperatorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) :
    ¬ IsSemialgebraicBehaviorSet D := by
  intro hD
  have hpre : IsSemialgebraicBehaviorSet
      (embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) ⁻¹' D) :=
    isSemialgebraicBehaviorSet_preimage_embedBehavior hD
  refine not_isSemialgebraicBehaviorSet_sandwich (C :=
      embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) ⁻¹' D) ?_ ?_ hpre
  · intro p hp
    change embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p ∈ D
    exact hDq ((embedBehavior_mem_finiteTensorCorrelations_iff hnA hnB hmA hmB p).mpr hp)
  · intro p hp
    change embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p ∈ D at hp
    exact (embedBehavior_mem_commutingOperatorCorrelations_iff hnA hnB hmA hmB p).mp (hDqc hp)

/-- **Nonsemialgebraicity of `C_q`, `MixedPOVMCorrelations`, `C_{qa}`, and `C_{qc}` in all larger
scenarios (`supp:cor:larger-scenarios`).** For every `nA, nB ≥ 4` and `mA, mB ≥ 2`, all four models
are nonsemialgebraic over `ℝ`. -/
theorem not_isSemialgebraicBehaviorSet_larger_scenarios
    {nA nB mA mB : ℕ} (hnA : 4 ≤ nA) (hnB : 4 ≤ nB) (hmA : 2 ≤ mA) (hmB : 2 ≤ mB) :
    ¬ IsSemialgebraicBehaviorSet (FiniteTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) ∧
    ¬ IsSemialgebraicBehaviorSet (MixedPOVMCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) ∧
    ¬ IsSemialgebraicBehaviorSet
        (ApproxTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) ∧
    ¬ IsSemialgebraicBehaviorSet
        (CommutingOperatorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) := by
  refine ⟨not_isSemialgebraicBehaviorSet_larger_scenario_sandwich hnA hnB hmA hmB Subset.rfl
      (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _), ?_, ?_,
    not_isSemialgebraicBehaviorSet_larger_scenario_sandwich hnA hnB hmA hmB
      (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _) Subset.rfl⟩
  · intro hM
    have hpre : IsSemialgebraicBehaviorSet
        (embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) ⁻¹'
          MixedPOVMCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) :=
      isSemialgebraicBehaviorSet_preimage_embedBehavior hM
    have heq : embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) ⁻¹'
          MixedPOVMCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB) =
        MixedPOVMCorrelations Input4 Input4 Output2 Output2 := by
      ext p
      exact embedBehavior_mem_mixedPOVMCorrelations_iff hnA hnB hmA hmB p
    rw [heq] at hpre
    exact not_isSemialgebraicBehaviorSet_mixedPOVM hpre
  · intro hA
    have hpre : IsSemialgebraicBehaviorSet
        (embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) ⁻¹'
          ApproxTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) :=
      isSemialgebraicBehaviorSet_preimage_embedBehavior hA
    have heq : embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) ⁻¹'
          ApproxTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB) =
        ApproxTensorCorrelations Input4 Input4 Output2 Output2 := by
      ext p
      exact embedBehavior_mem_approxTensorCorrelations_iff hnA hnB hmA hmB p
    rw [heq] at hpre
    exact not_isSemialgebraicBehaviorSet_approxTensor hpre

end Papers.arxiv_2609_18865

