module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Santacreu, Pablo Sevilla-Peris,
   "Transference of ergodic properties of operators via matrix actions", arXiv:2605.25684,
   https://arxiv.org/abs/2605.25684v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Reflexive
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2605_25684.Basic

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace

/-!
# Matrix Eberlein Ergodic Theorems, Difference Matrices, and Reflexive Spaces

This module formalizes Section 4 of Daniel Santacreu and Pablo Sevilla-Peris,
*"Transference of ergodic properties of operators via matrix actions"* (`arXiv:2605.25684v1`).

## Main declarations

* **Eberlein-type mean ergodic theorems**: `IsMatrixStable`, `eberlein_tfae`,
  `isOpMatrixErgodic_iff_relCompact_range`, `isOpMatrixErgodic_iff_relCompact_range_of_barrelled`.
* **Difference matrix and orbit stability**: `diffMatrix`, `isTriangleMatrix_diffMatrix`,
  `matrixOpSeq_diffMatrix_succ`, `isOpMatrixNull_diffMatrix_mul_iff`,
  `matrixOpSeq_mul_diffMatrix_pow`, `isMatrixStable_of_isOpMatrixNull_mul_diffMatrix`,
  `alternatingRepeatMatrix`, `not_isMatrixStable_neg_id_alternatingRepeatMatrix`.
* **Ergodicity in barrelled, reflexive, and Montel spaces**:
  `opMatrixErgodic_implications`, `isOpMatrixErgodic_iff_of_reflexive`,
  `IsOpMatrixErgodic.of_pairProp`, `isOpMatrixErgodic_of_isOpMatrixBounded_of_semiReflexive`,
  `isOpMatrixErgodic_of_isOpMatrixBounded_of_reflexive`, `IsMatrixStable.of_pairProp2C`,
  `isOpMatrixErgodic_of_isMatrixStable_of_semiReflexive`,
  `isOpMatrixErgodic_of_isMatrixStable_of_reflexive`,
  `isUniformlyMatrixErgodic_of_isMatrixErgodic_of_montelSpace`,
  `isOpUniformlyMatrixErgodic_iff_of_montelSpace`,
  `isOpUniformlyMatrixErgodic_of_isOpMatrixBounded_of_semiMontel`,
  `isOpUniformlyMatrixErgodic_of_isOpMatrixBounded_of_montelSpace`.

## Source correspondence

* **Section 4** (*Operators. Eberlein's theorem and consequences*,
  `SantacreuSevilla_final.tex` lines 446–725):
  - Theorem `Eberlein`: `IsMatrixStable`, `eberlein_tfae`.
  - Corollary `AE coro` & Proposition `barrelled AE`:
    `isOpMatrixErgodic_iff_relCompact_range`,
    `isOpMatrixErgodic_iff_relCompact_range_of_barrelled`.
  - Counterexample (`-\id` and alternating repeated averages):
    `alternatingRepeatMatrix`, `not_isMatrixStable_neg_id_alternatingRepeatMatrix`.
  - Difference matrix `\Delta` and Remarks `Deltas`, `Deltas2`:
    `diffMatrix`, `isTriangleMatrix_diffMatrix`, `matrixOpSeq_diffMatrix_succ`,
    `isOpMatrixNull_diffMatrix_mul_iff`, `matrixOpSeq_mul_diffMatrix_pow`,
    `isMatrixStable_of_isOpMatrixNull_mul_diffMatrix`.
  - Theorem `coro Aergodic`: `opMatrixErgodic_implications`.
  - Theorem `pini roma`: `isOpMatrixErgodic_iff_of_reflexive`.
  - Theorem `suppe`: `IsOpMatrixErgodic.of_pairProp`.
  - Theorem `reflexive A Bergodic` & semi-reflexive remark:
    `isOpMatrixErgodic_of_isOpMatrixBounded_of_semiReflexive`,
    `isOpMatrixErgodic_of_isOpMatrixBounded_of_reflexive`.
  - Lemma `albeniz` & Theorem `encina`: `IsMatrixStable.of_pairProp2C`,
    `isOpMatrixErgodic_of_isMatrixStable_of_semiReflexive`,
    `isOpMatrixErgodic_of_isMatrixStable_of_reflexive`.
  - Montel & semi-Montel remarks and propositions (`semiMontel UAE`):
    `isUniformlyMatrixErgodic_of_isMatrixErgodic_of_montelSpace`,
    `isOpUniformlyMatrixErgodic_iff_of_montelSpace`,
    `isOpUniformlyMatrixErgodic_of_isOpMatrixBounded_of_semiMontel`,
    `isOpUniformlyMatrixErgodic_of_isOpMatrixBounded_of_montelSpace`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder Uniformity

namespace Papers.arxiv_2605_25684

section EberleinTheorem

section StabilityDefs

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- Asymptotic `(T - Id)`-invariance of the `A`-expected iterates `(A T)_n` at `x₀`:
both `(T - Id)((A T)_n x₀) → 0` and `(A T)_n((T - Id) x₀) → 0`. -/
def IsMatrixStable (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) (x₀ : E) : Prop :=
  Tendsto (fun n ↦ (T - ContinuousLinearMap.id 𝕜 E)
      (matrixOpSeq A (fun k ↦ T ^ k) n x₀)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ matrixOpSeq A (fun k ↦ T ^ k) n
      ((T - ContinuousLinearMap.id 𝕜 E) x₀)) atTop (𝓝 0)

/-- Definitional unfolding of `IsMatrixStable`. -/
theorem isMatrixStable_def (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) (x₀ : E) :
    IsMatrixStable A T x₀ =
      (Tendsto (fun n ↦ (T - ContinuousLinearMap.id 𝕜 E)
          (matrixOpSeq A (fun k ↦ T ^ k) n x₀)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ matrixOpSeq A (fun k ↦ T ^ k) n
          ((T - ContinuousLinearMap.id 𝕜 E) x₀)) atTop (𝓝 0)) := rfl

/-- Characterization of `IsMatrixStable`. -/
@[simp, grind =]
theorem isMatrixStable_iff (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) (x₀ : E) :
    IsMatrixStable A T x₀ ↔
      Tendsto (fun n ↦ (T - ContinuousLinearMap.id 𝕜 E)
          (matrixOpSeq A (fun k ↦ T ^ k) n x₀)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ matrixOpSeq A (fun k ↦ T ^ k) n
          ((T - ContinuousLinearMap.id 𝕜 E) x₀)) atTop (𝓝 0) := Iff.rfl

private lemma matrixOpSeq_pow_comm_apply_iter (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) (n i : ℕ) (x : E) :
    (T ^ i) (matrixOpSeq A (fun j ↦ T ^ j) n x) =
      matrixOpSeq A (fun j ↦ T ^ j) n ((T ^ i) x) := by
  have hcomm : (T ^ i).comp (matrixOpSeq A (fun j ↦ T ^ j) n) =
      (matrixOpSeq A (fun j ↦ T ^ j) n).comp (T ^ i) := by
    induction i with
    | zero => ext; simp
    | succ i ih =>
      calc (T ^ (i + 1)).comp (matrixOpSeq A (fun j ↦ T ^ j) n)
          = (T.comp (T ^ i)).comp (matrixOpSeq A (fun j ↦ T ^ j) n) := by
              rw [pow_succ', ContinuousLinearMap.mul_def]
        _ = T.comp ((T ^ i).comp (matrixOpSeq A (fun j ↦ T ^ j) n)) :=
              ContinuousLinearMap.comp_assoc _ _ _
        _ = T.comp ((matrixOpSeq A (fun j ↦ T ^ j) n).comp (T ^ i)) := by rw [ih]
        _ = (T.comp (matrixOpSeq A (fun j ↦ T ^ j) n)).comp (T ^ i) :=
              (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = ((matrixOpSeq A (fun j ↦ T ^ j) n).comp T).comp (T ^ i) := by
              rw [matrixOpSeq_pow_comm A T n]
        _ = (matrixOpSeq A (fun j ↦ T ^ j) n).comp (T.comp (T ^ i)) :=
              ContinuousLinearMap.comp_assoc _ _ _
        _ = (matrixOpSeq A (fun j ↦ T ^ j) n).comp (T ^ (i + 1)) := by
              rw [← ContinuousLinearMap.mul_def T (T ^ i), ← pow_succ']
  exact DFunLike.congr_fun hcomm x

private lemma matrixOpSeq_pow_sub_eq_sum (A : ℕ → ℕ → 𝕜) (T : E →L[𝕜] E) (n k : ℕ) (x : E) :
    matrixOpSeq A (fun j ↦ T ^ j) n ((T ^ k) x) - matrixOpSeq A (fun j ↦ T ^ j) n x =
      ∑ i ∈ Finset.range k,
        (T ^ i) (matrixOpSeq A (fun j ↦ T ^ j) n ((T - ContinuousLinearMap.id 𝕜 E) x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep : matrixOpSeq A (fun j ↦ T ^ j) n ((T ^ (k + 1)) x) -
        matrixOpSeq A (fun j ↦ T ^ j) n ((T ^ k) x) =
        (T ^ k) (matrixOpSeq A (fun j ↦ T ^ j) n ((T - ContinuousLinearMap.id 𝕜 E) x)) := by
      have hpow : (T ^ (k + 1)) x = (T ^ k) (T x) := by
        rw [pow_succ, mul_apply_eq_comp]
      rw [hpow, ← map_sub, ← map_sub, matrixOpSeq_pow_comm_apply_iter]
      rfl
    rw [← hstep]
    abel

private lemma matrixOpSeq_pow_eq_of_fix {A : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A)
    {T : E →L[𝕜] E} {y : E} (hy : T y = y) (n : ℕ) :
    matrixOpSeq A (fun j ↦ T ^ j) n y = y := by
  have hpow : ∀ j : ℕ, (T ^ j) y = y := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (T ^ (j + 1)) y = (T ^ j) (T y) := by
        rw [pow_succ, mul_apply_eq_comp]
      rw [h1, hy, ih]
  rw [matrixOpSeq_apply]
  simp_rw [hpow, ← Finset.sum_smul, hA.row_sum_one n, one_smul]

end StabilityDefs

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

private lemma rclike_polynormableSpace_local [LocallyConvexSpace ℝ E] :
    PolynormableSpace 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  infer_instance

private lemma matrixOpSeq_pow_mem_convexHull {A : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A)
    (T : E →L[𝕜] E) (x₀ : E) (n : ℕ) :
    matrixOpSeq A (fun j ↦ T ^ j) n x₀ ∈
      convexHull ℝ (Set.range fun m : ℕ ↦ (T ^ m) x₀) := by
  rw [matrixOpSeq_apply]
  have hrew : ∑ i ∈ Finset.range (n + 1), A n i • (T ^ i) x₀ =
      ∑ i ∈ Finset.range (n + 1), RCLike.re (A n i) • (T ^ i) x₀ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hA.eq_re n i]
    exact (RCLike.real_smul_eq_coe_smul (RCLike.re (A n i)) ((T ^ i) x₀)).symm
  rw [hrew]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hA.nonneg_real n i).1) ?_
    fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  rw [← map_sum RCLike.re, hA.row_sum_one n, RCLike.one_re]

/-- **Matrix Eberlein Mean Ergodic Theorem (`Eberlein`)**: for a probability matrix `A`, an
`A`-bounded operator `T`, and a stable point `x₀`, four descriptions of a limit `y` are equivalent.
-/
theorem eberlein_tfae [LocallyConvexSpace ℝ E] [T2Space E] {A : ℕ → ℕ → 𝕜}
    (hA : IsProbabilityMatrix A) {T : E →L[𝕜] E} (hT : IsOpMatrixBounded A T)
    {x₀ : E} (hStable : IsMatrixStable A T x₀) (y : E) :
    List.TFAE
      [ T y = y ∧ y ∈ closure (convexHull ℝ (Set.range fun n : ℕ ↦ (T ^ n) x₀)),
        Tendsto (fun n ↦ matrixOpSeq A (fun k ↦ T ^ k) n x₀) atTop (𝓝 y),
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (matrixOpSeq A (fun k ↦ T ^ k) n x₀))
          atTop (𝓝 (toWeakSpace 𝕜 E y)),
        MapClusterPt (toWeakSpace 𝕜 E y) atTop
          (fun n ↦ toWeakSpace 𝕜 E (matrixOpSeq A (fun k ↦ T ^ k) n x₀)) ] := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local
  tfae_have 2 → 3 := fun h ↦ ((toWeakSpaceCLM 𝕜 E).continuous.tendsto y).comp h
  tfae_have 3 → 4 := fun h ↦ h.mapClusterPt
  tfae_have 1 → 2 := by
    rintro ⟨hy_fix, hy_cl⟩
    rw [← tendsto_sub_nhds_zero_iff, (PolynormableSpace.withSeminorms 𝕜 E).tendsto_nhds_atTop]
    rintro ⟨p, hp⟩ ε hε
    obtain ⟨q, hq, hbound⟩ := (isOpMatrixBounded_iff A T).1 hT p hp
    have hq_cont : Continuous fun w : E ↦ q (y - w) :=
      hq.comp (continuous_const.sub continuous_id)
    have hmem : {w : E | q (y - w) < ε / 2} ∈ 𝓝 y := by
      have h0 : (Set.Iio (ε / 2) : Set ℝ) ∈ 𝓝 (q (y - y)) := by
        rw [sub_self, map_zero]
        exact Iio_mem_nhds (half_pos hε)
      exact hq_cont.continuousAt.preimage_mem_nhds h0
    obtain ⟨w, hw_ball, hw_hull⟩ := mem_closure_iff_nhds.1 hy_cl _ hmem
    rw [convexHull_eq] at hw_hull
    obtain ⟨ι, s, α, z, hα0, hα1, hz, rfl⟩ := hw_hull
    classical
    let idx : ι → ℕ := fun i ↦ if h : i ∈ s then (hz i h).choose else 0
    have hidx : ∀ i ∈ s, (T ^ idx i) x₀ = z i := fun i hi ↦ by
      simp only [idx, hi, ↓reduceDIte]
      exact (hz i hi).choose_spec
    have hw_eq : s.centerMass α z = ∑ i ∈ s, α i • (T ^ idx i) x₀ := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hα1]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hidx i hi]
    have hw_ball' : q (y - ∑ i ∈ s, α i • (T ^ idx i) x₀) < ε / 2 := hw_eq ▸ hw_ball
    let M : ℕ := s.sup idx
    let Q : E → ℝ := fun u ↦ ∑ i ∈ Finset.range M, p ((T ^ i) u)
    have hQ_nonneg : ∀ u, 0 ≤ Q u := fun u ↦ Finset.sum_nonneg fun i _ ↦ apply_nonneg p _
    have hQ_cont : Continuous Q := by
      have hcont : ∀ m : ℕ, Continuous fun u : E ↦ ∑ i ∈ Finset.range m, p ((T ^ i) u) := by
        intro m
        induction m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact continuous_const
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hp.comp (T ^ m).continuous)
      exact hcont M
    have hQ_zero : Q 0 = 0 := by simp [Q]
    have hQ_tend : Tendsto
        (fun n ↦ Q (matrixOpSeq A (fun k ↦ T ^ k) n ((T - ContinuousLinearMap.id 𝕜 E) x₀)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, hQ_zero] using (hQ_cont.tendsto 0).comp hStable.2
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hQ_tend (ε / (2 * (M + 1 : ℝ))) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    set L := matrixOpSeq A (fun k ↦ T ^ k) n
    have hLy : L y = y := matrixOpSeq_pow_eq_of_fix hA hy_fix n
    have hdecomp : L x₀ - y = L (s.sum (fun k ↦ α k • (T ^ idx k) x₀) - y) +
        (L x₀ - L (s.sum fun k ↦ α k • (T ^ idx k) x₀)) := by
      rw [map_sub, hLy]
      abel
    have hterm1 : p (L (s.sum (fun k ↦ α k • (T ^ idx k) x₀) - y)) < ε / 2 := by
      calc p (L (s.sum (fun k ↦ α k • (T ^ idx k) x₀) - y))
          ≤ q (s.sum (fun k ↦ α k • (T ^ idx k) x₀) - y) := hbound n _
        _ = q (y - s.sum fun k ↦ α k • (T ^ idx k) x₀) := by rw [← neg_sub, map_neg_eq_map]
        _ < ε / 2 := hw_ball'
    have hQ_bound : ∀ k ∈ s,
        p (L ((T ^ idx k) x₀) - L x₀) ≤ Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) * M := by
      intro k hk
      rw [matrixOpSeq_pow_sub_eq_sum A T n (idx k) x₀]
      calc p (∑ i ∈ Finset.range (idx k), (T ^ i) (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)))
          ≤ ∑ i ∈ Finset.range (idx k),
              p ((T ^ i) (L ((T - ContinuousLinearMap.id 𝕜 E) x₀))) :=
              Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
        _ ≤ ∑ _i ∈ Finset.range (idx k), Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hiM : i ∈ Finset.range M :=
                Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le (Finset.le_sup (f := idx) hk))
              exact Finset.single_le_sum
                (f := fun j ↦ p ((T ^ j) (L ((T - ContinuousLinearMap.id 𝕜 E) x₀))))
                (fun j _ ↦ apply_nonneg p _) hiM
        _ = idx k * Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ M * Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.le_sup (f := idx) hk))
                (hQ_nonneg _)
        _ = Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) * M := mul_comm _ _
    have hterm2 : p (L x₀ - L (s.sum fun k ↦ α k • (T ^ idx k) x₀)) < ε / 2 := by
      have hrew : L x₀ - L (s.sum fun k ↦ α k • (T ^ idx k) x₀) =
          ∑ k ∈ s, α k • (L x₀ - L ((T ^ idx k) x₀)) := by
        have h1 : L x₀ = ∑ k ∈ s, α k • L x₀ := by rw [← Finset.sum_smul, hα1, one_smul]
        have h2 : L (s.sum fun k ↦ α k • (T ^ idx k) x₀) =
            ∑ k ∈ s, α k • L ((T ^ idx k) x₀) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← smul_one_smul 𝕜 (α k), map_smul, smul_one_smul]
        conv_lhs =>
          rw [h1, h2, ← Finset.sum_sub_distrib]
          arg 2; ext k
          rw [← smul_sub]
      rw [hrew]
      calc p (∑ k ∈ s, α k • (L x₀ - L ((T ^ idx k) x₀)))
          ≤ ∑ k ∈ s, p (α k • (L x₀ - L ((T ^ idx k) x₀))) :=
              Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
        _ = ∑ k ∈ s, α k * p (L ((T ^ idx k) x₀) - L x₀) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [← smul_one_smul 𝕜 (α k), map_smul_eq_mul, norm_smul, norm_one, mul_one,
                Real.norm_of_nonneg (hα0 k hk), ← neg_sub (L ((T ^ idx k) x₀)), map_neg_eq_map]
        _ ≤ ∑ k ∈ s, α k * (Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) * M) :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hQ_bound k hk) (hα0 k hk)
        _ = (∑ k ∈ s, α k) * (Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) * M) :=
              (Finset.sum_mul _ _ _).symm
        _ = Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) * M := by rw [hα1, one_mul]
        _ < (ε / (2 * (M + 1 : ℝ))) * (M + 1 : ℝ) := by
              have hQn : Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) < ε / (2 * (M + 1 : ℝ)) := by
                have h := hN n hn
                rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hQ_nonneg _)] at h
              have hM_le : (M : ℝ) ≤ (M + 1 : ℝ) := le_add_of_nonneg_right zero_le_one
              calc Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) * M
                  ≤ Q (L ((T - ContinuousLinearMap.id 𝕜 E) x₀)) * (M + 1 : ℝ) :=
                      mul_le_mul_of_nonneg_left hM_le (hQ_nonneg _)
                _ < (ε / (2 * (M + 1 : ℝ))) * (M + 1 : ℝ) :=
                      mul_lt_mul_of_pos_right hQn (by positivity)
        _ = ε / 2 := by field_simp
    change p ((L x₀ - y) - 0) < ε
    rw [sub_zero, hdecomp]
    exact (map_add_le_add p _ _).trans_lt (add_halves ε ▸ add_lt_add hterm1 hterm2)
  tfae_have 4 → 1 := by
    intro hclust
    let C : Set E := convexHull ℝ (Set.range fun m : ℕ ↦ (T ^ m) x₀)
    have hcl_conv : Convex ℝ (closure C) := (convex_convexHull ℝ _).closure
    have hweak_closed : IsClosed (toWeakSpace 𝕜 E '' closure C) := by
      have h := Convex.toWeakSpace_closure 𝕜 hcl_conv
      rw [closure_closure] at h
      rw [h]
      exact isClosed_closure
    have hy_weak : toWeakSpace 𝕜 E y ∈ toWeakSpace 𝕜 E '' closure C := by
      by_contra hnot
      obtain ⟨n, hn⟩ := ((mapClusterPt_iff_frequently.1 hclust)
        (toWeakSpace 𝕜 E '' closure C)ᶜ (hweak_closed.isOpen_compl.mem_nhds hnot)).exists
      exact hn (mem_image_of_mem _ (subset_closure (matrixOpSeq_pow_mem_convexHull hA T x₀ n)))
    have hy_cl : y ∈ closure C := (toWeakSpace 𝕜 E).injective.mem_set_image.1 hy_weak
    refine ⟨?_, hy_cl⟩
    by_contra hne
    have hnot : T y ∉ ({y} : Set E) := fun h ↦ hne (mem_singleton_iff.1 h)
    obtain ⟨g, u, hgu, huy⟩ :=
      RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) (convex_singleton y)
        isClosed_singleton hnot
    have hy_lt : RCLike.re (g y) < u := hgu y (mem_singleton _)
    let ε : ℝ := RCLike.re (g (T y)) - u
    have hε : 0 < ε := sub_pos.mpr huy
    have hg_tend : Tendsto (fun n ↦ g (matrixOpSeq A (fun k ↦ T ^ k) n x₀ -
        T (matrixOpSeq A (fun k ↦ T ^ k) n x₀))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n ↦ -((T - ContinuousLinearMap.id 𝕜 E)
          (matrixOpSeq A (fun k ↦ T ^ k) n x₀))) atTop (𝓝 0) := by
        simpa only [neg_zero] using hStable.1.neg
      simpa only [Function.comp_def, map_zero, sub_apply, ContinuousLinearMap.id_apply, neg_sub]
        using (g.continuous.tendsto 0).comp hneg
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hg_tend (ε / 3) (by positivity)
    let U : Set (WeakSpace 𝕜 E) :=
      {z : WeakSpace 𝕜 E | ‖g ((toWeakSpace 𝕜 E).symm z - y)‖ < ε / 3 ∧
        ‖(g.comp T) ((toWeakSpace 𝕜 E).symm z - y)‖ < ε / 3}
    have hU_open : IsOpen U := by
      have hg1 : Continuous fun z : WeakSpace 𝕜 E ↦ g ((toWeakSpace 𝕜 E).symm z) :=
        WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip g
      have hg2 : Continuous fun z : WeakSpace 𝕜 E ↦ (g.comp T) ((toWeakSpace 𝕜 E).symm z) :=
        WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip (g.comp T)
      have h1 : Continuous fun z : WeakSpace 𝕜 E ↦ ‖g ((toWeakSpace 𝕜 E).symm z - y)‖ := by
        simp_rw [map_sub]
        exact continuous_norm.comp (hg1.sub continuous_const)
      have h2 : Continuous fun z : WeakSpace 𝕜 E ↦
          ‖(g.comp T) ((toWeakSpace 𝕜 E).symm z - y)‖ := by
        simp_rw [map_sub]
        exact continuous_norm.comp (hg2.sub continuous_const)
      exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
    have hyU : toWeakSpace 𝕜 E y ∈ U := by
      simp [U, hε]
    obtain ⟨n, hnU, hn_ge⟩ := ((mapClusterPt_iff_frequently.1 hclust U
      (hU_open.mem_nhds hyU)).and_eventually (eventually_ge_atTop n₀)).exists
    set w := matrixOpSeq A (fun k ↦ T ^ k) n x₀
    have h1 : ‖g (y - w)‖ < ε / 3 := by
      rw [← neg_sub w y, map_neg, norm_neg]
      exact hnU.1
    have h2 : ‖g (w - T w)‖ < ε / 3 := by
      have h := hn₀ n hn_ge
      rwa [dist_zero_right] at h
    have h3 : ‖g (T w - T y)‖ < ε / 3 := by
      rw [← map_sub T w y]
      exact hnU.2
    have hsum_norm : ‖g (T y - y)‖ < ε := by
      have hid : T y - y = -(y - w) - (w - T w) - (T w - T y) := by abel
      rw [hid, map_sub, map_sub, map_neg]
      calc ‖-g (y - w) - g (w - T w) - g (T w - T y)‖
          ≤ ‖-g (y - w) - g (w - T w)‖ + ‖g (T w - T y)‖ := norm_sub_le _ _
        _ ≤ ‖-g (y - w)‖ + ‖g (w - T w)‖ + ‖g (T w - T y)‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖g (y - w)‖ + ‖g (w - T w)‖ + ‖g (T w - T y)‖ := by rw [norm_neg]
        _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
        _ = ε := by ring
    have hre_le : RCLike.re (g (T y)) - RCLike.re (g y) ≤ ‖g (T y - y)‖ := by
      rw [← map_sub RCLike.re (g (T y)) (g y), ← map_sub g (T y) y]
      exact RCLike.re_le_norm (g (T y - y))
    linarith [hy_lt, hsum_norm, hre_le]
  tfae_finish

private noncomputable def limitCLM_of_tendsto [LocallyConvexSpace ℝ E] [T2Space E]
    (F : ℕ → E →L[𝕜] E)
    (hBound : ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ n x, p (F n x) ≤ q x)
    (hlim : ∀ x : E, ∃ y : E, Tendsto (fun n ↦ F n x) atTop (𝓝 y)) :
    E →L[𝕜] E :=
  let P_fun : E → E := fun x ↦ (hlim x).choose
  let hP_lim : ∀ x : E, Tendsto (fun n ↦ F n x) atTop (𝓝 (P_fun x)) :=
    fun x ↦ (hlim x).choose_spec
  let P_lin : E →ₗ[𝕜] E :=
    { toFun := P_fun
      map_add' x z := tendsto_nhds_unique (hP_lim (x + z))
        (by simpa only [map_add] using (hP_lim x).add (hP_lim z))
      map_smul' c x := tendsto_nhds_unique (hP_lim (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hP_lim x).const_smul c) }
  { toLinearMap := P_lin
    cont := by
      have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local
      have hws : WithSeminorms (fun p : {p : Seminorm 𝕜 E // Continuous p} ↦ p.1) :=
        PolynormableSpace.withSeminorms 𝕜 E
      refine hws.continuous_of_continuous_comp P_lin fun ⟨p, hp⟩ ↦ ?_
      obtain ⟨q, hq, hbound⟩ := hBound p hp
      refine Seminorm.continuous_of_continuousAt_zero ?_
      rw [Metric.continuousAt_iff']
      intro ε hε
      have h0_mem : {x : E | q x < ε} ∈ 𝓝 (0 : E) := by
        have h : (Set.Iio ε : Set ℝ) ∈ 𝓝 (q 0) := by
          rw [map_zero]
          exact Iio_mem_nhds hε
        exact hq.continuousAt.preimage_mem_nhds h
      filter_upwards [h0_mem] with x hx
      change dist (p (P_lin x)) (p (P_lin 0)) < ε
      rw [map_zero P_lin, map_zero p, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
      have hp_tend : Tendsto (fun n ↦ p (F n x)) atTop (𝓝 (p (P_lin x))) :=
        (hp.tendsto (P_lin x)).comp (hP_lim x)
      have hle : p (P_lin x) ≤ q x :=
        le_of_tendsto hp_tend (Eventually.of_forall fun n ↦ hbound n x)
      exact hle.trans_lt hx }

private lemma t2Space_weakSpace [LocallyConvexSpace ℝ E] [T2Space E] : T2Space (WeakSpace 𝕜 E) := by
  refine T2Space.of_injective_continuous
    (f := fun (z : WeakSpace 𝕜 E) (g : StrongDual 𝕜 E) ↦ (topDualPairing 𝕜 E).flip z g)
    (fun z₁ z₂ h ↦ ?_)
    (continuous_pi fun g ↦ WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip g)
  by_contra hne
  have hne' : (toWeakSpace 𝕜 E).symm z₁ ≠ (toWeakSpace 𝕜 E).symm z₂ :=
    fun heq ↦ hne ((toWeakSpace 𝕜 E).symm.injective heq)
  have hnot : (toWeakSpace 𝕜 E).symm z₁ ∉ ({(toWeakSpace 𝕜 E).symm z₂} : Set E) :=
    fun hmem ↦ hne' (mem_singleton_iff.1 hmem)
  obtain ⟨g, u, hgu, huy⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    (convex_singleton ((toWeakSpace 𝕜 E).symm z₂)) isClosed_singleton hnot
  have h1 : g ((toWeakSpace 𝕜 E).symm z₁) = g ((toWeakSpace 𝕜 E).symm z₂) := congrFun h g
  have h2 : RCLike.re (g ((toWeakSpace 𝕜 E).symm z₂)) < u := hgu _ (mem_singleton _)
  have hre := congrArg RCLike.re h1
  linarith [h2, huy, hre]

private lemma isOpMatrixBounded_isVonNBounded_range [LocallyConvexSpace ℝ E]
    {A : ℕ → ℕ → 𝕜} {T : E →L[𝕜] E} (hT : IsOpMatrixBounded A T) (x : E) :
    Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ matrixOpSeq A (fun k ↦ T ^ k) n x) := by
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local
  rw [(PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bddAbove]
  rintro ⟨p, hp⟩
  obtain ⟨q, _, hbound⟩ := (isOpMatrixBounded_iff A T).1 hT p hp
  exact ⟨q x, Set.forall_mem_image.2 (Set.forall_mem_range.2 fun n ↦ hbound n x)⟩

/-- Weak relative-compactness characterization of `A`-ergodicity for `A`-bounded operators
(`AE coro`). -/
theorem isOpMatrixErgodic_iff_relCompact_range [LocallyConvexSpace ℝ E] [T2Space E]
    {A : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A) {T : E →L[𝕜] E}
    (hT : IsOpMatrixBounded A T) (hStable : ∀ x : E, IsMatrixStable A T x) :
    IsOpMatrixErgodic A T ↔
      ∀ x : E, IsCompact (closure (toWeakSpace 𝕜 E ''
        Set.range fun n : ℕ ↦ matrixOpSeq A (fun k ↦ T ^ k) n x)) := by
  have : T2Space (WeakSpace 𝕜 E) := t2Space_weakSpace (𝕜 := 𝕜) (E := E)
  constructor
  · rintro ⟨P, hP⟩ x
    let u : ℕ → WeakSpace 𝕜 E := fun n ↦ toWeakSpace 𝕜 E (matrixOpSeq A (fun k ↦ T ^ k) n x)
    have hu : Tendsto u atTop (𝓝 (toWeakSpace 𝕜 E (P x))) :=
      ((toWeakSpaceCLM 𝕜 E).continuous.tendsto (P x)).comp (hP x)
    have hK : IsCompact (insert (toWeakSpace 𝕜 E (P x)) (Set.range u)) :=
      hu.isCompact_insert_range
    rw [← Set.range_comp]
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) hK.isClosed)
  · intro hcmp
    have hlim : ∀ x : E, ∃ y : E,
        Tendsto (fun n ↦ matrixOpSeq A (fun k ↦ T ^ k) n x) atTop (𝓝 y) := by
      intro x
      let u : ℕ → WeakSpace 𝕜 E := fun n ↦ toWeakSpace 𝕜 E (matrixOpSeq A (fun k ↦ T ^ k) n x)
      obtain ⟨z, _, hclust⟩ := (hcmp x).exists_clusterPt (f := Filter.map u atTop)
        (tendsto_principal.2 (Eventually.of_forall fun n ↦
          subset_closure (mem_image_of_mem _ ⟨n, rfl⟩)))
      have hclust' : MapClusterPt (toWeakSpace 𝕜 E ((toWeakSpace 𝕜 E).symm z)) atTop
          (fun n ↦ toWeakSpace 𝕜 E (matrixOpSeq A (fun k ↦ T ^ k) n x)) := by
        rw [LinearEquiv.apply_symm_apply]
        exact hclust
      refine ⟨(toWeakSpace 𝕜 E).symm z, ?_⟩
      exact ((eberlein_tfae hA hT (hStable x) ((toWeakSpace 𝕜 E).symm z)).out 4 2).1 hclust'
    let F : ℕ → E →L[𝕜] E := fun n ↦ matrixOpSeq A (fun k ↦ T ^ k) n
    let P : E →L[𝕜] E := limitCLM_of_tendsto F ((isOpMatrixBounded_iff A T).1 hT) hlim
    exact (isOpMatrixErgodic_iff A T).2 ⟨P, fun x ↦ (hlim x).choose_spec⟩

/-- Weak relative-compactness characterization of `A`-ergodicity on barrelled spaces
(`barrelled AE`). -/
theorem isOpMatrixErgodic_iff_relCompact_range_of_barrelled [LocallyConvexSpace ℝ E] [T2Space E]
    [BarrelledSpace 𝕜 E] {A : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A) {T : E →L[𝕜] E}
    (hStable : ∀ x : E, IsMatrixStable A T x) :
    IsOpMatrixErgodic A T ↔
      ∀ x : E, IsCompact (closure (toWeakSpace 𝕜 E ''
        Set.range fun n : ℕ ↦ matrixOpSeq A (fun k ↦ T ^ k) n x)) := by
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  refine ⟨fun hErg ↦ (isOpMatrixErgodic_iff_relCompact_range hA
    ((isOpMatrixErgodic_iff A T).1 hErg).isMatrixBounded hStable).1 hErg, fun hcmp ↦ ?_⟩
  have hBdd : IsOpMatrixBounded A T := by
    rw [isOpMatrixBounded_iff, isMatrixBounded_iff_equicontinuous]
    refine (PolynormableSpace.banach_steinhaus (𝓕 := fun n ↦ matrixOpSeq A (fun k ↦ T ^ k) n)
      fun x ↦ ?_).equicontinuous
    have hweak_bdd : Bornology.IsVonNBounded 𝕜 (toWeakSpace 𝕜 E ''
        Set.range fun n : ℕ ↦ matrixOpSeq A (fun k ↦ T ^ k) n x) :=
      (hcmp x).isVonNBounded 𝕜 |>.subset subset_closure
    exact (@Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace
      𝕜 E _ _ _ _ _ _ _ _ _ _).mpr hweak_bdd
  exact (isOpMatrixErgodic_iff_relCompact_range hA hBdd hStable).2 hcmp

end EberleinTheorem

section DifferenceMatrixAndReflexive

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The backward-difference lower-triangular matrix `Δ` with `Δ_{n, n} = 1`, `Δ_{n+1, n} = -1`,
and `0` elsewhere. -/
def diffMatrix (n k : ℕ) : 𝕜 := if k = n then 1 else if n = k + 1 then -1 else 0

/-- Definitional unfolding of `diffMatrix`. -/
theorem diffMatrix_def (n k : ℕ) :
    (diffMatrix n k : 𝕜) = if k = n then 1 else if n = k + 1 then -1 else 0 := rfl

/-- Evaluation of `diffMatrix`. -/
@[simp] theorem diffMatrix_apply (n k : ℕ) :
    (diffMatrix n k : 𝕜) = if k = n then 1 else if n = k + 1 then -1 else 0 := rfl

/-- `diffMatrix` is a triangle matrix (lower triangular with nonzero diagonal entries). -/
theorem isTriangleMatrix_diffMatrix : SequenceSpace.IsTriangleMatrix (diffMatrix : ℕ → ℕ → 𝕜) :=
  (SequenceSpace.isTriangleMatrix_def _).2
    ⟨(SequenceSpace.isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by
      have h1 : k ≠ n := hnk.ne'
      have h2 : n ≠ k + 1 := by omega
      simp [h1, h2], fun n ↦ by simp⟩

/-- `diffMatrix` is lower triangular. -/
theorem isLowerTriangularMatrix_diffMatrix :
    SequenceSpace.IsLowerTriangularMatrix (diffMatrix : ℕ → ℕ → 𝕜) :=
  ((SequenceSpace.isTriangleMatrix_def _).1 (isTriangleMatrix_diffMatrix (𝕜 := 𝕜))).1

section DifferenceIdentities

variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- At index `0`, `Δ 𝒯` evaluates to `T 0`. -/
@[simp] theorem matrixOpSeq_diffMatrix_zero (T : ℕ → E →L[𝕜] E) :
    matrixOpSeq (diffMatrix : ℕ → ℕ → 𝕜) T 0 = T 0 := by
  ext x; simp [matrixOpSeq_apply]

/-- At successor indices `n + 1`, `Δ 𝒯` evaluates to the forward difference `T (n + 1) - T n`. -/
@[simp] theorem matrixOpSeq_diffMatrix_succ (T : ℕ → E →L[𝕜] E) (n : ℕ) :
    matrixOpSeq (diffMatrix : ℕ → ℕ → 𝕜) T (n + 1) = T (n + 1) - T n := by
  ext x
  rw [matrixOpSeq_apply, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range n, (diffMatrix (n + 1) i : 𝕜) • T i x = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hin : i < n := Finset.mem_range.1 hi
      rw [diffMatrix_apply, ite_eq_right (by omega), ite_eq_right (by omega), zero_smul]
  rw [hzero, zero_add]
  have hd1 : (diffMatrix (n + 1) (n + 1) : 𝕜) = 1 := by simp
  have hd2 : (diffMatrix (n + 1) n : 𝕜) = -1 := by simp
  rw [hd1, hd2, one_smul, neg_one_smul]
  change -T n x + T (n + 1) x = T (n + 1) x - T n x
  abel

/-- For lower triangular `A`, `((Δ A) 𝒯)_{n+1} x = (A 𝒯)_{n+1} x - (A 𝒯)_n x` (`Deltas`). -/
theorem matrixOpSeq_diffMatrix_mul_succ {A : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsLowerTriangularMatrix A) (T : ℕ → E →L[𝕜] E) (n : ℕ) (x : E) :
    matrixOpSeq (SequenceSpace.triMatrixMul diffMatrix A) T (n + 1) x =
      matrixOpSeq A T (n + 1) x - matrixOpSeq A T n x := by
  rw [← matrixOpSeq_triMatrixMul diffMatrix hA T (n + 1), matrixOpSeq_diffMatrix_succ]
  rfl

/-- `T` is `(Δ A)`-null iff `(A T)_{n+1} x - (A T)_n x → 0` for all `x` (`Deltas`). -/
theorem isOpMatrixNull_diffMatrix_mul_iff {A : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsLowerTriangularMatrix A) (T : E →L[𝕜] E) :
    IsOpMatrixNull (SequenceSpace.triMatrixMul diffMatrix A) T ↔
      ∀ x : E, Tendsto (fun n ↦ matrixOpSeq A (fun k ↦ T ^ k) (n + 1) x -
        matrixOpSeq A (fun k ↦ T ^ k) n x) atTop (𝓝 0) := by
  rw [isOpMatrixNull_iff, isMatrixNull_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_congr' (Eventually.of_forall fun n ↦ ?_)
  exact matrixOpSeq_diffMatrix_mul_succ hA (fun k ↦ T ^ k) n x

/-- Telescoping identity `T ((A Δ) T)_n x - A_{n,0} x = (T - Id)((A T)_n x)` (`Deltas2`). -/
theorem matrixOpSeq_mul_diffMatrix_pow {A : ℕ → ℕ → 𝕜}
    (_hA : SequenceSpace.IsLowerTriangularMatrix A) (T : E →L[𝕜] E) (n : ℕ) (x : E) :
    T (matrixOpSeq (SequenceSpace.triMatrixMul A diffMatrix) (fun k ↦ T ^ k) n x) -
        A n 0 • x =
      (T - ContinuousLinearMap.id 𝕜 E) (matrixOpSeq A (fun k ↦ T ^ k) n x) := by
  rw [← matrixOpSeq_triMatrixMul A (isLowerTriangularMatrix_diffMatrix (𝕜 := 𝕜))
    (fun k ↦ T ^ k) n, matrixOpSeq_apply, map_sum]
  simp_rw [map_smul]
  rw [Finset.sum_range_succ', matrixOpSeq_diffMatrix_zero]
  have htail : ∑ k ∈ Finset.range n,
      A n (k + 1) • T (matrixOpSeq (diffMatrix : ℕ → ℕ → 𝕜) (fun j ↦ T ^ j) (k + 1) x) =
      ∑ k ∈ Finset.range n,
        A n (k + 1) • (T - ContinuousLinearMap.id 𝕜 E) ((T ^ (k + 1)) x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [matrixOpSeq_diffMatrix_succ]
    have hpow : (T ^ (k + 1)) x = T ((T ^ k) x) := by
      rw [pow_succ', mul_apply_eq_comp]
    change A n (k + 1) • T ((T ^ (k + 1)) x - (T ^ k) x) =
      A n (k + 1) • (T ((T ^ (k + 1)) x) - (T ^ (k + 1)) x)
    rw [map_sub, ← hpow]
  rw [htail]
  have h0 : A n 0 • T ((T ^ 0) x) =
      A n 0 • (T - ContinuousLinearMap.id 𝕜 E) ((T ^ 0) x) + A n 0 • x := by
    simp [smul_sub]
  rw [h0, ← add_assoc, add_sub_cancel_right, ← Finset.sum_range_succ'
    (fun i ↦ A n i • (T - ContinuousLinearMap.id 𝕜 E) ((T ^ i) x)) n]
  rw [matrixOpSeq_apply, map_sum]
  simp_rw [map_smul]

end DifferenceIdentities

section DifferenceStability

variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- If `A_{n,0} → 0` and `T` is `(A Δ)`-null, then `IsMatrixStable A T x` holds for all `x`
(`Deltas2`). -/
theorem isMatrixStable_of_isOpMatrixNull_mul_diffMatrix {A : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsLowerTriangularMatrix A)
    (hCol0 : Tendsto (fun n ↦ A n 0) atTop (𝓝 0)) {T : E →L[𝕜] E}
    (hNull : IsOpMatrixNull (SequenceSpace.triMatrixMul A diffMatrix) T) (x : E) :
    IsMatrixStable A T x := by
  have h1 : Tendsto (fun n ↦ (T - ContinuousLinearMap.id 𝕜 E)
      (matrixOpSeq A (fun k ↦ T ^ k) n x)) atTop (𝓝 0) := by
    have hT0 : Tendsto (fun n ↦ T (matrixOpSeq (SequenceSpace.triMatrixMul A diffMatrix)
        (fun k ↦ T ^ k) n x)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (T.continuous.tendsto 0).comp
        ((isMatrixNull_iff _ _).1 ((isOpMatrixNull_iff _ _).1 hNull) x)
    have hcol : Tendsto (fun n ↦ A n 0 • x) atTop (𝓝 0) := by
      simpa only [zero_smul] using hCol0.smul_const x
    have hsub := hT0.sub hcol
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ matrixOpSeq_mul_diffMatrix_pow hA T n x
  refine (isMatrixStable_iff A T x).2 ⟨h1, h1.congr fun n ↦ ?_⟩
  exact matrixOpSeq_comm_sub_id_apply A T n x

end DifferenceStability

/-- Alternating repeated-average probability matrix from Section 4:
row `2m` and row `2m + 1` equal `(m + 1)⁻¹` on even columns `k ≤ n` and `0` elsewhere. -/
noncomputable def alternatingRepeatMatrix (n k : ℕ) : 𝕜 :=
  if k ≤ n ∧ Even k then (((n / 2 + 1 : ℕ) : 𝕜)⁻¹) else 0

/-- `alternatingRepeatMatrix` is a probability matrix. -/
theorem isProbabilityMatrix_alternatingRepeatMatrix :
    IsProbabilityMatrix (alternatingRepeatMatrix : ℕ → ℕ → 𝕜) where
  lowerTriangular := (SequenceSpace.isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by
    simp [alternatingRepeatMatrix, not_le.2 hnk]
  nonneg_real n k := by
    by_cases h : k ≤ n ∧ Even k
    · have hinv : (((n / 2 + 1 : ℕ) : 𝕜)⁻¹) = ((((n / 2 + 1 : ℕ) : ℝ)⁻¹ : ℝ) : 𝕜) := by simp
      rw [alternatingRepeatMatrix, ite_eq_left h, hinv, RCLike.ofReal_re, RCLike.ofReal_im]
      exact ⟨by positivity, rfl⟩
    · simp [alternatingRepeatMatrix, h]
  row_sum_one n := by
    have hfilter : ∑ k ∈ Finset.range (n + 1), (alternatingRepeatMatrix n k : 𝕜) =
        ∑ _k ∈ (Finset.range (n + 1)).filter Even, (((n / 2 + 1 : ℕ) : 𝕜)⁻¹) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      by_cases hev : Even k <;> simp [alternatingRepeatMatrix, hkn, hev]
    have hcard : ((Finset.range (n + 1)).filter Even).card = n / 2 + 1 := by
      clear hfilter
      induction n with
      | zero => simp [Finset.filter_singleton]
      | succ m ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hm : Even (m + 1)
        · obtain ⟨r, hr⟩ := hm
          have hm' : Even (m + 1) := ⟨r, hr⟩
          have hm_div : (m + 1) / 2 = m / 2 + 1 := by omega
          rw [ite_eq_left hm', Finset.card_insert_of_notMem (by simp), ih, hm_div]
        · rw [Nat.not_even_iff_odd] at hm
          obtain ⟨r, hr⟩ := hm
          have hnot : ¬ Even (m + 1) := Nat.not_even_iff_odd.2 ⟨r, hr⟩
          have hm_div : (m + 1) / 2 = m / 2 := by omega
          rw [ite_eq_right hnot, ih, hm_div]
    rw [hfilter, Finset.sum_const, hcard, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (n / 2))

/-- For `T = -Id` and `A = alternatingRepeatMatrix`, `(A T)_n x = x` for every `n` and `x`. -/
theorem matrixOpSeq_alternatingRepeatMatrix_neg_id {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    (n : ℕ) (x : E) :
    matrixOpSeq (alternatingRepeatMatrix : ℕ → ℕ → 𝕜)
      (fun k ↦ (-ContinuousLinearMap.id 𝕜 E) ^ k) n x = x := by
  rw [matrixOpSeq_apply]
  have hpow : ∀ k, Even k → ((-ContinuousLinearMap.id 𝕜 E) ^ k) x = x := fun k ⟨r, hr⟩ ↦ by
    subst hr
    rw [← two_mul, pow_mul]
    have h2 : (-ContinuousLinearMap.id 𝕜 E) ^ 2 = 1 := by
      ext y; simp [sq]
    rw [h2, one_pow]; rfl
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (alternatingRepeatMatrix n k : 𝕜) • ((-ContinuousLinearMap.id 𝕜 E) ^ k) x =
      (∑ k ∈ Finset.range (n + 1), (alternatingRepeatMatrix n k : 𝕜)) • x := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    by_cases hev : Even k
    · rw [hpow k hev]
    · simp [alternatingRepeatMatrix, hkn, hev]
  rw [hsum, (isProbabilityMatrix_alternatingRepeatMatrix (𝕜 := 𝕜)).row_sum_one n, one_smul]

/-- For `T = -Id` and `A = alternatingRepeatMatrix`, `T` is `(Δ A)`-null yet fails
`IsMatrixStable A T x` for every `x ≠ 0` (Section 4 counterexample). -/
theorem not_isMatrixStable_neg_id_alternatingRepeatMatrix {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [T2Space E] :
    IsOpMatrixNull (SequenceSpace.triMatrixMul diffMatrix
      (alternatingRepeatMatrix : ℕ → ℕ → 𝕜)) (-ContinuousLinearMap.id 𝕜 E) ∧
      ∀ x : E, x ≠ 0 → ¬ IsMatrixStable (alternatingRepeatMatrix : ℕ → ℕ → 𝕜)
        (-ContinuousLinearMap.id 𝕜 E) x := by
  refine ⟨(isOpMatrixNull_diffMatrix_mul_iff
    (isProbabilityMatrix_alternatingRepeatMatrix (𝕜 := 𝕜)).lowerTriangular _).2 fun x ↦ ?_,
    fun x hx hSt ↦ ?_⟩
  · simp_rw [matrixOpSeq_alternatingRepeatMatrix_neg_id, sub_self, tendsto_const_nhds_iff]
  · have hconst : (fun n ↦ (-ContinuousLinearMap.id 𝕜 E - ContinuousLinearMap.id 𝕜 E)
        (matrixOpSeq (alternatingRepeatMatrix : ℕ → ℕ → 𝕜)
          (fun k ↦ (-ContinuousLinearMap.id 𝕜 E) ^ k) n x)) =
        fun _ ↦ (-2 : 𝕜) • x := by
      ext n
      rw [matrixOpSeq_alternatingRepeatMatrix_neg_id]
      change -x - x = (-2 : 𝕜) • x
      rw [sub_eq_add_neg, show (-2 : 𝕜) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul,
        neg_add]
    have h0 := hSt.1
    rw [hconst, tendsto_const_nhds_iff] at h0
    have h2 : (-2 : 𝕜) ≠ 0 := by norm_num
    exact hx ((smul_eq_zero_iff_right h2).1 h0)

section ErgodicConsequences

variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

private lemma isOpMatrixNull_diffMatrix_mul_of_ergodic
    {A : ℕ → ℕ → 𝕜} (hA : SequenceSpace.IsLowerTriangularMatrix A)
    {T : E →L[𝕜] E} (hErg : IsOpMatrixErgodic A T) :
    IsOpMatrixNull (SequenceSpace.triMatrixMul diffMatrix A) T := by
  obtain ⟨P, hP⟩ := (isOpMatrixErgodic_iff A T).1 hErg
  refine (isOpMatrixNull_diffMatrix_mul_iff hA T).2 fun x ↦ ?_
  have hshift : Tendsto (fun n ↦ matrixOpSeq A (fun k ↦ T ^ k) (n + 1) x) atTop (𝓝 (P x)) :=
    (tendsto_add_atTop_iff_nat 1).2 (hP x)
  simpa only [sub_self] using hshift.sub (hP x)

private lemma isVonNBounded_closure_of_nhds_local {s : Set E} (hs : Bornology.IsVonNBounded 𝕜 s) :
    Bornology.IsVonNBounded 𝕜 (closure s) := by
  intro V hV
  obtain ⟨W, hW₁, hW₂, hW₃⟩ := exists_mem_nhds_isClosed_subset hV
  filter_upwards [hs hW₁, Bornology.eventually_ne_cobounded (0 : 𝕜)] with c hc hc0
  exact (closure_minimal hc (isClosedMap_smul_of_ne_zero hc0 W hW₂)).trans (smul_set_mono hW₃)

variable [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E]

/-- **Theorem `coro Aergodic`**: on a barrelled space with `A_{n,0} → 0`, `(1) ⇒ (2) ⇒ (3)`,
and `(1) ⇔ (2)` whenever `(Δ A, A Δ)` satisfies `(*2C)`. -/
theorem opMatrixErgodic_implications [T2Space E] [BarrelledSpace 𝕜 E]
    {A : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A)
    (hCol0 : Tendsto (fun n ↦ A n 0) atTop (𝓝 0)) (T : E →L[𝕜] E) :
    ((IsOpMatrixBounded A T ∧
        IsOpMatrixNull (SequenceSpace.triMatrixMul A diffMatrix) T ∧
        ∀ x : E, IsCompact (closure (toWeakSpace 𝕜 E ''
          Set.range fun n : ℕ ↦ matrixOpSeq A (fun k ↦ T ^ k) n x))) →
      IsOpMatrixErgodic A T) ∧
    (IsOpMatrixErgodic A T →
      IsOpMatrixBounded A T ∧
        IsOpMatrixNull (SequenceSpace.triMatrixMul diffMatrix A) T) ∧
    (PairProp2C (SequenceSpace.triMatrixMul diffMatrix A)
        (SequenceSpace.triMatrixMul A diffMatrix) →
      ((IsOpMatrixBounded A T ∧
        IsOpMatrixNull (SequenceSpace.triMatrixMul A diffMatrix) T ∧
        ∀ x : E, IsCompact (closure (toWeakSpace 𝕜 E ''
          Set.range fun n : ℕ ↦ matrixOpSeq A (fun k ↦ T ^ k) n x))) ↔
      IsOpMatrixErgodic A T)) := by
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local
  have h12 : (IsOpMatrixBounded A T ∧
      IsOpMatrixNull (SequenceSpace.triMatrixMul A diffMatrix) T ∧
      ∀ x : E, IsCompact (closure (toWeakSpace 𝕜 E ''
        Set.range fun n : ℕ ↦ matrixOpSeq A (fun k ↦ T ^ k) n x))) →
      IsOpMatrixErgodic A T := by
    rintro ⟨hBdd, hNull, hcmp⟩
    exact (isOpMatrixErgodic_iff_relCompact_range hA hBdd
      (isMatrixStable_of_isOpMatrixNull_mul_diffMatrix hA.lowerTriangular hCol0 hNull)).2 hcmp
  have h23 : IsOpMatrixErgodic A T →
      IsOpMatrixBounded A T ∧ IsOpMatrixNull (SequenceSpace.triMatrixMul diffMatrix A) T :=
    fun hErg ↦ ⟨((isOpMatrixErgodic_iff A T).1 hErg).isMatrixBounded,
      isOpMatrixNull_diffMatrix_mul_of_ergodic hA.lowerTriangular hErg⟩
  refine ⟨h12, h23, fun hPair ↦ ⟨h12, fun hErg ↦ ?_⟩⟩
  obtain ⟨hBdd, hDiffA⟩ := h23 hErg
  have hADiff : IsOpMatrixNull (SequenceSpace.triMatrixMul A diffMatrix) T :=
    schubert_op_null_of_null (hA.lowerTriangular.triMatrixMul diffMatrix) hPair hDiffA
  have hcmp := (isOpMatrixErgodic_iff_relCompact_range hA hBdd
    (isMatrixStable_of_isOpMatrixNull_mul_diffMatrix hA.lowerTriangular hCol0 hADiff)).1 hErg
  exact ⟨hBdd, hADiff, hcmp⟩

/-- **Theorem `pini roma`**: on a reflexive locally convex space, if `A` is a probability matrix
with `A_{n,0} → 0` and `(Δ A, A Δ)` satisfies `(*2C)`, then `T` is `A`-ergodic iff `T` is
`A`-bounded and `(A Δ)`-null. -/
theorem isOpMatrixErgodic_iff_of_reflexive [T2Space E] [ReflexiveSpace 𝕜 E]
    {A : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A)
    (hCol0 : Tendsto (fun n ↦ A n 0) atTop (𝓝 0))
    (hPair : PairProp2C (SequenceSpace.triMatrixMul diffMatrix A)
      (SequenceSpace.triMatrixMul A diffMatrix)) (T : E →L[𝕜] E) :
    IsOpMatrixErgodic A T ↔
      IsOpMatrixBounded A T ∧ IsOpMatrixNull (SequenceSpace.triMatrixMul A diffMatrix) T := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  have : BarrelledSpace 𝕜 E := ReflexiveSpace.barrelledSpace
  have hiff := (opMatrixErgodic_implications hA hCol0 T).2.2 hPair
  rw [← hiff]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun x ↦ ?_⟩⟩
  exact SemiReflexiveSpace.isCompact_closure_toWeakSpace
    (isOpMatrixBounded_isVonNBounded_range h1 x)

/-- **Theorem `suppe`**: on a reflexive locally convex space, if `A, B` are probability matrices
with `B_{n,0} → 0`, `(A, B)` satisfies `(*C)`, and `(Δ A, B Δ)` satisfies `(*2C)`, then every
`A`-ergodic operator is `B`-ergodic. -/
theorem IsOpMatrixErgodic.of_pairProp [T2Space E] [ReflexiveSpace 𝕜 E]
    {A B : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A) (hB : IsProbabilityMatrix B)
    (hCol0 : Tendsto (fun n ↦ B n 0) atTop (𝓝 0)) (hAB : PairPropC A B)
    (hDiff : PairProp2C (SequenceSpace.triMatrixMul diffMatrix A)
      (SequenceSpace.triMatrixMul B diffMatrix))
    {T : E →L[𝕜] E} (hT : IsOpMatrixErgodic A T) :
    IsOpMatrixErgodic B T := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  have : BarrelledSpace 𝕜 E := ReflexiveSpace.barrelledSpace
  have hABdd : IsOpMatrixBounded A T := ((isOpMatrixErgodic_iff A T).1 hT).isMatrixBounded
  have hDiffA : IsOpMatrixNull (SequenceSpace.triMatrixMul diffMatrix A) T :=
    isOpMatrixNull_diffMatrix_mul_of_ergodic hA.lowerTriangular hT
  have hBBdd : IsOpMatrixBounded B T := schubert_op_bounded hA.lowerTriangular hAB hABdd
  have hBDiff : IsOpMatrixNull (SequenceSpace.triMatrixMul B diffMatrix) T :=
    schubert_op_null_of_null (hA.lowerTriangular.triMatrixMul diffMatrix) hDiff hDiffA
  have hSt := isMatrixStable_of_isOpMatrixNull_mul_diffMatrix hB.lowerTriangular hCol0 hBDiff
  exact (isOpMatrixErgodic_iff_relCompact_range hB hBBdd hSt).2 fun x ↦
    SemiReflexiveSpace.isCompact_closure_toWeakSpace
      (isOpMatrixBounded_isVonNBounded_range hBBdd x)

/-- Semi-reflexive version of Theorem `reflexive A Bergodic`: if `A, B` are probability matrices
with `B_{n,0} → 0`, `(A, B)` satisfies `(*C)`, and `(A, B Δ)` satisfies `(*3C)`, then every
`A`-bounded operator on a semi-reflexive space is `B`-ergodic. -/
theorem isOpMatrixErgodic_of_isOpMatrixBounded_of_semiReflexive [T2Space E]
    [SemiReflexiveSpace 𝕜 E] {A B : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A)
    (hB : IsProbabilityMatrix B) (hCol0 : Tendsto (fun n ↦ B n 0) atTop (𝓝 0))
    (hAB : PairPropC A B) (hDiff : PairProp3C A (SequenceSpace.triMatrixMul B diffMatrix))
    {T : E →L[𝕜] E} (hT : IsOpMatrixBounded A T) :
    IsOpMatrixErgodic B T := by
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local
  have hBBdd : IsOpMatrixBounded B T := schubert_op_bounded hA.lowerTriangular hAB hT
  have hBDiff : IsOpMatrixNull (SequenceSpace.triMatrixMul B diffMatrix) T :=
    schubert_op_null_of_bounded hA.lowerTriangular hDiff hT
  have hSt := isMatrixStable_of_isOpMatrixNull_mul_diffMatrix hB.lowerTriangular hCol0 hBDiff
  exact (isOpMatrixErgodic_iff_relCompact_range hB hBBdd hSt).2 fun x ↦
    SemiReflexiveSpace.isCompact_closure_toWeakSpace
      (isOpMatrixBounded_isVonNBounded_range hBBdd x)

/-- **Theorem `reflexive A Bergodic`**: if `A, B` are probability matrices with `B_{n,0} → 0`,
`(A, B)` satisfies `(*C)`, and `(A, B Δ)` satisfies `(*3C)`, then every `A`-bounded operator
on a reflexive space is `B`-ergodic. -/
theorem isOpMatrixErgodic_of_isOpMatrixBounded_of_reflexive [T2Space E] [ReflexiveSpace 𝕜 E]
    {A B : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A) (hB : IsProbabilityMatrix B)
    (hCol0 : Tendsto (fun n ↦ B n 0) atTop (𝓝 0)) (hAB : PairPropC A B)
    (hDiff : PairProp3C A (SequenceSpace.triMatrixMul B diffMatrix))
    {T : E →L[𝕜] E} (hT : IsOpMatrixBounded A T) :
    IsOpMatrixErgodic B T :=
  isOpMatrixErgodic_of_isOpMatrixBounded_of_semiReflexive hA hB hCol0 hAB hDiff hT

/-- **Lemma `albeniz`**: if `(A, B)` satisfies `(*2C)`, then `IsMatrixStable A T x` for all `x`
implies `IsMatrixStable B T x` for all `x`. -/
theorem IsMatrixStable.of_pairProp2C {A B : ℕ → ℕ → 𝕜}
    (hA : SequenceSpace.IsLowerTriangularMatrix A) (hAB : PairProp2C A B)
    {T : E →L[𝕜] E} (hStable : ∀ x : E, IsMatrixStable A T x) (x : E) :
    IsMatrixStable B T x := by
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local
  let S : ℕ → E →L[𝕜] E := fun n ↦ (T - ContinuousLinearMap.id 𝕜 E).comp (T ^ n)
  have hS_eq : ∀ (M : ℕ → ℕ → 𝕜) (n : ℕ) (z : E),
      matrixOpSeq M S n z = (T - ContinuousLinearMap.id 𝕜 E)
        (matrixOpSeq M (fun k ↦ T ^ k) n z) := fun M n z ↦ by
    rw [matrixOpSeq_apply, matrixOpSeq_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]; rfl
  have hANull : IsMatrixNull A S := fun z ↦
    (hStable z).1.congr fun n ↦ (hS_eq A n z).symm
  have hBNull : IsMatrixNull B S := schubert_null_of_null hA hAB hANull
  have h1 : Tendsto (fun n ↦ (T - ContinuousLinearMap.id 𝕜 E)
      (matrixOpSeq B (fun k ↦ T ^ k) n x)) atTop (𝓝 0) :=
    (hBNull x).congr fun n ↦ hS_eq B n x
  exact (isMatrixStable_iff B T x).2 ⟨h1, h1.congr fun n ↦ matrixOpSeq_comm_sub_id_apply B T n x⟩

/-- Semi-reflexive version of Theorem `encina`: if `A, B` are probability matrices with `(A, B)`
satisfying `(*2C)`, then every `A`-bounded operator satisfying `IsMatrixStable A T x` for all `x`
is `B`-ergodic. -/
theorem isOpMatrixErgodic_of_isMatrixStable_of_semiReflexive [T2Space E]
    [SemiReflexiveSpace 𝕜 E] {A B : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A)
    (hB : IsProbabilityMatrix B) (hAB : PairProp2C A B) {T : E →L[𝕜] E}
    (hT : IsOpMatrixBounded A T) (hStable : ∀ x : E, IsMatrixStable A T x) :
    IsOpMatrixErgodic B T := by
  have hBBdd : IsOpMatrixBounded B T :=
    schubert_op_bounded hA.lowerTriangular hAB.toPairPropC hT
  have hBSt : ∀ x : E, IsMatrixStable B T x :=
    IsMatrixStable.of_pairProp2C hA.lowerTriangular hAB hStable
  exact (isOpMatrixErgodic_iff_relCompact_range hB hBBdd hBSt).2 fun x ↦
    SemiReflexiveSpace.isCompact_closure_toWeakSpace
      (isOpMatrixBounded_isVonNBounded_range hBBdd x)

/-- **Theorem `encina`**: if `A, B` are probability matrices with `(A, B)` satisfying `(*2C)`, then
every `A`-bounded operator on a reflexive space satisfying `IsMatrixStable A T x` for all `x` is
`B`-ergodic. -/
theorem isOpMatrixErgodic_of_isMatrixStable_of_reflexive [T2Space E] [ReflexiveSpace 𝕜 E]
    {A B : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A) (hB : IsProbabilityMatrix B)
    (hAB : PairProp2C A B) {T : E →L[𝕜] E} (hT : IsOpMatrixBounded A T)
    (hStable : ∀ x : E, IsMatrixStable A T x) :
    IsOpMatrixErgodic B T :=
  isOpMatrixErgodic_of_isMatrixStable_of_semiReflexive hA hB hAB hT hStable

/-- On a Montel space, every `A`-bounded and `A`-ergodic sequence of operators is uniformly
`A`-ergodic (Section 4 Montel remark). -/
theorem isUniformlyMatrixErgodic_of_isMatrixErgodic_of_montelSpace [MontelSpace 𝕜 E]
    {A : ℕ → ℕ → 𝕜} {T : ℕ → E →L[𝕜] E} (hBdd : IsMatrixBounded A T)
    (hErg : IsMatrixErgodic A T) :
    IsUniformlyMatrixErgodic A T := by
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  obtain ⟨P, hP⟩ := (isMatrixErgodic_iff A T).1 hErg
  refine (isUniformlyMatrixErgodic_iff A T).2 ⟨P, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff.mpr fun ⟨B, V⟩ ⟨hB, hV⟩ ↦ ?_
  have hEq : Equicontinuous (fun n (x : E) ↦ matrixOpSeq A T n x) :=
    (isMatrixBounded_iff_equicontinuous A T).1 hBdd
  have hunif : TendstoUniformlyOn (fun n (x : E) ↦ matrixOpSeq A T n x) (fun x ↦ P x) atTop B :=
    MontelSpace.tendstoUniformlyOn_of_isVonNBounded hEq hB hP
  have hent : {p : E × E | p.2 - p.1 ∈ V} ∈ 𝓤 E :=
    (uniformity_eq_comap_nhds_zero E ▸ preimage_mem_comap hV : )
  filter_upwards [hunif _ hent] with n hn x hx
  exact hn x hx

/-- On a Montel space, if `A` is a probability matrix with `A_{n,0} → 0` and `(Δ A, A Δ)`
satisfies `(*2C)`, then `T` is uniformly `A`-ergodic iff `T` is `A`-bounded and `(A Δ)`-null. -/
theorem isOpUniformlyMatrixErgodic_iff_of_montelSpace [T2Space E] [BarrelledSpace 𝕜 E]
    [MontelSpace 𝕜 E] {A : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A)
    (hCol0 : Tendsto (fun n ↦ A n 0) atTop (𝓝 0))
    (hPair : PairProp2C (SequenceSpace.triMatrixMul diffMatrix A)
      (SequenceSpace.triMatrixMul A diffMatrix)) (T : E →L[𝕜] E) :
    IsOpUniformlyMatrixErgodic A T ↔
      IsOpMatrixBounded A T ∧ IsOpMatrixNull (SequenceSpace.triMatrixMul A diffMatrix) T := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  have : ReflexiveSpace 𝕜 E := ReflexiveSpace.of_isMontel
  rw [← isOpMatrixErgodic_iff_of_reflexive hA hCol0 hPair T]
  refine ⟨fun hU ↦ (isOpMatrixErgodic_iff A T).2
    ((isOpUniformlyMatrixErgodic_iff A T).1 hU).isMatrixErgodic, fun hErg ↦ ?_⟩
  have hBdd := ((isOpMatrixErgodic_iff A T).1 hErg).isMatrixBounded
  exact (isOpUniformlyMatrixErgodic_iff A T).2
    (isUniformlyMatrixErgodic_of_isMatrixErgodic_of_montelSpace
      ((isOpMatrixBounded_iff A T).1 hBdd) ((isOpMatrixErgodic_iff A T).1 hErg))

private lemma semiReflexiveSpace_of_montelSpace [T2Space E] [MontelSpace 𝕜 E] :
    SemiReflexiveSpace 𝕜 E := by
  have : T2Space (WeakSpace 𝕜 E) := t2Space_weakSpace (𝕜 := 𝕜) (E := E)
  refine (semiReflexiveSpace_iff_isCompact_closure_toWeakSpace (𝕜 := 𝕜) (E := E)).2 fun B hB ↦ ?_
  have hK : IsCompact (closure B) :=
    MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closure
      (isVonNBounded_closure_of_nhds_local hB)
  have hcl_sub : closure (toWeakSpace 𝕜 E '' B) ⊆ toWeakSpace 𝕜 E '' closure B :=
    closure_minimal (image_mono subset_closure)
      (hK.image (toWeakSpaceCLM 𝕜 E).continuous).isClosed
  exact (hK.image (toWeakSpaceCLM 𝕜 E).continuous).of_isClosed_subset isClosed_closure hcl_sub

/-- Semi-Montel version of Proposition `semiMontel UAE`: if `A, B` are probability matrices with
`B_{n,0} → 0`, `(A, B)` satisfies `(*C)`, and `(A, B Δ)` satisfies `(*3C)`, then every
`A`-bounded operator on a semi-Montel space is uniformly `B`-ergodic. -/
theorem isOpUniformlyMatrixErgodic_of_isOpMatrixBounded_of_semiMontel [T2Space E]
    [MontelSpace 𝕜 E] {A B : ℕ → ℕ → 𝕜} (hA : IsProbabilityMatrix A)
    (hB : IsProbabilityMatrix B) (hCol0 : Tendsto (fun n ↦ B n 0) atTop (𝓝 0))
    (hAB : PairPropC A B) (hDiff : PairProp3C A (SequenceSpace.triMatrixMul B diffMatrix))
    {T : E →L[𝕜] E} (hT : IsOpMatrixBounded A T) :
    IsOpUniformlyMatrixErgodic B T := by
  have : SemiReflexiveSpace 𝕜 E := semiReflexiveSpace_of_montelSpace (𝕜 := 𝕜) (E := E)
  have hBErg : IsOpMatrixErgodic B T :=
    isOpMatrixErgodic_of_isOpMatrixBounded_of_semiReflexive hA hB hCol0 hAB hDiff hT
  have hBBdd : IsOpMatrixBounded B T := schubert_op_bounded hA.lowerTriangular hAB hT
  exact (isOpUniformlyMatrixErgodic_iff B T).2
    (isUniformlyMatrixErgodic_of_isMatrixErgodic_of_montelSpace
      ((isOpMatrixBounded_iff B T).1 hBBdd) ((isOpMatrixErgodic_iff B T).1 hBErg))

/-- **Proposition `semiMontel UAE`**: if `A, B` are probability matrices with `B_{n,0} → 0`,
`(A, B)` satisfies `(*C)`, and `(A, B Δ)` satisfies `(*3C)`, then every `A`-bounded operator
on a Montel space is uniformly `B`-ergodic. -/
theorem isOpUniformlyMatrixErgodic_of_isOpMatrixBounded_of_montelSpace [T2Space E]
    [MontelSpace 𝕜 E] {A B : ℕ → ℕ → 𝕜}
    (hA : IsProbabilityMatrix A) (hB : IsProbabilityMatrix B)
    (hCol0 : Tendsto (fun n ↦ B n 0) atTop (𝓝 0)) (hAB : PairPropC A B)
    (hDiff : PairProp3C A (SequenceSpace.triMatrixMul B diffMatrix))
    {T : E →L[𝕜] E} (hT : IsOpMatrixBounded A T) :
    IsOpUniformlyMatrixErgodic B T :=
  isOpUniformlyMatrixErgodic_of_isOpMatrixBounded_of_semiMontel hA hB hCol0 hAB hDiff hT

end ErgodicConsequences

end DifferenceMatrixAndReflexive

end Papers.arxiv_2605_25684

