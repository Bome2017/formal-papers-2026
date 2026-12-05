module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Ordered POVMs and Residual
   Collapse", arXiv:2605.17592, https://arxiv.org/abs/2605.17592. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17592.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Minimal Naimark Dilation and Canonical Tail Isometries

Formalization of Section 2.1 and Section 2.2 (`thm:2-1`, `prop:2-2`, `prop:2-3`) of James Tian,
*Ordered POVMs and Residual Collapse* (`arXiv:2605.17592`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Minimal Naimark dilation `K = ⊕_{n ≥ 0} K_n` of the sequential residual recursion `(R_n, T_n)`
   with coordinate projections `(P_n)` and tail projections `(Q_n)` (`thm:2-1`).
2. Existence of sequential driving contractions `(A_n)` for any discrete POVM `(T_n)` via
   Douglas factorization (`prop:2-2`).
3. Canonical tail isometries `U_n : H_n →ₗᵢ[ℂ] K` identifying the compressions of `A_n` and
   `1 - A_n` to `H_n = \overline{\mathrm{ran}}(R_n^{1/2})` with `U_n^* P_n U_n` and
   `U_n^* Q_{n+1} U_n` (`prop:2-3`).

## Main declarations

* `Papers.arxiv_2605_17592.dilationSummand`, `Papers.arxiv_2605_17592.dilationSpace`,
  `Papers.arxiv_2605_17592.dilationCoordProj`, `Papers.arxiv_2605_17592.dilationTailProj`,
  `Papers.arxiv_2605_17592.dilationStepTailProj`, `Papers.arxiv_2605_17592.dilationIsometry`,
  `Papers.arxiv_2605_17592.minimalNaimarkDilation`: minimal Naimark dilation (`thm:2-1`).
* `Papers.arxiv_2605_17592.exists_residual_driving_contractions`: recovery of driving
  contractions for a discrete POVM (`prop:2-2`).
* `Papers.arxiv_2605_17592.residualRangeSubspace`,
  `Papers.arxiv_2605_17592.residualSqrtCorestr`,
  `Papers.arxiv_2605_17592.dilationResidualSubspace`,
  `Papers.arxiv_2605_17592.residualTailIsometry`,
  `Papers.arxiv_2605_17592.existsUnique_residualTailIsometry`: canonical tail isometries and
  compression identities (`prop:2-3`).

## Source correspondence

Cites `povm.tex` (`arXiv:2605.17592`):
* `thm:2-1`: `minimalNaimarkDilation` and supporting dilation definitions.
* `prop:2-2`: `exists_residual_driving_contractions`.
* `prop:2-3`, `eq:2-2`, `eq:2-3`, `eq:2-4`, `eq:2-5`, `eq:2-6`: `residualTailIsometry`,
  `existsUnique_residualTailIsometry`, `compressionSubmodule_eq_residualTailIsometry`,
  `compressionSubmodule_one_sub_eq_residualTailIsometry`, `extractedSeq_eq_residualTailIsometry`,
  `residualSeq_succ_eq_residualTailIsometry`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2605_17592

section Helpers

private lemma sqrt_adjoint_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    (CFC.sqrt T).adjoint = CFC.sqrt T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint

private lemma sum_apply_finset {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) (f : ι → (E →L[ℂ] F)) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) :
    RCLike.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma denseRange_comap_topologicalClosure_subtypeL {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : Submodule ℂ E) :
    DenseRange (Submodule.comap S.topologicalClosure.subtype S).subtypeL := by
  rw [denseRange_iff_closure_range]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨⟨y, Submodule.le_topologicalClosure _ hy⟩,
    ⟨⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, hy⟩, rfl⟩, hxy⟩

private theorem isClosed_range_of_isStarProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    IsClosed (P.range : Set E) := by
  have hrange : P.range = LinearMap.ker ((1 : E →L[ℂ] E) - P).toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      one_apply_eq_self, sub_eq_zero]
    refine ⟨?_, fun hy ↦ ⟨y, hy.symm⟩⟩
    rintro ⟨x, rfl⟩
    have hidem : P (P x) = P x :=
      congrArg (fun f : E →L[ℂ] E ↦ f x) hP.isIdempotentElem
    exact hidem.symm
  rw [hrange]
  exact isClosed_singleton.preimage ((1 : E →L[ℂ] E) - P).continuous

end Helpers

section MinimalDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `n`-th dilation summand `K_n = \overline{\mathrm{ran}}(A_n^{1/2} R_n^{1/2})`
(0-indexed). -/
@[expose] def dilationSummand (A : ℕ → (H →L[ℂ] H)) (n : ℕ) : Submodule ℂ H :=
  ((CFC.sqrt (A n) * CFC.sqrt (residualSeq A n)).range).topologicalClosure

theorem isClosed_dilationSummand (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    IsClosed (dilationSummand A n : Set H) :=
  Submodule.isClosed_topologicalClosure _

instance instCompleteSpaceDilationSummand (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    CompleteSpace ↥(dilationSummand A n) :=
  (isClosed_dilationSummand A n).completeSpace_coe

/-- The Hilbert direct sum `K = ⊕_{n ≥ 0} K_n` hosting the minimal Naimark dilation. -/
abbrev dilationSpace (A : ℕ → (H →L[ℂ] H)) :=
  ↥(lp (fun n : ℕ ↦ ↥(dilationSummand A n)) 2)

/-- Coordinate evaluation `w ↦ w n` on `dilationSpace A`. -/
@[expose] def dilationCoordEval (A : ℕ → (H →L[ℂ] H)) (w : dilationSpace A) (n : ℕ) :
    ↥(dilationSummand A n) :=
  w n

@[simp]
theorem dilationCoordEval_zero (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    dilationCoordEval A 0 n = 0 := rfl

@[simp]
theorem dilationCoordEval_add (A : ℕ → (H →L[ℂ] H)) (w₁ w₂ : dilationSpace A) (n : ℕ) :
    dilationCoordEval A (w₁ + w₂) n =
      dilationCoordEval A w₁ n + dilationCoordEval A w₂ n := rfl

@[simp]
theorem dilationCoordEval_sub (A : ℕ → (H →L[ℂ] H)) (w₁ w₂ : dilationSpace A) (n : ℕ) :
    dilationCoordEval A (w₁ - w₂) n =
      dilationCoordEval A w₁ n - dilationCoordEval A w₂ n := rfl

@[simp]
theorem dilationCoordEval_smul (A : ℕ → (H →L[ℂ] H)) (c : ℂ) (w : dilationSpace A) (n : ℕ) :
    dilationCoordEval A (c • w) n = c • dilationCoordEval A w n := rfl

@[simp]
theorem dilationCoordEval_single (A : ℕ → (H →L[ℂ] H)) (n : ℕ)
    (v : ↥(dilationSummand A n)) (m : ℕ) :
    dilationCoordEval A (lp.single (E := fun k : ℕ ↦ ↥(dilationSummand A k)) 2 n v) m =
      Pi.single (M := fun k : ℕ ↦ ↥(dilationSummand A k)) n v m :=
  lp.single_apply (E := fun k : ℕ ↦ ↥(dilationSummand A k)) 2 n v m

/-- Orthogonal projection `P_n` of `dilationSpace A` onto the `n`-th summand `K_n`. -/
def dilationCoordProj (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    dilationSpace A →L[ℂ] dilationSpace A :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        lp.single (E := fun k : ℕ ↦ ↥(dilationSummand A k)) 2 n (dilationCoordEval A w n)
      map_add' := fun w₁ w₂ ↦ by
        change lp.single (E := fun k : ℕ ↦ ↥(dilationSummand A k)) 2 n
          (dilationCoordEval A (w₁ + w₂) n) = _
        rw [dilationCoordEval_add, lp.single_add]
      map_smul' := fun c w ↦ by
        change lp.single (E := fun k : ℕ ↦ ↥(dilationSummand A k)) 2 n
          (dilationCoordEval A (c • w) n) = _
        rw [dilationCoordEval_smul, lp.single_smul, RingHom.id_apply] }
    1
    (fun w ↦ by
      change ‖lp.single (E := fun k : ℕ ↦ ↥(dilationSummand A k)) 2 n
        (dilationCoordEval A w n)‖ ≤ 1 * ‖w‖
      rw [one_mul, lp.norm_single (by norm_num)]
      exact lp.norm_apply_le_norm (by simp) w n)

@[simp]
theorem dilationCoordProj_apply (A : ℕ → (H →L[ℂ] H)) (n : ℕ) (w : dilationSpace A) :
    dilationCoordProj A n w =
      lp.single (E := fun k : ℕ ↦ ↥(dilationSummand A k)) 2 n (dilationCoordEval A w n) := by
  simp [dilationCoordProj]

theorem dilationCoordProj_apply_coord (A : ℕ → (H →L[ℂ] H)) (n : ℕ)
    (w : dilationSpace A) (m : ℕ) :
    dilationCoordEval A (dilationCoordProj A n w) m =
      Pi.single (M := fun k : ℕ ↦ ↥(dilationSummand A k)) n (dilationCoordEval A w n) m := by
  simp [dilationCoordProj_apply]

theorem isStarProjection_dilationCoordProj (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    IsStarProjection (dilationCoordProj A n) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext w : 1
    refine Subtype.ext (funext fun m ↦ ?_)
    change dilationCoordEval A (dilationCoordProj A n (dilationCoordProj A n w)) m =
      dilationCoordEval A (dilationCoordProj A n w) m
    rw [dilationCoordProj_apply_coord]
    by_cases hmn : m = n
    · subst hmn; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hmn, dilationCoordProj_apply_coord, Pi.single_eq_of_ne hmn]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪dilationCoordProj A n u, v⟫_ℂ = ⟪u, dilationCoordProj A n v⟫_ℂ
    rw [dilationCoordProj_apply, dilationCoordProj_apply, lp.inner_single_left,
      lp.inner_single_right]
    rfl

theorem dilationCoordProj_comp_of_ne (A : ℕ → (H →L[ℂ] H)) {n m : ℕ} (hnm : n ≠ m) :
    dilationCoordProj A n * dilationCoordProj A m = 0 := by
  ext w : 1
  refine Subtype.ext (funext fun k ↦ ?_)
  change dilationCoordEval A (dilationCoordProj A n (dilationCoordProj A m w)) k = 0
  rw [dilationCoordProj_apply_coord]
  by_cases hkn : k = n
  · subst hkn; rw [Pi.single_eq_same, dilationCoordProj_apply_coord, Pi.single_eq_of_ne hnm]
  · rw [Pi.single_eq_of_ne hkn]

theorem range_dilationCoordProj (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    (dilationCoordProj A n).range =
      {w : dilationSpace A | ∀ m : ℕ, m ≠ n → dilationCoordEval A w m = 0} := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨w, ?_⟩⟩
  · rintro ⟨u, rfl⟩ m hm
    change dilationCoordEval A (dilationCoordProj A n u) m = 0
    rw [dilationCoordProj_apply_coord, Pi.single_eq_of_ne hm]
  · refine Subtype.ext (funext fun m ↦ ?_)
    change dilationCoordEval A (dilationCoordProj A n w) m = dilationCoordEval A w m
    rw [dilationCoordProj_apply_coord]
    by_cases hmn : m = n
    · subst hmn; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hmn, hw m hmn]

private def dilationTailProjFun (A : ℕ → (H →L[ℂ] H)) (n : ℕ) (w : dilationSpace A) :
    dilationSpace A :=
  ⟨fun m ↦ if m ≤ n then 0 else dilationCoordEval A w m, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hw := (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simp only [h2, Real.rpow_two] at hw ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hw
    split_ifs <;> simp [dilationCoordEval]⟩

/-- Orthogonal projection `Q_{n+1}` of `dilationSpace A` onto `{w | ∀ m ≤ n, w m = 0}`,
corresponding to the strong sum `∑_{m > n} P_m`. -/
def dilationTailProj (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    dilationSpace A →L[ℂ] dilationSpace A :=
  LinearMap.mkContinuous
    { toFun := dilationTailProjFun A n
      map_add' := fun w₁ w₂ ↦ by
        refine Subtype.ext (funext fun m ↦ ?_)
        change (if m ≤ n then 0 else dilationCoordEval A (w₁ + w₂) m) =
          (if m ≤ n then 0 else dilationCoordEval A w₁ m) +
            (if m ≤ n then 0 else dilationCoordEval A w₂ m)
        split_ifs <;> simp
      map_smul' := fun c w ↦ by
        refine Subtype.ext (funext fun m ↦ ?_)
        change (if m ≤ n then 0 else dilationCoordEval A (c • w) m) =
          c • (if m ≤ n then 0 else dilationCoordEval A w m)
        split_ifs <;> simp }
    1
    (fun w ↦ by
      change ‖dilationTailProjFun A n w‖ ≤ 1 * ‖w‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (dilationTailProjFun A n w)
      have h2w := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
      have hs1 := (lp.memℓp (dilationTailProjFun A n w)).summable
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have hs2 := (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      simp only [h2, Real.rpow_two] at h1 h2w hs1 hs2
      rw [h1, h2w]
      refine hs1.tsum_le_tsum (fun m ↦ ?_) hs2
      change ‖if m ≤ n then (0 : ↥(dilationSummand A m)) else dilationCoordEval A w m‖ ^ 2 ≤
        ‖dilationCoordEval A w m‖ ^ 2
      split_ifs <;> simp)

@[simp]
theorem dilationTailProj_apply_coord (A : ℕ → (H →L[ℂ] H)) (n : ℕ)
    (w : dilationSpace A) (m : ℕ) :
    dilationCoordEval A (dilationTailProj A n w) m =
      if m ≤ n then 0 else dilationCoordEval A w m := by
  simp [dilationTailProj, dilationTailProjFun, dilationCoordEval]

theorem isStarProjection_dilationTailProj (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    IsStarProjection (dilationTailProj A n) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext w : 1
    refine Subtype.ext (funext fun m ↦ ?_)
    change dilationCoordEval A (dilationTailProj A n (dilationTailProj A n w)) m =
      dilationCoordEval A (dilationTailProj A n w) m
    simp only [dilationTailProj_apply_coord]
    by_cases hmn : m ≤ n <;> simp [hmn]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; ext m
    change ⟪dilationCoordEval A (dilationTailProj A n u) m, dilationCoordEval A v m⟫_ℂ =
      ⟪dilationCoordEval A u m, dilationCoordEval A (dilationTailProj A n v) m⟫_ℂ
    simp only [dilationTailProj_apply_coord]
    by_cases hmn : m ≤ n <;> simp [hmn]

theorem range_dilationTailProj (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    (dilationTailProj A n).range =
      {w : dilationSpace A | ∀ m ≤ n, dilationCoordEval A w m = 0} := by
  ext w
  refine ⟨fun ⟨u, hu⟩ m hm ↦ ?_, fun hw ↦ ⟨w, ?_⟩⟩
  · rw [← hu]; simp [dilationTailProj_apply_coord, hm]
  · refine Subtype.ext (funext fun m ↦ ?_)
    change dilationCoordEval A (dilationTailProj A n w) m = dilationCoordEval A w m
    simp only [dilationTailProj_apply_coord]
    split_ifs with hm
    · exact (hw m hm).symm
    · rfl

private lemma dilationCoordProj_comp_dilationTailProj_of_le (A : ℕ → (H →L[ℂ] H))
    {i n : ℕ} (hin : i ≤ n) :
    dilationCoordProj A i * dilationTailProj A n = 0 := by
  ext w : 1
  refine Subtype.ext (funext fun m ↦ ?_)
  change dilationCoordEval A (dilationCoordProj A i (dilationTailProj A n w)) m = 0
  rw [dilationCoordProj_apply_coord, dilationTailProj_apply_coord,
    ite_eq_left_iff.mpr (fun h ↦ (h hin).elim), Pi.single_zero, Pi.zero_apply]

/-- Strong convergence `∑_{m ∈ Ioc n N} P_m w → Q_{n+1} w` as `N → ∞`. -/
theorem tendsto_sum_dilationCoordProj_dilationTailProj (A : ℕ → (H →L[ℂ] H)) (n : ℕ)
    (w : dilationSpace A) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ioc n N, dilationCoordProj A m w) atTop
      (𝓝 (dilationTailProj A n w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsum_w : Summable (fun k : ℕ ↦ ‖dilationCoordEval A w k‖ ^ 2) := by
    simpa [h2, dilationCoordEval] using
      (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hdiff_sq : ∀ N : ℕ, n ≤ N →
      ‖(∑ m ∈ Finset.Ioc n N, dilationCoordProj A m w) - dilationTailProj A n w‖ ^ 2 =
        (∑' k : ℕ, ‖dilationCoordEval A w k‖ ^ 2) -
          ∑ k ∈ Finset.range (N + 1), ‖dilationCoordEval A w k‖ ^ 2 := by
    intro N _
    let d := (∑ m ∈ Finset.Ioc n N, dilationCoordProj A m w) - dilationTailProj A n w
    have hd_sq : ‖d‖ ^ 2 = ∑' k : ℕ, ‖dilationCoordEval A d k‖ ^ 2 := by
      simpa [h2, dilationCoordEval] using
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) d
    have hd_norm_sq : ∀ k : ℕ,
        ‖dilationCoordEval A d k‖ ^ 2 = if N < k then ‖dilationCoordEval A w k‖ ^ 2 else 0 := by
      intro k
      have hsum_coord : ∀ s : Finset ℕ,
          dilationCoordEval A (∑ m ∈ s, dilationCoordProj A m w) k =
            ∑ m ∈ s, dilationCoordEval A (dilationCoordProj A m w) k := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, dilationCoordEval_add, ih]
      have hdk : dilationCoordEval A d k =
          dilationCoordEval A (∑ m ∈ Finset.Ioc n N, dilationCoordProj A m w) k -
            dilationCoordEval A (dilationTailProj A n w) k := rfl
      rw [hdk, hsum_coord (Finset.Ioc n N)]
      simp only [dilationCoordProj_apply_coord, dilationTailProj_apply_coord]
      by_cases hkn : k ≤ n
      · have hsum0 : ∑ m ∈ Finset.Ioc n N,
            Pi.single (M := fun j : ℕ ↦ ↥(dilationSummand A j)) m
              (dilationCoordEval A w m) k = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            rw [Finset.mem_Ioc] at hm
            simp [show k ≠ m by omega]
        rw [hsum0]
        simp [hkn, show ¬ N < k by omega]
      · push Not at hkn
        by_cases hkN : k ≤ N
        · have hkmem : k ∈ Finset.Ioc n N := Finset.mem_Ioc.mpr ⟨hkn, hkN⟩
          have hsumk : ∑ m ∈ Finset.Ioc n N,
              Pi.single (M := fun j : ℕ ↦ ↥(dilationSummand A j)) m
                (dilationCoordEval A w m) k = dilationCoordEval A w k := by
            rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm])
              (fun hk' ↦ (hk' hkmem).elim), Pi.single_eq_same]
          rw [hsumk]
          simp [show ¬ k ≤ n by omega, show ¬ N < k by omega]
        · push Not at hkN
          have hsum0 : ∑ m ∈ Finset.Ioc n N,
              Pi.single (M := fun j : ℕ ↦ ↥(dilationSummand A j)) m
                (dilationCoordEval A w m) k = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              rw [Finset.mem_Ioc] at hm
              simp [show k ≠ m by omega]
          rw [hsum0]
          simp [show ¬ k ≤ n by omega, hkN]
    have hsplit := (hsum_w.sum_add_tsum_nat_add (N + 1)).symm
    have htail_eq : ∑' k : ℕ, ‖dilationCoordEval A d k‖ ^ 2 =
        ∑' k : ℕ, ‖dilationCoordEval A w (k + (N + 1))‖ ^ 2 := by
      rw [funext hd_norm_sq]
      refine HasSum.tsum_eq ?_
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by split_ifs <;> positivity)]
      have hshift :=
        (hsum_w.comp_injective (add_left_injective (N + 1))).hasSum.tendsto_sum_nat.comp
          (tendsto_sub_atTop_nat (N + 1))
      refine hshift.congr' ?_
      filter_upwards [eventually_ge_atTop (N + 1)] with M hM
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
      dsimp only [Function.comp_apply]
      rw [add_tsub_cancel_left, Finset.sum_range_add]
      have hzero : ∑ i ∈ Finset.range (N + 1),
          (if N < i then ‖dilationCoordEval A w i‖ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          ite_eq_right_iff.mpr fun hlt ↦ by rw [Finset.mem_range] at hi; omega
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_comm (N + 1) i, ite_eq_left_iff.mpr fun hle ↦ by omega]
    rw [hd_sq, htail_eq, hsplit, add_sub_cancel_left]
  have hsq_tendsto : Tendsto
      (fun N : ℕ ↦ ‖(∑ m ∈ Finset.Ioc n N, dilationCoordProj A m w) - dilationTailProj A n w‖ ^ 2)
      atTop (𝓝 0) := by
    have hpart := hsum_w.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hlim0 : Tendsto
        (fun N : ℕ ↦ (∑' k : ℕ, ‖dilationCoordEval A w k‖ ^ 2) -
          ∑ k ∈ Finset.range (N + 1), ‖dilationCoordEval A w k‖ ^ 2)
        atTop (𝓝 ((∑' k : ℕ, ‖dilationCoordEval A w k‖ ^ 2) -
          ∑' k : ℕ, ‖dilationCoordEval A w k‖ ^ 2)) :=
      tendsto_const_nhds.sub hpart
    rw [sub_self] at hlim0
    refine hlim0.congr' ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    exact (hdiff_sq N hN).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr' (Eventually.of_forall fun N ↦ Real.sqrt_sq (norm_nonneg _))

/-- Tail projection `Q_n` starting from stage `n` (0-indexed): `Q_0 = 1` and
`Q_{n+1} = dilationTailProj A n`, projecting onto `{w | ∀ m < n, w m = 0}`. -/
def dilationStepTailProj (A : ℕ → (H →L[ℂ] H)) : ℕ → (dilationSpace A →L[ℂ] dilationSpace A)
  | 0 => 1
  | n + 1 => dilationTailProj A n

@[simp]
theorem dilationStepTailProj_zero (A : ℕ → (H →L[ℂ] H)) : dilationStepTailProj A 0 = 1 := by
  simp [dilationStepTailProj]

@[simp]
theorem dilationStepTailProj_succ (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    dilationStepTailProj A (n + 1) = dilationTailProj A n := by
  simp [dilationStepTailProj]

@[simp]
theorem dilationStepTailProj_apply_coord (A : ℕ → (H →L[ℂ] H)) (n : ℕ)
    (w : dilationSpace A) (m : ℕ) :
    dilationCoordEval A (dilationStepTailProj A n w) m =
      if m < n then 0 else dilationCoordEval A w m := by
  cases n with
  | zero => simp [dilationCoordEval]
  | succ n => simp [dilationStepTailProj_succ, dilationTailProj_apply_coord]

theorem isStarProjection_dilationStepTailProj (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    IsStarProjection (dilationStepTailProj A n) := by
  cases n with
  | zero => exact ⟨IsIdempotentElem.one, star_one (dilationSpace A →L[ℂ] dilationSpace A)⟩
  | succ n => exact isStarProjection_dilationTailProj A n

theorem range_dilationStepTailProj (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    (dilationStepTailProj A n).range =
      {w : dilationSpace A | ∀ m < n, dilationCoordEval A w m = 0} := by
  cases n with
  | zero => ext w; simp
  | succ n => rw [dilationStepTailProj_succ, range_dilationTailProj]; ext w; simp

theorem dilationStepTailProj_eq_add_succ (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    dilationStepTailProj A n = dilationCoordProj A n + dilationStepTailProj A (n + 1) := by
  ext w : 1
  refine Subtype.ext (funext fun m ↦ ?_)
  change dilationCoordEval A (dilationStepTailProj A n w) m =
    dilationCoordEval A (dilationCoordProj A n w) m +
      dilationCoordEval A (dilationStepTailProj A (n + 1) w) m
  simp only [dilationStepTailProj_apply_coord, dilationCoordProj_apply_coord]
  by_cases hlt : m < n
  · simp [hlt, show m ≠ n by omega, show m < n + 1 by omega]
  · by_cases heq : m = n
    · subst heq; simp
    · simp [hlt, heq, show ¬ m < n + 1 by omega]

theorem dilationStepTailProj_comp_of_le (A : ℕ → (H →L[ℂ] H)) {n m : ℕ} (hnm : n ≤ m) :
    dilationStepTailProj A n * dilationStepTailProj A m = dilationStepTailProj A m := by
  ext w : 1
  refine Subtype.ext (funext fun k ↦ ?_)
  change dilationCoordEval A (dilationStepTailProj A n (dilationStepTailProj A m w)) k =
    dilationCoordEval A (dilationStepTailProj A m w) k
  simp only [dilationStepTailProj_apply_coord]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

theorem dilationStepTailProj_comp_of_ge (A : ℕ → (H →L[ℂ] H)) {n m : ℕ} (hnm : n ≤ m) :
    dilationStepTailProj A m * dilationStepTailProj A n = dilationStepTailProj A m := by
  have h := congrArg ContinuousLinearMap.adjoint (dilationStepTailProj_comp_of_le A hnm)
  have h1 : (dilationStepTailProj A n).adjoint = dilationStepTailProj A n :=
    (ContinuousLinearMap.star_eq_adjoint _).symm.trans
      (isStarProjection_dilationStepTailProj A n).isSelfAdjoint
  have h2 : (dilationStepTailProj A m).adjoint = dilationStepTailProj A m :=
    (ContinuousLinearMap.star_eq_adjoint _).symm.trans
      (isStarProjection_dilationStepTailProj A m).isSelfAdjoint
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, h1, h2] at h
  exact h

private def dilationCoordVec (A : ℕ → (H →L[ℂ] H)) (n : ℕ) (h : H) :
    ↥(dilationSummand A n) :=
  ⟨(CFC.sqrt (A n) * CFC.sqrt (residualSeq A n)) h,
    Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩

private theorem inner_dilationCoordVec {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (n : ℕ) (h k : H) :
    ⟪dilationCoordVec A n h, dilationCoordVec A n k⟫_ℂ = ⟪extractedSeq A n h, k⟫_ℂ := by
  calc
    ⟪dilationCoordVec A n h, dilationCoordVec A n k⟫_ℂ =
        ⟪CFC.sqrt (A n) (CFC.sqrt (residualSeq A n) h),
          CFC.sqrt (A n) (CFC.sqrt (residualSeq A n) k)⟫_ℂ := rfl
    _ = ⟪(CFC.sqrt (A n)).adjoint (CFC.sqrt (A n) (CFC.sqrt (residualSeq A n) h)),
          CFC.sqrt (residualSeq A n) k⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪A n (CFC.sqrt (residualSeq A n) h), CFC.sqrt (residualSeq A n) k⟫_ℂ := by
      rw [sqrt_adjoint_eq]; change ⟪(CFC.sqrt (A n) * CFC.sqrt (A n)) _, _⟫_ℂ = _
      rw [CFC.sqrt_mul_sqrt_self (A n) (hA n).nonneg]
    _ = ⟪(CFC.sqrt (residualSeq A n)).adjoint (A n (CFC.sqrt (residualSeq A n) h)), k⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪extractedSeq A n h, k⟫_ℂ := by rw [sqrt_adjoint_eq, extractedSeq_def]; rfl

private theorem sum_norm_sq_dilationCoordVec {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (N : ℕ) (h : H) :
    ∑ n ∈ Finset.range N, ‖dilationCoordVec A n h‖ ^ 2 =
      ‖h‖ ^ 2 - RCLike.re ⟪residualSeq A N h, h⟫_ℂ := by
  have hterm : ∀ n : ℕ, ‖dilationCoordVec A n h‖ ^ 2 = RCLike.re ⟪extractedSeq A n h, h⟫_ℂ := by
    intro n
    rw [← re_inner_self_eq_norm_sq, inner_dilationCoordVec hA n h h]
  simp_rw [hterm]
  have hsum_op : (∑ n ∈ Finset.range N, extractedSeq A n) h = h - residualSeq A N h := by
    have h1 := congrArg (fun f : H →L[ℂ] H ↦ f h) (sum_extractedSeq_add_residualSeq hA N)
    simp only [add_apply, one_apply_eq_self] at h1
    exact eq_sub_of_add_eq h1
  rw [← map_sum, ← sum_inner, ← sum_apply_finset, hsum_op, inner_sub_left, map_sub,
    re_inner_self_eq_norm_sq]

private theorem memℓp_dilationCoordVec {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (h : H) :
    Memℓp (fun n : ℕ ↦ dilationCoordVec A n h) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2, Real.rpow_two]
  refine summable_of_sum_range_le (c := ‖h‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  rw [sum_norm_sq_dilationCoordVec hA N h]
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (isPositiveContraction_residualSeq hA N).nonneg).re_inner_nonneg_left h
  linarith

/-- The canonical Naimark dilation isometry `V : H →ₗᵢ[ℂ] dilationSpace A` sending
`h ↦ (A_n^{1/2} R_n^{1/2} h)_{n ≥ 0}` when `R_n → 0` strongly (`thm:2-1`). -/
def dilationIsometry {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0)) :
    H →ₗᵢ[ℂ] dilationSpace A where
  toFun h := ⟨fun n ↦ dilationCoordVec A n h, memℓp_dilationCoordVec hA h⟩
  map_add' h₁ h₂ := by
    refine Subtype.ext (funext fun n ↦ Subtype.ext ?_)
    exact map_add (CFC.sqrt (A n) * CFC.sqrt (residualSeq A n)) h₁ h₂
  map_smul' c h := by
    refine Subtype.ext (funext fun n ↦ Subtype.ext ?_)
    exact map_smul (CFC.sqrt (A n) * CFC.sqrt (residualSeq A n)) c h
  norm_map' h := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsumm : Summable (fun n : ℕ ↦ ‖dilationCoordVec A n h‖ ^ 2) := by
      simpa [h2] using (memℓp_dilationCoordVec hA h).summable
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have htsum_eq : ∑' n : ℕ, ‖dilationCoordVec A n h‖ ^ 2 = ‖h‖ ^ 2 := by
      have ht1 : Tendsto (fun N : ℕ ↦ ‖h‖ ^ 2 - RCLike.re ⟪residualSeq A N h, h⟫_ℂ)
          atTop (𝓝 (∑' n : ℕ, ‖dilationCoordVec A n h‖ ^ 2)) := by
        simpa only [sum_norm_sq_dilationCoordVec hA] using hsumm.hasSum.tendsto_sum_nat
      have hc : Tendsto (fun N : ℕ ↦ ⟪residualSeq A N h, h⟫_ℂ) atTop (𝓝 ⟪(0 : H), h⟫_ℂ) :=
        (hlim h).inner tendsto_const_nhds
      rw [inner_zero_left] at hc
      have ht2 : Tendsto (fun N : ℕ ↦ ‖h‖ ^ 2 - RCLike.re ⟪residualSeq A N h, h⟫_ℂ)
          atTop (𝓝 (‖h‖ ^ 2)) := by
        simpa using tendsto_const_nhds.sub ((RCLike.continuous_re.tendsto _).comp hc)
      exact tendsto_nhds_unique ht1 ht2
    let v : dilationSpace A := ⟨fun n ↦ dilationCoordVec A n h, memℓp_dilationCoordVec hA h⟩
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
    simp only [h2, Real.rpow_two] at hlp
    have hv_sq : ‖v‖ ^ 2 = ‖h‖ ^ 2 := hlp.trans htsum_eq
    change ‖v‖ = ‖h‖
    nlinarith [norm_nonneg v, norm_nonneg h]

@[simp]
theorem dilationIsometry_apply_coord {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (h : H) (n : ℕ) :
    ((dilationCoordEval A (dilationIsometry hA hlim h) n : ↥(dilationSummand A n)) : H) =
      (CFC.sqrt (A n) * CFC.sqrt (residualSeq A n)) h := by
  simp [dilationIsometry, dilationCoordEval, dilationCoordVec]

/-- **Theorem 2.1 (`thm:2-1`, Minimal Naimark Dilation)**:
For a sequence of positive contractions `(A_n)` on `H` with `R_n → 0` strongly,
`V := dilationIsometry hA hlim` is an isometry satisfying `V^* P_n V = T_n`,
`V^* Q_{n+1} V = R_{n+1}`, `V^* Q_n V = R_n`, `∑_{m ∈ Ioc n N} P_m w → Q_{n+1} w`, and
minimality `(⨆ n, (P_n V).range).topologicalClosure = ⊤`. -/
theorem minimalNaimarkDilation {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0)) :
    let V := dilationIsometry hA hlim
    Isometry V ∧
      (∀ n : ℕ, V.toContinuousLinearMap.adjoint ∘L dilationCoordProj A n ∘L
        V.toContinuousLinearMap = extractedSeq A n) ∧
      (∀ n : ℕ, V.toContinuousLinearMap.adjoint ∘L dilationTailProj A n ∘L
        V.toContinuousLinearMap = residualSeq A (n + 1)) ∧
      (∀ n : ℕ, V.toContinuousLinearMap.adjoint ∘L dilationStepTailProj A n ∘L
        V.toContinuousLinearMap = residualSeq A n) ∧
      (∀ (n : ℕ) (w : dilationSpace A),
        Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ioc n N, dilationCoordProj A m w) atTop
          (𝓝 (dilationTailProj A n w))) ∧
      (⨆ n : ℕ, (dilationCoordProj A n ∘L V.toContinuousLinearMap).range).topologicalClosure =
        ⊤ := by
  intro V
  have hP : ∀ n : ℕ,
      V.toContinuousLinearMap.adjoint ∘L dilationCoordProj A n ∘L V.toContinuousLinearMap =
        extractedSeq A n := by
    intro n; ext h; apply ext_inner_right ℂ; intro k
    calc
      ⟪(V.toContinuousLinearMap.adjoint ∘L dilationCoordProj A n ∘L V.toContinuousLinearMap) h,
          k⟫_ℂ =
          ⟪dilationCoordProj A n (V h), V k⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪dilationCoordEval A (V h) n, dilationCoordEval A (V k) n⟫_ℂ := by
        rw [dilationCoordProj_apply]; exact lp.inner_single_left n _ _
      _ = ⟪extractedSeq A n h, k⟫_ℂ := inner_dilationCoordVec hA n h k
  have hQ_succ : ∀ n : ℕ,
      V.toContinuousLinearMap.adjoint ∘L dilationTailProj A n ∘L V.toContinuousLinearMap =
        residualSeq A (n + 1) := by
    intro n; ext h; apply ext_inner_right ℂ; intro k
    have hV_inner : ⟪V h, V k⟫_ℂ = ⟪h, k⟫_ℂ := V.inner_map_map h k
    have hsumm := lp.summable_inner (𝕜 := ℂ) (V h) (V k)
    have htsum_tail : ⟪dilationTailProj A n (V h), V k⟫_ℂ =
        ∑' m : ℕ, ⟪dilationCoordEval A (V h) (m + (n + 1)),
          dilationCoordEval A (V k) (m + (n + 1))⟫_ℂ := by
      rw [lp.inner_eq_tsum]
      refine HasSum.tsum_eq ?_
      have hsumm_tail : Summable (fun m : ℕ ↦
          ⟪(dilationTailProj A n (V h)) m, (V k) m⟫_ℂ) := by
        refine Summable.of_norm_bounded hsumm.norm fun m ↦ ?_
        change ‖⟪dilationCoordEval A (dilationTailProj A n (V h)) m,
          dilationCoordEval A (V k) m⟫_ℂ‖ ≤
          ‖⟪dilationCoordEval A (V h) m, dilationCoordEval A (V k) m⟫_ℂ‖
        simp only [dilationTailProj_apply_coord]
        split_ifs <;> simp
      rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_tail.norm]
      have hshift := (hsumm.comp_injective (add_left_injective (n + 1))).hasSum.tendsto_sum_nat.comp
        (tendsto_sub_atTop_nat (n + 1))
      refine hshift.congr' ?_
      filter_upwards [eventually_ge_atTop (n + 1)] with M hM
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
      dsimp only [Function.comp_apply]
      rw [add_tsub_cancel_left, Finset.sum_range_add]
      have hzero : ∑ i ∈ Finset.range (n + 1),
          ⟪(dilationTailProj A n (V h)) i, (V k) i⟫_ℂ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          change ⟪dilationCoordEval A (dilationTailProj A n (V h)) i,
            dilationCoordEval A (V k) i⟫_ℂ = 0
          rw [Finset.mem_range] at hi
          simp [dilationTailProj_apply_coord, show i ≤ n by omega]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ = ⟪dilationCoordEval A (dilationTailProj A n (V h)) (n + 1 + i),
        dilationCoordEval A (V k) (n + 1 + i)⟫_ℂ
      rw [dilationTailProj_apply_coord,
        ite_eq_right_iff.mpr (fun hle ↦ by omega), add_comm (n + 1) i]
      rfl
    have hdecomp : ⟪V h, V k⟫_ℂ =
        (∑ m ∈ Finset.range (n + 1),
          ⟪dilationCoordEval A (V h) m, dilationCoordEval A (V k) m⟫_ℂ) +
          ⟪dilationTailProj A n (V h), V k⟫_ℂ := by
      rw [lp.inner_eq_tsum, htsum_tail, ← hsumm.sum_add_tsum_nat_add (n + 1)]
      rfl
    have hsum_op : (∑ m ∈ Finset.range (n + 1), extractedSeq A m) h =
        h - residualSeq A (n + 1) h := by
      have h1 := congrArg (fun f : H →L[ℂ] H ↦ f h) (sum_extractedSeq_add_residualSeq hA (n + 1))
      simp only [add_apply, one_apply_eq_self] at h1
      exact eq_sub_of_add_eq h1
    have hfront : ∑ m ∈ Finset.range (n + 1),
        ⟪dilationCoordEval A (V h) m, dilationCoordEval A (V k) m⟫_ℂ =
        ⟪h, k⟫_ℂ - ⟪residualSeq A (n + 1) h, k⟫_ℂ := by
      have hterms : ∀ m : ℕ,
          ⟪dilationCoordEval A (V h) m, dilationCoordEval A (V k) m⟫_ℂ =
            ⟪extractedSeq A m h, k⟫_ℂ := fun m ↦ inner_dilationCoordVec hA m h k
      simp_rw [hterms]
      rw [← sum_inner, ← sum_apply_finset, hsum_op, inner_sub_left]
    have htail_eq : ⟪dilationTailProj A n (V h), V k⟫_ℂ = ⟪residualSeq A (n + 1) h, k⟫_ℂ := by
      calc
        ⟪dilationTailProj A n (V h), V k⟫_ℂ =
            ⟪V h, V k⟫_ℂ - ∑ m ∈ Finset.range (n + 1),
              ⟪dilationCoordEval A (V h) m, dilationCoordEval A (V k) m⟫_ℂ :=
          eq_sub_of_add_eq' hdecomp.symm
        _ = ⟪h, k⟫_ℂ - (⟪h, k⟫_ℂ - ⟪residualSeq A (n + 1) h, k⟫_ℂ) := by
          rw [hV_inner, hfront]
        _ = ⟪residualSeq A (n + 1) h, k⟫_ℂ := sub_sub_cancel _ _
    calc
      ⟪(V.toContinuousLinearMap.adjoint ∘L dilationTailProj A n ∘L V.toContinuousLinearMap) h,
          k⟫_ℂ =
          ⟪dilationTailProj A n (V h), V k⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪residualSeq A (n + 1) h, k⟫_ℂ := htail_eq
  have hQ_all : ∀ n : ℕ,
      V.toContinuousLinearMap.adjoint ∘L dilationStepTailProj A n ∘L V.toContinuousLinearMap =
        residualSeq A n := by
    intro n
    cases n with
    | zero =>
      ext h; apply ext_inner_right ℂ; intro k
      calc
        ⟪(V.toContinuousLinearMap.adjoint ∘L dilationStepTailProj A 0 ∘L
            V.toContinuousLinearMap) h, k⟫_ℂ = ⟪V h, V k⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_left _ _ _
        _ = ⟪h, k⟫_ℂ := V.inner_map_map h k
        _ = ⟪residualSeq A 0 h, k⟫_ℂ := rfl
    | succ n => rw [dilationStepTailProj_succ]; exact hQ_succ n
  have hmin :
      (⨆ n : ℕ, (dilationCoordProj A n ∘L V.toContinuousLinearMap).range).topologicalClosure =
        ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro w hw
    refine Subtype.ext (funext fun n ↦ ?_)
    change dilationCoordEval A w n = 0
    have horth_h : ∀ h : H,
        ⟪(CFC.sqrt (A n) * CFC.sqrt (residualSeq A n)) h,
          (dilationCoordEval A w n : H)⟫_ℂ = 0 := by
      intro h
      have hmem : dilationCoordProj A n (V h) ∈
          ⨆ m : ℕ, (dilationCoordProj A m ∘L V.toContinuousLinearMap).range :=
        Submodule.mem_iSup_of_mem n ⟨h, rfl⟩
      have h0 : ⟪dilationCoordProj A n (V h), w⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ w).mp hw _ hmem
      have h1 : ⟪dilationCoordProj A n (V h), w⟫_ℂ =
          ⟪(CFC.sqrt (A n) * CFC.sqrt (residualSeq A n)) h,
            (dilationCoordEval A w n : H)⟫_ℂ := by
        rw [dilationCoordProj_apply]; exact lp.inner_single_left n _ _
      rwa [h1] at h0
    have hcl : IsClosed {x : H | ⟪x, (dilationCoordEval A w n : H)⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hself0 : ⟪(dilationCoordEval A w n : H), (dilationCoordEval A w n : H)⟫_ℂ = 0 :=
      hcl.closure_subset_iff.mpr (by rintro _ ⟨h, rfl⟩; exact horth_h h)
        (dilationCoordEval A w n).2
    exact Subtype.ext (inner_self_eq_zero.mp hself0)
  exact ⟨V.isometry, hP, hQ_succ, hQ_all, tendsto_sum_dilationCoordProj_dilationTailProj A, hmin⟩

end MinimalDilation

section DrivingContractions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Proposition 2.2 (`prop:2-2`, Recovering the Driving Contractions)**:
Every discrete POVM `(T_n)_{n ≥ 0}` on `H` admits a sequence of positive contractions
`(A_n)_{n ≥ 0}` realizing `T_n = R_n^{1/2} A_n R_n^{1/2}` and `R_n = 1 - ∑_{m < n} T_m`. -/
theorem exists_residual_driving_contractions (T : DiscretePOVM ℕ H) :
    ∃ A : ℕ → (H →L[ℂ] H),
      (∀ n : ℕ, IsPositiveContraction (A n)) ∧
      (∀ n : ℕ, extractedSeq A n = T.effects n) ∧
      (∀ n : ℕ, residualSeq A n = 1 - ∑ m ∈ Finset.range n, T.effects m) := by
  let R : ℕ → (H →L[ℂ] H) := fun n ↦ 1 - ∑ m ∈ Finset.range n, T.effects m
  have hR_nonneg : ∀ n : ℕ, 0 ≤ R n := by
    intro n
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    have hsa : IsSelfAdjoint (R n) := by
      change star (1 - ∑ m ∈ Finset.range n, T.effects m) = 1 - ∑ m ∈ Finset.range n, T.effects m
      rw [star_sub, star_one (H →L[ℂ] H), star_sum]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ T.isSelfAdjoint m
    have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    refine ⟨hsymm, fun x ↦ ?_⟩
    have hle := sum_le_hasSum (Finset.range n)
      (fun m _ ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp (T.nonneg m)).re_inner_nonneg_left x)
      (RCLike.reCLM.hasSum (T.hasSum_inner_self x))
    simp only [RCLike.reCLM_apply] at hle
    rw [RCLike.nonneg_iff]
    refine ⟨?_, RCLike.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact (hsymm x x).symm)⟩
    simp only [R, sub_apply, one_apply_eq_self (x := x), sum_apply_finset, inner_sub_left,
      sum_inner, map_sub, map_sum]
    exact sub_nonneg.mpr hle
  have hT_le_R : ∀ n : ℕ, T.effects n ≤ R n := by
    intro n
    rw [← sub_nonneg, show R n - T.effects n = R (n + 1) by
      simp only [R, Finset.sum_range_succ]; abel]
    exact hR_nonneg (n + 1)
  have hex_D : ∀ n : ℕ, ∃ D : H →L[ℂ] H,
      CFC.sqrt (R n) * D = CFC.sqrt (T.effects n) ∧ ‖D‖ ≤ 1 := by
    intro n
    let S := CFC.sqrt (T.effects n)
    let B := CFC.sqrt (R n)
    have hSS : S ∘L S.adjoint = T.effects n := by
      rw [sqrt_adjoint_eq]; exact CFC.sqrt_mul_sqrt_self (T.effects n) (T.nonneg n)
    have hBB : B ∘L B.adjoint = R n := by
      rw [sqrt_adjoint_eq]; exact CFC.sqrt_mul_sqrt_self (R n) (hR_nonneg n)
    have hloew : S ∘L S.adjoint ≤ ((1 ^ 2 : ℝ) : ℂ) • (B ∘L B.adjoint) := by
      rw [hSS, hBB, one_pow, Complex.ofReal_one, one_smul]; exact hT_le_R n
    exact ((ContinuousLinearMap.douglas_range_le_tfae S B zero_le_one).out 2 3).mp hloew
  choose D hBD hDnorm using hex_D
  let A : ℕ → (H →L[ℂ] H) := fun n ↦ D n * (D n).adjoint
  have hA : ∀ n : ℕ, IsPositiveContraction (A n) := fun n ↦
    (isPositiveContraction_iff (A n)).mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr (by
          have hp := ContinuousLinearMap.isPositive_adjoint_comp_self (D n).adjoint
          rwa [ContinuousLinearMap.adjoint_adjoint] at hp),
       by
        have hnorm_le : ∀ x : H, ‖(D n).adjoint x‖ ≤ 1 * ‖(ContinuousLinearMap.id ℂ H) x‖ :=
          fun x ↦ by
            rw [ContinuousLinearMap.id_apply]
            refine (((D n).adjoint).le_opNorm x).trans ?_
            have hnorm_adj : ‖(D n).adjoint‖ = ‖D n‖ :=
              (ContinuousLinearMap.adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).norm_map (D n)
            rw [hnorm_adj]
            exact mul_le_mul_of_nonneg_right (hDnorm n) (norm_nonneg x)
        have hle1 : ((D n).adjoint).adjoint ∘L (D n).adjoint ≤
            ((1 ^ 2 : ℝ) : ℂ) • ((ContinuousLinearMap.id ℂ H).adjoint ∘L
              ContinuousLinearMap.id ℂ H) :=
          ((ContinuousLinearMap.douglas_domain_tfae (D n).adjoint
            (ContinuousLinearMap.id ℂ H) zero_le_one).out 1 3).mp hnorm_le
        rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_id,
          one_pow, Complex.ofReal_one, one_smul, ContinuousLinearMap.id_comp] at hle1
        exact hle1⟩
  have hfactor : ∀ n : ℕ, CFC.sqrt (R n) * A n * CFC.sqrt (R n) = T.effects n := by
    intro n
    have hadj : (D n).adjoint * CFC.sqrt (R n) = CFC.sqrt (T.effects n) := by
      have h1 := congrArg ContinuousLinearMap.adjoint (hBD n)
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        sqrt_adjoint_eq, sqrt_adjoint_eq] at h1
      exact h1
    calc
      CFC.sqrt (R n) * A n * CFC.sqrt (R n) =
          (CFC.sqrt (R n) * D n) * ((D n).adjoint * CFC.sqrt (R n)) := by
        change CFC.sqrt (R n) * (D n * (D n).adjoint) * CFC.sqrt (R n) = _
        simp only [mul_assoc]
      _ = CFC.sqrt (T.effects n) * CFC.sqrt (T.effects n) := by rw [hBD n, hadj]
      _ = T.effects n := CFC.sqrt_mul_sqrt_self (T.effects n) (T.nonneg n)
  have hR_eq : ∀ n : ℕ, residualSeq A n = R n := by
    intro n
    induction n with
    | zero => simp [R]
    | succ n ih =>
      rw [residualSeq_succ_eq_sub hA n, extractedSeq_def, ih, hfactor n]
      simp only [R, Finset.sum_range_succ]; abel
  exact ⟨A, hA, fun n ↦ by rw [extractedSeq_def, hR_eq n, hfactor n], hR_eq⟩

end DrivingContractions

section TailIsometries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The residual range subspace `H_n = \overline{\mathrm{ran}}(R_n^{1/2})` (0-indexed). -/
@[expose] def residualRangeSubspace (A : ℕ → (H →L[ℂ] H)) (n : ℕ) : Submodule ℂ H :=
  ((CFC.sqrt (residualSeq A n)).range).topologicalClosure

theorem isClosed_residualRangeSubspace (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    IsClosed (residualRangeSubspace A n : Set H) :=
  Submodule.isClosed_topologicalClosure _

instance instCompleteSpaceResidualRangeSubspace (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    CompleteSpace ↥(residualRangeSubspace A n) :=
  (isClosed_residualRangeSubspace A n).completeSpace_coe

/-- Corestriction of `R_n^{1/2}` to `H_n = \overline{\mathrm{ran}}(R_n^{1/2})`. -/
@[expose] def residualSqrtCorestr (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    H →L[ℂ] ↥(residualRangeSubspace A n) :=
  (CFC.sqrt (residualSeq A n)).codRestrict (residualRangeSubspace A n) fun h ↦
    Submodule.le_topologicalClosure _ ⟨h, rfl⟩

@[simp]
theorem residualSqrtCorestr_apply (A : ℕ → (H →L[ℂ] H)) (n : ℕ) (h : H) :
    residualSqrtCorestr A n h =
      ⟨CFC.sqrt (residualSeq A n) h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩ :=
  rfl

/-- The dilation tail image subspace `M_n = \overline{Q_n V H}` (0-indexed). -/
@[expose] def dilationResidualSubspace (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) : Submodule ℂ (dilationSpace A) :=
  ((dilationStepTailProj A n ∘L
    (dilationIsometry hA hlim).toContinuousLinearMap).range).topologicalClosure

theorem isClosed_dilationResidualSubspace (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    IsClosed (dilationResidualSubspace A hA hlim n : Set (dilationSpace A)) :=
  Submodule.isClosed_topologicalClosure _

instance instCompleteSpaceDilationResidualSubspace (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    CompleteSpace ↥(dilationResidualSubspace A hA hlim n) :=
  (isClosed_dilationResidualSubspace A hA hlim n).completeSpace_coe

theorem dilationResidualSubspace_le_range_dilationStepTailProj (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    dilationResidualSubspace A hA hlim n ≤ (dilationStepTailProj A n).range := by
  refine Submodule.topologicalClosure_minimal
    (s := (dilationStepTailProj A n ∘L (dilationIsometry hA hlim).toContinuousLinearMap).range)
    (t := (dilationStepTailProj A n).range) ?_
    (isClosed_range_of_isStarProjection (isStarProjection_dilationStepTailProj A n))
  rintro _ ⟨h, rfl⟩
  exact ⟨(dilationIsometry hA hlim) h, rfl⟩

private theorem norm_dilationStepTailProj_isometry_eq_norm_sqrt {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) (h : H) :
    ‖dilationStepTailProj A n (dilationIsometry hA hlim h)‖ =
      ‖CFC.sqrt (residualSeq A n) h‖ := by
  let V := dilationIsometry hA hlim
  let Q := dilationStepTailProj A n
  have hQproj := isStarProjection_dilationStepTailProj A n
  have hQsa : Q.adjoint = Q :=
    (ContinuousLinearMap.star_eq_adjoint Q).symm.trans hQproj.isSelfAdjoint
  have hQidem : Q (Q (V h)) = Q (V h) :=
    congrArg (fun f : dilationSpace A →L[ℂ] dilationSpace A ↦ f (V h)) hQproj.isIdempotentElem
  have hVQ := (minimalNaimarkDilation hA hlim).2.2.2.1 n
  have hlhs : ‖Q (V h)‖ ^ 2 = RCLike.re ⟪residualSeq A n h, h⟫_ℂ := by
    rw [← re_inner_self_eq_norm_sq]
    congr 1
    calc
      ⟪Q (V h), Q (V h)⟫_ℂ = ⟪Q.adjoint (Q (V h)), V h⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left Q (V h) (Q (V h))).symm
      _ = ⟪Q (V h), V h⟫_ℂ := by rw [hQsa, hQidem]
      _ = ⟪(V.toContinuousLinearMap.adjoint ∘L Q ∘L V.toContinuousLinearMap) h, h⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left V.toContinuousLinearMap h (Q (V h))).symm
      _ = ⟪residualSeq A n h, h⟫_ℂ := by rw [hVQ]
  have hrhs : ‖CFC.sqrt (residualSeq A n) h‖ ^ 2 = RCLike.re ⟪residualSeq A n h, h⟫_ℂ := by
    rw [← re_inner_self_eq_norm_sq]
    congr 1
    calc
      ⟪CFC.sqrt (residualSeq A n) h, CFC.sqrt (residualSeq A n) h⟫_ℂ =
          ⟪(CFC.sqrt (residualSeq A n)).adjoint (CFC.sqrt (residualSeq A n) h), h⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left _ h _).symm
      _ = ⟪residualSeq A n h, h⟫_ℂ := by
        rw [sqrt_adjoint_eq]
        change ⟪(CFC.sqrt (residualSeq A n) * CFC.sqrt (residualSeq A n)) h, h⟫_ℂ = _
        rw [CFC.sqrt_mul_sqrt_self (residualSeq A n)
          (isPositiveContraction_residualSeq hA n).nonneg]
  nlinarith [norm_nonneg (Q (V h)), norm_nonneg (CFC.sqrt (residualSeq A n) h)]

private def residualDenseSubmodule (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    Submodule ℂ ↥(residualRangeSubspace A n) :=
  Submodule.comap (residualRangeSubspace A n).subtype (CFC.sqrt (residualSeq A n)).range

private theorem residualDenseSubmodule_denseRange (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    DenseRange (residualDenseSubmodule A n).subtypeL :=
  denseRange_comap_topologicalClosure_subtypeL (CFC.sqrt (residualSeq A n)).range

private theorem residualDenseSubmodule_isUniformInducing (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    IsUniformInducing (residualDenseSubmodule A n).subtypeL :=
  (isometry_subtype_coe (s := (residualDenseSubmodule A n : Set
    ↥(residualRangeSubspace A n)))).isUniformInducing

private def residualTailDenseFun {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) (x : ↥(residualDenseSubmodule A n)) : dilationSpace A :=
  dilationStepTailProj A n (dilationIsometry hA hlim (Classical.choose x.2))

private theorem residualTailDenseFun_apply_sqrt {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) (h : H) :
    residualTailDenseFun hA hlim n ⟨residualSqrtCorestr A n h, ⟨h, rfl⟩⟩ =
      dilationStepTailProj A n (dilationIsometry hA hlim h) := by
  let x : ↥(residualDenseSubmodule A n) := ⟨residualSqrtCorestr A n h, ⟨h, rfl⟩⟩
  have hspec : CFC.sqrt (residualSeq A n) (Classical.choose x.2) =
      CFC.sqrt (residualSeq A n) h := Classical.choose_spec x.2
  have hdiff0 : CFC.sqrt (residualSeq A n) (Classical.choose x.2 - h) = 0 := by
    rw [map_sub, hspec, sub_self]
  have heq0 : dilationStepTailProj A n (dilationIsometry hA hlim (Classical.choose x.2 - h)) = 0 :=
    norm_eq_zero.mp (by
      rw [norm_dilationStepTailProj_isometry_eq_norm_sqrt hA hlim n _, hdiff0, norm_zero])
  rw [map_sub, map_sub, sub_eq_zero] at heq0
  exact heq0

private theorem isometry_residualTailDenseFun {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    Isometry (residualTailDenseFun hA hlim n) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : residualTailDenseFun hA hlim n x - residualTailDenseFun hA hlim n y =
      dilationStepTailProj A n
        (dilationIsometry hA hlim (Classical.choose x.2 - Classical.choose y.2)) := by
    dsimp [residualTailDenseFun]; rw [map_sub, map_sub]
  have hx : CFC.sqrt (residualSeq A n) (Classical.choose x.2) = (x : H) :=
    Classical.choose_spec x.2
  have hy : CFC.sqrt (residualSeq A n) (Classical.choose y.2) = (y : H) :=
    Classical.choose_spec y.2
  rw [hsub, norm_dilationStepTailProj_isometry_eq_norm_sqrt hA hlim n _, map_sub, hx, hy]
  rfl

/-- **Proposition 2.3 (`prop:2-3`, Canonical Tail Isometry `U_n`)**:
The unique linear isometry `U_n : H_n →ₗᵢ[ℂ] K` satisfying
`U_n (R_n^{1/2} h) = Q_n V h` for every `h : H`. -/
def residualTailIsometry {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) : ↥(residualRangeSubspace A n) →ₗᵢ[ℂ] dilationSpace A :=
  let hsub := residualDenseSubmodule_denseRange A n
  let hu := residualDenseSubmodule_isUniformInducing A n
  let di := hu.isDenseInducing hsub
  let f := di.extend (residualTailDenseFun hA hlim n)
  have hne : ∀ b : ↥(residualRangeSubspace A n),
      Filter.NeBot (comap (residualDenseSubmodule A n).subtypeL (𝓝 b)) := fun b ↦
    Filter.comap_neBot fun U hU ↦ by
      rcases mem_closure_iff_nhds.mp (hsub b) U hU with ⟨_, hyU, a, rfl⟩
      exact ⟨a, hyU⟩
  have hf_cont : Continuous f :=
    di.continuous_extend fun b ↦ CompleteSpace.complete
      (((cauchy_nhds (a := b)).comap' hu.comap_uniformity.le (hne b)).map
        (isometry_residualTailDenseFun hA hlim n).uniformContinuous)
  have hf_sqrt : ∀ h : H, f (residualSqrtCorestr A n h) =
      dilationStepTailProj A n (dilationIsometry hA hlim h) := fun h ↦
    (di.extend_eq (isometry_residualTailDenseFun hA hlim n).continuous
      ⟨residualSqrtCorestr A n h, ⟨h, rfl⟩⟩).trans
      (residualTailDenseFun_apply_sqrt hA hlim n h)
  { toFun := f
    map_add' := fun x y ↦ by
      refine hsub.induction_on₂
        (isClosed_eq (hf_cont.comp continuous_add)
          ((hf_cont.comp continuous_fst).add (hf_cont.comp continuous_snd)))
        (fun a b ↦ ?_) x y
      obtain ⟨ha, hha⟩ := a.2
      obtain ⟨hb, hhb⟩ := b.2
      have ha_eq : (residualDenseSubmodule A n).subtypeL a = residualSqrtCorestr A n ha :=
        Subtype.ext hha.symm
      have hb_eq : (residualDenseSubmodule A n).subtypeL b = residualSqrtCorestr A n hb :=
        Subtype.ext hhb.symm
      have hab_eq : (residualDenseSubmodule A n).subtypeL a +
          (residualDenseSubmodule A n).subtypeL b = residualSqrtCorestr A n (ha + hb) := by
        rw [ha_eq, hb_eq]; ext; exact (map_add (CFC.sqrt (residualSeq A n)) ha hb).symm
      rw [hab_eq, ha_eq, hb_eq, hf_sqrt, hf_sqrt, hf_sqrt, map_add, map_add]
    map_smul' := fun c x ↦ by
      refine hsub.induction_on x
        (isClosed_eq (hf_cont.comp ((continuous_const (y := c)).smul continuous_id))
          ((continuous_const (y := c)).smul hf_cont))
        fun a ↦ ?_
      obtain ⟨ha, hha⟩ := a.2
      have ha_eq : (residualDenseSubmodule A n).subtypeL a = residualSqrtCorestr A n ha :=
        Subtype.ext hha.symm
      have hca_eq : c • (residualDenseSubmodule A n).subtypeL a =
          residualSqrtCorestr A n (c • ha) := by
        rw [ha_eq]; ext; exact (map_smul (CFC.sqrt (residualSeq A n)) c ha).symm
      rw [RingHom.id_apply, hca_eq, ha_eq, hf_sqrt, hf_sqrt, map_smul, map_smul]
    norm_map' := fun x ↦ by
      refine hsub.induction_on x
        (isClosed_eq (continuous_norm.comp hf_cont) continuous_norm)
        fun a ↦ ?_
      change ‖f ((residualDenseSubmodule A n).subtypeL a)‖ =
        ‖(residualDenseSubmodule A n).subtypeL a‖
      obtain ⟨ha, hha⟩ := a.2
      have ha_eq : (residualDenseSubmodule A n).subtypeL a = residualSqrtCorestr A n ha :=
        Subtype.ext hha.symm
      rw [ha_eq, hf_sqrt, norm_dilationStepTailProj_isometry_eq_norm_sqrt hA hlim n ha]
      rfl }

theorem residualTailIsometry_apply_sqrt {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) (h : H) :
    residualTailIsometry hA hlim n (residualSqrtCorestr A n h) =
      dilationStepTailProj A n (dilationIsometry hA hlim h) := by
  dsimp [residualTailIsometry]
  let hsub := residualDenseSubmodule_denseRange A n
  let di := (residualDenseSubmodule_isUniformInducing A n).isDenseInducing hsub
  exact (di.extend_eq (isometry_residualTailDenseFun hA hlim n).continuous
    ⟨residualSqrtCorestr A n h, ⟨h, rfl⟩⟩).trans
    (residualTailDenseFun_apply_sqrt hA hlim n h)

theorem range_residualTailIsometry {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    (residualTailIsometry hA hlim n).toContinuousLinearMap.range =
      dilationResidualSubspace A hA hlim n := by
  let U := residualTailIsometry hA hlim n
  have hsub := residualDenseSubmodule_denseRange A n
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine hsub.induction_on x
      ((isClosed_dilationResidualSubspace A hA hlim n).preimage U.continuous)
      fun a ↦ ?_
    obtain ⟨ha, hha⟩ := a.2
    have ha_eq : (residualDenseSubmodule A n).subtypeL a = residualSqrtCorestr A n ha :=
      Subtype.ext hha.symm
    change U ((residualDenseSubmodule A n).subtypeL a) ∈ dilationResidualSubspace A hA hlim n
    rw [ha_eq, residualTailIsometry_apply_sqrt]
    exact Submodule.le_topologicalClosure _ ⟨ha, rfl⟩
  · refine Submodule.topologicalClosure_minimal
      (s := (dilationStepTailProj A n ∘L
        (dilationIsometry hA hlim).toContinuousLinearMap).range)
      (t := U.toContinuousLinearMap.range) ?_
      U.isometry.isUniformInducing.isComplete_range.isClosed
    rintro _ ⟨h, rfl⟩
    exact ⟨residualSqrtCorestr A n h, residualTailIsometry_apply_sqrt hA hlim n h⟩

/-- Uniqueness of the tail isometry `U_n : H_n →ₗᵢ[ℂ] K` satisfying `eq:2-3` (`prop:2-3`). -/
theorem existsUnique_residualTailIsometry {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    ∃! U : ↥(residualRangeSubspace A n) →ₗᵢ[ℂ] dilationSpace A,
      ∀ h : H, U (residualSqrtCorestr A n h) =
        dilationStepTailProj A n (dilationIsometry hA hlim h) := by
  refine ⟨residualTailIsometry hA hlim n, residualTailIsometry_apply_sqrt hA hlim n, fun U hU ↦ ?_⟩
  refine LinearIsometry.ext fun x ↦ ?_
  have hsub := residualDenseSubmodule_denseRange A n
  refine hsub.induction_on x
    (isClosed_eq U.continuous (residualTailIsometry hA hlim n).continuous)
    fun a ↦ ?_
  obtain ⟨ha, hha⟩ := a.2
  have ha_eq : (residualDenseSubmodule A n).subtypeL a = residualSqrtCorestr A n ha :=
    Subtype.ext hha.symm
  rw [ha_eq, hU ha, residualTailIsometry_apply_sqrt]

/-- Equation (`eq:2-4`): `S_n A_n |_{H_n} = U_n^* P_n U_n`. -/
theorem compressionSubmodule_eq_residualTailIsometry {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (A n) =
      (residualTailIsometry hA hlim n).toContinuousLinearMap.adjoint ∘L
        dilationCoordProj A n ∘L
        (residualTailIsometry hA hlim n).toContinuousLinearMap := by
  let U := (residualTailIsometry hA hlim n).toContinuousLinearMap
  let V := dilationIsometry hA hlim
  let P := dilationCoordProj A n
  let Q := dilationStepTailProj A n
  have hPQ : P * Q = P := by
    rw [show Q = dilationCoordProj A n + dilationStepTailProj A (n + 1) from
        dilationStepTailProj_eq_add_succ A n,
      mul_add, dilationStepTailProj_succ,
      dilationCoordProj_comp_dilationTailProj_of_le A le_rfl, add_zero]
    exact (isStarProjection_dilationCoordProj A n).isIdempotentElem.eq
  have hQP : Q * P = P := by
    have hs := congrArg ContinuousLinearMap.adjoint hPQ
    have hPsa : P.adjoint = P :=
      (ContinuousLinearMap.star_eq_adjoint P).symm.trans
        (isStarProjection_dilationCoordProj A n).isSelfAdjoint
    have hQsa : Q.adjoint = Q :=
      (ContinuousLinearMap.star_eq_adjoint Q).symm.trans
        (isStarProjection_dilationStepTailProj A n).isSelfAdjoint
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hPsa, hQsa] at hs
    exact hs
  have hVP := (minimalNaimarkDilation hA hlim).2.1 n
  have hsub := residualDenseSubmodule_denseRange A n
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  refine hsub.induction_on₂
    (isClosed_eq
      (((ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (A n)).continuous.comp
        continuous_fst).inner continuous_snd)
      (((U.adjoint ∘L P ∘L U).continuous.comp continuous_fst).inner continuous_snd))
    (fun a b ↦ ?_) x y
  obtain ⟨ha, hha⟩ := a.2
  obtain ⟨hb, hhb⟩ := b.2
  have ha_eq : (residualDenseSubmodule A n).subtypeL a = residualSqrtCorestr A n ha :=
    Subtype.ext hha.symm
  have hb_eq : (residualDenseSubmodule A n).subtypeL b = residualSqrtCorestr A n hb :=
    Subtype.ext hhb.symm
  rw [ha_eq, hb_eq]
  have hlhs :
      ⟪ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (A n)
          (residualSqrtCorestr A n ha), residualSqrtCorestr A n hb⟫_ℂ =
        ⟪extractedSeq A n ha, hb⟫_ℂ := by
    rw [ContinuousLinearMap.compressionSubmodule_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    calc
      ⟪A n (CFC.sqrt (residualSeq A n) ha), CFC.sqrt (residualSeq A n) hb⟫_ℂ =
          ⟪(CFC.sqrt (residualSeq A n)).adjoint (A n (CFC.sqrt (residualSeq A n) ha)), hb⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left _ hb _).symm
      _ = ⟪extractedSeq A n ha, hb⟫_ℂ := by rw [sqrt_adjoint_eq, extractedSeq_def]; rfl
  have hrhs :
      ⟪(U.adjoint ∘L P ∘L U) (residualSqrtCorestr A n ha), residualSqrtCorestr A n hb⟫_ℂ =
        ⟪extractedSeq A n ha, hb⟫_ℂ := by
    calc
      ⟪(U.adjoint ∘L P ∘L U) (residualSqrtCorestr A n ha), residualSqrtCorestr A n hb⟫_ℂ =
          ⟪P (U (residualSqrtCorestr A n ha)), U (residualSqrtCorestr A n hb)⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left U _ _
      _ = ⟪P (Q (V ha)), Q (V hb)⟫_ℂ := by
        change ⟪P ((residualTailIsometry hA hlim n) (residualSqrtCorestr A n ha)),
          (residualTailIsometry hA hlim n) (residualSqrtCorestr A n hb)⟫_ℂ = _
        rw [residualTailIsometry_apply_sqrt, residualTailIsometry_apply_sqrt]
      _ = ⟪Q.adjoint (P (Q (V ha))), V hb⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left Q (V hb) _).symm
      _ = ⟪P (V ha), V hb⟫_ℂ := by
        have hQsa : Q.adjoint = Q :=
          (ContinuousLinearMap.star_eq_adjoint Q).symm.trans
            (isStarProjection_dilationStepTailProj A n).isSelfAdjoint
        rw [hQsa]
        change ⟪(Q * P * Q) (V ha), V hb⟫_ℂ = _
        rw [hQP, hPQ]
      _ = ⟪(V.toContinuousLinearMap.adjoint ∘L P ∘L V.toContinuousLinearMap) ha, hb⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left V.toContinuousLinearMap hb _).symm
      _ = ⟪extractedSeq A n ha, hb⟫_ℂ := by rw [hVP]
  rw [hlhs, hrhs]

/-- Equation (`eq:2-5`): `S_n (1 - A_n) |_{H_n} = U_n^* Q_{n+1} U_n`. -/
theorem compressionSubmodule_one_sub_eq_residualTailIsometry {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (1 - A n) =
      (residualTailIsometry hA hlim n).toContinuousLinearMap.adjoint ∘L
        dilationTailProj A n ∘L
        (residualTailIsometry hA hlim n).toContinuousLinearMap := by
  let U := (residualTailIsometry hA hlim n).toContinuousLinearMap
  have hsum_comp :
      ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (A n) +
        ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (1 - A n) = 1 := by
    ext x : 1
    refine Subtype.ext ?_
    simp only [add_apply, ContinuousLinearMap.compressionSubmodule_apply,
      one_apply_eq_self (x := (x : H)),
      Submodule.coe_orthogonalProjectionOnto_apply, sub_apply, ← map_add, add_sub_cancel]
    exact Submodule.starProjection_eq_self_iff.mpr x.2
  have hU_isom : U.adjoint ∘L U = 1 := by
    ext x : 1
    apply ext_inner_right ℂ
    intro y
    calc
      ⟪(U.adjoint ∘L U) x, y⟫_ℂ = ⟪U x, U y⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left U y (U x)
      _ = ⟪x, y⟫_ℂ := (residualTailIsometry hA hlim n).inner_map_map x y
  have hQ_split : dilationTailProj A n = dilationStepTailProj A n - dilationCoordProj A n :=
    eq_sub_of_add_eq' (dilationStepTailProj_eq_add_succ A n).symm
  have hQU : dilationStepTailProj A n ∘L U = U := by
    ext x : 1
    obtain ⟨y, hy⟩ := dilationResidualSubspace_le_range_dilationStepTailProj A hA hlim n
      (by rw [← range_residualTailIsometry hA hlim n]; exact ⟨x, rfl⟩)
    have hy' : dilationStepTailProj A n y = U x := hy
    change dilationStepTailProj A n (U x) = U x
    rw [← hy']
    exact congrArg (fun f : dilationSpace A →L[ℂ] dilationSpace A ↦ f y)
      (isStarProjection_dilationStepTailProj A n).isIdempotentElem
  calc
    ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (1 - A n) =
        1 - ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (A n) :=
      eq_sub_of_add_eq' hsum_comp
    _ = U.adjoint ∘L U - U.adjoint ∘L dilationCoordProj A n ∘L U := by
      rw [hU_isom, compressionSubmodule_eq_residualTailIsometry hA hlim n]
    _ = U.adjoint ∘L (dilationStepTailProj A n ∘L U) -
          U.adjoint ∘L dilationCoordProj A n ∘L U := by
      rw [hQU]
    _ = U.adjoint ∘L (dilationStepTailProj A n - dilationCoordProj A n) ∘L U := by
      ext x : 1; simp [sub_apply]
    _ = U.adjoint ∘L dilationTailProj A n ∘L U := by rw [← hQ_split]

/-- First identity of (`eq:2-6`): `T_n = R_n^{1/2} U_n^* P_n U_n R_n^{1/2}`. -/
theorem extractedSeq_eq_residualTailIsometry {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    extractedSeq A n =
      (residualSqrtCorestr A n).adjoint ∘L
        ((residualTailIsometry hA hlim n).toContinuousLinearMap.adjoint ∘L
          dilationCoordProj A n ∘L
          (residualTailIsometry hA hlim n).toContinuousLinearMap) ∘L
        residualSqrtCorestr A n := by
  rw [← compressionSubmodule_eq_residualTailIsometry hA hlim n]
  ext h; apply ext_inner_right ℂ; intro k
  calc
    ⟪extractedSeq A n h, k⟫_ℂ =
        ⟪(CFC.sqrt (residualSeq A n)).adjoint (A n (CFC.sqrt (residualSeq A n) h)), k⟫_ℂ := by
      rw [sqrt_adjoint_eq, extractedSeq_def]; rfl
    _ = ⟪A n (CFC.sqrt (residualSeq A n) h), CFC.sqrt (residualSeq A n) k⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left _ k _
    _ = ⟪ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (A n)
          (residualSqrtCorestr A n h), residualSqrtCorestr A n k⟫_ℂ := by
      rw [ContinuousLinearMap.compressionSubmodule_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]; rfl
    _ = ⟪((residualSqrtCorestr A n).adjoint ∘L
          ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (A n) ∘L
          residualSqrtCorestr A n) h, k⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (residualSqrtCorestr A n) k _).symm

/-- Second identity of (`eq:2-6`): `R_{n+1} = R_n^{1/2} U_n^* Q_{n+1} U_n R_n^{1/2}`. -/
theorem residualSeq_succ_eq_residualTailIsometry {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    residualSeq A (n + 1) =
      (residualSqrtCorestr A n).adjoint ∘L
        ((residualTailIsometry hA hlim n).toContinuousLinearMap.adjoint ∘L
          dilationTailProj A n ∘L
          (residualTailIsometry hA hlim n).toContinuousLinearMap) ∘L
        residualSqrtCorestr A n := by
  rw [← compressionSubmodule_one_sub_eq_residualTailIsometry hA hlim n]
  ext h; apply ext_inner_right ℂ; intro k
  calc
    ⟪residualSeq A (n + 1) h, k⟫_ℂ =
        ⟪(CFC.sqrt (residualSeq A n)).adjoint ((1 - A n) (CFC.sqrt (residualSeq A n) h)),
          k⟫_ℂ := by
      rw [sqrt_adjoint_eq, residualSeq_succ]; rfl
    _ = ⟪(1 - A n) (CFC.sqrt (residualSeq A n) h), CFC.sqrt (residualSeq A n) k⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left _ k _
    _ = ⟪ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (1 - A n)
          (residualSqrtCorestr A n h), residualSqrtCorestr A n k⟫_ℂ := by
      rw [ContinuousLinearMap.compressionSubmodule_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]; rfl
    _ = ⟪((residualSqrtCorestr A n).adjoint ∘L
          ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (1 - A n) ∘L
          residualSqrtCorestr A n) h, k⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (residualSqrtCorestr A n) k _).symm

end TailIsometries

end Papers.arxiv_2605_17592
