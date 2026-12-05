module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sreejith Siju and Bentuo Zheng,
"Ball covering property on operators and Calkin algebras", arXiv:2607.14879 (v1),
https://arxiv.org/abs/2607.14879. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.BallCovering.BasisConstants
public import PaperLib.Analysis.BallCovering.Defs
public import PaperLib.Analysis.Fredholm.CalkinAlgebra

import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Failure of the Ball Covering Property on Calkin Algebras

This module formalizes Section 2 of Sreejith Siju and Bentuo Zheng, *"Ball covering property on
operators and Calkin algebras"* (`arXiv:2607.14879v1`), establishing that the Calkin algebra
`ContinuousLinearMap.CalkinAlgebra 𝕜 X` of bounded linear operators modulo compact operators fails
the ball covering property (`NormedSpace.HasBallCoveringProperty`) across two main classes of
infinite-dimensional Banach spaces over `ℝ` or `ℂ`:

1. **Property (E) and complemented subspaces with shrinking bases**:
   - `Papers.arxiv_2607_14879.HasPropertyE`: every bounded operator `T : X →L[𝕜] X` admits a
     unit-norm weakly null sequence `(x_n)` in `X` with `‖T (x_n)‖ → T.essentialNorm`.
   - `Papers.arxiv_2607_14879.hasPropertyE_of_isOneComplemented`: every infinite-dimensional
     `1`-complemented subspace `X` of a Banach space `Y` with a bimonotone shrinking Schauder basis
     satisfies `HasPropertyE 𝕜 X`.
   - `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_of_closedComplemented`: if
     `X` is an infinite-dimensional complemented subspace of a Banach space `Y` with a shrinking
     unconditional Schauder basis and `X` has Property (E), then `CalkinAlgebra 𝕜 X` fails the ball
     covering property.
   - `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_of_isOneComplemented`:
     consequently, if `X` is an infinite-dimensional `1`-complemented subspace of a Banach space `Y`
     with a shrinking `1`-unconditional Schauder basis, then `CalkinAlgebra 𝕜 X` fails the ball
     covering property.
2. **Banach spaces with `1`-unconditional bases (without shrinkingness)**:
   - `Papers.arxiv_2607_14879.tendsto_norm_id_sub_proj_comp_of_isCompactOperator`: for any
     Schauder basis `b` of a Banach space `X` and compact operator `K : X →L[𝕜] X`,
     `‖(id - b.proj n).comp K‖ → 0`.
   - `Papers.arxiv_2607_14879.exists_isBlockSequence_tendsto_essentialNorm_of_isBimonotone`: for
     any bimonotone Schauder basis `b` of a Banach space `X` and `T : X →L[𝕜] X`, there exist a
     unit-norm block sequence `(x_n)` and a strictly increasing index sequence `(k_n)` with
     `‖(id - b.proj (k_n)) (T (x_n))‖ → T.essentialNorm`.
   - `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra`: if a Banach space `X`
     admits an `ℕ`-indexed unconditional Schauder basis with unconditional constant `1`, then
     `CalkinAlgebra 𝕜 X` fails the ball covering property.
3. **Concrete instantiations and finite-dimensional sharpness**:
   - `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_lp`,
     `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_lp_one`, and
     `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_zeroAtInfty` instantiate
     the failure of the ball covering property on `CalkinAlgebra 𝕜 ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`,
     including the non-shrinking endpoint `ℓ^1(ℕ, ℝ)`) and `CalkinAlgebra 𝕜 C₀(ℕ, 𝕜)`.
   - `Papers.arxiv_2607_14879.exists_infiniteDimensional_isOneComplemented_lp_two_witness`
     exhibits a proper infinite-dimensional `1`-complemented subspace of `ℓ^2(ℕ, ℝ)` satisfying all
     hypotheses of the shrinking-basis theorems simultaneously.
   - `Papers.arxiv_2607_14879.exists_isOneComplemented_finiteDimensional_counterexample`
     demonstrates that a `1`-dimensional `1`-complemented subspace of `ℓ^2(ℕ, ℝ)` fails
     `HasPropertyE ℝ X` while its Calkin algebra is trivial and therefore satisfies
     `HasBallCoveringProperty`.

## Main declarations

* `Papers.arxiv_2607_14879.HasPropertyE`, `Papers.arxiv_2607_14879.hasPropertyE_def`,
  `Papers.arxiv_2607_14879.hasPropertyE_iff`
* `Papers.arxiv_2607_14879.hasPropertyE_of_isOneComplemented`
* `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_of_closedComplemented`
* `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_of_isOneComplemented`
* `Papers.arxiv_2607_14879.exists_isOneComplemented_finiteDimensional_counterexample`
* `Papers.arxiv_2607_14879.tendsto_norm_id_sub_proj_comp_of_isCompactOperator`
* `Papers.arxiv_2607_14879.exists_isBlockSequence_tendsto_essentialNorm_of_isBimonotone`
* `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra`
* `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_lp`,
  `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_lp_one`,
  `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_zeroAtInfty`,
  `Papers.arxiv_2607_14879.exists_infiniteDimensional_isOneComplemented_lp_two_witness`

## Source correspondence

Corresponds to Section 2 ("BCP of Calkin Algebra") of `arXiv:2607.14879v1`:
* Section 2 unlabelled `definition` (Property (E)): `Papers.arxiv_2607_14879.HasPropertyE`,
  `Papers.arxiv_2607_14879.hasPropertyE_def`, `Papers.arxiv_2607_14879.hasPropertyE_iff`.
* Lemma: `Papers.arxiv_2607_14879.hasPropertyE_of_isOneComplemented` (with
  explicit `¬ FiniteDimensional 𝕜 X` hypothesis).
* Theorem:
  `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_of_closedComplemented`.
* Section 2 unlabelled `corollary`:
  `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_of_isOneComplemented` (with
  explicit `¬ FiniteDimensional 𝕜 X` hypothesis), paired with
  `Papers.arxiv_2607_14879.exists_isOneComplemented_finiteDimensional_counterexample`.
* Lemma:
  `Papers.arxiv_2607_14879.tendsto_norm_id_sub_proj_comp_of_isCompactOperator`.
* Lemma:
  `Papers.arxiv_2607_14879.exists_isBlockSequence_tendsto_essentialNorm_of_isBimonotone`.
* Theorem:
  `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra`, instantiated on `ℓ^p` and
  `c_0` by `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_lp`,
  `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_lp_one`, and
  `Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_zeroAtInfty`.

## Formalization Notes

In `arXiv:2607.14879v1` Section 2, Lemma and the unlabelled corollary following
Theorem omit the hypothesis `¬ FiniteDimensional 𝕜 X` that is stated explicitly in
Theorem. On any nonzero finite-dimensional normed space `X` over `ℝ` or `ℂ`, weak
convergence coincides with norm convergence, so no sequence of unit vectors can be weakly null and
`Papers.arxiv_2607_14879.HasPropertyE 𝕜 X` fails (already at `T = 0`), while every continuous
linear operator on `X` is compact so `ContinuousLinearMap.CalkinAlgebra 𝕜 X` is a subsingleton and
vacuously satisfies `NormedSpace.HasBallCoveringProperty`. Both statements hold as written once
`hinf : ¬ FiniteDimensional 𝕜 X` is included
(`Papers.arxiv_2607_14879.hasPropertyE_of_isOneComplemented` and
`Papers.arxiv_2607_14879.not_hasBallCoveringProperty_calkinAlgebra_of_isOneComplemented`), and
`Papers.arxiv_2607_14879.exists_isOneComplemented_finiteDimensional_counterexample` records the
concrete `1`-dimensional counterexample in `ℓ^2(ℕ, ℝ)` under standard Lean axioms.
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

namespace Papers.arxiv_2607_14879

/-! ### Private analytic and combinatorial helpers -/

section PrivateHelpers

private lemma norm_inv_norm_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {z : E} (hz : z ≠ 0) :
    ‖((‖z‖ : ℝ) : 𝕜)⁻¹ • z‖ = 1 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private lemma exists_norm_eq_one_lt_norm_apply {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : E →L[𝕜] F) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < ‖A‖) :
    ∃ u : E, ‖u‖ = 1 ∧ c < ‖A u‖ := by
  by_contra! hle
  have hbound : ‖A‖ ≤ c := A.opNorm_le_bound hc0 fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := ((‖v‖ : ℝ) : 𝕜)⁻¹ • v
      have hu1 : ‖u‖ = 1 := norm_inv_norm_smul hv
      have huv : v = ((‖v‖ : ℝ) : 𝕜) • u := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hv_pos.ne'), one_smul]
      calc ‖A v‖ = ‖((‖v‖ : ℝ) : 𝕜) • A u‖ := by rw [← map_smul, ← huv]
        _ = ‖v‖ * ‖A u‖ := by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hv_pos]
        _ ≤ ‖v‖ * c := mul_le_mul_of_nonneg_left (hle u hu1) hv_pos.le
        _ = c * ‖v‖ := mul_comm _ _
  linarith

private noncomputable def indicatorLp {β 𝕜 : Type*} [NontriviallyNormedField 𝕜] (S : Set β)
    [DecidablePred (· ∈ S)] : ℓ^∞(β, 𝕜) :=
  ⟨fun i ↦ if i ∈ S then 1 else 0, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩

@[simp]
private lemma indicatorLp_apply {β 𝕜 : Type*} [NontriviallyNormedField 𝕜] (S : Set β)
    [DecidablePred (· ∈ S)] (i : β) :
    indicatorLp (𝕜 := 𝕜) S i = if i ∈ S then 1 else 0 := rfl

private lemma norm_indicatorLp_le_one {β 𝕜 : Type*} [NontriviallyNormedField 𝕜] (S : Set β)
    [DecidablePred (· ∈ S)] :
    ‖indicatorLp (𝕜 := 𝕜) S‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun i ↦ by
    rw [indicatorLp_apply]; split_ifs <;> simp

private lemma hasFiniteRange_schauderProj {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (b : SchauderBasis 𝕜 E) (n : ℕ) :
    ((b.proj n : E →L[𝕜] E) : E →ₗ[𝕜] E).HasFiniteRange := by
  have hle : LinearMap.range ((b.proj n : E →L[𝕜] E) : E →ₗ[𝕜] E) ≤
      Submodule.span 𝕜 (b '' (Finset.range n : Set ℕ)) := by
    rintro y ⟨x, rfl⟩
    change b.proj n x ∈ Submodule.span 𝕜 (b '' (Finset.range n : Set ℕ))
    rw [SchauderBasis.proj_apply]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (b '' (Finset.range n : Set ℕ))) :=
    FiniteDimensional.span_of_finite 𝕜 ((Finset.finite_toSet (Finset.range n)).image b)
  exact Module.Finite.iff_fg.mp
    (FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))

private lemma isCompactOperator_schauderProj {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (b : SchauderBasis 𝕜 E) (n : ℕ) :
    IsCompactOperator (b.proj n) :=
  (hasFiniteRange_schauderProj b n).isCompactOperator

private lemma strictMono_nat_pair_right (n : ℕ) : StrictMono (Nat.pair n) :=
  fun _ _ h ↦ Nat.pair_lt_pair_right n h

private lemma tendsto_one_div_add_one :
    Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_finset_sum_zero {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {g : ι → ℕ → E}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

end PrivateHelpers

/-! ### Property (E) and `1`-complemented subspaces -/

/-- A normed space `X` over `𝕜` has **Property (E)** if every continuous linear endomorphism
`T : X →L[𝕜] X` admits a normalized weakly null sequence `x : ℕ → X` along which `‖T (x n)‖`
converges to `T.essentialNorm`. -/
def HasPropertyE (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ T : X →L[𝕜] X, ∃ x : ℕ → X, (∀ n, ‖x n‖ = 1) ∧
    (∀ φ : StrongDual 𝕜 X, Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 T.essentialNorm)

/-- Definitional unfolding of `HasPropertyE`. -/
theorem hasPropertyE_def (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    HasPropertyE 𝕜 X =
      (∀ T : X →L[𝕜] X, ∃ x : ℕ → X, (∀ n, ‖x n‖ = 1) ∧
        (∀ φ : StrongDual 𝕜 X, Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 T.essentialNorm)) := by
  rfl

/-- Characterization of `HasPropertyE`. -/
@[simp, grind =]
theorem hasPropertyE_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    HasPropertyE 𝕜 X ↔
      ∀ T : X →L[𝕜] X, ∃ x : ℕ → X, (∀ n, ‖x n‖ = 1) ∧
        (∀ φ : StrongDual 𝕜 X, Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 T.essentialNorm) := by
  rfl

private lemma exists_nonzero_ker_proj_of_not_finiteDimensional {𝕜 Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Submodule 𝕜 Y} (hinf : ¬ FiniteDimensional 𝕜 X) (b : SchauderBasis 𝕜 Y) (n : ℕ) :
    ∃ v : X, v ≠ 0 ∧ b.proj n (v : Y) = 0 := by
  by_contra! hall
  have : FiniteDimensional 𝕜 (b.proj n).toLinearMap.range :=
    Module.Finite.iff_fg.mpr (hasFiniteRange_schauderProj b n)
  let L : X →ₗ[𝕜] (b.proj n).toLinearMap.range :=
    (b.proj n).toLinearMap.rangeRestrict.comp X.subtype
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun v hv ↦ by
    by_contra hv0
    exact hall v hv0 (congrArg Subtype.val hv)
  exact hinf (FiniteDimensional.of_injective L hinj)

private lemma tendsto_weak_zero_of_proj_tail {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {X : Submodule 𝕜 Y} (P : Y →L[𝕜] X) (b : SchauderBasis 𝕜 Y) (hb_sh : b.IsShrinking)
    {u : ℕ → Y} {C : ℝ} (hu_norm : ∀ n, ‖u n‖ ≤ C) (φ : StrongDual 𝕜 X) :
    Tendsto (fun n ↦ φ (P ((ContinuousLinearMap.id 𝕜 Y - b.proj n) (u n)))) atTop (𝓝 0) := by
  let ψ : StrongDual 𝕜 Y := φ.comp P
  have hψ : Tendsto (fun n ↦ ‖ψ - ψ.comp (b.proj n)‖) atTop (𝓝 0) := by
    simpa [sub_self] using
      ((tendsto_const_nhds (x := ψ)).sub (b.isShrinking_iff_tendsto_comp_proj.mp hb_sh ψ)).norm
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) (by simpa using hψ.mul_const (max C 0)))
  have heq : φ (P ((ContinuousLinearMap.id 𝕜 Y - b.proj n) (u n))) =
      (ψ - ψ.comp (b.proj n)) (u n) := by
    simp [ψ]
  rw [heq]
  exact ((ψ - ψ.comp (b.proj n)).le_opNorm (u n)).trans
    (mul_le_mul_of_nonneg_left ((hu_norm n).trans (le_max_left C 0)) (norm_nonneg _))

/-- Every infinite-dimensional `1`-complemented subspace `X` of a Banach space `Y` over `ℝ` or `ℂ`
admitting a bimonotone shrinking Schauder basis `b` satisfies `HasPropertyE 𝕜 X`. -/
theorem hasPropertyE_of_isOneComplemented {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {X : Submodule 𝕜 Y} (hX : X.IsOneComplemented) (hinf : ¬ FiniteDimensional 𝕜 X)
    (b : SchauderBasis 𝕜 Y) (hb_bi : b.IsBimonotone) (hb_sh : b.IsShrinking) :
    HasPropertyE 𝕜 X := by
  have : CompleteSpace X := hX.completeSpace
  obtain ⟨P, hP_id, hP_norm⟩ := Submodule.isOneComplemented_iff.mp hX
  rw [hasPropertyE_iff]
  intro T
  by_cases hT : IsCompactOperator T
  · choose v hv_ne hv_proj using exists_nonzero_ker_proj_of_not_finiteDimensional hinf b
    let x : ℕ → X := fun n ↦ ((‖v n‖ : ℝ) : 𝕜)⁻¹ • v n
    have hx_norm (n : ℕ) : ‖x n‖ = 1 := norm_inv_norm_smul (hv_ne n)
    have hx_weak (φ : StrongDual 𝕜 X) : Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0) := by
      have htail := tendsto_weak_zero_of_proj_tail P b hb_sh (u := fun n ↦ (x n : Y)) (C := 1)
        (fun n ↦ (hx_norm n).le) φ
      refine htail.congr fun n ↦ ?_
      have hp0 : b.proj n (x n : Y) = 0 := by simp [x, hv_proj n]
      simp [hp0, hP_id (x n)]
    refine ⟨x, hx_norm, hx_weak, ?_⟩
    rw [ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator hT]
    exact hT.tendsto_norm_zero_of_weak_null ⟨1, fun n ↦ (hx_norm n).le⟩ hx_weak
  · have hTe_pos : 0 < T.essentialNorm :=
      T.essentialNorm_nonneg.lt_of_ne' (mt ContinuousLinearMap.essentialNorm_eq_zero_iff.mp hT)
    let Q (n : ℕ) : Y →L[𝕜] Y := ContinuousLinearMap.id 𝕜 Y - b.proj n
    let R (n : ℕ) : X →L[𝕜] X := P.comp ((Q n).comp X.subtypeL)
    let ε (n : ℕ) : ℝ := min (T.essentialNorm / 2) (1 / (n + 1 : ℝ))
    have hε_pos (n : ℕ) : 0 < ε n := lt_min (half_pos hTe_pos) (by positivity)
    have hε_le (n : ℕ) : ε n ≤ T.essentialNorm / 2 := min_le_left _ _
    have hε_zero : Tendsto ε atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ min_le_right _ _) tendsto_one_div_add_one
    have hTR_ge (n : ℕ) : T.essentialNorm ≤ ‖T.comp (R n)‖ := by
      let Kn : X →L[𝕜] X := T.comp (P.comp ((b.proj n).comp X.subtypeL))
      have hKn : IsCompactOperator Kn :=
        (((isCompactOperator_schauderProj b n).comp_clm X.subtypeL).clm_comp P).clm_comp T
      have hsub : T - Kn = T.comp (R n) := by
        ext w; simp [Kn, R, Q, hP_id w]
      calc T.essentialNorm = (T - Kn).essentialNorm :=
            (T.essentialNorm_sub_of_isCompactOperator hKn).symm
        _ = (T.comp (R n)).essentialNorm := by rw [hsub]
        _ ≤ ‖T.comp (R n)‖ := ContinuousLinearMap.essentialNorm_le_opNorm _
    have hex_y (n : ℕ) : ∃ y : X, ‖y‖ = 1 ∧ T.essentialNorm - ε n < ‖(T.comp (R n)) y‖ :=
      exists_norm_eq_one_lt_norm_apply (T.comp (R n)) (by linarith [hε_le n])
        (by linarith [hTR_ge n, hε_pos n])
    choose y hy_norm hy_gt using hex_y
    let z (n : ℕ) : X := R n (y n)
    have hz_gt (n : ℕ) : T.essentialNorm / 2 < ‖T (z n)‖ := by
      have := hy_gt n; have := hε_le n
      change T.essentialNorm - ε n < ‖T (z n)‖ at *; linarith
    have hz_pos (n : ℕ) : 0 < ‖z n‖ := by
      by_contra! hz0
      have h0 : z n = 0 := norm_le_zero_iff.mp hz0
      have := hz_gt n; simp [h0] at this; linarith
    have hz_le_one (n : ℕ) : ‖z n‖ ≤ 1 := by
      calc ‖z n‖ = ‖P (Q n (y n : Y))‖ := rfl
        _ ≤ ‖P‖ * ‖Q n (y n : Y)‖ := P.le_opNorm _
        _ ≤ 1 * (‖Q n‖ * ‖(y n : Y)‖) := mul_le_mul hP_norm ((Q n).le_opNorm _)
            (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hb_bi.norm_id_sub_proj_le_one n) (hy_norm n).le
              (norm_nonneg _) zero_le_one)
            zero_le_one
        _ = 1 := by ring
    have hT_pos : 0 < ‖T‖ := by
      by_contra! hT0
      have := (T.le_opNorm (z 0)).trans (mul_nonpos_of_nonpos_of_nonneg hT0 (norm_nonneg _))
      linarith [hz_gt 0]
    have hz_inv_bdd (n : ℕ) : ‖z n‖⁻¹ ≤ ‖T‖ / (T.essentialNorm / 2) := by
      have hlow : (T.essentialNorm / 2) / ‖T‖ ≤ ‖z n‖ :=
        (div_le_iff₀' hT_pos).mpr ((hz_gt n).le.trans (T.le_opNorm (z n)))
      simpa [inv_div] using inv_anti₀ (div_pos (half_pos hTe_pos) hT_pos) hlow
    let x (n : ℕ) : X := ((‖z n‖ : ℝ) : 𝕜)⁻¹ • z n
    have hx_norm (n : ℕ) : ‖x n‖ = 1 := norm_inv_norm_smul (norm_pos_iff.mp (hz_pos n))
    have hx_weak (φ : StrongDual 𝕜 X) : Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0) := by
      have hz_w : Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_weak_zero_of_proj_tail P b hb_sh (u := fun n ↦ (y n : Y)) (C := 1)
            (fun n ↦ (hy_norm n).le) φ)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (by simpa using hz_w.const_mul (‖T‖ / (T.essentialNorm / 2))))
      rw [show φ (x n) = ((‖z n‖ : ℝ) : 𝕜)⁻¹ * φ (z n) by simp [x], norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos (hz_pos n)]
      exact mul_le_mul_of_nonneg_right (hz_inv_bdd n) (norm_nonneg _)
    refine ⟨x, hx_norm, hx_weak, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
    obtain ⟨L, hL_comp, hTL_lt⟩ := ContinuousLinearMap.essentialNorm_lt_iff.mp
      (lt_add_of_pos_right T.essentialNorm (half_pos hδ))
    have hLx : Tendsto (fun n ↦ ‖L (x n)‖) atTop (𝓝 0) :=
      hL_comp.tendsto_norm_zero_of_weak_null ⟨1, fun n ↦ (hx_norm n).le⟩ hx_weak
    have hev₁ : ∀ᶠ n in atTop, ε n < δ := hε_zero.eventually (gt_mem_nhds hδ)
    have hev₂ : ∀ᶠ n in atTop, ‖L (x n)‖ < δ / 2 := hLx.eventually (gt_mem_nhds (half_pos hδ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev₁.and hev₂)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hε_lt, hLn_lt⟩ := hN n hn
    have hlow : T.essentialNorm - δ < ‖T (x n)‖ := by
      have h1 : 1 ≤ ‖z n‖⁻¹ := (one_le_inv₀ (hz_pos n)).mpr (hz_le_one n)
      have hTx : ‖T (z n)‖ ≤ ‖T (x n)‖ := by
        rw [show T (x n) = ((‖z n‖ : ℝ) : 𝕜)⁻¹ • T (z n) by simp [x], norm_smul, norm_inv,
          RCLike.norm_ofReal, abs_of_pos (hz_pos n)]
        simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (T (z n)))
      have hgt := hy_gt n
      change T.essentialNorm - ε n < ‖T (z n)‖ at hgt
      linarith
    have hhigh : ‖T (x n)‖ < T.essentialNorm + δ := by
      calc ‖T (x n)‖ = ‖(T - L) (x n) + L (x n)‖ := by simp
        _ ≤ ‖(T - L) (x n)‖ + ‖L (x n)‖ := norm_add_le _ _
        _ ≤ ‖T - L‖ * ‖x n‖ + ‖L (x n)‖ := add_le_add ((T - L).le_opNorm _) le_rfl
        _ = ‖T - L‖ + ‖L (x n)‖ := by rw [hx_norm n, mul_one]
        _ < (T.essentialNorm + δ / 2) + δ / 2 := add_lt_add hTL_lt hLn_lt
        _ = T.essentialNorm + δ := by ring
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-! ### Failure of BCP for Calkin algebras under shrinking unconditional ambient bases -/

private lemma separableSpace_strongDual_of_closedComplemented {𝕜 Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Submodule 𝕜 Y} (hX : X.ClosedComplemented)
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 Y)] :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 X) := by
  obtain ⟨P, hP⟩ := hX
  let res : StrongDual 𝕜 Y → StrongDual 𝕜 X := fun ψ ↦ ψ.comp X.subtypeL
  have hcont : Continuous res := (LipschitzWith.of_dist_le_mul (K := 1) fun ψ₁ ψ₂ ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦
      (ψ₁ - ψ₂).le_opNorm (x : Y)).continuous
  have hsurj : Function.Surjective res := fun φ ↦
    ⟨φ.comp P, ContinuousLinearMap.ext fun x ↦ congrArg φ (hP x)⟩
  exact hsurj.denseRange.separableSpace hcont

private lemma exists_upper_bound_of_mem_span_gt {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] (f : ℕ → E) (N : ℕ) {u : E} (hu : u ∈ Submodule.span 𝕜 (f '' {j | N < j})) :
    ∃ M, N + 1 ≤ M ∧ u ∈ Submodule.span 𝕜 (f '' {j | N + 1 ≤ j ∧ j ≤ M}) := by
  induction hu using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨j, hj, rfl⟩ := hm
    exact ⟨j, hj, Submodule.subset_span ⟨j, ⟨hj, le_rfl⟩, rfl⟩⟩
  | zero => exact ⟨N + 1, le_rfl, Submodule.zero_mem _⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁, hu₁⟩ := ih₁
    obtain ⟨M₂, hM₂, hu₂⟩ := ih₂
    refine ⟨max M₁ M₂, hM₁.trans (le_max_left _ _), add_mem
      (Submodule.span_mono (by
        rintro _ ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨j, ⟨hj1, hj2.trans (le_max_left _ _)⟩, rfl⟩) hu₁)
      (Submodule.span_mono (by
        rintro _ ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨j, ⟨hj1, hj2.trans (le_max_right _ _)⟩, rfl⟩) hu₂)⟩
  | smul c _ _ ih =>
    obtain ⟨M, hM, hu'⟩ := ih
    exact ⟨M, hM, Submodule.smul_mem _ c hu'⟩

private lemma exists_span_block_approx_essentialNorm {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {f : ℕ → X} {f_coord : ℕ → StrongDual 𝕜 X}
    (hf : NormedSpace.IsShrinkingMarkushevichBasis f f_coord)
    (hE : HasPropertyE 𝕜 X) (A : X →L[𝕜] X) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m M : ℕ, ∃ y : X, N < m ∧ m ≤ M ∧ ‖y‖ = 1 ∧
      y ∈ Submodule.span 𝕜 (f '' {i | m ≤ i ∧ i ≤ M}) ∧
      |‖A y‖ - A.essentialNorm| < δ := by
  obtain ⟨z, hz_norm, hz_weak, hz_A⟩ := hasPropertyE_iff.mp hE A
  let η : ℝ := min (1 / 4) (δ / (4 * (‖A‖ + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_A : (‖A‖ + 1) * (2 * η) ≤ δ / 2 := by
    have hle : η ≤ δ / (4 * (‖A‖ + 1)) := min_le_right _ _
    have hpos : 0 < ‖A‖ + 1 := by positivity
    calc (‖A‖ + 1) * (2 * η) ≤ (‖A‖ + 1) * (2 * (δ / (4 * (‖A‖ + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = δ / 2 := by field_simp; ring
  let p : ℕ → X := fun r ↦ ∑ i ∈ Finset.Iic N, f_coord i (z r) • f i
  have hp_zero : Tendsto p atTop (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.Iic N) fun i _ ↦
      by simpa using (hz_weak (f_coord i)).smul_const (f i)
  have hev₁ : ∀ᶠ r in atTop, ‖p r‖ < η / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hp_zero).eventually (gt_mem_nhds (half_pos hη_pos))
  have hev₂ : ∀ᶠ r in atTop, |‖A (z r)‖ - A.essentialNorm| < δ / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hz_A (δ / 2) (half_pos hδ)
  obtain ⟨r, hpr_lt, hAzr_lt⟩ := (hev₁.and hev₂).exists
  let w : X := z r - p r
  have hw_clos : w ∈ (Submodule.span 𝕜 (f '' {j | N < j})).topologicalClosure := by
    rw [hf.isMarkushevichBasis.closure_span_gt_eq_iInter_ker N]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    intro i hi
    change f_coord i (z r - ∑ j ∈ Finset.Iic N, f_coord j (z r) • f j) = 0
    simp only [map_sub, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [hf.isMarkushevichBasis.isBiorthogonal.apply_ne hji.symm])
      (fun hnot ↦ (hnot hi).elim)]
    simp [hf.isMarkushevichBasis.isBiorthogonal.apply_same]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw_clos
  obtain ⟨u, hu_span, hwu⟩ := Metric.mem_closure_iff.mp hw_clos (η / 2) (half_pos hη_pos)
  rw [dist_eq_norm] at hwu
  have hzu : ‖z r - u‖ < η := by
    rw [show z r - u = p r + (w - u) by dsimp only [w]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith [hpr_lt, hwu])
  have hu_gt : 1 - η < ‖u‖ := by
    have htri : ‖z r‖ ≤ ‖z r - u‖ + ‖u‖ := norm_le_norm_sub_add (z r) u
    rw [hz_norm r] at htri; linarith
  have hu_lt : ‖u‖ < 1 + η := by
    have htri : ‖u‖ ≤ ‖u - z r‖ + ‖z r‖ := norm_le_norm_sub_add u (z r)
    rw [norm_sub_rev, hz_norm r] at htri; linarith
  have hu_pos : 0 < ‖u‖ := by linarith [hη_quarter]
  obtain ⟨M, hM, hu_fin⟩ := exists_upper_bound_of_mem_span_gt f N hu_span
  let y : X := ((‖u‖ : ℝ) : 𝕜)⁻¹ • u
  have hy_norm : ‖y‖ = 1 := norm_inv_norm_smul (norm_pos_iff.mp hu_pos)
  have huy : ‖u - y‖ < η := by
    have heq : u - y = (((‖u‖ - 1 : ℝ) : 𝕜)) • y := by
      rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
      congr 1
      dsimp only [y]
      rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hu_pos.ne'), one_smul]
    rw [heq, norm_smul, RCLike.norm_ofReal, hy_norm, mul_one, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hzy : ‖y - z r‖ < 2 * η := by
    rw [norm_sub_rev, show z r - y = (z r - u) + (u - y) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith [hzu, huy])
  have hAy_zr : |‖A y‖ - ‖A (z r)‖| ≤ δ / 2 := by
    calc |‖A y‖ - ‖A (z r)‖| ≤ ‖A y - A (z r)‖ := abs_norm_sub_norm_le _ _
      _ = ‖A (y - z r)‖ := by rw [← map_sub]
      _ ≤ ‖A‖ * ‖y - z r‖ := A.le_opNorm _
      _ ≤ (‖A‖ + 1) * (2 * η) := mul_le_mul (by linarith) hzy.le (norm_nonneg _) (by positivity)
      _ ≤ δ / 2 := hη_A
  refine ⟨N + 1, M, y, Nat.lt_succ_self N, hM, hy_norm, Submodule.smul_mem _ _ hu_fin, ?_⟩
  calc |‖A y‖ - A.essentialNorm|
      ≤ |‖A y‖ - ‖A (z r)‖| + |‖A (z r)‖ - A.essentialNorm| := by
        simpa using abs_add_le (‖A y‖ - ‖A (z r)‖) (‖A (z r)‖ - A.essentialNorm)
    _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hAy_zr hAzr_lt
    _ = δ := add_halves δ

private structure BlockApproxData {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (f : ℕ → X) (K : ℕ → X →L[𝕜] X) where
  m : ℕ → ℕ
  M : ℕ → ℕ
  y : ℕ → X
  intervals : ∀ r, m r ≤ M r ∧ M r < m (r + 1)
  norm_y : ∀ r, ‖y r‖ = 1
  mem_span : ∀ r, y r ∈ Submodule.span 𝕜 (f '' {i | m r ≤ i ∧ i ≤ M r})
  approx : ∀ r,
    |‖K (Nat.unpair r).1 (y r)‖ - (K (Nat.unpair r).1).essentialNorm| < 1 / (r + 1 : ℝ)

private lemma exists_blockApproxData {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {f : ℕ → X} {f_coord : ℕ → StrongDual 𝕜 X}
    (hf : NormedSpace.IsShrinkingMarkushevichBasis f f_coord)
    (hE : HasPropertyE 𝕜 X) (K : ℕ → X →L[𝕜] X) :
    Nonempty (BlockApproxData f K) := by
  classical
  have hstep (r N : ℕ) :=
    exists_span_block_approx_essentialNorm hf hE (K (Nat.unpair r).1) N
      (show (0 : ℝ) < 1 / (r + 1 : ℝ) by positivity)
  let stage : ℕ → ℕ × ℕ × X := Nat.rec
    (let c := hstep 0 0; (c.choose, c.choose_spec.choose, c.choose_spec.choose_spec.choose))
    (fun r prev ↦
      let c := hstep (r + 1) prev.2.1
      (c.choose, c.choose_spec.choose, c.choose_spec.choose_spec.choose))
  have hspec (r : ℕ) :
      (match r with | 0 => 0 | k + 1 => (stage k).2.1) < (stage r).1 ∧
      (stage r).1 ≤ (stage r).2.1 ∧ ‖(stage r).2.2‖ = 1 ∧
      (stage r).2.2 ∈ Submodule.span 𝕜 (f '' {i | (stage r).1 ≤ i ∧ i ≤ (stage r).2.1}) ∧
      |‖K (Nat.unpair r).1 (stage r).2.2‖ - (K (Nat.unpair r).1).essentialNorm| <
        1 / (r + 1 : ℝ) := by
    cases r with
    | zero => exact (hstep 0 0).choose_spec.choose_spec.choose_spec
    | succ k => exact (hstep (k + 1) (stage k).2.1).choose_spec.choose_spec.choose_spec
  exact ⟨{
    m := fun r ↦ (stage r).1
    M := fun r ↦ (stage r).2.1
    y := fun r ↦ (stage r).2.2
    intervals := fun r ↦ ⟨(hspec r).2.1, (hspec (r + 1)).1⟩
    norm_y := fun r ↦ (hspec r).2.2.1
    mem_span := fun r ↦ (hspec r).2.2.2.1
    approx := fun r ↦ (hspec r).2.2.2.2
  }⟩

private lemma proj_Icc_eq_sub {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (b : UnconditionalSchauderBasis ℕ 𝕜 Y)
    {m M : ℕ} (hmM : m ≤ M) (u : Y) :
    b.proj (Finset.Icc m M) u =
      b.toSchauderBasis.proj (M + 1) u - b.toSchauderBasis.proj m u := by
  rw [b.toSchauderBasis_proj, b.toSchauderBasis_proj, GeneralSchauderBasis.proj_apply,
    GeneralSchauderBasis.proj_apply, GeneralSchauderBasis.proj_apply]
  have hsub : Finset.range m ⊆ Finset.range (M + 1) :=
    Finset.range_mono (hmM.trans (Nat.le_succ M))
  have hsdiff : Finset.range (M + 1) \ Finset.range m = Finset.Icc m M := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]; omega
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

private lemma proj_Ioo_eq_sub {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (b : UnconditionalSchauderBasis ℕ 𝕜 Y)
    {M m' : ℕ} (hMm' : M + 1 ≤ m') (u : Y) :
    b.proj (Finset.Ioo M m') u =
      b.toSchauderBasis.proj m' u - b.toSchauderBasis.proj (M + 1) u := by
  rw [b.toSchauderBasis_proj, b.toSchauderBasis_proj, GeneralSchauderBasis.proj_apply,
    GeneralSchauderBasis.proj_apply, GeneralSchauderBasis.proj_apply]
  have hsub : Finset.range (M + 1) ⊆ Finset.range m' := Finset.range_mono hMm'
  have hsdiff : Finset.range m' \ Finset.range (M + 1) = Finset.Ioo M m' := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioo]; omega
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

private structure LacunaryData {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Submodule 𝕜 Y} (b : UnconditionalSchauderBasis ℕ 𝕜 Y) (f : ℕ → X) (y : ℕ → X) where
  m : ℕ → ℕ
  M : ℕ → ℕ
  t : ℕ → ℕ
  r : ℕ → ℕ
  strict_mM : ∀ j, m j < M j ∧ M j < m (j + 1)
  strict_t : StrictMono t
  strict_r : StrictMono r
  unpair_r : ∀ j, (Nat.unpair (r j)).1 = (Nat.unpair j).1
  err_x : ∀ j, ‖(y (r j) : Y) - b.proj (Finset.Icc (m j) (M j)) (y (r j) : Y)‖ < 1 / (j + 1 : ℝ)
  err_f : ∀ j, ‖(f (t j) : Y) - b.proj (Finset.Ioo (M j) (m (j + 1))) (f (t j) : Y)‖ <
    1 / (j + 1 : ℝ)

private lemma exists_lacunaryData {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {X : Submodule 𝕜 Y} (b : UnconditionalSchauderBasis ℕ 𝕜 Y)
    {f : ℕ → X} {f_coord : ℕ → StrongDual 𝕜 X} (hf_norm : ∀ i, ‖f i‖ = 1)
    (hf : NormedSpace.IsShrinkingMarkushevichBasis f f_coord)
    {K : ℕ → X →L[𝕜] X} (D : BlockApproxData f K) :
    Nonempty (LacunaryData b f D.y) := by
  classical
  have hy_block : NormedSpace.IsBlockSequence (𝕜 := 𝕜) f D.y :=
    NormedSpace.isBlockSequence_iff_exists_intervals.mpr ⟨D.m, D.M, D.intervals, D.mem_span⟩
  have hfY_weak (ψ : StrongDual 𝕜 Y) : Tendsto (fun t ↦ ψ (f t : Y)) atTop (𝓝 0) :=
    hf.tendsto_weak_zero ⟨1, fun i ↦ (hf_norm i).le⟩ (ψ.comp X.subtypeL)
  have hyY_weak (ψ : StrongDual 𝕜 Y) : Tendsto (fun r ↦ ψ (D.y r : Y)) atTop (𝓝 0) :=
    hf.tendsto_weak_zero_of_isBlockSequence hy_block ⟨1, fun r ↦ (D.norm_y r).le⟩
      (ψ.comp X.subtypeL)
  have hm_mono : StrictMono D.m :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (D.intervals r).1 (D.intervals r).2
  have hex_step (j mj rj : ℕ) :
      ∃ Mj tj mj1 rj1 : ℕ,
        mj < Mj ∧ Mj + 1 < mj1 ∧ D.M rj < tj ∧ rj < rj1 ∧ tj < D.m rj1 ∧
        (Nat.unpair rj1).1 = (Nat.unpair (j + 1)).1 ∧
        ‖(D.y rj : Y) - b.toSchauderBasis.proj (Mj + 1) (D.y rj : Y)‖ <
          (1 / (j + 1 : ℝ)) / 2 ∧
        ‖(f tj : Y) - b.proj (Finset.Ioo Mj mj1) (f tj : Y)‖ < 1 / (j + 1 : ℝ) ∧
        ‖b.toSchauderBasis.proj mj1 (D.y rj1 : Y)‖ < (1 / ((j + 1 : ℕ) + 1 : ℝ)) / 2 := by
    set εj : ℝ := 1 / (j + 1 : ℝ)
    have hεj : 0 < εj / 2 := by positivity
    have hlim_x : Tendsto (fun k ↦ ‖(D.y rj : Y) - b.toSchauderBasis.proj (k + 1) (D.y rj : Y)‖)
        atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := (D.y rj : Y))).sub
        ((b.toSchauderBasis.tendsto_proj (D.y rj : Y)).comp (tendsto_add_atTop_nat 1))).norm
    obtain ⟨Mj, hMj_gt, hMj_err⟩ :=
      ((eventually_gt_atTop mj).and (hlim_x.eventually (gt_mem_nhds hεj))).exists
    have hlim_f : Tendsto (fun t ↦ ‖b.toSchauderBasis.proj (Mj + 1) (f t : Y)‖) atTop (𝓝 0) :=
      (isCompactOperator_schauderProj b.toSchauderBasis (Mj + 1)).tendsto_norm_zero_of_weak_null
        ⟨1, fun t ↦ (hf_norm t).le⟩ hfY_weak
    obtain ⟨tj, htj_gt, htj_err⟩ :=
      ((eventually_gt_atTop (D.M rj)).and (hlim_f.eventually (gt_mem_nhds hεj))).exists
    have hlim_ft : Tendsto (fun m' ↦ ‖(f tj : Y) - b.toSchauderBasis.proj m' (f tj : Y)‖)
        atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := (f tj : Y))).sub
        (b.toSchauderBasis.tendsto_proj (f tj : Y))).norm
    obtain ⟨mj1, hmj1_gt, hmj1_err⟩ :=
      ((eventually_gt_atTop (Mj + 1)).and (hlim_ft.eventually (gt_mem_nhds hεj))).exists
    have hf_ioo : ‖(f tj : Y) - b.proj (Finset.Ioo Mj mj1) (f tj : Y)‖ < εj := by
      rw [proj_Ioo_eq_sub b hmj1_gt.le,
        show (f tj : Y) - (b.toSchauderBasis.proj mj1 (f tj : Y) -
            b.toSchauderBasis.proj (Mj + 1) (f tj : Y)) =
          ((f tj : Y) - b.toSchauderBasis.proj mj1 (f tj : Y)) +
            b.toSchauderBasis.proj (Mj + 1) (f tj : Y) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    let n₁ : ℕ := (Nat.unpair (j + 1)).1
    have hpair_top : Tendsto (Nat.pair n₁) atTop atTop :=
      (strictMono_nat_pair_right n₁).tendsto_atTop
    have hlim_y : Tendsto (fun k ↦ ‖b.toSchauderBasis.proj mj1 (D.y (Nat.pair n₁ k) : Y)‖)
        atTop (𝓝 0) :=
      ((isCompactOperator_schauderProj b.toSchauderBasis mj1).tendsto_norm_zero_of_weak_null
        ⟨1, fun r ↦ (D.norm_y r).le⟩ hyY_weak).comp hpair_top
    have hev_k := ((hpair_top.eventually (eventually_gt_atTop rj)).and
      ((hm_mono.tendsto_atTop.comp hpair_top).eventually (eventually_gt_atTop tj))).and
      (hlim_y.eventually (gt_mem_nhds
        (show (0 : ℝ) < (1 / ((j + 1 : ℕ) + 1 : ℝ)) / 2 by positivity)))
    obtain ⟨k, ⟨hrj_lt, htj_m⟩, hy_err⟩ := hev_k.exists
    exact ⟨Mj, tj, mj1, Nat.pair n₁ k, hMj_gt, hmj1_gt, htj_gt, hrj_lt, htj_m,
      by rw [Nat.unpair_pair], hMj_err, hf_ioo, hy_err⟩
  let state : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun j mr ↦
    let c := hex_step j mr.1 mr.2
    (c.choose_spec.choose_spec.choose, c.choose_spec.choose_spec.choose_spec.choose)
  let M_seq (j : ℕ) : ℕ := (hex_step j (state j).1 (state j).2).choose
  let t_seq (j : ℕ) : ℕ := (hex_step j (state j).1 (state j).2).choose_spec.choose
  have hstep_spec (j : ℕ) :=
    (hex_step j (state j).1 (state j).2).choose_spec.choose_spec.choose_spec.choose_spec
  have hinv_m : ∀ j, ‖b.toSchauderBasis.proj (state j).1 (D.y (state j).2 : Y)‖ <
      (1 / (j + 1 : ℝ)) / 2 := by
    intro j; cases j with
    | zero => simp [state]
    | succ k => exact (hstep_spec k).2.2.2.2.2.2.2.2
  refine ⟨{
    m := fun j ↦ (state j).1
    M := M_seq
    t := t_seq
    r := fun j ↦ (state j).2
    strict_mM := fun j ↦ ⟨(hstep_spec j).1, Nat.lt_of_succ_lt (hstep_spec j).2.1⟩
    strict_t := strictMono_nat_of_lt_succ fun j ↦
      lt_of_lt_of_le (hstep_spec j).2.2.2.2.1
        ((D.intervals (state (j + 1)).2).1.trans (hstep_spec (j + 1)).2.2.1.le)
    strict_r := strictMono_nat_of_lt_succ fun j ↦ (hstep_spec j).2.2.2.1
    unpair_r := fun j ↦ by
      cases j with
      | zero => rfl
      | succ k => exact (hstep_spec k).2.2.2.2.2.1
    err_x := fun j ↦ by
      rw [proj_Icc_eq_sub b (hstep_spec j).1.le,
        show (D.y (state j).2 : Y) -
            (b.toSchauderBasis.proj (M_seq j + 1) (D.y (state j).2 : Y) -
              b.toSchauderBasis.proj (state j).1 (D.y (state j).2 : Y)) =
          ((D.y (state j).2 : Y) - b.toSchauderBasis.proj (M_seq j + 1) (D.y (state j).2 : Y)) +
            b.toSchauderBasis.proj (state j).1 (D.y (state j).2 : Y) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith [(hstep_spec j).2.2.2.2.2.2.1, hinv_m j])
    err_f := fun j ↦ (hstep_spec j).2.2.2.2.2.2.2.1
  }⟩

private lemma multiplier_indicatorLp_eq_comp_sub_proj {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) (S : Set ℕ) [DecidablePred (· ∈ S)] (A : Finset ℕ)
    (hdisj : ∀ i ∈ A, i ∉ S) :
    b.multiplier (indicatorLp S) =
      (b.multiplier (indicatorLp S)).comp (ContinuousLinearMap.id 𝕜 Y - b.proj A) :=
  b.multiplier_eq_iff.mpr fun i ↦ by
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      b.proj_apply_basis_mem, indicatorLp_apply]
    by_cases hi : i ∈ A
    · simp [hi, hdisj i hi]
    · simp [hi]

/-- If `X` is an infinite-dimensional complemented subspace of a Banach space `Y` over `ℝ` or `ℂ`
admitting a shrinking unconditional Schauder basis `b` and `X` has Property (E), then the Calkin
algebra `ContinuousLinearMap.CalkinAlgebra 𝕜 X` fails the ball covering property. -/
theorem not_hasBallCoveringProperty_calkinAlgebra_of_closedComplemented
    {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {X : Submodule 𝕜 Y} (hX : X.ClosedComplemented) (hinf : ¬ FiniteDimensional 𝕜 X)
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) (hb_sh : b.toSchauderBasis.IsShrinking)
    (hE : HasPropertyE 𝕜 X) :
    ¬ NormedSpace.HasBallCoveringProperty (ContinuousLinearMap.CalkinAlgebra 𝕜 X) := by
  classical
  have : CompleteSpace X := hX.completeSpace
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 Y) :=
    hb_sh.isShrinkingMarkushevichBasis.separableSpace_strongDual
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 X) :=
    separableSpace_strongDual_of_closedComplemented hX
  obtain ⟨P, hP_id⟩ := hX
  obtain ⟨f, f_coord, hf_norm, hf_mb⟩ :=
    NormedSpace.exists_normalized_isShrinkingMarkushevichBasis (𝕜 := 𝕜) hinf
  have hsph : (Metric.sphere (0 : ContinuousLinearMap.CalkinAlgebra 𝕜 X) 1).Nonempty :=
    ⟨1, by rw [mem_sphere_zero_iff_norm, ContinuousLinearMap.norm_one_calkinAlgebra hinf]⟩
  refine NormedSpace.not_hasBallCoveringProperty_of_forall_seq_exists_sphere hsph fun c ↦ ?_
  let K : ℕ → X →L[𝕜] X := fun n ↦ Classical.choose (ContinuousLinearMap.calkinMk_surjective (c n))
  have hK (n : ℕ) : ContinuousLinearMap.calkinMk 𝕜 X (K n) = c n :=
    Classical.choose_spec (ContinuousLinearMap.calkinMk_surjective (c n))
  obtain ⟨D⟩ := exists_blockApproxData hf_mb hE K
  obtain ⟨L⟩ := exists_lacunaryData b hf_norm hf_mb D
  let x : ℕ → X := fun j ↦ D.y (L.r j)
  have hm_mono : StrictMono L.m :=
    strictMono_nat_of_lt_succ fun j ↦ (L.strict_mM j).1.trans (L.strict_mM j).2
  have hM_mono : StrictMono L.M :=
    strictMono_nat_of_lt_succ fun j ↦ (L.strict_mM j).2.trans (L.strict_mM (j + 1)).1
  let G : Set ℕ := ⋃ j : ℕ, {i : ℕ | L.M j < i ∧ i < L.m (j + 1)}
  have hG_disj (j i : ℕ) (hi : i ∈ Finset.Icc (L.m j) (L.M j)) : i ∉ G := by
    rw [Finset.mem_Icc] at hi
    rintro ⟨_, ⟨k, rfl⟩, hk₁, hk₂⟩
    rcases lt_or_ge k j with hkj | hjk
    · have hle : L.m (k + 1) ≤ L.m j := hm_mono.monotone hkj; omega
    · have hle : L.M j ≤ L.M k := hM_mono.monotone hjk; omega
  let mG : Y →L[𝕜] Y := b.multiplier (indicatorLp G)
  let mGc : Y →L[𝕜] Y := b.multiplier (indicatorLp Gᶜ)
  let S : X →L[𝕜] X := P.comp (mG.comp X.subtypeL)
  have hmGc_eq : ContinuousLinearMap.id 𝕜 Y - mG = mGc :=
    (b.multiplier_eq_iff.mpr fun i ↦ by
      simp only [sub_apply, ContinuousLinearMap.id_apply, mG,
        b.multiplier_apply_basis, indicatorLp_apply, Set.mem_compl_iff]
      by_cases hi : i ∈ G <;> simp [hi]).symm
  have hSx_zero : Tendsto (fun j ↦ ‖S (x j)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by rw [← mul_zero (‖P‖ * ‖mG‖)]; exact tendsto_one_div_add_one.const_mul (‖P‖ * ‖mG‖))
    have heq : S (x j) =
        P (mG ((x j : Y) - b.proj (Finset.Icc (L.m j) (L.M j)) (x j : Y))) := by
      change P (mG (x j : Y)) = _; congr 1
      exact DFunLike.congr_fun
        (multiplier_indicatorLp_eq_comp_sub_proj b G _ (hG_disj j)) (x j : Y)
    rw [heq]
    calc ‖P (mG ((x j : Y) - b.proj (Finset.Icc (L.m j) (L.M j)) (x j : Y)))‖
        ≤ ‖P‖ * (‖mG‖ * ‖(x j : Y) - b.proj (Finset.Icc (L.m j) (L.M j)) (x j : Y)‖) :=
          (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (mG.le_opNorm _) (norm_nonneg P))
      _ ≤ (‖P‖ * ‖mG‖) * (1 / (j + 1 : ℝ)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (L.err_x j).le
            (mul_nonneg (norm_nonneg P) (norm_nonneg mG))
  have hSf_sub : Tendsto (fun j ↦ ‖f (L.t j) - S (f (L.t j))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by rw [← mul_zero (‖P‖ * ‖mGc‖)]; exact tendsto_one_div_add_one.const_mul (‖P‖ * ‖mGc‖))
    have heq : f (L.t j) - S (f (L.t j)) =
        P (mGc ((f (L.t j) : Y) -
          b.proj (Finset.Ioo (L.M j) (L.m (j + 1))) (f (L.t j) : Y))) := by
      have h1 : f (L.t j) - S (f (L.t j)) =
          P ((ContinuousLinearMap.id 𝕜 Y - mG) (f (L.t j) : Y)) := by
        simp [S, map_sub, hP_id (f (L.t j))]
      rw [h1, hmGc_eq]; congr 1
      exact DFunLike.congr_fun (multiplier_indicatorLp_eq_comp_sub_proj b Gᶜ _
        fun i hi hnot ↦ hnot (Set.mem_iUnion.mpr ⟨j, Finset.mem_Ioo.mp hi⟩)) (f (L.t j) : Y)
    rw [heq]
    calc ‖P (mGc ((f (L.t j) : Y) -
            b.proj (Finset.Ioo (L.M j) (L.m (j + 1))) (f (L.t j) : Y)))‖
        ≤ ‖P‖ * (‖mGc‖ * ‖(f (L.t j) : Y) -
            b.proj (Finset.Ioo (L.M j) (L.m (j + 1))) (f (L.t j) : Y)‖) :=
          (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (mGc.le_opNorm _) (norm_nonneg P))
      _ ≤ (‖P‖ * ‖mGc‖) * (1 / (j + 1 : ℝ)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (L.err_f j).le
            (mul_nonneg (norm_nonneg P) (norm_nonneg mGc))
  have hS_not_comp : ¬ IsCompactOperator S := fun hSc ↦ by
    have hft_weak (φ : StrongDual 𝕜 X) : Tendsto (fun j ↦ φ (f (L.t j))) atTop (𝓝 0) :=
      (hf_mb.tendsto_weak_zero ⟨1, fun i ↦ (hf_norm i).le⟩ φ).comp L.strict_t.tendsto_atTop
    have hSf0 : Tendsto (fun j ↦ ‖S (f (L.t j))‖) atTop (𝓝 0) :=
      hSc.tendsto_norm_zero_of_weak_null ⟨1, fun j ↦ (hf_norm (L.t j)).le⟩ hft_weak
    have h1 : Tendsto (fun j ↦ ‖f (L.t j) - S (f (L.t j))‖ + ‖S (f (L.t j))‖) atTop (𝓝 0) := by
      simpa using hSf_sub.add hSf0
    have hge (j : ℕ) : 1 ≤ ‖f (L.t j) - S (f (L.t j))‖ + ‖S (f (L.t j))‖ := by
      simpa [hf_norm (L.t j)] using norm_le_norm_sub_add (f (L.t j)) (S (f (L.t j)))
    linarith [ge_of_tendsto h1 (Eventually.of_forall hge)]
  have hSe_pos : 0 < S.essentialNorm :=
    S.essentialNorm_nonneg.lt_of_ne'
      (mt ContinuousLinearMap.essentialNorm_eq_zero_iff.mp hS_not_comp)
  let T : X →L[𝕜] X := ((S.essentialNorm : ℝ) : 𝕜)⁻¹ • S
  have hTe_one : T.essentialNorm = 1 := by
    rw [ContinuousLinearMap.essentialNorm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hSe_pos, inv_mul_cancel₀ hSe_pos.ne']
  have hTx_zero : Tendsto (fun j ↦ ‖T (x j)‖) atTop (𝓝 0) := by
    have hcongr : (fun j ↦ ‖T (x j)‖) = fun j ↦ (S.essentialNorm)⁻¹ * ‖S (x j)‖ := by
      ext j; simp [T, norm_smul, abs_of_pos hSe_pos]
    rw [hcongr]; simpa using hSx_zero.const_mul (S.essentialNorm)⁻¹
  refine ⟨ContinuousLinearMap.calkinMk 𝕜 X T,
    by rw [mem_sphere_zero_iff_norm, ContinuousLinearMap.norm_calkinMk, hTe_one], fun n ↦ ?_⟩
  rw [← hK n, ← map_sub, ContinuousLinearMap.norm_calkinMk, ContinuousLinearMap.norm_calkinMk,
    ContinuousLinearMap.le_essentialNorm_iff]
  intro Jn hJn
  let σ : ℕ → ℕ := Nat.pair n
  have hσ_mono : StrictMono σ := strictMono_nat_pair_right n
  have hy_block : NormedSpace.IsBlockSequence (𝕜 := 𝕜) f D.y :=
    NormedSpace.isBlockSequence_iff_exists_intervals.mpr ⟨D.m, D.M, D.intervals, D.mem_span⟩
  have hxσ_weak (φ : StrongDual 𝕜 X) : Tendsto (fun k ↦ φ (x (σ k))) atTop (𝓝 0) :=
    hf_mb.tendsto_weak_zero_of_isBlockSequence
      (hy_block.subseq (L.strict_r.comp hσ_mono))
      ⟨1, fun k ↦ (D.norm_y (L.r (σ k))).le⟩ φ
  have hJx_zero : Tendsto (fun k ↦ ‖Jn (x (σ k))‖) atTop (𝓝 0) :=
    hJn.tendsto_norm_zero_of_weak_null ⟨1, fun k ↦ (D.norm_y (L.r (σ k))).le⟩ hxσ_weak
  have hKx_lim : Tendsto (fun k ↦ ‖K n (x (σ k))‖) atTop (𝓝 (K n).essentialNorm) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) tendsto_one_div_add_one)
    have hunp : (Nat.unpair (L.r (σ k))).1 = n := by
      rw [L.unpair_r (σ k)]; dsimp only [σ]; rw [Nat.unpair_pair]
    have hap := D.approx (L.r (σ k))
    rw [hunp] at hap
    have hle : (k : ℝ) + 1 ≤ (L.r (σ k) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right ((L.strict_r.comp hσ_mono).id_le k) 1
    exact (Real.norm_eq_abs _ ▸ hap.le).trans (one_div_le_one_div_of_le (by positivity) hle)
  have hlim : Tendsto (fun k ↦ ‖K n (x (σ k))‖ - ‖T (x (σ k))‖ - ‖Jn (x (σ k))‖) atTop
      (𝓝 (K n).essentialNorm) := by
    simpa using (hKx_lim.sub (hTx_zero.comp hσ_mono.tendsto_atTop)).sub hJx_zero
  refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
  have hnorm_x : ‖x (σ k)‖ = 1 := D.norm_y (L.r (σ k))
  have htri₁ : ‖K n (x (σ k))‖ ≤ ‖(K n - T - Jn) (x (σ k))‖ + ‖T (x (σ k))‖ + ‖Jn (x (σ k))‖ := by
    have h1 := norm_add_le ((K n - T - Jn) (x (σ k)) + T (x (σ k))) (Jn (x (σ k)))
    have h2 := norm_add_le ((K n - T - Jn) (x (σ k))) (T (x (σ k)))
    have heq : (K n - T - Jn) (x (σ k)) + T (x (σ k)) + Jn (x (σ k)) = K n (x (σ k)) := by
      simp [sub_apply]; abel
    rw [heq] at h1; linarith
  have htri₂ : ‖(K n - T - Jn) (x (σ k))‖ ≤ ‖K n - T - Jn‖ := by
    simpa [hnorm_x] using (K n - T - Jn).le_opNorm (x (σ k))
  linarith

/-- If `X` is an infinite-dimensional `1`-complemented subspace of a Banach space `Y` over `ℝ` or
`ℂ` admitting a shrinking `1`-unconditional Schauder basis `b`, then the Calkin algebra
`ContinuousLinearMap.CalkinAlgebra 𝕜 X` fails the ball covering property. -/
theorem not_hasBallCoveringProperty_calkinAlgebra_of_isOneComplemented
    {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {X : Submodule 𝕜 Y} (hX : X.IsOneComplemented) (hinf : ¬ FiniteDimensional 𝕜 X)
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) (hb_sh : b.toSchauderBasis.IsShrinking)
    (hb_one : b.unconditionalConstant = 1) :
    ¬ NormedSpace.HasBallCoveringProperty (ContinuousLinearMap.CalkinAlgebra 𝕜 X) :=
  not_hasBallCoveringProperty_calkinAlgebra_of_closedComplemented hX.closedComplemented hinf b hb_sh
    (hasPropertyE_of_isOneComplemented hX hinf b.toSchauderBasis
      (b.isBimonotone_toSchauderBasis_of_unconditionalConstant_le_one hb_one.le) hb_sh)

/-! ### Finite-dimensional sharpness counterexample -/

/-- **Finite-dimensional sharpness counterexample on `ℓ²(ℕ, ℝ)`**: the `1`-dimensional coordinate
subspace `X = ℝ ∙ e₀ ≤ ℓ²(ℕ, ℝ)` is nontrivial and `1`-complemented in `ℓ²(ℕ, ℝ)`, whose canonical
basis `b` is bimonotone, shrinking, and `1`-unconditional, yet `X` fails `HasPropertyE ℝ X` and
`CalkinAlgebra ℝ X` satisfies `HasBallCoveringProperty` (demonstrating that `¬ FiniteDimensional`
is essential in `hasPropertyE_of_isOneComplemented` and
`not_hasBallCoveringProperty_calkinAlgebra_of_isOneComplemented`). -/
theorem exists_isOneComplemented_finiteDimensional_counterexample :
    ∃ (X : Submodule ℝ ℓ^2(ℕ, ℝ)) (b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ)),
      Nontrivial X ∧ X.IsOneComplemented ∧
      b.toSchauderBasis.IsBimonotone ∧ b.toSchauderBasis.IsShrinking ∧
      b.unconditionalConstant = 1 ∧
      ¬ HasPropertyE ℝ X ∧
      NormedSpace.HasBallCoveringProperty (ContinuousLinearMap.CalkinAlgebra ℝ X) := by
  let e₀ : ℓ^2(ℕ, ℝ) := lp.single 2 0 1
  let X : Submodule ℝ ℓ^2(ℕ, ℝ) := Submodule.span ℝ {e₀}
  let b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ) := lp.unconditionalBasis ENNReal.ofNat_ne_top
  have he₀_norm : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have hnt : Nontrivial X :=
    ⟨⟨⟨e₀, Submodule.mem_span_singleton_self e₀⟩, 0, Subtype.coe_ne_coe.mp he₀_ne⟩⟩
  have h1comp : X.IsOneComplemented := by
    let P₀ : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).smulRight e₀
    let P : ℓ^2(ℕ, ℝ) →L[ℝ] X :=
      P₀.codRestrict X fun y ↦ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀)
    refine Submodule.isOneComplemented_iff.mpr ⟨P, ?_, ?_⟩
    · rintro ⟨_, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      apply Subtype.ext
      change P₀ (c • e₀) = c • e₀
      simp [P₀, e₀, lp.single_apply]
    · refine P.opNorm_le_bound zero_le_one fun y ↦ ?_
      change ‖(y 0) • e₀‖ ≤ 1 * ‖y‖
      rw [norm_smul, he₀_norm, mul_one, one_mul]
      exact lp.norm_apply_le_norm (by norm_num) y 0
  have hb_sh : b.toSchauderBasis.IsShrinking :=
    b.toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual
      (lp.surjective_inclusionInDoubleDual (by norm_num) ENNReal.ofNat_ne_top)
  have hnotE : ¬ HasPropertyE ℝ X := fun hE ↦ by
    obtain ⟨x, hx_norm, hx_weak, -⟩ := hasPropertyE_iff.mp hE 0
    let φ : StrongDual ℝ X := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).comp X.subtypeL
    have hφ_norm (n : ℕ) : ‖φ (x n)‖ = 1 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (x n).2
      have hval : φ (x n) = c := by
        change (x n : ℓ^2(ℕ, ℝ)) 0 = c
        rw [← hc]; simp [e₀, lp.single_apply]
      have hn : ‖x n‖ = ‖c‖ := by
        change ‖(x n : ℓ^2(ℕ, ℝ))‖ = ‖c‖
        rw [← hc, norm_smul, he₀_norm, mul_one]
      rw [hval, ← hn, hx_norm n]
    have hlim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [hφ_norm] using tendsto_zero_iff_norm_tendsto_zero.mp (hx_weak φ)
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  have hBCP : NormedSpace.HasBallCoveringProperty (ContinuousLinearMap.CalkinAlgebra ℝ X) := by
    have : FiniteDimensional ℝ X := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e₀)
    have : Subsingleton (ContinuousLinearMap.CalkinAlgebra ℝ X) :=
      not_nontrivial_iff_subsingleton.mp fun hntC ↦
        ContinuousLinearMap.nontrivial_calkinAlgebra_iff.mp hntC inferInstance
    exact NormedSpace.hasBallCoveringProperty_of_subsingleton
  exact ⟨X, b, hnt, h1comp, lp.isBimonotone_toSchauderBasis_unconditionalBasis ENNReal.ofNat_ne_top,
    hb_sh, lp.unconditionalConstant_unconditionalBasis ENNReal.ofNat_ne_top, hnotE, hBCP⟩

/-! ### Block-sequence essential-norm approximation and `1`-unconditional Calkin algebras -/

/-- In a Banach space `X` with a Schauder basis `b`, `‖(id - b.proj n).comp K‖ → 0` as `n → ∞` for
every compact operator `K : X →L[𝕜] X`. -/
theorem tendsto_norm_id_sub_proj_comp_of_isCompactOperator
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (b : SchauderBasis 𝕜 X) {K : X →L[𝕜] X} (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ ‖(ContinuousLinearMap.id 𝕜 X - b.proj n).comp K‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (b.tendsto_id_sub_proj_comp_of_isCompactOperator hK)

private lemma exists_finitelySupported_unit_lt_norm {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : SchauderBasis 𝕜 X)
    (A : X →L[𝕜] X) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < ‖A‖) (N : ℕ) :
    ∃ M : ℕ, ∃ y : X, N < M ∧ ‖y‖ = 1 ∧ b.proj M y = y ∧ c < ‖A y‖ := by
  obtain ⟨u, hu_norm, hu_gt⟩ := exists_norm_eq_one_lt_norm_apply A hc0 hc
  let f : X → X := fun z ↦ ((‖z‖ : ℝ) : 𝕜)⁻¹ • z
  have hf_cont : ContinuousAt f u := by
    refine ContinuousAt.smul ?_ continuousAt_id
    exact ContinuousAt.inv₀
      (RCLike.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
      (by simp [hu_norm])
  have hfu : f u = u := by simp [f, hu_norm]
  have hf_tend := hf_cont.tendsto
  rw [hfu] at hf_tend
  have hlim_u : Tendsto (fun M ↦ f (b.proj M u)) atTop (𝓝 u) :=
    hf_tend.comp (b.tendsto_proj u)
  have hlim_A : Tendsto (fun M ↦ ‖A (f (b.proj M u))‖) atTop (𝓝 ‖A u‖) :=
    (A.continuous.tendsto u).comp hlim_u |>.norm
  have hlim_n : Tendsto (fun M ↦ ‖b.proj M u‖) atTop (𝓝 1) :=
    hu_norm ▸ (b.tendsto_proj u).norm
  have hev := ((eventually_gt_atTop N).and (hlim_n.eventually (lt_mem_nhds zero_lt_one))).and
    (hlim_A.eventually (lt_mem_nhds hu_gt))
  obtain ⟨M, ⟨hNM, hproj_pos⟩, hAM_gt⟩ := hev.exists
  let y : X := f (b.proj M u)
  refine ⟨M, y, hNM, norm_inv_norm_smul (norm_pos_iff.mp hproj_pos), ?_, hAM_gt⟩
  dsimp only [y, f]
  rw [map_smul, b.proj_comp M M u, min_self]

private lemma sub_proj_mem_span_Ico {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : SchauderBasis 𝕜 X)
    {m M : ℕ} (hmM : m ≤ M) {y : X} (hy : b.proj M y = y) :
    (ContinuousLinearMap.id 𝕜 X - b.proj m) y ∈
      Submodule.span 𝕜 (b '' {i | m ≤ i ∧ i < M}) := by
  have heq : (ContinuousLinearMap.id 𝕜 X - b.proj m) y =
      ∑ i ∈ Finset.Ico m M, b.coord i y • b i := by
    have hsub : Finset.range m ⊆ Finset.range M := Finset.range_mono hmM
    have hsdiff : Finset.range M \ Finset.range m = Finset.Ico m M := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
    rw [sub_apply, ContinuousLinearMap.id_apply]
    nth_rw 1 [← hy]
    rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply, ← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  rw [heq]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Ico.mp hi, rfl⟩)

/-- For every bimonotone Schauder basis `b` of a Banach space `X` over `ℝ` or `ℂ` and every bounded
linear endomorphism `T : X →L[𝕜] X`, there exist a normalized block sequence `x : ℕ → X` of `b` and
a strictly increasing sequence `k : ℕ → ℕ` such that `‖(id - b.proj (k n)) (T (x n))‖` converges to
`T.essentialNorm`. -/
theorem exists_isBlockSequence_tendsto_essentialNorm_of_isBimonotone
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {b : SchauderBasis 𝕜 X} (hb : b.IsBimonotone) (T : X →L[𝕜] X) :
    ∃ (x : ℕ → X) (k : ℕ → ℕ),
      (∀ n, ‖x n‖ = 1) ∧ NormedSpace.IsBlockSequence (𝕜 := 𝕜) b x ∧ StrictMono k ∧
      Tendsto (fun n ↦ ‖(ContinuousLinearMap.id 𝕜 X - b.proj (k n)) (T (x n))‖)
        atTop (𝓝 T.essentialNorm) := by
  let Q (m : ℕ) : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - b.proj m
  by_cases hT : IsCompactOperator T
  · let x : ℕ → X := fun n ↦ ((‖b n‖ : ℝ) : 𝕜)⁻¹ • b n
    have hx_norm (n : ℕ) : ‖x n‖ = 1 := norm_inv_norm_smul (b.ne_zero n)
    have hx_block : NormedSpace.IsBlockSequence (𝕜 := 𝕜) b x :=
      NormedSpace.isBlockSequence_iff.mpr ⟨id, rfl, strictMono_id, fun n ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨n, ⟨le_rfl, Nat.lt_succ_self n⟩, rfl⟩)⟩
    refine ⟨x, id, hx_norm, hx_block, strictMono_id, ?_⟩
    rw [ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator hT]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_norm_id_sub_proj_comp_of_isCompactOperator b hT)
    calc ‖Q n (T (x n))‖ = ‖((Q n).comp T) (x n)‖ := rfl
      _ ≤ ‖(Q n).comp T‖ * ‖x n‖ := ((Q n).comp T).le_opNorm (x n)
      _ = ‖(Q n).comp T‖ := by rw [hx_norm n, mul_one]
  · have hTe_pos : 0 < T.essentialNorm :=
      T.essentialNorm_nonneg.lt_of_ne' (mt ContinuousLinearMap.essentialNorm_eq_zero_iff.mp hT)
    let δ (n : ℕ) : ℝ := min (T.essentialNorm / 8) (1 / (4 * (n + 1 : ℝ)))
    have hδ_pos (n : ℕ) : 0 < δ n := lt_min (by positivity) (by positivity)
    have hδ_anti : Antitone δ := fun m n hmn ↦ min_le_min le_rfl
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left 4 (by omega)))
    have hδ_le_Te (n : ℕ) : δ n ≤ T.essentialNorm / 8 := min_le_left _ _
    have hstepA (n : ℕ) : ∃ (tn Mn : ℕ) (yn : X),
        n ≤ tn ∧ n < Mn ∧ ‖yn‖ = 1 ∧ b.proj Mn yn = yn ∧
        ‖(Q tn).comp T‖ < T.essentialNorm + 2 * δ n ∧
        T.essentialNorm - δ n < ‖Q tn (T yn)‖ := by
      obtain ⟨Sn, hSn_comp, hTSn⟩ := ContinuousLinearMap.essentialNorm_lt_iff.mp
        (lt_add_of_pos_right T.essentialNorm (hδ_pos n))
      obtain ⟨tn, htn_ge, htn_Sn⟩ := ((eventually_ge_atTop n).and
        ((tendsto_norm_id_sub_proj_comp_of_isCompactOperator b hSn_comp).eventually
          (gt_mem_nhds (hδ_pos n)))).exists
      have hQT_lt : ‖(Q tn).comp T‖ < T.essentialNorm + 2 * δ n := by
        rw [show (Q tn).comp T = (Q tn).comp (T - Sn) + (Q tn).comp Sn by ext v; simp]
        calc ‖(Q tn).comp (T - Sn) + (Q tn).comp Sn‖
            ≤ ‖Q tn‖ * ‖T - Sn‖ + ‖(Q tn).comp Sn‖ :=
              (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl)
          _ ≤ 1 * ‖T - Sn‖ + ‖(Q tn).comp Sn‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (hb.norm_id_sub_proj_le_one tn)
                (norm_nonneg _)) le_rfl
          _ < 1 * (T.essentialNorm + δ n) + δ n := add_lt_add (by linarith) htn_Sn
          _ = T.essentialNorm + 2 * δ n := by ring
      have hQT_ge : T.essentialNorm ≤ ‖(Q tn).comp T‖ := by
        have hcomp : IsCompactOperator ((b.proj tn).comp T) :=
          (isCompactOperator_schauderProj b tn).comp_clm T
        have hsub : T - (b.proj tn).comp T = (Q tn).comp T := by ext v; simp [Q]
        calc T.essentialNorm = (T - (b.proj tn).comp T).essentialNorm :=
              (T.essentialNorm_sub_of_isCompactOperator hcomp).symm
          _ ≤ ‖(Q tn).comp T‖ := hsub ▸ ContinuousLinearMap.essentialNorm_le_opNorm _
      obtain ⟨Mn, yn, hMn_gt, hyn_norm, hyn_proj, hyn_gt⟩ :=
        exists_finitelySupported_unit_lt_norm b ((Q tn).comp T) (‖(Q tn).comp T‖ - δ n)
          (by linarith [hQT_ge, hδ_le_Te n, hTe_pos]) (by linarith [hδ_pos n]) n
      have hyn_gt' : ‖(Q tn).comp T‖ - δ n < ‖Q tn (T yn)‖ := hyn_gt
      exact ⟨tn, Mn, yn, htn_ge, hMn_gt, hyn_norm, hyn_proj, hQT_lt, by linarith [hQT_ge]⟩
    choose t M y ht_ge hM_gt hy_norm hy_proj hQT_lt hy_gt using hstepA
    have ht_top : Tendsto t atTop atTop :=
      tendsto_atTop_mono ht_ge tendsto_id
    have hex_r (n rn : ℕ) : ∃ rn1 : ℕ,
        max (t rn) (M rn) < rn1 ∧
        ‖(Q (t rn1)).comp (T.comp (b.proj (M rn)))‖ < δ n := by
      have hcomp : IsCompactOperator (T.comp (b.proj (M rn))) :=
        (isCompactOperator_schauderProj b (M rn)).clm_comp T
      have hlim := (tendsto_norm_id_sub_proj_comp_of_isCompactOperator b hcomp).comp ht_top
      exact ((eventually_gt_atTop (max (t rn) (M rn))).and
        (hlim.eventually (gt_mem_nhds (hδ_pos n)))).exists
    let r : ℕ → ℕ := Nat.rec 0 fun n rn ↦ (hex_r n rn).choose
    have hr_spec (n : ℕ) := (hex_r n (r n)).choose_spec
    have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun n ↦
      (Nat.le_of_lt (hM_gt (r n))).trans_lt (lt_of_le_of_lt (le_max_right _ _) (hr_spec n).1)
    let k : ℕ → ℕ := fun n ↦ t (r n)
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun n ↦
      (lt_of_le_of_lt (le_max_left _ _) (hr_spec n).1).trans_le (ht_ge (r (n + 1)))
    let z (n : ℕ) : X := Q (M (r n)) (y (r (n + 1)))
    have hz_gt (n : ℕ) : T.essentialNorm - 2 * δ n < ‖Q (k (n + 1)) (T (z n))‖ := by
      have hdecomp : y (r (n + 1)) = b.proj (M (r n)) (y (r (n + 1))) + z n := by
        simp [z, Q]
      have htri : ‖Q (k (n + 1)) (T (y (r (n + 1))))‖ ≤
          ‖(Q (k (n + 1))).comp (T.comp (b.proj (M (r n))))‖ * ‖y (r (n + 1))‖ +
            ‖Q (k (n + 1)) (T (z n))‖ := by
        conv_lhs => rw [hdecomp, map_add, map_add]
        exact (norm_add_le _ _).trans
          (add_le_add (((Q (k (n + 1))).comp (T.comp (b.proj (M (r n))))).le_opNorm _) le_rfl)
      rw [hy_norm (r (n + 1)), mul_one] at htri
      have h1 := hy_gt (r (n + 1))
      have h2 := hδ_anti (Nat.le_trans (Nat.le_succ n) (hr_mono.id_le (n + 1)))
      have h3 := (hr_spec n).2
      linarith
    have hz_pos (n : ℕ) : 0 < ‖z n‖ := by
      by_contra! hz0
      have h0 : z n = 0 := norm_le_zero_iff.mp hz0
      have := hz_gt n; simp [h0] at this; linarith [hδ_le_Te n]
    have hz_le_one (n : ℕ) : ‖z n‖ ≤ 1 := by
      simpa [hy_norm (r (n + 1))] using
        ((Q (M (r n))).le_opNorm (y (r (n + 1)))).trans
          (mul_le_mul_of_nonneg_right (hb.norm_id_sub_proj_le_one _) (norm_nonneg _))
    let x : ℕ → X := fun j ↦ match j with
      | 0 => y (r 0)
      | n + 1 => ((‖z n‖ : ℝ) : 𝕜)⁻¹ • z n
    have hx_norm (j : ℕ) : ‖x j‖ = 1 := by
      cases j with
      | zero => exact hy_norm (r 0)
      | succ n => exact norm_inv_norm_smul (norm_pos_iff.mp (hz_pos n))
    let q : ℕ → ℕ := fun j ↦ match j with | 0 => 0 | n + 1 => M (r n)
    have hq_mono : StrictMono q := strictMono_nat_of_lt_succ fun j ↦ by
      cases j with
      | zero => exact (Nat.zero_le _).trans_lt (hM_gt (r 0))
      | succ n =>
        exact (lt_of_le_of_lt (le_max_right _ _) (hr_spec n).1).trans (hM_gt (r (n + 1)))
    have hx_block : NormedSpace.IsBlockSequence (𝕜 := 𝕜) b x := by
      refine NormedSpace.isBlockSequence_iff.mpr ⟨q, rfl, hq_mono, fun j ↦ ?_⟩
      cases j with
      | zero =>
        simpa [x, q] using sub_proj_mem_span_Ico b (Nat.zero_le (M (r 0))) (hy_proj (r 0))
      | succ n =>
        exact Submodule.smul_mem _ _
          (sub_proj_mem_span_Ico b (hq_mono (Nat.lt_succ_self (n + 1))).le (hy_proj (r (n + 1))))
    refine ⟨x, k, hx_norm, hx_block, hk_mono, ?_⟩
    rw [← tendsto_add_atTop_iff_nat 1, ← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      (by rw [← mul_zero (1 / 2 : ℝ)]; exact tendsto_one_div_add_one.const_mul (1 / 2 : ℝ)))
    have hlow : T.essentialNorm - 2 * δ n < ‖Q (k (n + 1)) (T (x (n + 1)))‖ := by
      have h1 : 1 ≤ ‖z n‖⁻¹ := (one_le_inv₀ (hz_pos n)).mpr (hz_le_one n)
      have hle : ‖Q (k (n + 1)) (T (z n))‖ ≤ ‖Q (k (n + 1)) (T (x (n + 1)))‖ := by
        change ‖Q (k (n + 1)) (T (z n))‖ ≤ ‖Q (k (n + 1)) (T (((‖z n‖ : ℝ) : 𝕜)⁻¹ • z n))‖
        rw [map_smul, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hz_pos n)]
        simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      exact (hz_gt n).trans_le hle
    have hhigh : ‖Q (k (n + 1)) (T (x (n + 1)))‖ < T.essentialNorm + 2 * δ n := by
      have h2 := hδ_anti (Nat.le_trans (Nat.le_succ n) (hr_mono.id_le (n + 1)))
      calc ‖Q (k (n + 1)) (T (x (n + 1)))‖
          ≤ ‖(Q (k (n + 1))).comp T‖ * ‖x (n + 1)‖ := ((Q (k (n + 1))).comp T).le_opNorm _
        _ = ‖(Q (k (n + 1))).comp T‖ := by rw [hx_norm (n + 1), mul_one]
        _ < T.essentialNorm + 2 * δ (r (n + 1)) := hQT_lt (r (n + 1))
        _ ≤ T.essentialNorm + 2 * δ n := by linarith
    have habs : |‖Q (k (n + 1)) (T (x (n + 1)))‖ - T.essentialNorm| ≤ 2 * δ n :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hδ_bound : 2 * δ n ≤ (1 / 2 : ℝ) * (1 / (n + 1 : ℝ)) := by
      have hle : δ n ≤ 1 / (4 * (n + 1 : ℝ)) := min_le_right _ _
      calc 2 * δ n ≤ 2 * (1 / (4 * (n + 1 : ℝ))) := by linarith
        _ = (1 / 2 : ℝ) * (1 / (n + 1 : ℝ)) := by field_simp; ring
    exact (Real.norm_eq_abs _ ▸ habs).trans hδ_bound

private lemma one_le_dist_of_isNormalized_unconditionalConstant_eq_one
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {e : UnconditionalSchauderBasis ℕ 𝕜 X} (he_norm : e.IsNormalized)
    (he_unc : e.unconditionalConstant = 1) {i j : ℕ} (hij : i ≠ j) :
    1 ≤ dist (e i) (e j) := by
  have hcoord : ‖e.coord i‖ ≤ 1 := by
    have h1 := e.norm_proj_singleton i
    rw [GeneralSchauderBasis.isNormalized_iff.mp he_norm i, mul_one] at h1
    exact h1 ▸ (e.norm_proj_le_unconditionalConstant {i}).trans he_unc.le
  have heval : e.coord i (e i - e j) = 1 := by
    simp [map_sub, e.ortho, hij]
  rw [dist_eq_norm]
  calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
    _ = ‖e.coord i (e i - e j)‖ := by rw [heval]
    _ ≤ ‖e.coord i‖ * ‖e i - e j‖ := (e.coord i).le_opNorm _
    _ ≤ 1 * ‖e i - e j‖ := mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
    _ = ‖e i - e j‖ := one_mul _

/-- If a Banach space `X` over `ℝ` or `ℂ` admits an `ℕ`-indexed unconditional Schauder basis `b`
with `b.unconditionalConstant = 1`, then its Calkin algebra
`ContinuousLinearMap.CalkinAlgebra 𝕜 X` fails the ball covering property. -/
theorem not_hasBallCoveringProperty_calkinAlgebra
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.unconditionalConstant = 1) :
    ¬ NormedSpace.HasBallCoveringProperty (ContinuousLinearMap.CalkinAlgebra 𝕜 X) := by
  classical
  let e : UnconditionalSchauderBasis ℕ 𝕜 X := b.normalize
  have he_norm : e.IsNormalized := b.isNormalized_normalize
  have he_unc : e.unconditionalConstant = 1 := (b.unconditionalConstant_normalize).trans hb
  have he_bi : e.toSchauderBasis.IsBimonotone :=
    e.isBimonotone_toSchauderBasis_of_unconditionalConstant_le_one he_unc.le
  have hinf : ¬ FiniteDimensional 𝕜 X := fun hfin ↦ by
    have : FiniteDimensional 𝕜 X := hfin
    exact Module.Finite.not_linearIndependent_of_infinite (e : ℕ → X) e.linearIndependent
  have hsph : (Metric.sphere (0 : ContinuousLinearMap.CalkinAlgebra 𝕜 X) 1).Nonempty :=
    ⟨1, by rw [mem_sphere_zero_iff_norm, ContinuousLinearMap.norm_one_calkinAlgebra hinf]⟩
  refine NormedSpace.not_hasBallCoveringProperty_of_forall_seq_exists_sphere hsph fun c ↦ ?_
  let K : ℕ → X →L[𝕜] X := fun n ↦ Classical.choose (ContinuousLinearMap.calkinMk_surjective (c n))
  have hK (n : ℕ) : ContinuousLinearMap.calkinMk 𝕜 X (K n) = c n :=
    Classical.choose_spec (ContinuousLinearMap.calkinMk_surjective (c n))
  let Q (m : ℕ) : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - e.toSchauderBasis.proj m
  choose y κ hy_norm hy_block hκ_mono hy_lim using
    fun n ↦ exists_isBlockSequence_tendsto_essentialNorm_of_isBimonotone he_bi (K n)
  have hex_int (n : ℕ) := NormedSpace.isBlockSequence_iff_exists_intervals.mp (hy_block n)
  choose a B haB hy_span using hex_int
  have hex_diag (m prev_M prev_k : ℕ) :
      ∃ j : ℕ, prev_M < a (Nat.unpair m).1 j ∧ prev_k < κ (Nat.unpair m).1 j ∧
        |‖Q (κ (Nat.unpair m).1 j) (K (Nat.unpair m).1 (y (Nat.unpair m).1 j))‖ -
          (K (Nat.unpair m).1).essentialNorm| < 1 / (m + 1 : ℝ) := by
    let nm := (Nat.unpair m).1
    have ha_mono : StrictMono (a nm) :=
      strictMono_nat_of_lt_succ fun j ↦ (haB nm j).1.trans_lt (haB nm j).2
    have hev₁ := ha_mono.tendsto_atTop.eventually (eventually_gt_atTop prev_M)
    have hev₂ := (hκ_mono nm).tendsto_atTop.eventually (eventually_gt_atTop prev_k)
    have hev₃ : ∀ᶠ j in atTop,
        |‖Q (κ nm j) (K nm (y nm j))‖ - (K nm).essentialNorm| < 1 / (m + 1 : ℝ) := by
      filter_upwards [(hy_lim nm).eventually
        (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / (m + 1 : ℝ) by positivity))] with j hj
      rwa [Real.dist_eq] at hj
    obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := ((hev₁.and hev₂).and hev₃).exists
    exact ⟨j, hj1, hj2, hj3⟩
  let j_seq : ℕ → ℕ := Nat.rec (hex_diag 0 0 0).choose fun m jm ↦
    (hex_diag (m + 1) (B (Nat.unpair m).1 jm + 1) (κ (Nat.unpair m).1 jm)).choose
  let x (m : ℕ) : X := y (Nat.unpair m).1 (j_seq m)
  let mx (m : ℕ) : ℕ := a (Nat.unpair m).1 (j_seq m)
  let Mx (m : ℕ) : ℕ := B (Nat.unpair m).1 (j_seq m)
  let k (m : ℕ) : ℕ := κ (Nat.unpair m).1 (j_seq m)
  have hj_spec (m : ℕ) :=
    (hex_diag (m + 1) (Mx m + 1) (k m)).choose_spec
  have hmx_le_Mx (m : ℕ) : mx m ≤ Mx m := (haB (Nat.unpair m).1 (j_seq m)).1
  have hMx_gap (m : ℕ) : Mx m + 1 < mx (m + 1) := (hj_spec m).1
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun m ↦ (hj_spec m).2.1
  have hmx_mono : StrictMono mx := strictMono_nat_of_lt_succ fun m ↦
    (hmx_le_Mx m).trans_lt ((Nat.lt_succ_self (Mx m)).trans (hMx_gap m))
  have hMx_mono : StrictMono Mx := strictMono_nat_of_lt_succ fun m ↦
    (Nat.lt_succ_self (Mx m)).trans ((hMx_gap m).trans_le (hmx_le_Mx (m + 1)))
  have hx_approx (m : ℕ) :
      |‖Q (k m) (K (Nat.unpair m).1 (x m))‖ - (K (Nat.unpair m).1).essentialNorm| <
        1 / (m + 1 : ℝ) := by
    cases m with
    | zero => exact (hex_diag 0 0 0).choose_spec.2.2
    | succ m' => exact (hj_spec m').2.2
  let D : Set ℕ := Set.range fun i : ℕ ↦ Mx i + 1
  let S : X →L[𝕜] X := e.multiplier (indicatorLp D)
  have hSx_zero (m : ℕ) : S (x m) = 0 := by
    have hker : Submodule.span 𝕜 (e '' {t | mx m ≤ t ∧ t ≤ Mx m}) ≤
        LinearMap.ker (S : X →ₗ[𝕜] X) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
      have htD : t ∉ D := by
        rintro ⟨i, ht_eq⟩
        dsimp only at ht_eq
        rcases lt_or_ge i m with him | hmi
        · have hle : mx (i + 1) ≤ mx m := hmx_mono.monotone him
          have hgap := hMx_gap i; omega
        · have hle : Mx m ≤ Mx i := hMx_mono.monotone hmi; omega
      change e.multiplier (indicatorLp D) (e t) = 0
      simp [htD]
    have hmem := hy_span (Nat.unpair m).1 (j_seq m)
    rw [e.coe_toSchauderBasis] at hmem
    exact hker hmem
  have hS_not_comp : ¬ IsCompactOperator S := fun hSc ↦ by
    obtain ⟨i, j, hij, hdist⟩ := hSc.exists_dist_lt_of_norm_le (R := 1)
      (u := fun i ↦ e (Mx i + 1))
      (fun i ↦ (GeneralSchauderBasis.isNormalized_iff.mp he_norm (Mx i + 1)).le) zero_lt_one
    have hSi (idx : ℕ) : S (e (Mx idx + 1)) = e (Mx idx + 1) := by
      have hmem : Mx idx + 1 ∈ D := ⟨idx, rfl⟩
      simp [S, hmem]
    simp only [ContinuousLinearMap.coe_coe, hSi] at hdist
    have hne : Mx i + 1 ≠ Mx j + 1 := Nat.ne_of_lt (Nat.add_lt_add_right (hMx_mono hij) 1)
    linarith [one_le_dist_of_isNormalized_unconditionalConstant_eq_one he_norm he_unc hne]
  have hSe_pos : 0 < S.essentialNorm :=
    S.essentialNorm_nonneg.lt_of_ne'
      (mt ContinuousLinearMap.essentialNorm_eq_zero_iff.mp hS_not_comp)
  let T : X →L[𝕜] X := ((S.essentialNorm : ℝ) : 𝕜)⁻¹ • S
  have hTe_one : T.essentialNorm = 1 := by
    rw [ContinuousLinearMap.essentialNorm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hSe_pos, inv_mul_cancel₀ hSe_pos.ne']
  refine ⟨ContinuousLinearMap.calkinMk 𝕜 X T,
    by rw [mem_sphere_zero_iff_norm, ContinuousLinearMap.norm_calkinMk, hTe_one], fun n ↦ ?_⟩
  rw [← hK n, ← map_sub, ContinuousLinearMap.norm_calkinMk, ContinuousLinearMap.norm_calkinMk,
    ContinuousLinearMap.le_essentialNorm_iff]
  intro L hL
  let σ : ℕ → ℕ := Nat.pair n
  have hσ_mono : StrictMono σ := strictMono_nat_pair_right n
  have hLHS : Tendsto (fun r ↦ ‖Q (k (σ r)) (K n (x (σ r)))‖) atTop (𝓝 (K n).essentialNorm) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun r ↦ ?_) tendsto_one_div_add_one)
    have hunp : (Nat.unpair (σ r)).1 = n := by dsimp only [σ]; rw [Nat.unpair_pair]
    have hap := hx_approx (σ r)
    rw [hunp] at hap
    have hle : (r : ℝ) + 1 ≤ (σ r : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hσ_mono.id_le r) 1
    exact (Real.norm_eq_abs _ ▸ hap.le).trans (one_div_le_one_div_of_le (by positivity) hle)
  have hQL : Tendsto (fun r ↦ ‖(Q (k (σ r))).comp L‖) atTop (𝓝 0) :=
    (tendsto_norm_id_sub_proj_comp_of_isCompactOperator e.toSchauderBasis hL).comp
      (hk_mono.comp hσ_mono).tendsto_atTop
  have hRHS : Tendsto (fun r ↦ ‖K n - T - L‖ + ‖(Q (k (σ r))).comp L‖) atTop
      (𝓝 ‖K n - T - L‖) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := ‖K n - T - L‖)).add hQL
  refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  have hTx : T (x (σ r)) = 0 := by simp [T, hSx_zero (σ r)]
  have hxn : ‖x (σ r)‖ = 1 := hy_norm (Nat.unpair (σ r)).1 (j_seq (σ r))
  have heq : Q (k (σ r)) (K n (x (σ r))) =
      Q (k (σ r)) ((K n - T - L) (x (σ r))) + ((Q (k (σ r))).comp L) (x (σ r)) := by
    simp [sub_apply, hTx, map_sub]
  rw [heq]
  calc ‖Q (k (σ r)) ((K n - T - L) (x (σ r))) + ((Q (k (σ r))).comp L) (x (σ r))‖
      ≤ ‖Q (k (σ r))‖ * (‖K n - T - L‖ * ‖x (σ r)‖) + ‖(Q (k (σ r))).comp L‖ * ‖x (σ r)‖ :=
        (norm_add_le _ _).trans (add_le_add
          (((Q (k (σ r))).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((K n - T - L).le_opNorm _) (norm_nonneg _)))
          (((Q (k (σ r))).comp L).le_opNorm _))
    _ ≤ 1 * (‖K n - T - L‖ * 1) + ‖(Q (k (σ r))).comp L‖ * 1 := by
        rw [hxn]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (he_bi.norm_id_sub_proj_le_one (k (σ r))) (by positivity)) le_rfl
    _ = ‖K n - T - L‖ + ‖(Q (k (σ r))).comp L‖ := by ring

/-! ### Concrete sequence-space and subspace instantiations -/

/-- For `1 ≤ p < ∞` and `𝕜` equal to `ℝ` or `ℂ`, the Calkin algebra
`ContinuousLinearMap.CalkinAlgebra 𝕜 ℓ^p(ℕ, 𝕜)` fails the ball covering property. -/
theorem not_hasBallCoveringProperty_calkinAlgebra_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ NormedSpace.HasBallCoveringProperty (ContinuousLinearMap.CalkinAlgebra 𝕜 ℓ^p(ℕ, 𝕜)) :=
  not_hasBallCoveringProperty_calkinAlgebra (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp)
    (lp.unconditionalConstant_unconditionalBasis hp)

/-- The Calkin algebra `ContinuousLinearMap.CalkinAlgebra ℝ ℓ^1(ℕ, ℝ)` fails the ball covering
property (illustrating the non-shrinking `1`-unconditional regime). -/
theorem not_hasBallCoveringProperty_calkinAlgebra_lp_one :
    ¬ NormedSpace.HasBallCoveringProperty (ContinuousLinearMap.CalkinAlgebra ℝ ℓ^1(ℕ, ℝ)) :=
  not_hasBallCoveringProperty_calkinAlgebra_lp ENNReal.one_ne_top

/-- Over `ℝ` or `ℂ`, the Calkin algebra `ContinuousLinearMap.CalkinAlgebra 𝕜 C₀(ℕ, 𝕜)` of `c₀`
fails the ball covering property. -/
theorem not_hasBallCoveringProperty_calkinAlgebra_zeroAtInfty {𝕜 : Type*} [RCLike 𝕜] :
    ¬ NormedSpace.HasBallCoveringProperty (ContinuousLinearMap.CalkinAlgebra 𝕜 C₀(ℕ, 𝕜)) :=
  not_hasBallCoveringProperty_calkinAlgebra
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜))
    ZeroAtInftyContinuousMap.unconditionalConstant_unconditionalBasis

/-- **Intended-domain non-vacuity witness on `ℓ²(ℕ, ℝ)`**: the even-coordinate subspace
`X = {y ∈ ℓ²(ℕ, ℝ) | ∀ k, y (2 * k + 1) = 0}` is a proper (`X ≠ ⊥`, `X ≠ ⊤`),
infinite-dimensional, `1`-complemented subspace of `ℓ²(ℕ, ℝ)` jointly satisfying all hypotheses and
conclusions of `hasPropertyE_of_isOneComplemented`,
`not_hasBallCoveringProperty_calkinAlgebra_of_closedComplemented`, and
`not_hasBallCoveringProperty_calkinAlgebra_of_isOneComplemented`. -/
theorem exists_infiniteDimensional_isOneComplemented_lp_two_witness :
    ∃ (X : Submodule ℝ ℓ^2(ℕ, ℝ)) (b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ)),
      X ≠ ⊥ ∧ X ≠ ⊤ ∧ ¬ FiniteDimensional ℝ X ∧ X.IsOneComplemented ∧
      b.toSchauderBasis.IsBimonotone ∧ b.toSchauderBasis.IsShrinking ∧
      b.unconditionalConstant = 1 ∧
      HasPropertyE ℝ X ∧
      ¬ NormedSpace.HasBallCoveringProperty (ContinuousLinearMap.CalkinAlgebra ℝ X) := by
  classical
  let X : Submodule ℝ ℓ^2(ℕ, ℝ) :=
    ⨅ k : ℕ, LinearMap.ker ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 * k + 1)) : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℝ)
  let b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ) := lp.unconditionalBasis ENNReal.ofNat_ne_top
  have hmem_X (y : ℓ^2(ℕ, ℝ)) : y ∈ X ↔ ∀ k : ℕ, y (2 * k + 1) = 0 := by
    simp [X, Submodule.mem_iInf]
  have hne_bot : X ≠ ⊥ := by
    intro hbot
    have h0_mem : (lp.single 2 0 (1 : ℝ) : ℓ^2(ℕ, ℝ)) ∈ X :=
      (hmem_X _).mpr fun k ↦ by simp [lp.single_apply]
    have h0_eq : (lp.single 2 0 (1 : ℝ) : ℓ^2(ℕ, ℝ)) = 0 :=
      (Submodule.mem_bot ℝ).mp (hbot ▸ h0_mem)
    have hval := congrArg (fun y : ℓ^2(ℕ, ℝ) ↦ y 0) h0_eq
    simp [lp.single_apply] at hval
  have hne_top : X ≠ ⊤ := by
    intro htop
    have h1_mem : (lp.single 2 1 (1 : ℝ) : ℓ^2(ℕ, ℝ)) ∈ X := htop ▸ Submodule.mem_top
    have hval := (hmem_X _).mp h1_mem 0
    simp [lp.single_apply] at hval
  have hinf : ¬ FiniteDimensional ℝ X := by
    let u : ℕ → X := fun j ↦
      ⟨lp.single 2 (2 * j) 1, (hmem_X _).mpr fun k ↦ by
        have hne : 2 * k + 1 ≠ 2 * j := by omega
        simp [lp.single_apply, Pi.single_eq_of_ne hne]⟩
    have hli : LinearIndependent ℝ u := by
      rw [linearIndependent_iff']
      intro s c hc j hj
      have hval := congrArg ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 * j)).comp X.subtypeL) hc
      rw [map_zero, map_sum] at hval
      simp only [map_smul, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        lp.evalCLM_apply, u, lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, show ∀ i : ℕ, (2 * j = 2 * i ↔ i = j) from fun i ↦ by omega] at hval
      rw [Finset.sum_ite_eq' s j c] at hval
      simpa [hj] using hval
    intro hfin
    have : FiniteDimensional ℝ X := hfin
    exact Module.Finite.not_linearIndependent_of_infinite u hli
  have hb_one : b.unconditionalConstant = 1 :=
    lp.unconditionalConstant_unconditionalBasis ENNReal.ofNat_ne_top
  have hb_bi : b.toSchauderBasis.IsBimonotone :=
    lp.isBimonotone_toSchauderBasis_unconditionalBasis ENNReal.ofNat_ne_top
  have hb_sh : b.toSchauderBasis.IsShrinking :=
    b.toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual
      (lp.surjective_inclusionInDoubleDual (by norm_num) ENNReal.ofNat_ne_top)
  have h1comp : X.IsOneComplemented := by
    let E_even : Set ℕ := {i : ℕ | i % 2 = 0}
    let M : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := b.multiplier (indicatorLp E_even)
    have hM_coord (y : ℓ^2(ℕ, ℝ)) (i : ℕ) : M y i = (if i % 2 = 0 then 1 else 0) * y i := by
      simpa [b, M, E_even] using b.coord_multiplier (indicatorLp E_even) i y
    let P : ℓ^2(ℕ, ℝ) →L[ℝ] X := M.codRestrict X fun y ↦ (hmem_X _).mpr fun k ↦ by
      rw [hM_coord]; simp
    refine Submodule.isOneComplemented_iff.mpr ⟨P, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      ext i; change M y i = y i
      rw [hM_coord]
      by_cases hi : i % 2 = 0
      · simp [hi]
      · have hodd : i = 2 * (i / 2) + 1 := by omega
        have hy0 : y i = 0 := hodd ▸ (hmem_X y).mp hy (i / 2)
        simp [hi, hy0]
    · refine P.opNorm_le_bound zero_le_one fun y ↦ ?_
      change ‖M y‖ ≤ 1 * ‖y‖
      have hM_norm : ‖M‖ ≤ 1 := by
        calc ‖M‖ ≤ b.unconditionalConstant * ‖indicatorLp (𝕜 := ℝ) E_even‖ :=
              b.norm_multiplier_le_unconditionalConstant _
          _ ≤ 1 * 1 := by
              rw [hb_one]
              exact mul_le_mul_of_nonneg_left (norm_indicatorLp_le_one E_even) zero_le_one
          _ = 1 := mul_one 1
      exact (M.le_opNorm y).trans (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg y))
  exact ⟨X, b, hne_bot, hne_top, hinf, h1comp, hb_bi, hb_sh, hb_one,
    hasPropertyE_of_isOneComplemented h1comp hinf b.toSchauderBasis hb_bi hb_sh,
    not_hasBallCoveringProperty_calkinAlgebra_of_isOneComplemented h1comp hinf b hb_sh hb_one⟩

end Papers.arxiv_2607_14879
