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
public import Mathlib.Algebra.Module.LinearMap.FiniteRange

import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Uniform Ball Covering Property for Operator Spaces and Endomorphism Algebras

This module formalizes Section 3 ("BCP for $\mathcal{B}(X)$") of Sreejith Siju and Bentuo Zheng,
*Ball covering property on operators and Calkin algebras* (`arXiv:2607.14879v1`), in Lean with
standard axioms:

1. **Operator subspaces containing finite-rank maps
   (`hasUniformBallCoveringProperty_of_hasFiniteRange_le`)**:
   if `X` is a normed space over `ℝ` or `ℂ` with separable continuous dual `StrongDual 𝕜 X` and `Y`
   is a Banach space admitting an `ℕ`-indexed unconditional Schauder basis `b` with
   `b.unconditionalConstant < 2`, then every `𝕜`-linear subspace `E` of `X →L[𝕜] Y` containing all
   continuous finite-rank operators (`LinearMap.HasFiniteRange`) satisfies
   `NormedSpace.HasUniformBallCoveringProperty E`.
2. **Full bounded-operator, compact-operator, and endomorphism specializations**:
   immediate specializations to `X →L[𝕜] Y`, `compactOperator (RingHom.id 𝕜) X Y`, and the Banach
   algebra `X →L[𝕜] X` when `b` is a shrinking unconditional basis of `X` with
   `b.unconditionalConstant < 2`.
3. **Concrete sequence-space instantiations and non-monotone sharpness witness**:
   instantiations on `ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)` for
   `1 < p < ∞`, on `C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)` and `C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)`, and an explicit
   sheared unconditional basis `b` on `ℓ^2(ℕ, ℝ)` simultaneously satisfying `IsShrinking`,
   `¬ IsMonotone`, and `1 < b.unconditionalConstant < 2`.

## Proof architecture note

After unit-normalizing `b` to `e = b.normalize` with `γ = e.unconditionalConstant` (`1 ≤ γ < 2`,
gap `δ = 2 - γ > 0`), the coordinate reflection `id - 2 • e.proj F` is the `±1`
coordinate multiplier `e.multiplier (signLp F)`, hence has operator norm at most `γ` for every
finite set `F : Finset ℕ`. Since `1 ≤ β₁ = ⨆ F, ‖(e.proj F).comp T‖` holds for every unit-norm
operator `T : X →L[𝕜] Y`, the `q = 2` finite-rank centers `2 • ∑ i ∈ F, x^*_{m_i} ⊗ e_i` drawn from
a countable dense sequence in `Metric.closedBall (0 : StrongDual 𝕜 X) γ` cover the entire unit
sphere of `E` uniformly with norm gap `(2 - γ) / 4 > 0` and radius bound `5`, without requiring
completeness of `X` or a case split at `(7 / 4) * β₁`.

## Main declarations

* `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_of_hasFiniteRange_le`: UBCP for any
  submodule `E ≤ (X →L[𝕜] Y)` containing all continuous finite-rank operators when `StrongDual 𝕜 X`
  is separable and `b.unconditionalConstant < 2`.
* `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_continuousLinearMap`: UBCP for the full
  operator space `X →L[𝕜] Y`.
* `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_compactOperator`: UBCP for the
  submodule `compactOperator (RingHom.id 𝕜) X Y` of compact operators.
* `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_endomorphism`: UBCP for `X →L[𝕜] X`
  when `X` has a shrinking unconditional Schauder basis with `b.unconditionalConstant < 2`.
* `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_lp_endomorphism`,
  `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_lp_to_lp_one`: UBCP for
  `ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)` (`1 < p < ∞`).
* `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_zeroAtInfty_endomorphism`,
  `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_zeroAtInfty_to_lp_one`: UBCP for
  `C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)` and `C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)`.
* `Papers.arxiv_2607_14879.exists_nonMonotone_shrinking_lt_two_ubcp_witness`: explicit sheared
  unconditional basis `b` on `ℓ^2(ℕ, ℝ)` witnessing `b.toSchauderBasis.IsShrinking`,
  `¬ b.toSchauderBasis.IsMonotone`, `1 < b.unconditionalConstant`, `b.unconditionalConstant < 2`,
  and `NormedSpace.HasUniformBallCoveringProperty (ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ))`.

## Source correspondence

Corresponds to `arXiv:2607.14879v1`, Section 3 (`\section{BCP for $\mathcal{B}(X)$}`, lines 441–530
of `Ball_covering_property_on_operators_and_Calkin_algebra.tex`):
- Section 3 unlabelled Theorem (lines 444–525, UBCP of subspaces `E` of `B(X, Y)` containing
  `F(X, Y)` when `X*` is separable and `Y` has an unconditional basis with unconditional constant
  `< 2`): `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_of_hasFiniteRange_le`,
  `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_continuousLinearMap` (`E = B(X, Y)`),
  and `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_compactOperator` (`E = K(X, Y)`).
- Section 3 unlabelled Corollary (lines 527–529, UBCP of `B(X)` when `X` has a shrinking
  unconditional basis with unconditional constant `< 2`):
  `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_endomorphism`.
- Section 3 introductory sequence-space examples and strictly non-monotone `< 2` regime (lines
  442–443, 527–529): `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_lp_endomorphism`,
  `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_lp_to_lp_one`,
  `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_zeroAtInfty_endomorphism`,
  `Papers.arxiv_2607_14879.hasUniformBallCoveringProperty_zeroAtInfty_to_lp_one`, and
  `Papers.arxiv_2607_14879.exists_nonMonotone_shrinking_lt_two_ubcp_witness`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

namespace Papers.arxiv_2607_14879

section PrivateHelpers

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- In any separable normed space, every closed ball around `0` of nonnegative radius contains a
dense sequence. -/
private lemma exists_dense_seq_closedBall {Z : Type*} [SeminormedAddCommGroup Z]
    [TopologicalSpace.SeparableSpace Z] {r : ℝ} (hr : 0 ≤ r) :
    ∃ d : ℕ → Z, (∀ m, ‖d m‖ ≤ r) ∧ ∀ z : Z, ‖z‖ ≤ r → ∀ ε > 0, ∃ m, ‖z - d m‖ < ε := by
  obtain ⟨D, hD_sub, hD_cnt, hD_clos⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace
      (Metric.closedBall (0 : Z) r)).exists_countable_dense_subset
  have h0_clos : (0 : Z) ∈ closure D := hD_clos (Metric.mem_closedBall_self hr)
  obtain ⟨d₀, hd₀, -⟩ := Metric.mem_closure_iff.mp h0_clos 1 zero_lt_one
  obtain ⟨d, rfl⟩ := hD_cnt.exists_eq_range ⟨d₀, hd₀⟩
  refine ⟨d, fun m ↦ mem_closedBall_zero_iff.mp (hD_sub (Set.mem_range_self m)),
    fun z hz ε hε ↦ ?_⟩
  obtain ⟨_, ⟨m, rfl⟩, hzm⟩ :=
    Metric.mem_closure_iff.mp (hD_clos (mem_closedBall_zero_iff.mpr hz)) ε hε
  rw [dist_eq_norm] at hzm
  exact ⟨m, hzm⟩

/-- Every rank-one continuous linear map `φ.smulRight y` has finite-dimensional range. -/
private lemma hasFiniteRange_smulRight (φ : StrongDual 𝕜 X) (y : Y) :
    ((φ.smulRight y : X →L[𝕜] Y) : X →ₗ[𝕜] Y).HasFiniteRange := by
  have hfactor : ((φ.smulRight y : X →L[𝕜] Y) : X →ₗ[𝕜] Y) =
      (LinearMap.toSpanSingleton 𝕜 Y y).comp (φ : X →ₗ[𝕜] 𝕜) := by
    ext x
    rfl
  rw [hfactor]
  exact LinearMap.HasFiniteRange.of_isNoetherian_rng.comp_left _

/-- Scalar multiples of finite sums of rank-one operators have finite-dimensional range. -/
private lemma hasFiniteRange_smul_sum_smulRight {ι : Type*} (c : 𝕜) (S : Finset ι)
    (φ : ι → StrongDual 𝕜 X) (v : ι → Y) :
    (((c • ∑ p ∈ S, (φ p).smulRight (v p) : X →L[𝕜] Y) : X →ₗ[𝕜] Y)).HasFiniteRange := by
  rw [← LinearMap.mem_finiteRange_iff_hasFiniteRange, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_sum]
  refine Submodule.smul_mem _ c (Submodule.sum_mem _ fun p _ ↦ ?_)
  rw [LinearMap.mem_finiteRange_iff_hasFiniteRange]
  exact hasFiniteRange_smulRight (φ p) (v p)

/-- Bounded `±1` sequence equal to `-1` on `F` and `1` outside `F`. -/
private noncomputable def signLp (F : Finset ℕ) : ℓ^∞(ℕ, 𝕜) :=
  ⟨fun i ↦ if i ∈ F then -1 else 1, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩

private lemma signLp_apply (F : Finset ℕ) (i : ℕ) :
    signLp (𝕜 := 𝕜) F i = if i ∈ F then -1 else 1 := rfl

private lemma norm_signLp_le_one (F : Finset ℕ) :
    ‖signLp (𝕜 := 𝕜) F‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun i ↦ by
    rw [signLp_apply]; split_ifs <;> simp

/-- In a Banach space `Y` with unconditional basis `e`, the reflection `id - 2 • e.proj F` across
the complement of `F` has operator norm at most `e.unconditionalConstant`. -/
private lemma norm_id_sub_two_smul_proj_le [CompleteSpace Y]
    (e : UnconditionalSchauderBasis ℕ 𝕜 Y) (F : Finset ℕ) :
    ‖ContinuousLinearMap.id 𝕜 Y - (2 : 𝕜) • e.proj F‖ ≤ e.unconditionalConstant := by
  have hrefl : e.multiplier (signLp (𝕜 := 𝕜) F) =
      ContinuousLinearMap.id 𝕜 Y - (2 : 𝕜) • e.proj F :=
    e.multiplier_eq_iff.mpr fun i ↦ by
      rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
        GeneralSchauderBasis.proj_apply_basis_mem, signLp_apply]
      by_cases hi : i ∈ F
      · simp only [hi, ↓reduceIte, two_smul, neg_one_smul]
        abel
      · simp [hi]
  rw [← hrefl]
  calc ‖e.multiplier (signLp (𝕜 := 𝕜) F)‖
      ≤ e.unconditionalConstant * ‖signLp (𝕜 := 𝕜) F‖ :=
        e.norm_multiplier_le_unconditionalConstant _
    _ ≤ e.unconditionalConstant * 1 :=
        mul_le_mul_of_nonneg_left (norm_signLp_le_one F) e.unconditionalConstant_nonneg
    _ = e.unconditionalConstant := mul_one _

/-- For a normalized unconditional basis `e` of a Banach space `Y` and `T : X →L[𝕜] Y`, the family
of finite-projection norms `‖(e.proj F).comp T‖` is bounded above by `e.unconditionalConstant * ‖T‖`
and its supremum dominates `‖T‖`. -/
private lemma bddAbove_and_norm_le_sSup_proj_comp [CompleteSpace Y]
    (e : UnconditionalSchauderBasis ℕ 𝕜 Y) (T : X →L[𝕜] Y) :
    BddAbove (Set.range fun F : Finset ℕ ↦ ‖(e.proj F).comp T‖) ∧
      ‖T‖ ≤ sSup (Set.range fun F : Finset ℕ ↦ ‖(e.proj F).comp T‖) := by
  let S : Set ℝ := Set.range fun F : Finset ℕ ↦ ‖(e.proj F).comp T‖
  have hbdd : BddAbove S := by
    refine ⟨e.unconditionalConstant * ‖T‖, ?_⟩
    rintro _ ⟨F, rfl⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (e.norm_proj_le_unconditionalConstant F) (norm_nonneg T))
  refine ⟨hbdd, ?_⟩
  have hβ_nonneg : 0 ≤ sSup S :=
    (norm_nonneg ((e.proj ∅).comp T)).trans (le_csSup hbdd ⟨∅, rfl⟩)
  refine T.opNorm_le_bound hβ_nonneg fun x ↦ ?_
  refine le_of_tendsto (e.toSchauderBasis.tendsto_proj (T x)).norm (Eventually.of_forall fun n ↦ ?_)
  rw [e.toSchauderBasis_proj n]
  calc ‖e.proj (Finset.range n) (T x)‖
      = ‖((e.proj (Finset.range n)).comp T) x‖ := rfl
    _ ≤ ‖(e.proj (Finset.range n)).comp T‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
    _ ≤ sSup S * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨Finset.range n, rfl⟩) (norm_nonneg x)

/-- Decomposes `(e.proj F).comp T` as a finite sum of rank-one maps `((e.coord i).comp T) ⊗ e_i`
and bounds each dual functional `‖(e.coord i).comp T‖ ≤ e.unconditionalConstant * ‖T‖` when `e` is
unit-normalized. -/
private lemma proj_comp_eq_sum_and_norm_coord_comp_le [CompleteSpace Y]
    (e : UnconditionalSchauderBasis ℕ 𝕜 Y) (he : e.IsNormalized) (T : X →L[𝕜] Y) :
    (∀ F : Finset ℕ, (e.proj F).comp T = ∑ i ∈ F, ((e.coord i).comp T).smulRight (e i)) ∧
      ∀ i : ℕ, ‖(e.coord i).comp T‖ ≤ e.unconditionalConstant * ‖T‖ := by
  refine ⟨fun F ↦ ?_, fun i ↦ ?_⟩
  · ext x
    simp [GeneralSchauderBasis.proj_apply]
  · have he_i : ‖e i‖ = 1 := e.isNormalized_iff.mp he i
    have hsing : (e.proj {i}).comp T = ((e.coord i).comp T).smulRight (e i) := by
      ext x
      simp [GeneralSchauderBasis.proj_singleton]
    calc ‖(e.coord i).comp T‖
        = ‖(e.coord i).comp T‖ * ‖e i‖ := by rw [he_i, mul_one]
      _ = ‖((e.coord i).comp T).smulRight (e i)‖ :=
          (ContinuousLinearMap.norm_smulRight_apply _ _).symm
      _ = ‖(e.proj {i}).comp T‖ := by rw [← hsing]
      _ ≤ ‖e.proj {i}‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ e.unconditionalConstant * ‖T‖ :=
          mul_le_mul_of_nonneg_right (e.norm_proj_le_unconditionalConstant {i}) (norm_nonneg T)

end PrivateHelpers

section OperatorUBCP

/-- If `X` is a normed space over `ℝ` or `ℂ` with separable continuous dual `StrongDual 𝕜 X` and
`Y` is a Banach space admitting an `ℕ`-indexed unconditional Schauder basis `b` with
`b.unconditionalConstant < 2`, then every submodule `E` of `X →L[𝕜] Y` containing all continuous
finite-rank operators has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_of_hasFiniteRange_le
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) (hb : b.unconditionalConstant < 2)
    (E : Submodule 𝕜 (X →L[𝕜] Y))
    (hE : ∀ F : X →L[𝕜] Y, (F : X →ₗ[𝕜] Y).HasFiniteRange → F ∈ E) :
    NormedSpace.HasUniformBallCoveringProperty E := by
  classical
  let e : UnconditionalSchauderBasis ℕ 𝕜 Y := b.normalize
  have he_norm : e.IsNormalized := b.isNormalized_normalize
  have he_norm_eq (i : ℕ) : ‖e i‖ = 1 := e.isNormalized_iff.mp he_norm i
  set γ : ℝ := e.unconditionalConstant
  have hγ_eq : γ = b.unconditionalConstant := b.unconditionalConstant_normalize
  have hγ_ge_one : 1 ≤ γ := e.one_le_unconditionalConstant
  have hγ_lt_two : γ < 2 := hγ_eq.trans_lt hb
  set δ : ℝ := 2 - γ
  have hδ_pos : 0 < δ := sub_pos.mpr hγ_lt_two
  obtain ⟨xstar, _, hxstar_dense⟩ :=
    exists_dense_seq_closedBall (Z := StrongDual 𝕜 X) (zero_le_one.trans hγ_ge_one)
  let center : Finset (ℕ × ℕ) → (X →L[𝕜] Y) :=
    fun S ↦ (2 : 𝕜) • ∑ p ∈ S, (xstar p.2).smulRight (e p.1)
  have hcenter_mem (S : Finset (ℕ × ℕ)) : center S ∈ E :=
    hE (center S) (hasFiniteRange_smul_sum_smulRight _ S (fun p ↦ xstar p.2) (fun p ↦ e p.1))
  let A : Set E := {a : E | (a : X →L[𝕜] Y) ∈ Set.range center ∧ ‖a‖ ≤ 5}
  have hA_cnt : A.Countable := by
    refine ((Set.countable_range center).preimage Subtype.val_injective).mono ?_
    exact fun _ ha ↦ ha.1
  refine NormedSpace.hasUniformBallCoveringProperty_of_countable_centers
    hA_cnt (by norm_num : (0 : ℝ) < 5) (by positivity : (0 : ℝ) < δ / 4)
    (fun _ ha ↦ ha.2) fun u hu ↦ ?_
  let T : X →L[𝕜] Y := (u : X →L[𝕜] Y)
  have hT_norm : ‖T‖ = 1 := (Submodule.norm_coe u).trans (mem_sphere_zero_iff_norm.mp hu)
  have hproj_sup := bddAbove_and_norm_le_sSup_proj_comp e T
  set β₁ : ℝ := sSup (Set.range fun F : Finset ℕ ↦ ‖(e.proj F).comp T‖)
  have hβ₁_ge_one : 1 ≤ β₁ := hT_norm ▸ hproj_sup.2
  have hβ₁_le_γ : β₁ ≤ γ := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨F, rfl⟩
    calc ‖(e.proj F).comp T‖ ≤ ‖e.proj F‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ γ * 1 := by
          rw [hT_norm]
          exact mul_le_mul_of_nonneg_right (e.norm_proj_le_unconditionalConstant F) zero_le_one
      _ = γ := mul_one γ
  obtain ⟨_, ⟨F, rfl⟩, hF_gt⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty _) (by linarith : β₁ - δ / 8 < β₁)
  have hF_le : ‖(e.proj F).comp T‖ ≤ β₁ := le_csSup hproj_sup.1 ⟨F, rfl⟩
  have hcoord := proj_comp_eq_sum_and_norm_coord_comp_le e he_norm T
  let ε_F : ℝ := (δ / 8) / (F.card + 1 : ℝ)
  have hε_F_pos : 0 < ε_F := by positivity
  have hpick (i : ℕ) : ∃ m : ℕ, ‖(e.coord i).comp T - xstar m‖ < ε_F := by
    have hi_le : ‖(e.coord i).comp T‖ ≤ γ := by
      simpa [hT_norm] using hcoord.2 i
    exact hxstar_dense ((e.coord i).comp T) hi_le ε_F hε_F_pos
  choose m hm using hpick
  let S : Finset (ℕ × ℕ) := F.image fun i ↦ (i, m i)
  let op : X →L[𝕜] Y := center S
  have hop_eq : op = (2 : 𝕜) • ∑ i ∈ F, (xstar (m i)).smulRight (e i) := by
    dsimp only [op, center, S]
    rw [Finset.sum_image fun i _ j _ hij ↦ (Prod.mk.inj hij).1]
  let err : X →L[𝕜] Y := (e.proj F).comp T - ∑ i ∈ F, (xstar (m i)).smulRight (e i)
  have herr_norm : ‖err‖ < δ / 8 := by
    have herr_eq : err = ∑ i ∈ F, ((e.coord i).comp T - xstar (m i)).smulRight (e i) := by
      rw [show err = (e.proj F).comp T - ∑ i ∈ F, (xstar (m i)).smulRight (e i) from rfl,
        hcoord.1 F, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext x
      simp [sub_smul]
    rw [herr_eq]
    calc ‖∑ i ∈ F, ((e.coord i).comp T - xstar (m i)).smulRight (e i)‖
        ≤ ∑ i ∈ F, ‖((e.coord i).comp T - xstar (m i)).smulRight (e i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ F, ‖(e.coord i).comp T - xstar (m i)‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [ContinuousLinearMap.norm_smulRight_apply, he_norm_eq i, mul_one]
      _ ≤ ∑ _i ∈ F, ε_F := Finset.sum_le_sum fun i _ ↦ (hm i).le
      _ = (F.card : ℝ) * ε_F := by simp
      _ < ((F.card : ℝ) + 1) * ε_F := mul_lt_mul_of_pos_right (lt_add_one _) hε_F_pos
      _ = δ / 8 := mul_div_cancel₀ (δ / 8) (by positivity)
  have htwo_norm : ‖(2 : 𝕜)‖ = 2 := by
    rw [← RCLike.ofReal_ofNat 2, RCLike.norm_ofReal]
    norm_num
  have hdiff_two : (2 : 𝕜) • (e.proj F).comp T - op = (2 : 𝕜) • err := by
    rw [hop_eq, ← smul_sub]
  have hdiff_two_norm : ‖(2 : 𝕜) • (e.proj F).comp T - op‖ < δ / 4 := by
    rw [hdiff_two, norm_smul, htwo_norm]
    linarith
  have htwo_proj_norm : ‖(2 : 𝕜) • (e.proj F).comp T‖ = 2 * ‖(e.proj F).comp T‖ := by
    rw [norm_smul, htwo_norm]
  have hop_le_five : ‖op‖ ≤ 5 := by
    have htri : ‖op‖ ≤ ‖(2 : 𝕜) • (e.proj F).comp T‖ +
        ‖(2 : 𝕜) • (e.proj F).comp T - op‖ := by
      nth_rw 1 [show op = (2 : 𝕜) • (e.proj F).comp T -
        ((2 : 𝕜) • (e.proj F).comp T - op) by abel]
      exact norm_sub_le _ _
    linarith
  have hop_gt : 2 * β₁ - δ / 2 < ‖op‖ := by
    have htri : ‖(2 : 𝕜) • (e.proj F).comp T‖ ≤
        ‖op‖ + ‖(2 : 𝕜) • (e.proj F).comp T - op‖ := by
      nth_rw 1 [show (2 : 𝕜) • (e.proj F).comp T =
        op + ((2 : 𝕜) • (e.proj F).comp T - op) by abel]
      exact norm_add_le _ _
    linarith
  have hrefl_T : ‖T - (2 : 𝕜) • (e.proj F).comp T‖ ≤ γ := by
    have hcomp : T - (2 : 𝕜) • (e.proj F).comp T =
        (ContinuousLinearMap.id 𝕜 Y - (2 : 𝕜) • e.proj F).comp T := by
      ext x
      simp
    rw [hcomp]
    calc ‖(ContinuousLinearMap.id 𝕜 Y - (2 : 𝕜) • e.proj F).comp T‖
        ≤ ‖ContinuousLinearMap.id 𝕜 Y - (2 : 𝕜) • e.proj F‖ * ‖T‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ γ * 1 := by
          rw [hT_norm]
          exact mul_le_mul_of_nonneg_right (norm_id_sub_two_smul_proj_le e F) zero_le_one
      _ = γ := mul_one γ
  have hT_sub_op : ‖T - op‖ < ‖op‖ - δ / 4 := by
    have htri : ‖T - op‖ ≤ ‖T - (2 : 𝕜) • (e.proj F).comp T‖ +
        ‖(2 : 𝕜) • (e.proj F).comp T - op‖ := by
      rw [show T - op = (T - (2 : 𝕜) • (e.proj F).comp T) +
        ((2 : 𝕜) • (e.proj F).comp T - op) by abel]
      exact norm_add_le _ _
    linarith
  let a : E := ⟨op, hcenter_mem S⟩
  refine ⟨a, ⟨⟨S, rfl⟩, hop_le_five⟩, ?_⟩
  change ‖T - op‖ < ‖op‖ - δ / 4
  exact hT_sub_op

/-- If `X` is a normed space over `ℝ` or `ℂ` with separable continuous dual `StrongDual 𝕜 X` and
`Y` is a Banach space admitting an `ℕ`-indexed unconditional Schauder basis `b` with
`b.unconditionalConstant < 2`, then the full space `X →L[𝕜] Y` of continuous linear operators has
the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_continuousLinearMap
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) (hb : b.unconditionalConstant < 2) :
    NormedSpace.HasUniformBallCoveringProperty (X →L[𝕜] Y) := by
  let eTop : (⊤ : Submodule 𝕜 (X →L[𝕜] Y)) ≃ₗᵢ[𝕜] (X →L[𝕜] Y) :=
    { Submodule.topEquiv with norm_map' := fun _ ↦ rfl }
  exact eTop.hasUniformBallCoveringProperty_iff.mp
    (hasUniformBallCoveringProperty_of_hasFiniteRange_le b hb ⊤ fun _ _ ↦ Submodule.mem_top)

/-- If `X` is a normed space over `ℝ` or `ℂ` with separable continuous dual `StrongDual 𝕜 X` and
`Y` is a Banach space admitting an `ℕ`-indexed unconditional Schauder basis `b` with
`b.unconditionalConstant < 2`, then the submodule `compactOperator (RingHom.id 𝕜) X Y` of compact
linear operators from `X` to `Y` has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_compactOperator
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) (hb : b.unconditionalConstant < 2) :
    NormedSpace.HasUniformBallCoveringProperty (compactOperator (RingHom.id 𝕜) X Y) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact hasUniformBallCoveringProperty_of_hasFiniteRange_le b hb
    (compactOperator (RingHom.id 𝕜) X Y) fun _ hF ↦ hF.isCompactOperator

/-- If `X` is a Banach space over `ℝ` or `ℂ` admitting an `ℕ`-indexed shrinking unconditional
Schauder basis `b` with `b.unconditionalConstant < 2`, then the endomorphism algebra `X →L[𝕜] X`
has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_endomorphism
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb_sh : b.toSchauderBasis.IsShrinking)
    (hb : b.unconditionalConstant < 2) :
    NormedSpace.HasUniformBallCoveringProperty (X →L[𝕜] X) := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 X) :=
    hb_sh.isShrinkingMarkushevichBasis.separableSpace_strongDual
  exact hasUniformBallCoveringProperty_continuousLinearMap b hb

end OperatorUBCP

/-! ### Concrete sequence-space instantiations and non-monotone `< 2` witness -/

/-- For `1 < p < ∞`, the Banach algebra `ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)` over `ℝ` or `ℂ` has the
uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_lp_endomorphism
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    NormedSpace.HasUniformBallCoveringProperty (ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)) := by
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp
  have hb_sh : b.toSchauderBasis.IsShrinking :=
    b.toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual
      (lp.surjective_inclusionInDoubleDual hp₁ hp)
  have hb_lt : b.unconditionalConstant < 2 := by
    rw [lp.unconditionalConstant_unconditionalBasis hp]
    exact one_lt_two
  exact hasUniformBallCoveringProperty_endomorphism b hb_sh hb_lt

/-- For `1 < p < ∞`, the operator space `ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)` into the non-reflexive codomain
`ℓ^1(ℕ, 𝕜)` (whose coordinate basis is not shrinking) has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_lp_to_lp_one
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    NormedSpace.HasUniformBallCoveringProperty (ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)) := by
  let bp := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp
  have hbp_sh : bp.toSchauderBasis.IsShrinking :=
    bp.toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual
      (lp.surjective_inclusionInDoubleDual hp₁ hp)
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 ℓ^p(ℕ, 𝕜)) :=
    hbp_sh.isShrinkingMarkushevichBasis.separableSpace_strongDual
  let b1 := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 1) ENNReal.one_ne_top
  have hb1_lt : b1.unconditionalConstant < 2 := by
    rw [lp.unconditionalConstant_unconditionalBasis ENNReal.one_ne_top]
    exact one_lt_two
  exact hasUniformBallCoveringProperty_continuousLinearMap b1 hb1_lt

private lemma separableSpace_strongDual_zeroAtInfty_nat (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 C₀(ℕ, 𝕜)) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : TopologicalSpace.SeparableSpace ℓ^1(ℕ, 𝕜) := lp.separableSpace ENNReal.one_ne_top
  rw [← TopologicalSpace.isSeparable_univ_iff,
    ← (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).surjective.range_eq, ← Set.image_univ]
  exact (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance).image
    (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).continuous

/-- Over `ℝ` or `ℂ`, the Banach algebra `C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)` of continuous linear
endomorphisms of `c₀` has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_zeroAtInfty_endomorphism {𝕜 : Type*} [RCLike 𝕜] :
    NormedSpace.HasUniformBallCoveringProperty (C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 C₀(ℕ, 𝕜)) :=
    separableSpace_strongDual_zeroAtInfty_nat 𝕜
  let b := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  have hb_lt : b.unconditionalConstant < 2 := by
    rw [ZeroAtInftyContinuousMap.unconditionalConstant_unconditionalBasis]
    exact one_lt_two
  exact hasUniformBallCoveringProperty_continuousLinearMap b hb_lt

/-- Over `ℝ` or `ℂ`, the space `C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)` of continuous linear operators from `c₀`
into `ℓ^1` has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_zeroAtInfty_to_lp_one {𝕜 : Type*} [RCLike 𝕜] :
    NormedSpace.HasUniformBallCoveringProperty (C₀(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 C₀(ℕ, 𝕜)) :=
    separableSpace_strongDual_zeroAtInfty_nat 𝕜
  let b1 := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 1) ENNReal.one_ne_top
  have hb1_lt : b1.unconditionalConstant < 2 := by
    rw [lp.unconditionalConstant_unconditionalBasis ENNReal.one_ne_top]
    exact one_lt_two
  exact hasUniformBallCoveringProperty_continuousLinearMap b1 hb1_lt

/-- **Non-monotone `< 2` witness on `ℓ^2(ℕ, ℝ)`**: shearing the first two coordinates of the
canonical basis of `ℓ^2(ℕ, ℝ)` by `1 / 5` yields an unconditional Schauder basis `b` that is
shrinking, non-monotone (`¬ b.toSchauderBasis.IsMonotone`), and satisfies
`1 < b.unconditionalConstant < 2` (`b.unconditionalConstant ≤ 36 / 25`), witnessing the strictly
non-monotone regime of `hasUniformBallCoveringProperty_endomorphism`. -/
theorem exists_nonMonotone_shrinking_lt_two_ubcp_witness :
    ∃ b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ),
      b.toSchauderBasis.IsShrinking ∧
      ¬ b.toSchauderBasis.IsMonotone ∧
      1 < b.unconditionalConstant ∧
      b.unconditionalConstant < 2 ∧
      NormedSpace.HasUniformBallCoveringProperty (ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) := by
  let e := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top
  let N : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
    (1 / 5 : ℝ) • (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).smulRight (lp.single 2 1 1)
  have hNN (x : ℓ^2(ℕ, ℝ)) : N (N x) = 0 := by
    simp [N, lp.single_apply]
  have hN_norm : ‖N‖ ≤ 1 / 5 := by
    refine N.opNorm_le_bound (by norm_num) fun x ↦ ?_
    simp only [N, smul_apply, ContinuousLinearMap.smulRight_apply,
      lp.evalCLM_apply]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5),
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
    exact mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0) (by norm_num)
  let T : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := ContinuousLinearMap.id ℝ _ + N
  let S : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := ContinuousLinearMap.id ℝ _ - N
  have hT_norm : ‖T‖ ≤ 6 / 5 :=
    (norm_add_le _ _).trans (by linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℓ^2(ℕ, ℝ))])
  have hS_norm : ‖S‖ ≤ 6 / 5 :=
    (norm_sub_le _ _).trans (by linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℓ^2(ℕ, ℝ))])
  let U : ℓ^2(ℕ, ℝ) ≃L[ℝ] ℓ^2(ℕ, ℝ) := ContinuousLinearEquiv.equivOfInverse T S
    (fun x ↦ by simp [T, S, map_add, hNN x]) (fun x ↦ by simp [T, S, map_sub, hNN x])
  let b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ) := e.map U
  have hb_sh : b.toSchauderBasis.IsShrinking :=
    b.toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual
      (lp.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top)
  have hnot_mono : ¬ b.toSchauderBasis.IsMonotone := by
    intro hmono
    let v : ℓ^2(ℕ, ℝ) := b 0 - (1 / 5 : ℝ) • b 1
    have hp0 : b.toSchauderBasis.proj 1 (b 0) = b 0 := by
      simpa using b.toSchauderBasis.proj_apply_basis_mem 1 0
    have hp1 : b.toSchauderBasis.proj 1 (b 1) = 0 := by
      simpa using b.toSchauderBasis.proj_apply_basis_mem 1 1
    have hproj_v : b.toSchauderBasis.proj 1 v = b 0 := by
      dsimp only [v]; rw [map_sub, map_smul, hp0, hp1, smul_zero, sub_zero]
    have hb0 : b 0 = lp.single 2 0 1 + (1 / 5 : ℝ) • lp.single 2 1 1 := by
      ext i
      by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
        simp [b, GeneralSchauderBasis.map_apply, U, T, N, e, lp.single_apply, h0, h1]
    have hb1 : b 1 = lp.single 2 1 1 := by
      ext i
      simp [b, GeneralSchauderBasis.map_apply, U, T, N, e, lp.single_apply]
    have hv_eq : v = lp.single 2 0 1 := by
      dsimp only [v]; rw [hb0, hb1]; abel
    have hv_norm : ‖v‖ = 1 := by
      rw [hv_eq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    have hb0_sum : b 0 = ∑ i ∈ ({0, 1} : Finset ℕ),
        lp.single 2 i (if i = 0 then (1 : ℝ) else 1 / 5) := by
      rw [hb0, Finset.sum_pair zero_ne_one, ← lp.single_smul]
      simp
    have hb0_sq : ‖b 0‖ ^ 2 = 26 / 25 := by
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hns := lp.norm_sum_single (p := 2) hp2
        (fun i : ℕ ↦ if i = 0 then (1 : ℝ) else 1 / 5) ({0, 1} : Finset ℕ)
      rw [← hb0_sum] at hns
      norm_num [Finset.sum_pair zero_ne_one] at hns
      exact hns
    have hb0_gt_one : 1 < ‖b 0‖ := by nlinarith [norm_nonneg (b 0)]
    have hle : ‖b 0‖ ≤ 1 := by
      calc ‖b 0‖ = ‖b.toSchauderBasis.proj 1 v‖ := by rw [hproj_v]
        _ ≤ ‖b.toSchauderBasis.proj 1‖ * ‖v‖ := (b.toSchauderBasis.proj 1).le_opNorm v
        _ ≤ 1 * 1 := mul_le_mul (SchauderBasis.isMonotone_iff.mp hmono 1) hv_norm.le
            (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    linarith
  have hgt_one : 1 < b.unconditionalConstant := by
    by_contra hle
    exact hnot_mono
      (b.isBimonotone_toSchauderBasis_of_unconditionalConstant_le_one (not_lt.mp hle)).isMonotone
  have hle_const : b.unconditionalConstant ≤ 36 / 25 := by
    refine b.unconditionalConstant_le_iff.mpr ⟨by norm_num, fun s a c hac ↦ ?_⟩
    have hbi (i : ℕ) : b i = T (e i) := e.map_apply U i
    have hsum_a : ∑ i ∈ s, a i • b i = T (∑ i ∈ s, a i • e i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hbi i, map_smul]
    have hsum_c : ∑ i ∈ s, c i • e i = S (∑ i ∈ s, c i • b i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hbi i]
      congr 1
      simp [T, S, map_add, hNN (e i)]
    have he_dom : ‖∑ i ∈ s, a i • e i‖ ≤ ‖∑ i ∈ s, c i • e i‖ := by
      have h1 := e.norm_sum_le_unconditionalConstant_mul s hac
      rwa [lp.unconditionalConstant_unconditionalBasis (p := 2) ENNReal.ofNat_ne_top, one_mul]
        at h1
    rw [hsum_a]
    calc ‖T (∑ i ∈ s, a i • e i)‖
        ≤ ‖T‖ * ‖∑ i ∈ s, a i • e i‖ := T.le_opNorm _
      _ ≤ (6 / 5) * ‖S (∑ i ∈ s, c i • b i)‖ := by
          rw [← hsum_c]
          exact mul_le_mul hT_norm he_dom (norm_nonneg _) (by norm_num)
      _ ≤ (6 / 5) * ((6 / 5) * ‖∑ i ∈ s, c i • b i‖) :=
          mul_le_mul_of_nonneg_left
            ((S.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)))
            (by norm_num)
      _ = (36 / 25) * ‖∑ i ∈ s, c i • b i‖ := by ring
  have hlt_two : b.unconditionalConstant < 2 := hle_const.trans_lt (by norm_num)
  exact ⟨b, hb_sh, hnot_mono, hgt_one, hlt_two,
    hasUniformBallCoveringProperty_endomorphism b hb_sh hlt_two⟩

end Papers.arxiv_2607_14879
