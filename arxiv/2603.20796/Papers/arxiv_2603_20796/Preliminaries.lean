module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshmi Kanta Dey, Subhadip Pal, "On the
   geometry of $G$-norm", arXiv:2603.20796, https://arxiv.org/abs/2603.20796. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Papers.arxiv_2603_20796.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Preliminaries: The Sets $S_G(T)$, $\widetilde{S}_G(T)$, and the Bipolar Theorem

This module formalizes Section 2 of Lakshmi Kanta Dey and Subhadip Pal,
*On the geometry of $G$-norm* (`arXiv:2603.20796`), under standard Lean axioms, and re-exports
Section 1 from `Papers.arxiv_2603_20796.Basic`.

## Main declarations

* `gSpectrumSet`, `gNormSet`: the sets `S_G(T)` and `S̃_G(T)`, attaining `‖T‖_G` as a maximum,
  their sequential limit descriptions, and finite-dimensional reductions.
* `subspacePolar`, `subspaceBipolar`, `subspaceBipolar_eq_closedAbsConvexHull`,
  `subspaceBipolar_eq_closure_convexHull_of_unitCircle_smul`,
  `not_subspaceBipolar_eq_closure_convexHull_counterexample`: the bipolar theorem for `(X, 𝒳)`,
  its circled specialization, and a counterexample to the literal uncircled statement.
* `gNorm_id`, `isGNorm_id`: recovery of the usual operator norm `‖T‖_id = ‖T‖` and norm
  separation for `G = id`.

## Source correspondence

* Section 2 (`arXiv:2603.20796`, Preliminaries):
  - `gSpectrumSet` (`S_G(T)`) and `gNormSet` (`\widetilde{S}_G(T)`).
  - Proposition 2.1: `isGreatest_norm_gSpectrumSet`, `isGreatest_gNormSet`,
    `gNorm_eq_sSup_norm_gSpectrumSet`, `gNorm_eq_sSup_gNormSet`.
  - Proposition 2.2: `gSpectrumSet_eq_seqLimits`, `gNormSet_eq_seqLimits`.
  - Remark 2.3: `relNumericalRange_eq_seqLimits`.
  - Proposition 2.4: `gSpectrumSet_eq_of_finiteDimensional`,
    `relNumericalRange_eq_of_finiteDimensional`.
  - Theorem 2.5 (Bipolar Theorem): `subspaceBipolar_eq_closedAbsConvexHull` and
    `subspaceBipolar_eq_closure_convexHull_of_unitCircle_smul`.
* Section 1 (`arXiv:2603.20796`, line 107 remark): `gNorm_id` and `isGNorm_id`.

## Formalization Notes

* Section 2, Theorem 2.5 (`arXiv:2603.20796`, lines 282–290) defines the absolute polar
  `A^\circ = \{f \in \mathcal{X} : |f(x)| \le 1\}` and bipolar
  `A^{\circ\circ} = \{x \in X : |f(x)| \le 1\}` while stating
  `A^{\circ\circ} = \overline{\mathrm{co}}^{\sigma(X, \mathcal{X})}(A \cup \{\theta\})`. For
  `X = \mathbb{K}`, `\mathcal{X} = X^*`, and `A = \{1\}`, `-1 \in A^{\circ\circ}` whereas
  `\overline{\mathrm{co}}^{\sigma(X, \mathcal{X})}(A \cup \{0\})` lies in `\{x : \Re x \ge 0\}`
  (`not_subspaceBipolar_eq_closure_convexHull_counterexample`). The sharp repaired statement uses
  the closed absolutely convex hull (`subspaceBipolar_eq_closedAbsConvexHull`), which specializes
  to the closed convex hull when `A` is `S^1`-invariant
  (`subspaceBipolar_eq_closure_convexHull_of_unitCircle_smul`).
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped ComplexOrder Pointwise

namespace Papers.arxiv_2603_20796

/-! ### Section 2: $S_G(T)$, $\widetilde{S}_G(T)$, sequential limits, and finite dimensions -/

section GNormSpectrumAndFiniteDim

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

private abbrev specApprox (G T : X →L[𝕜] Y) (δ : ℝ) : Set 𝕜 :=
  {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
    ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ y' (T x) = z}

private abbrev gNormSlice (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) (δ : ℝ) : Set ℝ :=
  {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)}

/-- The set `S_G(T) = ⋂ δ > 0, closure {y' (T x) | ‖x‖ = 1, ‖y'‖ = 1, 1 - δ < ‖G x‖}`. -/
def gSpectrumSet (G T : X →L[𝕜] Y) : Set 𝕜 :=
  ⋂ δ ∈ Set.Ioi (0 : ℝ), closure {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
    ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ y' (T x) = z}

theorem gSpectrumSet_def (G T : X →L[𝕜] Y) :
    gSpectrumSet G T =
      ⋂ δ ∈ Set.Ioi (0 : ℝ), closure {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
        ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ y' (T x) = z} := rfl

@[simp, grind =]
theorem mem_gSpectrumSet_iff {G T : X →L[𝕜] Y} {z : 𝕜} :
    z ∈ gSpectrumSet G T ↔
      ∀ δ > 0, z ∈ closure {w : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
        ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ y' (T x) = w} := by
  simp [gSpectrumSet]

theorem relNumericalRange_subset_gSpectrumSet (G T : X →L[𝕜] Y) :
    relNumericalRange G T ⊆ gSpectrumSet G T := by
  intro z hz
  rw [mem_gSpectrumSet_iff]
  intro δ hδ
  refine closure_mono ?_ (mem_relNumericalRange_iff.mp hz δ hδ)
  rintro _ ⟨x, y', hx, hy', hre, rfl⟩
  refine ⟨x, y', hx, hy', ?_, rfl⟩
  calc 1 - δ < RCLike.re (y' (G x)) := hre
    _ ≤ ‖y' (G x)‖ := RCLike.re_le_norm _
    _ ≤ ‖y'‖ * ‖G x‖ := y'.le_opNorm _
    _ = ‖G x‖ := by rw [hy', one_mul]

private lemma specApprox_closure_subset_closedBall (G T : X →L[𝕜] Y) (δ : ℝ) :
    closure (specApprox G T δ) ⊆ Metric.closedBall (0 : 𝕜) ‖T‖ := by
  refine closure_minimal ?_ isClosed_closedBall
  rintro _ ⟨x, y', hx, hy', -, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖y' (T x)‖ ≤ ‖y'‖ * ‖T x‖ := y'.le_opNorm _
    _ ≤ 1 * (‖T‖ * ‖x‖) := by rw [hy']; gcongr; exact T.le_opNorm x
    _ = ‖T‖ := by rw [hx, one_mul, mul_one]

theorem gSpectrumSet_subset_closedBall (G T : X →L[𝕜] Y) :
    gSpectrumSet G T ⊆ Metric.closedBall (0 : 𝕜) ‖T‖ := fun _ hz ↦
  specApprox_closure_subset_closedBall G T 1 (mem_gSpectrumSet_iff.mp hz 1 zero_lt_one)

theorem isClosed_gSpectrumSet (G T : X →L[𝕜] Y) : IsClosed (gSpectrumSet G T) :=
  isClosed_biInter fun _ _ ↦ isClosed_closure

theorem isCompact_gSpectrumSet (G T : X →L[𝕜] Y) : IsCompact (gSpectrumSet G T) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact (isCompact_closedBall (0 : 𝕜) ‖T‖).of_isClosed_subset
    (isClosed_gSpectrumSet G T) (gSpectrumSet_subset_closedBall G T)

theorem gSpectrumSet_nonempty {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    (gSpectrumSet G T).Nonempty :=
  (relNumericalRange_nonempty hG T).mono (relNumericalRange_subset_gSpectrumSet G T)

/-- The norm-value set `S̃_G(T) = ⋂ δ > 0, closure {‖T x‖ | ‖x‖ = 1, 1 - δ < ‖G x‖}`. -/
def gNormSet (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) : Set ℝ :=
  ⋂ δ ∈ Set.Ioi (0 : ℝ), closure {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)}

theorem gNormSet_def (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) :
    gNormSet G T =
      ⋂ δ ∈ Set.Ioi (0 : ℝ), closure {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)} := rfl

@[simp, grind =]
theorem mem_gNormSet_iff {G : X →L[𝕜] Y} {T : X →L[𝕜] Z} {r : ℝ} :
    r ∈ gNormSet G T ↔
      ∀ δ > 0, r ∈ closure {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)} := by
  simp [gNormSet]

@[simp]
theorem gNormSet_eq_exists_dual [Nontrivial Y] (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) :
    gNormSet G T = ⋂ δ ∈ Set.Ioi (0 : ℝ), closure {r : ℝ | ∃ (x : X) (y' : StrongDual 𝕜 Y),
      ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ ‖T x‖ = r} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  obtain ⟨y'₀, hy'₀, _⟩ := exists_dual_vector 𝕜 v (norm_ne_zero_iff.mpr hv)
  ext r
  simp only [mem_gNormSet_iff, Set.mem_iInter]
  refine forall₂_congr fun δ _ ↦ ?_
  have hset : gNormSlice G T δ = {s : ℝ | ∃ (x : X) (y' : StrongDual 𝕜 Y),
      ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ ‖T x‖ = s} := by
    ext s
    exact ⟨by rintro ⟨x, hx, hGx, rfl⟩; exact ⟨x, y'₀, hx, hy'₀, hGx, rfl⟩,
      by rintro ⟨x, _, hx, -, hGx, rfl⟩; exact ⟨x, hx, hGx, rfl⟩⟩
  change r ∈ closure (gNormSlice G T δ) ↔ _
  rw [hset]

theorem gNormSet_eq_exists_dual_of_norm_eq_one {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Z) :
    gNormSet G T = ⋂ δ ∈ Set.Ioi (0 : ℝ), closure {r : ℝ | ∃ (x : X) (y' : StrongDual 𝕜 Y),
      ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < ‖G x‖ ∧ ‖T x‖ = r} := by
  have : Nontrivial Y := nontrivial_codomain_of_norm_eq_one hG
  exact gNormSet_eq_exists_dual G T

private lemma gNormSlice_closure_subset_Icc (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) (δ : ℝ) :
    closure (gNormSlice G T δ) ⊆ Set.Icc 0 ‖T‖ := by
  refine closure_minimal ?_ isClosed_Icc
  rintro _ ⟨x, hx, -, rfl⟩
  exact ⟨norm_nonneg _, (T.le_opNorm x).trans_eq (by rw [hx, mul_one])⟩

theorem gNormSet_subset_Icc (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) :
    gNormSet G T ⊆ Set.Icc 0 ‖T‖ := fun _ hr ↦
  gNormSlice_closure_subset_Icc G T 1 (mem_gNormSet_iff.mp hr 1 zero_lt_one)

theorem isClosed_gNormSet (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) : IsClosed (gNormSet G T) :=
  isClosed_biInter fun _ _ ↦ isClosed_closure

theorem isCompact_gNormSet (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) : IsCompact (gNormSet G T) :=
  isCompact_Icc.of_isClosed_subset (isClosed_gNormSet G T) (gNormSet_subset_Icc G T)

theorem gNormSet_nonempty {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Z) :
    (gNormSet G T).Nonempty := by
  refine nonempty_iInter_closure_of_antitone (S := gNormSlice G T) ?_ ?_ ?_
  · intro δ₁ δ₂ _ hle r hr
    rcases hr with ⟨x, hx, hGx, rfl⟩
    exact ⟨x, hx, lt_of_le_of_lt (sub_le_sub_left hle _) hGx, rfl⟩
  · intro δ hδ
    obtain ⟨x, hx, hGx⟩ := exists_norm_eq_one_norm_apply_gt hG hδ
    exact ⟨‖T x‖, x, hx, hGx, rfl⟩
  · intro δ _
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (gNormSlice_closure_subset_Icc G T δ)

/-- `‖T‖_G` is attained as the maximum modulus of elements of `gSpectrumSet G T` for `‖G‖ = 1`. -/
theorem isGreatest_norm_gSpectrumSet {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    IsGreatest ((fun z : 𝕜 ↦ ‖z‖) '' gSpectrumSet G T) (gNorm G T) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hY : Nontrivial Y := nontrivial_codomain_of_norm_eq_one hG
  have hne : ∀ δ > 0, (specApprox G T δ).Nonempty := fun δ hδ ↦ by
    obtain ⟨x, hx, hGx⟩ := exists_norm_eq_one_norm_apply_gt hG hδ
    obtain ⟨y', hy', _⟩ := exists_dual_vector' 𝕜 (G x)
    exact ⟨y' (T x), x, y', hx, hy', hGx, rfl⟩
  have hcpt : ∀ δ > 0, IsCompact (closure (specApprox G T δ)) := fun δ _ ↦
    (isCompact_closedBall (0 : 𝕜) ‖T‖).of_isClosed_subset isClosed_closure
      (specApprox_closure_subset_closedBall G T δ)
  have hgr := isGreatest_image_iInter_closure_of_antitone (S := specApprox G T)
    (fun δ₁ δ₂ _ hle z hz ↦ by
      rcases hz with ⟨x, y', hx, hy', hGx, rfl⟩
      exact ⟨x, y', hx, hy', lt_of_le_of_lt (sub_le_sub_left hle _) hGx, rfl⟩)
    hne hcpt continuous_norm
  have hbdd_slice (δ : ℝ) : BddAbove (gNormSlice G T δ) :=
    ⟨‖T‖, by rintro _ ⟨x, hx, -, rfl⟩; exact (T.le_opNorm x).trans_eq (by rw [hx, mul_one])⟩
  have hslice (δ : ℝ) (hδ : 0 < δ) :
      sSup ((fun z : 𝕜 ↦ ‖z‖) '' specApprox G T δ) = sSup (gNormSlice G T δ) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ((hne δ hδ).image _) ?_
      rintro _ ⟨_, ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩
      exact ((y'.le_opNorm (T x)).trans_eq (by rw [hy', one_mul])).trans
        (le_csSup (hbdd_slice δ) ⟨x, hx, hGx, rfl⟩)
    · obtain ⟨x₀, hx₀, hGx₀⟩ := exists_norm_eq_one_norm_apply_gt hG hδ
      refine csSup_le ⟨‖T x₀‖, x₀, hx₀, hGx₀, rfl⟩ ?_
      rintro _ ⟨x, hx, hGx, rfl⟩
      obtain ⟨y', hy', hy'Tx⟩ := exists_dual_vector' 𝕜 (T x)
      have hnorm : ‖y' (T x)‖ = ‖T x‖ := by simp [hy'Tx]
      rw [← hnorm]
      refine le_csSup ?_ ⟨y' (T x), ⟨x, y', hx, hy', hGx, rfl⟩, rfl⟩
      exact ((hcpt δ hδ).image continuous_norm).bddAbove.mono (image_mono subset_closure)
  have hinf : sInf ((fun δ : ℝ ↦ sSup ((fun z : 𝕜 ↦ ‖z‖) '' specApprox G T δ)) '' Set.Ioi 0) =
      gNorm G T := by
    rw [gNorm_def]
    congr 1; ext r; simp only [Set.mem_image]
    exact ⟨by rintro ⟨δ, hδ, rfl⟩; exact ⟨δ, hδ, (hslice δ hδ).symm⟩,
      by rintro ⟨δ, hδ, rfl⟩; exact ⟨δ, hδ, hslice δ hδ⟩⟩
  rwa [hinf] at hgr

/-- `‖T‖_G` is the maximum element of `gNormSet G T` whenever `‖G‖ = 1`. -/
theorem isGreatest_gNormSet {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Z) :
    IsGreatest (gNormSet G T) (gNorm G T) := by
  have hgr := isGreatest_image_iInter_closure_of_antitone (S := gNormSlice G T)
    (fun δ₁ δ₂ _ hle r hr ↦ by
      rcases hr with ⟨x, hx, hGx, rfl⟩
      exact ⟨x, hx, lt_of_le_of_lt (sub_le_sub_left hle _) hGx, rfl⟩)
    (fun δ hδ ↦ by
      obtain ⟨x, hx, hGx⟩ := exists_norm_eq_one_norm_apply_gt hG hδ
      exact ⟨‖T x‖, x, hx, hGx, rfl⟩)
    (fun δ _ ↦ isCompact_Icc.of_isClosed_subset isClosed_closure
      (gNormSlice_closure_subset_Icc G T δ))
    continuous_id
  simpa only [Set.image_id, gNormSet_def, gNorm_def] using hgr

/-- Supremum formula `‖T‖_G = sSup {‖z‖ | z ∈ gSpectrumSet G T}` for `‖G‖ = 1`. -/
theorem gNorm_eq_sSup_norm_gSpectrumSet {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    gNorm G T = sSup ((fun z : 𝕜 ↦ ‖z‖) '' gSpectrumSet G T) :=
  (isGreatest_norm_gSpectrumSet hG T).csSup_eq.symm

/-- Supremum formula `‖T‖_G = sSup (gNormSet G T)` for `‖G‖ = 1`. -/
theorem gNorm_eq_sSup_gNormSet {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Z) :
    gNorm G T = sSup (gNormSet G T) :=
  (isGreatest_gNormSet hG T).csSup_eq.symm

theorem exists_mem_gSpectrumSet_norm_eq {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    ∃ z ∈ gSpectrumSet G T, ‖z‖ = gNorm G T :=
  (isGreatest_norm_gSpectrumSet hG T).1

theorem gNorm_mem_gNormSet {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Z) :
    gNorm G T ∈ gNormSet G T :=
  (isGreatest_gNormSet hG T).1

/-- Sequential limit description of `gSpectrumSet G T` for `‖G‖ = 1`. -/
theorem gSpectrumSet_eq_seqLimits {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    gSpectrumSet G T = {t : 𝕜 | ∃ (x : ℕ → X) (y' : ℕ → StrongDual 𝕜 Y),
      (∀ n, ‖x n‖ = 1) ∧ (∀ n, ‖y' n‖ = 1) ∧
      Tendsto (fun n ↦ ‖G (x n)‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ y' n (T (x n))) atTop (𝓝 t)} := by
  ext t; simp only [mem_gSpectrumSet_iff, Set.mem_ofPred_eq]; constructor
  · intro ht
    have hstep (n : ℕ) : ∃ (x : X) (y' : StrongDual 𝕜 Y), ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧
        1 - 1 / ((n : ℝ) + 1) < ‖G x‖ ∧ dist (y' (T x)) t < 1 / ((n : ℝ) + 1) := by
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨_, ⟨x, y', hx, hy', hGx, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (ht (1 / ((n : ℝ) + 1)) hδ) (1 / ((n : ℝ) + 1)) hδ
      exact ⟨x, y', hx, hy', hGx, by simpa [dist_comm] using hdist⟩
    choose x y' hx hy' hGx hdist using hstep
    refine ⟨x, y', hx, hy', ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
        (Eventually.of_forall fun n ↦ (hGx n).le)
        (Eventually.of_forall fun n ↦ (G.le_opNorm _).trans_eq (by rw [hG, hx n, mul_one]))
      have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using htend
    · rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ ↦ dist_nonneg)
        (Eventually.of_forall fun n ↦ (hdist n).le)
  · rintro ⟨x, y', hx, hy', hG_tend, ht_tend⟩ δ hδ
    refine mem_closure_of_tendsto ht_tend ?_
    filter_upwards [hG_tend.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))] with n hn
    exact ⟨x n, y' n, hx n, hy' n, hn, rfl⟩

/-- Sequential limit description of `gNormSet G T` for `‖G‖ = 1`. -/
theorem gNormSet_eq_seqLimits {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Z) :
    gNormSet G T = {r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ = 1) ∧
      Tendsto (fun n ↦ ‖G (x n)‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 r)} := by
  ext r; simp only [mem_gNormSet_iff, Set.mem_ofPred_eq]; constructor
  · intro hr
    have hstep (n : ℕ) : ∃ x : X, ‖x‖ = 1 ∧
        1 - 1 / ((n : ℝ) + 1) < ‖G x‖ ∧ dist ‖T x‖ r < 1 / ((n : ℝ) + 1) := by
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨_, ⟨x, hx, hGx, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (hr (1 / ((n : ℝ) + 1)) hδ) (1 / ((n : ℝ) + 1)) hδ
      exact ⟨x, hx, hGx, by simpa [dist_comm] using hdist⟩
    choose x hx hGx hdist using hstep
    refine ⟨x, hx, ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
        (Eventually.of_forall fun n ↦ (hGx n).le)
        (Eventually.of_forall fun n ↦ (G.le_opNorm _).trans_eq (by rw [hG, hx n, mul_one]))
      have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using htend
    · rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ ↦ dist_nonneg)
        (Eventually.of_forall fun n ↦ (hdist n).le)
  · rintro ⟨x, hx, hG_tend, hr_tend⟩ δ hδ
    refine mem_closure_of_tendsto hr_tend ?_
    filter_upwards [hG_tend.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))] with n hn
    exact ⟨x n, hx n, hn, rfl⟩

theorem exists_seq_dual_gNorm {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    ∃ (x : ℕ → X) (y' : ℕ → StrongDual 𝕜 Y) (t : 𝕜),
      (∀ n, ‖x n‖ = 1) ∧ (∀ n, ‖y' n‖ = 1) ∧
      Tendsto (fun n ↦ ‖G (x n)‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ y' n (T (x n))) atTop (𝓝 t) ∧ ‖t‖ = gNorm G T := by
  obtain ⟨t, ht, hnorm⟩ := exists_mem_gSpectrumSet_norm_eq hG T
  rw [gSpectrumSet_eq_seqLimits hG T] at ht
  obtain ⟨x, y', hx, hy', hG_tend, ht_tend⟩ := ht
  exact ⟨x, y', t, hx, hy', hG_tend, ht_tend, hnorm⟩

theorem exists_seq_norm_gNorm {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Z) :
    ∃ x : ℕ → X, (∀ n, ‖x n‖ = 1) ∧
      Tendsto (fun n ↦ ‖G (x n)‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 (gNorm G T)) := by
  have hmem := gNorm_mem_gNormSet hG T
  rwa [gNormSet_eq_seqLimits hG T] at hmem

/-- Sequential limit description of `relNumericalRange G T` for `‖G‖ = 1`. -/
theorem relNumericalRange_eq_seqLimits {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    relNumericalRange G T = {t : 𝕜 | ∃ (x : ℕ → X) (y' : ℕ → StrongDual 𝕜 Y),
      (∀ n, ‖x n‖ = 1) ∧ (∀ n, ‖y' n‖ = 1) ∧
      Tendsto (fun n ↦ RCLike.re (y' n (G (x n)))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ y' n (T (x n))) atTop (𝓝 t)} := by
  ext t; simp only [mem_relNumericalRange_iff, Set.mem_ofPred_eq]; constructor
  · intro ht
    have hstep (n : ℕ) : ∃ (x : X) (y' : StrongDual 𝕜 Y), ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧
        1 - 1 / ((n : ℝ) + 1) < RCLike.re (y' (G x)) ∧ dist (y' (T x)) t < 1 / ((n : ℝ) + 1) := by
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨_, ⟨x, y', hx, hy', hre, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (ht (1 / ((n : ℝ) + 1)) hδ) (1 / ((n : ℝ) + 1)) hδ
      exact ⟨x, y', hx, hy', hre, by simpa [dist_comm] using hdist⟩
    choose x y' hx hy' hre hdist using hstep
    refine ⟨x, y', hx, hy', ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
        (Eventually.of_forall fun n ↦ (hre n).le) (Eventually.of_forall fun n ↦ ?_)
      · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using htend
      · calc RCLike.re (y' n (G (x n))) ≤ ‖y' n (G (x n))‖ := RCLike.re_le_norm _
          _ ≤ ‖y' n‖ * ‖G (x n)‖ := (y' n).le_opNorm _
          _ ≤ 1 * (‖G‖ * ‖x n‖) := by rw [hy' n]; gcongr; exact G.le_opNorm _
          _ = 1 := by rw [hG, hx n, one_mul, mul_one]
    · rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ ↦ dist_nonneg)
        (Eventually.of_forall fun n ↦ (hdist n).le)
  · rintro ⟨x, y', hx, hy', hre_tend, ht_tend⟩ δ hδ
    refine mem_closure_of_tendsto ht_tend ?_
    filter_upwards [hre_tend.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))] with n hn
    exact ⟨x n, y' n, hx n, hy' n, hn, rfl⟩

theorem tendsto_eq_one_of_norm_le_one_of_tendsto_re {z : ℕ → 𝕜}
    (hnorm : ∀ n, ‖z n‖ ≤ 1) (hre : Tendsto (fun n ↦ RCLike.re (z n)) atTop (𝓝 1)) :
    Tendsto z atTop (𝓝 1) := by
  have him_sq : Tendsto (fun n ↦ RCLike.im (z n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hre.pow 2))
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun n ↦ ?_)
    have h1 : ‖z n‖ ^ 2 ≤ 1 := by nlinarith [hnorm n, norm_nonneg (z n)]
    have h2 := RCLike.norm_sq_eq_def (z := z n)
    nlinarith
  have him : Tendsto (fun n ↦ RCLike.im (z n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using him_sq.sqrt)
  have h1 : Tendsto (fun n ↦ (RCLike.re (z n) : 𝕜)) atTop (𝓝 (1 : 𝕜)) := by
    have hcont : Continuous (fun r : ℝ ↦ (r : 𝕜)) := RCLike.continuous_ofReal
    have ht := (hcont.tendsto 1).comp hre
    simpa only [Function.comp_def, RCLike.ofReal_one] using ht
  have h2 : Tendsto (fun n ↦ (RCLike.im (z n) : 𝕜) * (RCLike.I : 𝕜)) atTop
      (𝓝 ((0 : 𝕜) * (RCLike.I : 𝕜))) := by
    have hcont : Continuous (fun r : ℝ ↦ (r : 𝕜)) := RCLike.continuous_ofReal
    have ht := (hcont.tendsto 0).comp him
    have ht0 : Tendsto (fun n ↦ (RCLike.im (z n) : 𝕜)) atTop (𝓝 (0 : 𝕜)) := by
      simpa only [Function.comp_def, RCLike.ofReal_zero] using ht
    exact ht0.mul (tendsto_const_nhds (x := (RCLike.I : 𝕜)))
  simpa [RCLike.re_add_im] using h1.add h2

theorem tendsto_apply_eq_one_of_tendsto_re {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    {x : ℕ → X} {y' : ℕ → StrongDual 𝕜 Y}
    (hx : ∀ n, ‖x n‖ = 1) (hy' : ∀ n, ‖y' n‖ = 1)
    (hre : Tendsto (fun n ↦ RCLike.re (y' n (G (x n)))) atTop (𝓝 1)) :
    Tendsto (fun n ↦ y' n (G (x n))) atTop (𝓝 1) := by
  refine tendsto_eq_one_of_norm_le_one_of_tendsto_re (fun n ↦ ?_) hre
  calc ‖y' n (G (x n))‖ ≤ ‖y' n‖ * ‖G (x n)‖ := (y' n).le_opNorm _
    _ ≤ 1 * (‖G‖ * ‖x n‖) := by rw [hy' n]; gcongr; exact G.le_opNorm _
    _ = 1 := by rw [hG, hx n, one_mul, mul_one]

theorem tendsto_norm_apply_eq_one_of_tendsto_re {G : X →L[𝕜] Y} (hG : ‖G‖ = 1)
    {x : ℕ → X} {y' : ℕ → StrongDual 𝕜 Y}
    (hx : ∀ n, ‖x n‖ = 1) (hy' : ∀ n, ‖y' n‖ = 1)
    (hre : Tendsto (fun n ↦ RCLike.re (y' n (G (x n)))) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ‖G (x n)‖) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hre tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · calc RCLike.re (y' n (G (x n))) ≤ ‖y' n (G (x n))‖ := RCLike.re_le_norm _
      _ ≤ ‖y' n‖ * ‖G (x n)‖ := (y' n).le_opNorm _
      _ = ‖G (x n)‖ := by rw [hy' n, one_mul]
  · calc ‖G (x n)‖ ≤ ‖G‖ * ‖x n‖ := G.le_opNorm _
      _ = 1 := by rw [hG, hx n, mul_one]

theorem exists_seq_relNumericalRadius {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    ∃ (x : ℕ → X) (y' : ℕ → StrongDual 𝕜 Y) (t : 𝕜),
      (∀ n, ‖x n‖ = 1) ∧ (∀ n, ‖y' n‖ = 1) ∧
      Tendsto (fun n ↦ RCLike.re (y' n (G (x n)))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ y' n (T (x n))) atTop (𝓝 t) ∧ ‖t‖ = relNumericalRadius G T := by
  obtain ⟨t, ht, hnorm⟩ := exists_mem_relNumericalRange_norm_eq hG T
  rw [relNumericalRange_eq_seqLimits hG T] at ht
  obtain ⟨x, y', hx, hy', hre_tend, ht_tend⟩ := ht
  exact ⟨x, y', t, hx, hy', hre_tend, ht_tend, hnorm⟩

section FiniteDimensional

private lemma eq_one_of_norm_le_one_of_re_eq_one {z : 𝕜} (hz : ‖z‖ ≤ 1)
    (hre : RCLike.re z = 1) : z = 1 := by
  have him_sq : RCLike.im z ^ 2 ≤ 0 := by
    have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have h2 := RCLike.norm_sq_eq_def (z := z)
    nlinarith
  have him : RCLike.im z = 0 := by nlinarith [sq_nonneg (RCLike.im z)]
  calc z = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := (RCLike.re_add_im z).symm
    _ = 1 := by simp [hre, him]

/-- Finite-dimensional description of `S_G(T)` when `‖G‖ = 1`: pairs `(x, y^*)` in
`S_X × S_{Y^*}` attain `‖G x‖ = 1` directly. -/
theorem gSpectrumSet_eq_of_finiteDimensional [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y]
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    gSpectrumSet G T = {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
      ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ ‖G x‖ = 1 ∧ y' (T x) = z} := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 Y) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace (StrongDual 𝕜 Y) := FiniteDimensional.proper_rclike 𝕜 (StrongDual 𝕜 Y)
  rw [gSpectrumSet_eq_seqLimits hG T]
  ext t; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, y', hx, hy', hG_tend, ht_tend⟩
    have hcpt : IsCompact (Metric.sphere (0 : X) 1 ×ˢ Metric.sphere (0 : StrongDual 𝕜 Y) 1) :=
      (isCompact_sphere (0 : X) 1).prod (isCompact_sphere (0 : StrongDual 𝕜 Y) 1)
    obtain ⟨⟨x₀, y'₀⟩, hx₀y₀, φ, hφ_mono, hφ_tend⟩ := hcpt.tendsto_subseq
      (x := fun n ↦ (x n, y' n)) (fun n ↦ ⟨by simpa using hx n, by simpa using hy' n⟩)
    have hcomp1 : Tendsto (fun k ↦ ‖G (x (φ k))‖) atTop (𝓝 ‖G x₀‖) :=
      ((G.continuous.norm).comp continuous_fst).tendsto (x₀, y'₀) |>.comp hφ_tend
    have heval : Continuous (fun p : X × StrongDual 𝕜 Y ↦ p.2 (T p.1)) :=
      isBoundedBilinearMap_apply.continuous.comp
        (continuous_snd.prodMk (T.continuous.comp continuous_fst))
    refine ⟨x₀, y'₀, by simpa using hx₀y₀.1, by simpa using hx₀y₀.2,
      tendsto_nhds_unique hcomp1 (hG_tend.comp hφ_mono.tendsto_atTop),
      tendsto_nhds_unique ((heval.tendsto (x₀, y'₀)).comp hφ_tend)
        (ht_tend.comp hφ_mono.tendsto_atTop)⟩
  · rintro ⟨x, y', hx, hy', hGx, rfl⟩
    exact ⟨fun _ ↦ x, fun _ ↦ y', fun _ ↦ hx, fun _ ↦ hy', by simp [hGx], tendsto_const_nhds⟩

/-- Finite-dimensional description of `V_G(T)` when `‖G‖ = 1`: pairs `(x, y^*)` in
`S_X × S_{Y^*}` satisfy `y^* (G x) = 1` directly. -/
theorem relNumericalRange_eq_of_finiteDimensional [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y]
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    relNumericalRange G T = {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
      ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ y' (G x) = 1 ∧ y' (T x) = z} := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 Y) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace (StrongDual 𝕜 Y) := FiniteDimensional.proper_rclike 𝕜 (StrongDual 𝕜 Y)
  rw [relNumericalRange_eq_seqLimits hG T]
  ext t; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, y', hx, hy', hre_tend, ht_tend⟩
    have hcpt : IsCompact (Metric.sphere (0 : X) 1 ×ˢ Metric.sphere (0 : StrongDual 𝕜 Y) 1) :=
      (isCompact_sphere (0 : X) 1).prod (isCompact_sphere (0 : StrongDual 𝕜 Y) 1)
    obtain ⟨⟨x₀, y'₀⟩, hx₀y₀, φ, hφ_mono, hφ_tend⟩ := hcpt.tendsto_subseq
      (x := fun n ↦ (x n, y' n)) (fun n ↦ ⟨by simpa using hx n, by simpa using hy' n⟩)
    have hevalG : Continuous (fun p : X × StrongDual 𝕜 Y ↦ RCLike.re (p.2 (G p.1))) :=
      RCLike.continuous_re.comp
        (isBoundedBilinearMap_apply.continuous.comp
          (continuous_snd.prodMk (G.continuous.comp continuous_fst)))
    have hevalT : Continuous (fun p : X × StrongDual 𝕜 Y ↦ p.2 (T p.1)) :=
      isBoundedBilinearMap_apply.continuous.comp
        (continuous_snd.prodMk (T.continuous.comp continuous_fst))
    have hre₀ : RCLike.re (y'₀ (G x₀)) = 1 :=
      tendsto_nhds_unique ((hevalG.tendsto (x₀, y'₀)).comp hφ_tend)
        (hre_tend.comp hφ_mono.tendsto_atTop)
    have hx₀ : ‖x₀‖ = 1 := by simpa using hx₀y₀.1
    have hy'₀ : ‖y'₀‖ = 1 := by simpa using hx₀y₀.2
    have hnorm_le : ‖y'₀ (G x₀)‖ ≤ 1 := by
      calc ‖y'₀ (G x₀)‖ ≤ ‖y'₀‖ * ‖G x₀‖ := y'₀.le_opNorm _
        _ ≤ 1 * (‖G‖ * ‖x₀‖) := by rw [hy'₀]; gcongr; exact G.le_opNorm _
        _ = 1 := by rw [hG, hx₀, one_mul, mul_one]
    exact ⟨x₀, y'₀, hx₀, hy'₀, eq_one_of_norm_le_one_of_re_eq_one hnorm_le hre₀,
      tendsto_nhds_unique ((hevalT.tendsto (x₀, y'₀)).comp hφ_tend)
        (ht_tend.comp hφ_mono.tendsto_atTop)⟩
  · rintro ⟨x, y', hx, hy', hGx, rfl⟩
    exact ⟨fun _ ↦ x, fun _ ↦ y', fun _ ↦ hx, fun _ ↦ hy', by simp [hGx], tendsto_const_nhds⟩

/-- When `X` is finite-dimensional and `‖G‖ = 1`, `gNormSet G T` consists of `‖T x‖` over
unit vectors `x ∈ S_X` satisfying `‖G x‖ = 1`. -/
theorem gNormSet_eq_of_finiteDimensional [FiniteDimensional 𝕜 X]
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Z) :
    gNormSet G T = {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : ‖G x‖ = 1)} := by
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  rw [gNormSet_eq_seqLimits hG T]
  ext r; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, hx, hG_tend, hr_tend⟩
    obtain ⟨x₀, hx₀, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : X) 1).tendsto_subseq
      (x := x) (fun n ↦ by simpa using hx n)
    exact ⟨x₀, by simpa using hx₀,
      tendsto_nhds_unique (((G.continuous.norm).tendsto x₀).comp hφ_tend)
        (hG_tend.comp hφ_mono.tendsto_atTop),
      tendsto_nhds_unique (((T.continuous.norm).tendsto x₀).comp hφ_tend)
        (hr_tend.comp hφ_mono.tendsto_atTop)⟩
  · rintro ⟨x, hx, hGx, rfl⟩
    exact ⟨fun _ ↦ x, fun _ ↦ hx, by simp [hGx], tendsto_const_nhds⟩

/-- When `X` is finite-dimensional and `‖G‖ = 1`, `‖T‖_G` equals the supremum of `‖T x‖`
over unit vectors `x ∈ S_X` with `‖G x‖ = 1`. -/
theorem gNorm_eq_sSup_of_finiteDimensional [FiniteDimensional 𝕜 X]
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Z) :
    gNorm G T = sSup {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : ‖G x‖ = 1)} := by
  rw [gNorm_eq_sSup_gNormSet hG T, gNormSet_eq_of_finiteDimensional hG T]

/-- When `X` and `Y` are finite-dimensional and `‖G‖ = 1`, `ν_G(T)` equals the supremum of
`‖y^* (T x)‖` over `x ∈ S_X` and `y^* ∈ S_{Y^*}` with `y^* (G x) = 1`. -/
theorem relNumericalRadius_eq_sSup_of_finiteDimensional
    [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y]
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    relNumericalRadius G T = sSup ((fun z : 𝕜 ↦ ‖z‖) '' {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
      ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ y' (G x) = 1 ∧ y' (T x) = z}) := by
  rw [relNumericalRadius_def, relNumericalRange_eq_of_finiteDimensional hG T]

end FiniteDimensional

end GNormSpectrumAndFiniteDim

/-! ### Section 2 (continued): The Bipolar Theorem and circled specialization -/

section BipolarTheorem

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Canonical `𝕜`-linear equivalence between `E` and `WeakBilin B`. -/
def toWeakBilin {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : E ≃ₗ[𝕜] WeakBilin B :=
  LinearEquiv.refl 𝕜 E

@[simp] theorem toWeakBilin_symm_apply {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (x : E) :
    (toWeakBilin B).symm (toWeakBilin B x) = x := rfl

@[simp] theorem toWeakBilin_apply_symm {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (x : WeakBilin B) :
    toWeakBilin B ((toWeakBilin B).symm x) = x := rfl

/-- Canonical bilinear pairing `(x, f) ↦ f.1 x` between `X` and `𝒳 ≤ StrongDual 𝕜 X`. -/
def subspacePairing {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)) : X →ₗ[𝕜] 𝒳 →ₗ[𝕜] 𝕜 where
  toFun x := { toFun := fun f ↦ f.1 x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp, grind =]
theorem subspacePairing_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)) (x : X) (f : 𝒳) :
    subspacePairing 𝒳 x f = f.1 x := rfl

/-- The polar `A^\circ = {f ∈ 𝒳 | ∀ x ∈ A, ‖f x‖ ≤ 1}` of `A ⊆ X` in `𝒳 ≤ StrongDual 𝕜 X`. -/
def subspacePolar {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)) (A : Set X) : Set (StrongDual 𝕜 X) :=
  {f : StrongDual 𝕜 X | f ∈ 𝒳 ∧ ∀ x ∈ A, ‖f x‖ ≤ 1}

theorem subspacePolar_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)) (A : Set X) :
    subspacePolar 𝒳 A = {f : StrongDual 𝕜 X | f ∈ 𝒳 ∧ ∀ x ∈ A, ‖f x‖ ≤ 1} := rfl

@[simp, grind =]
theorem mem_subspacePolar_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)} {A : Set X} {f : StrongDual 𝕜 X} :
    f ∈ subspacePolar 𝒳 A ↔ f ∈ 𝒳 ∧ ∀ x ∈ A, ‖f x‖ ≤ 1 := Iff.rfl

/-- The bipolar `A^{\circ\circ} = {x ∈ X | ∀ f ∈ subspacePolar 𝒳 A, ‖f x‖ ≤ 1}`. -/
def subspaceBipolar {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)) (A : Set X) : Set X :=
  {x : X | ∀ f ∈ subspacePolar 𝒳 A, ‖f x‖ ≤ 1}

theorem subspaceBipolar_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)) (A : Set X) :
    subspaceBipolar 𝒳 A = {x : X | ∀ f ∈ subspacePolar 𝒳 A, ‖f x‖ ≤ 1} := rfl

@[simp, grind =]
theorem mem_subspaceBipolar_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)} {A : Set X} {x : X} :
    x ∈ subspaceBipolar 𝒳 A ↔ ∀ f ∈ subspacePolar 𝒳 A, ‖f x‖ ≤ 1 := Iff.rfl

/-- General bipolar identity in the weak topology `WeakBilin B`: the bipolar of `s` equals the
closed absolutely convex hull of `insert 0 s`. -/
theorem bipolar_eq_closedAbsConvexHull_weakBilin {E F : Type*}
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) :
    toWeakBilin B '' (B.flip.polar (B.polar s)) =
      closedAbsConvexHull 𝕜 (insert (0 : WeakBilin B) (toWeakBilin B '' s)) := by
  let _ : Module ℝ E := .restrictScalars ℝ 𝕜 E
  let _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have hb := StrongDual.bipolar_eq_closedAbsConvexHull 𝕜 (toWeakBilin B '' s)
  rw [← hb]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ f hf
    obtain ⟨y, rfl⟩ := LinearMap.dualEmbedding_surjective B f
    exact hx y fun u hu ↦ hf (toWeakBilin B u) (Set.mem_image_of_mem _ hu)
  · intro hz
    refine ⟨(toWeakBilin B).symm z, fun y hy ↦ ?_, toWeakBilin_apply_symm B z⟩
    exact hz (WeakBilin.eval B y) (by rintro _ ⟨u, hu, rfl⟩; exact hy u hu)

/-- For any `S^1`-invariant set `A`, the absolutely convex hull of `insert 0 A` coincides with
its real convex hull. -/
theorem absConvexHull_insert_zero_eq_convexHull_of_unitCircle_smul {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {A : Set E} (hA : ∀ ω ∈ unitCircle 𝕜, ∀ a ∈ A, ω • a ∈ A) :
    absConvexHull 𝕜 (insert (0 : E) A) = convexHull ℝ (insert (0 : E) A) := by
  refine le_antisymm ?_
    (convexHull_min subset_absConvexHull ((absConvex_absConvexHull (𝕜 := 𝕜)).2.lift ℝ))
  refine absConvexHull_min (subset_convexHull ℝ _) ⟨fun c hc ↦ ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    let T : Set E := {z : E | c • z ∈ convexHull ℝ (insert (0 : E) A)}
    have hT_conv : Convex ℝ T := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      change c • (a • y₁ + b • y₂) ∈ convexHull ℝ (insert (0 : E) A)
      have heq : c • (a • y₁ + b • y₂) = a • (c • y₁) + b • (c • y₂) := by
        rw [smul_add, smul_comm c a y₁, smul_comm c b y₂]
      rw [heq]
      exact convex_convexHull ℝ (insert (0 : E) A) hy₁ hy₂ ha hb hab
    have hT_sub : insert (0 : E) A ⊆ T := by
      rintro b (rfl | hb)
      · exact show c • (0 : E) ∈ convexHull ℝ (insert (0 : E) A) by
          rw [smul_zero]; exact subset_convexHull ℝ _ (Set.mem_insert 0 A)
      · change c • b ∈ convexHull ℝ (insert (0 : E) A)
        rcases eq_or_ne c 0 with rfl | hc0
        · rw [zero_smul]; exact subset_convexHull ℝ _ (Set.mem_insert 0 A)
        · have hnpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
          let ω : 𝕜 := (‖c‖ : 𝕜)⁻¹ * c
          have hω : ω ∈ unitCircle 𝕜 := by simp [ω, norm_mul, norm_inv, inv_mul_cancel₀ hnpos.ne']
          have hωb : ω • b ∈ insert (0 : E) A := Set.mem_insert_of_mem 0 (hA ω hω b hb)
          have h0 : (0 : E) ∈ insert (0 : E) A := Set.mem_insert 0 A
          have h1 : ‖c‖ • (ω • b) = (‖c‖ : 𝕜) • (ω • b) := by
            rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
          have h2 : (‖c‖ : 𝕜) * ω = c := by
            have hne0 : (‖c‖ : 𝕜) ≠ 0 := mt RCLike.ofReal_eq_zero.mp hnpos.ne'
            simp [ω, mul_inv_cancel_left₀ hne0]
          have heq : c • b = ‖c‖ • (ω • b) + (1 - ‖c‖) • (0 : E) := by
            rw [smul_zero, add_zero, h1, smul_smul, h2]
          rw [heq]
          exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hωb) (subset_convexHull ℝ _ h0)
            hnpos.le (sub_nonneg.mpr hc) (by ring)
    exact convexHull_min hT_sub hT_conv hy
  · rw [convex_RCLike_iff_convex_real]; exact convex_convexHull ℝ _

/-- For any nonempty `S^1`-invariant set `A`, `0` lies in `convexHull ℝ A`, so inserting `0`
does not enlarge the real convex hull. -/
theorem convexHull_insert_zero_eq_of_unitCircle_smul {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    {A : Set E} (hne : A.Nonempty) (hA : ∀ ω ∈ unitCircle 𝕜, ∀ a ∈ A, ω • a ∈ A) :
    convexHull ℝ (insert (0 : E) A) = convexHull ℝ A := by
  refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ A))
    (convexHull_mono (Set.subset_insert 0 A))
  rintro x (rfl | hx)
  · obtain ⟨a, ha⟩ := hne
    have hna : -a ∈ A := by simpa using hA (-1 : 𝕜) (by simp) a ha
    have heq : (0 : E) = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-a) := by
      rw [← smul_add, add_neg_cancel, smul_zero]
    rw [heq]
    exact convex_convexHull ℝ A (subset_convexHull ℝ A ha) (subset_convexHull ℝ A hna)
      (by norm_num) (by norm_num) (by norm_num)
  · exact subset_convexHull ℝ A hx

/-- In `WeakBilin B`, the bipolar of an `S^1`-invariant set `s` equals the closure of the real
convex hull of `insert 0 s`. -/
theorem bipolar_eq_closure_convexHull_weakBilin_of_unitCircle_smul {E F : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {s : Set E}
    (hs : ∀ ω ∈ unitCircle 𝕜, ∀ x ∈ s, ω • x ∈ s) :
    toWeakBilin B '' (B.flip.polar (B.polar s)) =
      closure (convexHull ℝ (insert (0 : WeakBilin B) (toWeakBilin B '' s))) := by
  rw [bipolar_eq_closedAbsConvexHull_weakBilin, closedAbsConvexHull_eq_closure_absConvexHull,
    absConvexHull_insert_zero_eq_convexHull_of_unitCircle_smul (𝕜 := 𝕜)]
  rintro ω hω _ ⟨x, hx, rfl⟩
  exact ⟨ω • x, hs ω hω x hx, map_smul (toWeakBilin B) ω x⟩

/-- In `WeakBilin B`, the bipolar of a nonempty `S^1`-invariant set `s` equals the closure of
the real convex hull of `s`. -/
theorem bipolar_eq_closure_convexHull_weakBilin_of_unitCircle_smul_nonempty {E F : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {s : Set E} (hne : s.Nonempty)
    (hs : ∀ ω ∈ unitCircle 𝕜, ∀ x ∈ s, ω • x ∈ s) :
    toWeakBilin B '' (B.flip.polar (B.polar s)) =
      closure (convexHull ℝ (toWeakBilin B '' s)) := by
  rw [bipolar_eq_closure_convexHull_weakBilin_of_unitCircle_smul B hs,
    convexHull_insert_zero_eq_of_unitCircle_smul (𝕜 := 𝕜) (hne.image _)]
  rintro ω hω _ ⟨x, hx, rfl⟩
  exact ⟨ω • x, hs ω hω x hx, map_smul (toWeakBilin B) ω x⟩

/-- **Bipolar Theorem** for `(X, 𝒳)`: `A^{\circ\circ}` equals the `σ(X, 𝒳)`-closed absolutely
convex hull of `A ∪ {0}`. -/
theorem subspaceBipolar_eq_closedAbsConvexHull {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)) (A : Set X) :
    toWeakBilin (subspacePairing 𝒳) '' subspaceBipolar 𝒳 A =
      closedAbsConvexHull 𝕜
        (insert (0 : WeakBilin (subspacePairing 𝒳)) (toWeakBilin (subspacePairing 𝒳) '' A)) := by
  have hb := bipolar_eq_closedAbsConvexHull_weakBilin (subspacePairing 𝒳) A
  have heq : (subspacePairing 𝒳).flip.polar ((subspacePairing 𝒳).polar A) =
      subspaceBipolar 𝒳 A := by
    ext x
    simp only [LinearMap.polar_mem_iff, LinearMap.flip_apply, subspacePairing_apply,
      mem_subspaceBipolar_iff, mem_subspacePolar_iff]
    exact ⟨fun hx f ⟨hf, hfA⟩ ↦ hx ⟨f, hf⟩ fun a ha ↦ hfA a ha,
      fun hx ⟨f, hf⟩ hfA ↦ hx f ⟨hf, fun a ha ↦ hfA a ha⟩⟩
  rwa [heq] at hb

/-- For an `S^1`-invariant subset `A ⊆ X`, `subspaceBipolar 𝒳 A` equals the `σ(X, 𝒳)`-closed
real convex hull of `insert 0 A`. -/
theorem subspaceBipolar_eq_closure_convexHull_of_unitCircle_smul {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)) {A : Set X}
    (hA : ∀ ω ∈ unitCircle 𝕜, ∀ x ∈ A, ω • x ∈ A) :
    toWeakBilin (subspacePairing 𝒳) '' subspaceBipolar 𝒳 A =
      closure (convexHull ℝ (insert (0 : WeakBilin (subspacePairing 𝒳))
        (toWeakBilin (subspacePairing 𝒳) '' A))) := by
  rw [subspaceBipolar_eq_closedAbsConvexHull, closedAbsConvexHull_eq_closure_absConvexHull,
    absConvexHull_insert_zero_eq_convexHull_of_unitCircle_smul (𝕜 := 𝕜)]
  rintro ω hω _ ⟨x, hx, rfl⟩
  exact ⟨ω • x, hA ω hω x hx, map_smul (toWeakBilin (subspacePairing 𝒳)) ω x⟩

/-- For a nonempty `S^1`-invariant subset `A ⊆ X`, `subspaceBipolar 𝒳 A` equals the
`σ(X, 𝒳)`-closed real convex hull of `A`. -/
theorem subspaceBipolar_eq_closure_convexHull_of_unitCircle_smul_nonempty {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (𝒳 : Submodule 𝕜 (StrongDual 𝕜 X)) {A : Set X} (hne : A.Nonempty)
    (hA : ∀ ω ∈ unitCircle 𝕜, ∀ x ∈ A, ω • x ∈ A) :
    toWeakBilin (subspacePairing 𝒳) '' subspaceBipolar 𝒳 A =
      closure (convexHull ℝ (toWeakBilin (subspacePairing 𝒳) '' A)) := by
  rw [subspaceBipolar_eq_closure_convexHull_of_unitCircle_smul 𝒳 hA,
    convexHull_insert_zero_eq_of_unitCircle_smul (𝕜 := 𝕜) (hne.image _)]
  rintro ω hω _ ⟨x, hx, rfl⟩
  exact ⟨ω • x, hA ω hω x hx, map_smul (toWeakBilin (subspacePairing 𝒳)) ω x⟩

omit [RCLike 𝕜] in
/-- Counterexample to the literal uncircled bipolar statement over `𝕜` (`ℝ` or `ℂ`):
for `X = 𝕜`, `𝒳 = ⊤`, and `A = {1}`, `-1 ∈ subspaceBipolar ⊤ {1}` whereas
`-1 ∉ closure (convexHull ℝ (insert 0 {1}))` in `σ(X, 𝒳)`. -/
theorem not_subspaceBipolar_eq_closure_convexHull_counterexample (𝕜' : Type*) [RCLike 𝕜'] :
    ∃ (𝒳 : Submodule 𝕜' (StrongDual 𝕜' 𝕜')) (A : Set 𝕜'),
      toWeakBilin (subspacePairing 𝒳) '' subspaceBipolar 𝒳 A ≠
        closure (convexHull ℝ (insert (0 : WeakBilin (subspacePairing 𝒳))
          (toWeakBilin (subspacePairing 𝒳) '' A))) := by
  let 𝒳 : Submodule 𝕜' (StrongDual 𝕜' 𝕜') := ⊤
  let B := subspacePairing 𝒳
  refine ⟨𝒳, {(1 : 𝕜')}, fun h ↦ ?_⟩
  have hneg1 : (-1 : 𝕜') ∈ subspaceBipolar 𝒳 {(1 : 𝕜')} := fun f ⟨_, hf1⟩ ↦ by
    simpa [map_neg, norm_neg] using hf1 1 rfl
  have hmem : toWeakBilin B (-1 : 𝕜') ∈
      closure (convexHull ℝ (insert (0 : WeakBilin B) (toWeakBilin B '' {(1 : 𝕜')}))) := by
    rw [← h]; exact ⟨-1, hneg1, rfl⟩
  let f₀ : 𝒳 := ⟨ContinuousLinearMap.id 𝕜' 𝕜', Submodule.mem_top⟩
  let φ : WeakBilin B → ℝ := fun z ↦ RCLike.re (B ((toWeakBilin B).symm z) f₀)
  have hφ_cont : Continuous φ := RCLike.continuous_re.comp (WeakBilin.eval_continuous B f₀)
  let H : Set (WeakBilin B) := {z | 0 ≤ φ z}
  have hH_convex : Convex ℝ H := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb _
    change 0 ≤ RCLike.re (B ((toWeakBilin B).symm (a • z₁ + b • z₂)) f₀)
    have hsmul (r : ℝ) (z : WeakBilin B) :
        B ((toWeakBilin B).symm (r • z)) f₀ = (r : 𝕜') * B ((toWeakBilin B).symm z) f₀ := by
      have h1 : (toWeakBilin B).symm (r • z) = r • (toWeakBilin B).symm z :=
        ((toWeakBilin B).symm.restrictScalars ℝ).map_smul r z
      have h2 : r • (toWeakBilin B).symm z = (r : 𝕜') • (toWeakBilin B).symm z := by
        rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
      rw [h1, h2, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [map_add, LinearMap.map_add, LinearMap.add_apply, hsmul, hsmul, map_add,
      RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
    exact add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)
  have hsub : insert (0 : WeakBilin B) (toWeakBilin B '' {(1 : 𝕜')}) ⊆ H := by
    rintro z (rfl | ⟨x, hx, rfl⟩)
    · simp [H, φ, B]
    · simp only [Set.mem_singleton_iff] at hx; subst hx; simp [H, φ, B, f₀]
  have h0_le : (0 : ℝ) ≤ φ (toWeakBilin B (-1 : 𝕜')) :=
    closure_minimal (convexHull_min hsub hH_convex) (isClosed_le continuous_const hφ_cont) hmem
  have hneg : φ (toWeakBilin B (-1 : 𝕜')) = -1 := by simp [φ, B, f₀]
  linarith

end BipolarTheorem

/-! ### Identity operator specialization of the $G$-norm -/

section IdentityGNorm

/-- For the identity operator on any normed space `X`, `‖T‖_id = ‖T‖`. -/
theorem gNorm_id {𝕜 X Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (T : X →L[𝕜] Z) :
    gNorm (ContinuousLinearMap.id 𝕜 X) T = ‖T‖ := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have hT0 : T = 0 := by ext x; simp [Subsingleton.elim x 0]
    simp [hT0]
  · refine le_antisymm (gNorm_le_opNorm _ T) ?_
    rw [gNorm_def]
    refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨δ, (hδ : 0 < δ), rfl⟩
    have hbdd : BddAbove {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖x‖)} :=
      ⟨‖T‖, by rintro _ ⟨x, hx, -, rfl⟩; exact (T.le_opNorm x).trans_eq (by rw [hx, mul_one])⟩
    refine T.opNorm_le_bound (by
      obtain ⟨v, hv⟩ := exists_ne (0 : X)
      let u : X := (‖v‖ : 𝕜)⁻¹ • v
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have huδ : 1 - δ < ‖ContinuousLinearMap.id 𝕜 X u‖ := by
        rw [ContinuousLinearMap.id_apply, hu]; linarith
      exact (norm_nonneg (T u)).trans (le_csSup hbdd ⟨u, hu, huδ, rfl⟩)) fun z ↦ ?_
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : X := (‖z‖ : 𝕜)⁻¹ • z
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hz_pos.ne']
      have huδ : 1 - δ < ‖u‖ := by rw [hu]; linarith
      have hTz : ‖T z‖ = ‖z‖ * ‖T u‖ := by
        simp only [u, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos]
        rw [← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]
      rw [hTz, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨u, hu, huδ, rfl⟩) hz_pos.le

/-- The identity operator satisfies `IsGNorm Z (id 𝕜 X)` for all normed spaces `X` and `Z`. -/
theorem isGNorm_id {𝕜 X Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    IsGNorm Z (ContinuousLinearMap.id 𝕜 X) := fun T hT ↦ by
  rw [gNorm_id] at hT
  exact norm_eq_zero.mp hT

end IdentityGNorm

end Papers.arxiv_2603_20796
