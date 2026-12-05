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

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2603_20796.Preliminaries

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Relative Spear Operators, Indices, and $G$-Norm Comparison

This module formalizes the relative spear operator characterization, the $\ell_1^2$ example,
preservation under isometric isomorphisms, the numerical index inequalities, and the $G$-norm
comparison theorem from Section 3 of Lakshmi Kanta Dey and Subhadip Pal,
*On the geometry of $G$-norm* (`arXiv:2603.20796`), under standard Lean axioms.

## Main declarations

* `exists_unitCircle_gNorm_add_eq_iff`, `isGreatest_gNorm_add_unitCircle_iff`,
  `sSup_gNorm_add_unitCircle_eq_iff`, `isRelativeSpearOperator_iff_forall_exists_gNorm_add_eq`,
  `relNumericalIndexTwo_eq_one_iff_forall_sSup_gNorm_add`: characterization of relative spear
  operators via `max_{ω ∈ S^1} ‖G + ω • T‖_G = 1 + ‖T‖_G`, and
  `IsSpearOperator.isRelativeSpearOperator`.
* `exampleProjG`, `exampleCounterT`, `isRelativeSpearOperator_exampleProjG`,
  `not_isSpearOperator_exampleProjG`, `isGNorm_id_ellOneTwo`,
  `isRelativeSpearOperator_id_ellOneTwo`: the `\ell_1^2` relative spear operator example that is
  not a spear operator, together with a genuine `IsGNorm` and `IsRelativeSpearOperator` witness.
* `gNorm_comp_left_of_isometry`, `IsRelativeSpearOperator.comp_left_of_isometry_surjective`:
  preservation of relative spear operators under postcomposition by surjective isometries.
* `relNumericalIndexOne_mul_relNumericalIndexTwo_le`,
  `relNumericalIndexOne_eq_relNumericalIndex_of_relNumericalIndexTwo_eq_one`: index relations
  between `n_G`, `n_G^(1)`, and `n_G^(2)`.
* `gNorm_congr_linearIsometryEquiv`, `relNumericalRadius_congr_linearIsometryEquiv`,
  `relNumericalIndexTwo_congr_linearIsometryEquiv`,
  `relNumericalIndexTwo_congr_of_isometry_surjective`: invariance under isometric isomorphisms.
* `gNorm_le_of_phi_tendsto`, `gNorm_le_of_comparison_fun`: comparison theorem for `G`-norms.

## Source correspondence

* Section 3 (`arXiv:2603.20796`, Results):
  - Theorem 3.1: `gNorm_add_smul_le_one_add`, `exists_unitCircle_gNorm_add_eq_iff`,
    `isGreatest_gNorm_add_unitCircle_iff`, `sSup_gNorm_add_unitCircle_eq_iff`,
    `isRelativeSpearOperator_iff_forall_exists_gNorm_add_eq`,
    `relNumericalIndexTwo_eq_one_iff_forall_sSup_gNorm_add`.
  - Paragraph after Theorem 3.1: `IsSpearOperator.isRelativeSpearOperator`.
  - Example 3.2: `exampleProjG`, `exampleCounterT`, `norm_exampleProjG`, `gNorm_exampleProjG`,
    `relNumericalRadius_exampleProjG`, `isRelativeSpearOperator_exampleProjG`,
    `norm_exampleCounterT`, `norm_exampleProjG_add_smul_exampleCounterT`,
    `not_isSpearOperator_exampleProjG`.
  - Theorem 3.3: `gNorm_comp_left_of_isometry`, `gNorm_comp_comp_of_isometry`,
    `IsRelativeSpearOperator.comp_left_of_isometry_surjective`,
    `IsRelativeSpearOperator.comp_linearIsometryEquiv`.
  - Lemma 3.4: `relNumericalIndexOne_mul_relNumericalIndexTwo_le`.
  - Proposition 3.5: `relNumericalIndexOne_eq_relNumericalIndex_of_relNumericalIndexTwo_eq_one`.
  - Theorem 3.6: `gNorm_congr_linearIsometryEquiv`, `relNumericalRange_congr_linearIsometryEquiv`,
    `relNumericalRadius_congr_linearIsometryEquiv`,
    `relNumericalIndexTwo_congr_linearIsometryEquiv`,
    `relNumericalIndexTwo_congr_of_isometry_surjective`.
  - Theorem 3.14: `gNorm_le_of_phi_tendsto`, `gNorm_le_of_comparison_fun`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped ComplexOrder Pointwise

namespace Papers.arxiv_2603_20796

/-! ### Characterization of relative spear operators -/

section RelativeSpearChar

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Triangle inequality bound `‖G + ω • T‖_G ≤ 1 + ‖T‖_G` for `‖G‖ = 1` and `ω ∈ unitCircle 𝕜`. -/
theorem gNorm_add_smul_le_one_add {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y)
    {ω : 𝕜} (hω : ω ∈ unitCircle 𝕜) :
    gNorm G (G + ω • T) ≤ 1 + gNorm G T := by
  calc gNorm G (G + ω • T) ≤ gNorm G G + gNorm G (ω • T) := gNorm_add_le G G (ω • T)
    _ = 1 + ‖ω‖ * gNorm G T := by rw [gNorm_self hG, gNorm_smul]
    _ = 1 + gNorm G T := by rw [mem_unitCircle_iff.mp hω, one_mul]

private lemma norm_le_gNorm_of_tendsto {G : X →L[𝕜] Y} {T : X →L[𝕜] Y}
    {x : ℕ → X} {y' : ℕ → StrongDual 𝕜 Y} {b : 𝕜}
    (hx : ∀ n, ‖x n‖ = 1) (hy' : ∀ n, ‖y' n‖ = 1)
    (hG_tend : Tendsto (fun n ↦ ‖G (x n)‖) atTop (𝓝 1))
    (hb_tend : Tendsto (fun n ↦ y' n (T (x n))) atTop (𝓝 b)) :
    ‖b‖ ≤ gNorm G T := by
  rw [gNorm_def]
  refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨δ, hδ, rfl⟩
  have hδ' : 0 < δ := hδ
  have hbdd : BddAbove {‖T z‖ | (z : X) (_ : ‖z‖ = 1) (_ : 1 - δ < ‖G z‖)} :=
    ⟨‖T‖, by rintro _ ⟨z, hz, -, rfl⟩; exact (T.le_opNorm z).trans_eq (by rw [hz, mul_one])⟩
  refine le_of_tendsto hb_tend.norm ?_
  filter_upwards [hG_tend.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))] with n hn
  calc ‖y' n (T (x n))‖ ≤ ‖y' n‖ * ‖T (x n)‖ := (y' n).le_opNorm _
    _ = ‖T (x n)‖ := by rw [hy' n, one_mul]
    _ ≤ sSup {‖T z‖ | (z : X) (_ : ‖z‖ = 1) (_ : 1 - δ < ‖G z‖)} :=
        le_csSup hbdd ⟨x n, hx n, hn, rfl⟩

/-- Pointwise relative spear characterization: `(∃ ω ∈ S^1, ‖G + ω • T‖_G = 1 + ‖T‖_G)` if and
only if `ν_G(T) = ‖T‖_G`. -/
theorem exists_unitCircle_gNorm_add_eq_iff {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    (∃ ω ∈ unitCircle 𝕜, gNorm G (G + ω • T) = 1 + gNorm G T) ↔
      relNumericalRadius G T = gNorm G T := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  constructor
  · rintro ⟨ω, hω, hEq⟩
    refine le_antisymm (relNumericalRadius_le_gNorm G T) ?_
    obtain ⟨x, y', t, hx, hy', hG_tend, ht_tend, ht_norm⟩ := exists_seq_dual_gNorm hG (G + ω • T)
    rw [hEq] at ht_norm
    let a : ℕ → 𝕜 := fun n ↦ y' n (G (x n))
    let b : ℕ → 𝕜 := fun n ↦ y' n (T (x n))
    have ha_mem (n : ℕ) : a n ∈ Metric.closedBall (0 : 𝕜) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y' n (G (x n))‖ ≤ ‖y' n‖ * ‖G (x n)‖ := (y' n).le_opNorm _
        _ ≤ 1 * (‖G‖ * ‖x n‖) := by rw [hy' n]; gcongr; exact G.le_opNorm _
        _ = 1 := by rw [hG, hx n, one_mul, mul_one]
    have hb_mem (n : ℕ) : b n ∈ Metric.closedBall (0 : 𝕜) ‖T‖ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y' n (T (x n))‖ ≤ ‖y' n‖ * ‖T (x n)‖ := (y' n).le_opNorm _
        _ ≤ 1 * (‖T‖ * ‖x n‖) := by rw [hy' n]; gcongr; exact T.le_opNorm _
        _ = ‖T‖ := by rw [hx n, one_mul, mul_one]
    have hcpt : IsCompact (Metric.closedBall (0 : 𝕜) 1 ×ˢ Metric.closedBall (0 : 𝕜) ‖T‖) :=
      (isCompact_closedBall (0 : 𝕜) 1).prod (isCompact_closedBall (0 : 𝕜) ‖T‖)
    obtain ⟨⟨a₀, b₀⟩, hab_mem, φ, hφ_mono, hφ_tend⟩ := hcpt.tendsto_subseq
      (x := fun n ↦ (a n, b n)) (fun n ↦ ⟨ha_mem n, hb_mem n⟩)
    have ha_tend : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 a₀) :=
      (continuous_fst.tendsto _).comp hφ_tend
    have hb_tend : Tendsto (fun k ↦ b (φ k)) atTop (𝓝 b₀) :=
      (continuous_snd.tendsto _).comp hφ_tend
    have ha₀_norm : ‖a₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hab_mem.1
    have hb₀_norm : ‖b₀‖ ≤ gNorm G T :=
      norm_le_gNorm_of_tendsto (fun k ↦ hx (φ k)) (fun k ↦ hy' (φ k))
        (hG_tend.comp hφ_mono.tendsto_atTop) hb_tend
    have hsum_tend : Tendsto (fun k ↦ y' (φ k) ((G + ω • T) (x (φ k)))) atTop
        (𝓝 (a₀ + ω * b₀)) := by
      have heq (k : ℕ) : y' (φ k) ((G + ω • T) (x (φ k))) = a (φ k) + ω * b (φ k) := by
        rw [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
      simpa only [heq] using ha_tend.add (hb_tend.const_mul ω)
    have ht_eq : t = a₀ + ω * b₀ :=
      tendsto_nhds_unique (ht_tend.comp hφ_mono.tendsto_atTop) hsum_tend
    have hle_tri : 1 + gNorm G T ≤ ‖a₀‖ + ‖b₀‖ := by
      calc 1 + gNorm G T = ‖t‖ := ht_norm.symm
        _ = ‖a₀ + ω * b₀‖ := by rw [ht_eq]
        _ ≤ ‖a₀‖ + ‖ω * b₀‖ := norm_add_le _ _
        _ = ‖a₀‖ + ‖b₀‖ := by rw [norm_mul, mem_unitCircle_iff.mp hω, one_mul]
    have ha₀_eq : ‖a₀‖ = 1 := by linarith
    have hb₀_eq : ‖b₀‖ = gNorm G T := by linarith
    obtain ⟨ω₀, hω₀, hω₀a⟩ := exists_unitCircle_mul_eq_norm a₀
    have hω₀a1 : ω₀ * a₀ = 1 := by simpa [ha₀_eq] using hω₀a
    let z' : ℕ → StrongDual 𝕜 Y := fun k ↦ ω₀ • y' (φ k)
    have hz'_norm (k : ℕ) : ‖z' k‖ = 1 := by
      simp [z', norm_smul, mem_unitCircle_iff.mp hω₀, hy' (φ k)]
    have hG_re : Tendsto (fun k ↦ RCLike.re (z' k (G (x (φ k))))) atTop (𝓝 1) := by
      have heq (k : ℕ) : z' k (G (x (φ k))) = ω₀ * a (φ k) := by
        simp [z', a, smul_eq_mul]
      have hzG : Tendsto (fun k ↦ z' k (G (x (φ k)))) atTop (𝓝 1) := by
        simpa only [heq, hω₀a1] using ha_tend.const_mul ω₀
      simpa [Function.comp_def] using (RCLike.continuous_re.tendsto 1).comp hzG
    have hT_lim : Tendsto (fun k ↦ z' k (T (x (φ k)))) atTop (𝓝 (ω₀ * b₀)) := by
      have heq (k : ℕ) : z' k (T (x (φ k))) = ω₀ * b (φ k) := by
        simp [z', b, smul_eq_mul]
      simpa only [heq] using hb_tend.const_mul ω₀
    have hmem : ω₀ * b₀ ∈ relNumericalRange G T := by
      rw [relNumericalRange_eq_seqLimits hG T]
      exact ⟨fun k ↦ x (φ k), z', fun k ↦ hx (φ k), hz'_norm, hG_re, hT_lim⟩
    calc gNorm G T = ‖b₀‖ := hb₀_eq.symm
      _ = ‖ω₀ * b₀‖ := by rw [norm_mul, mem_unitCircle_iff.mp hω₀, one_mul]
      _ ≤ relNumericalRadius G T := norm_le_relNumericalRadius hmem
  · intro hnu
    obtain ⟨x, y', t, hx, hy', hre_tend, ht_tend, ht_norm⟩ := exists_seq_relNumericalRadius hG T
    rw [hnu] at ht_norm
    have hy'G_tend : Tendsto (fun n ↦ y' n (G (x n))) atTop (𝓝 1) :=
      tendsto_apply_eq_one_of_tendsto_re hG hx hy' hre_tend
    have hG_tend : Tendsto (fun n ↦ ‖G (x n)‖) atTop (𝓝 1) :=
      tendsto_norm_apply_eq_one_of_tendsto_re hG hx hy' hre_tend
    obtain ⟨ω, hω, hωt⟩ := exists_unitCircle_mul_eq_norm t
    refine ⟨ω, hω, le_antisymm (gNorm_add_smul_le_one_add hG T hω) ?_⟩
    have hsum_tend : Tendsto (fun n ↦ y' n ((G + ω • T) (x n))) atTop
        (𝓝 ((1 + gNorm G T : ℝ) : 𝕜)) := by
      have heq (n : ℕ) : y' n ((G + ω • T) (x n)) = y' n (G (x n)) + ω * y' n (T (x n)) := by
        rw [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
      have hlim : (1 : 𝕜) + ω * t = ((1 + gNorm G T : ℝ) : 𝕜) := by
        rw [hωt, ht_norm]; push_cast; rfl
      simpa only [heq, hlim] using hy'G_tend.add (ht_tend.const_mul ω)
    have hspec : ((1 + gNorm G T : ℝ) : 𝕜) ∈ gSpectrumSet G (G + ω • T) := by
      rw [gSpectrumSet_eq_seqLimits hG (G + ω • T)]
      exact ⟨x, y', hx, hy', hG_tend, hsum_tend⟩
    have hle := (isGreatest_norm_gSpectrumSet hG (G + ω • T)).2
      ⟨((1 + gNorm G T : ℝ) : 𝕜), hspec, rfl⟩
    have hnn : 0 ≤ 1 + gNorm G T := add_nonneg zero_le_one (gNorm_nonneg G T)
    dsimp only at hle
    rwa [RCLike.norm_ofReal, abs_of_nonneg hnn] at hle

/-- `IsGreatest` formulation of the relative spear characterization. -/
theorem isGreatest_gNorm_add_unitCircle_iff {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    IsGreatest ((fun ω : 𝕜 ↦ gNorm G (G + ω • T)) '' unitCircle 𝕜) (1 + gNorm G T) ↔
      relNumericalRadius G T = gNorm G T := by
  rw [← exists_unitCircle_gNorm_add_eq_iff hG T]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro _ ⟨ω, hω, rfl⟩
  exact gNorm_add_smul_le_one_add hG T hω

/-- Supremum formulation `sSup_{ω ∈ S^1} ‖G + ω • T‖_G = 1 + ‖T‖_G` of the relative spear
characterization. -/
theorem sSup_gNorm_add_unitCircle_eq_iff {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    sSup ((fun ω : 𝕜 ↦ gNorm G (G + ω • T)) '' unitCircle 𝕜) = 1 + gNorm G T ↔
      relNumericalRadius G T = gNorm G T := by
  constructor
  · intro hsup
    rw [← exists_unitCircle_gNorm_add_eq_iff hG T]
    have hcont : Continuous (fun ω : 𝕜 ↦ gNorm G (G + ω • T)) := by
      refine Metric.continuous_iff.mpr fun ω₀ ε hε ↦ ?_
      refine ⟨ε / (‖T‖ + 1), by positivity, fun ω hω ↦ ?_⟩
      have hdiff1 : gNorm G (G + ω • T) - gNorm G (G + ω₀ • T) ≤ ‖ω - ω₀‖ * ‖T‖ := by
        have htri := gNorm_add_le G (G + ω₀ • T) ((ω - ω₀) • T)
        have heq : G + ω • T = (G + ω₀ • T) + (ω - ω₀) • T := by
          rw [sub_smul]; abel
        rw [← heq, gNorm_smul] at htri
        have hle := mul_le_mul_of_nonneg_left (gNorm_le_opNorm G T) (norm_nonneg (ω - ω₀))
        linarith
      have hdiff2 : gNorm G (G + ω₀ • T) - gNorm G (G + ω • T) ≤ ‖ω - ω₀‖ * ‖T‖ := by
        have htri := gNorm_add_le G (G + ω • T) ((ω₀ - ω) • T)
        have heq : G + ω₀ • T = (G + ω • T) + (ω₀ - ω) • T := by
          rw [sub_smul]; abel
        rw [← heq, gNorm_smul, norm_sub_rev] at htri
        have hle := mul_le_mul_of_nonneg_left (gNorm_le_opNorm G T) (norm_nonneg (ω - ω₀))
        linarith
      have habs : |gNorm G (G + ω • T) - gNorm G (G + ω₀ • T)| ≤ ‖ω - ω₀‖ * ‖T‖ :=
        abs_le.mpr ⟨by linarith, hdiff1⟩
      have hlt : ‖ω - ω₀‖ * ‖T‖ < ε := by
        have hd : ‖ω - ω₀‖ < ε / (‖T‖ + 1) := by simpa [dist_eq_norm] using hω
        calc ‖ω - ω₀‖ * ‖T‖ ≤ ‖ω - ω₀‖ * (‖T‖ + 1) := by
              gcongr; linarith
          _ < (ε / (‖T‖ + 1)) * (‖T‖ + 1) := by
              exact mul_lt_mul_of_pos_right hd (by positivity)
          _ = ε := div_mul_cancel₀ ε (by positivity)
      exact lt_of_le_of_lt (by simpa [Real.dist_eq] using habs) hlt
    have hcpt : IsCompact ((fun ω : 𝕜 ↦ gNorm G (G + ω • T)) '' unitCircle 𝕜) :=
      (isCompact_unitCircle 𝕜).image hcont
    have hmem := hcpt.sSup_mem ((unitCircle_nonempty 𝕜).image _)
    rwa [hsup] at hmem
  · intro hnu
    exact ((isGreatest_gNorm_add_unitCircle_iff hG T).mpr hnu).csSup_eq

/-- Global characterization of relative spear operators via `‖G + ω • T‖_G = 1 + ‖T‖_G`. -/
theorem isRelativeSpearOperator_iff_forall_exists_gNorm_add_eq
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    IsRelativeSpearOperator G ↔
      ∀ T : X →L[𝕜] Y, ∃ ω ∈ unitCircle 𝕜, gNorm G (G + ω • T) = 1 + gNorm G T := by
  simp only [isRelativeSpearOperator_iff, hG, true_and]
  exact forall_congr' fun T ↦ (exists_unitCircle_gNorm_add_eq_iff hG T).symm

/-- Global characterization of relative spear operators via `sSup_{ω ∈ S^1} ‖G + ω • T‖_G`. -/
theorem isRelativeSpearOperator_iff_forall_sSup_gNorm_add
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    IsRelativeSpearOperator G ↔
      ∀ T : X →L[𝕜] Y,
        sSup ((fun ω : 𝕜 ↦ gNorm G (G + ω • T)) '' unitCircle 𝕜) = 1 + gNorm G T := by
  simp only [isRelativeSpearOperator_iff, hG, true_and]
  exact forall_congr' fun T ↦ (sSup_gNorm_add_unitCircle_eq_iff hG T).symm

/-- Characterization of `n_G^(2)(X, Y) = 1` via `sSup_{ω ∈ S^1} ‖G + ω • T‖_G = 1 + ‖T‖_G`. -/
theorem relNumericalIndexTwo_eq_one_iff_forall_sSup_gNorm_add
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    relNumericalIndexTwo G = 1 ↔
      ∀ T : X →L[𝕜] Y,
        sSup ((fun ω : 𝕜 ↦ gNorm G (G + ω • T)) '' unitCircle 𝕜) = 1 + gNorm G T :=
  (isRelativeSpearOperator_iff_relNumericalIndexTwo_eq_one hG).symm.trans
    (isRelativeSpearOperator_iff_forall_sSup_gNorm_add hG)

/-- Every spear operator satisfies `ν_G(T) = ‖T‖` for all `T`. -/
theorem IsSpearOperator.relNumericalRadius_eq_opNorm {G : X →L[𝕜] Y}
    (hG : IsSpearOperator G) (T : X →L[𝕜] Y) :
    relNumericalRadius G T = ‖T‖ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hY : Nontrivial Y := nontrivial_codomain_of_norm_eq_one hG.1
  refine le_antisymm (relNumericalRadius_le_opNorm G T) ?_
  obtain ⟨ω, hω, hEq⟩ := hG.2 T
  have hstep (n : ℕ) : ∃ x : X, ‖x‖ = 1 ∧ 1 + ‖T‖ - 1 / ((n : ℝ) + 1) < ‖(G + ω • T) x‖ := by
    have hX : Nontrivial X := nontrivial_domain_of_norm_eq_one hG.1
    by_contra! hle
    have hle_op : ‖G + ω • T‖ ≤ 1 + ‖T‖ - 1 / ((n : ℝ) + 1) := by
      refine (G + ω • T).opNorm_le_bound (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith [norm_nonneg T]) fun z ↦ ?_
      by_cases hz : z = 0
      · simp [hz]
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        let u : X := (‖z‖ : 𝕜)⁻¹ • z
        have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hz_pos.ne']
        have hnorm : ‖(G + ω • T) z‖ = ‖z‖ * ‖(G + ω • T) u‖ := by
          simp only [u, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos]
          rw [← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]
        rw [hnorm, mul_comm]
        exact mul_le_mul_of_nonneg_right (hle u hu) hz_pos.le
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose x hx hGT using hstep
  have hdual (n : ℕ) : ∃ y' : StrongDual 𝕜 Y, ‖y'‖ = 1 ∧ y' ((G + ω • T) (x n)) =
      (‖(G + ω • T) (x n)‖ : 𝕜) := by
    obtain ⟨y', hy', hy'val⟩ := exists_dual_vector' 𝕜 ((G + ω • T) (x n))
    exact ⟨y', hy', hy'val⟩
  choose y' hy' hy'val using hdual
  have ht_tend : Tendsto (fun n ↦ y' n ((G + ω • T) (x n))) atTop
      (𝓝 ((1 + ‖T‖ : ℝ) : 𝕜)) := by
    have hnorm_tend : Tendsto (fun n ↦ ‖(G + ω • T) (x n)‖) atTop (𝓝 (1 + ‖T‖)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
        (Eventually.of_forall fun n ↦ (hGT n).le)
        (Eventually.of_forall fun n ↦ ?_)
      · have htend : Tendsto (fun n : ℕ ↦ 1 + ‖T‖ - 1 / ((n : ℝ) + 1)) atTop
            (𝓝 (1 + ‖T‖ - 0)) := tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using htend
      · calc ‖(G + ω • T) (x n)‖ ≤ ‖G + ω • T‖ * ‖x n‖ := (G + ω • T).le_opNorm _
          _ = 1 + ‖T‖ := by rw [hEq, hx n, mul_one]
    have heq (n : ℕ) : y' n ((G + ω • T) (x n)) = (‖(G + ω • T) (x n)‖ : 𝕜) := hy'val n
    simp only [heq]
    have hcont : Continuous (fun r : ℝ ↦ (r : 𝕜)) := RCLike.continuous_ofReal
    exact (hcont.tendsto (1 + ‖T‖)).comp hnorm_tend
  let a : ℕ → 𝕜 := fun n ↦ y' n (G (x n))
  let b : ℕ → 𝕜 := fun n ↦ y' n (T (x n))
  have ha_mem (n : ℕ) : a n ∈ Metric.closedBall (0 : 𝕜) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y' n (G (x n))‖ ≤ ‖y' n‖ * ‖G (x n)‖ := (y' n).le_opNorm _
      _ ≤ 1 * (‖G‖ * ‖x n‖) := by rw [hy' n]; gcongr; exact G.le_opNorm _
      _ = 1 := by rw [hG.1, hx n, one_mul, mul_one]
  have hb_mem (n : ℕ) : b n ∈ Metric.closedBall (0 : 𝕜) ‖T‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y' n (T (x n))‖ ≤ ‖y' n‖ * ‖T (x n)‖ := (y' n).le_opNorm _
      _ ≤ 1 * (‖T‖ * ‖x n‖) := by rw [hy' n]; gcongr; exact T.le_opNorm _
      _ = ‖T‖ := by rw [hx n, one_mul, mul_one]
  have hcpt : IsCompact (Metric.closedBall (0 : 𝕜) 1 ×ˢ Metric.closedBall (0 : 𝕜) ‖T‖) :=
    (isCompact_closedBall (0 : 𝕜) 1).prod (isCompact_closedBall (0 : 𝕜) ‖T‖)
  obtain ⟨⟨a₀, b₀⟩, hab_mem, φ, hφ_mono, hφ_tend⟩ := hcpt.tendsto_subseq
    (x := fun n ↦ (a n, b n)) (fun n ↦ ⟨ha_mem n, hb_mem n⟩)
  have ha_tend : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 a₀) := continuous_fst.tendsto _ |>.comp hφ_tend
  have hb_tend : Tendsto (fun k ↦ b (φ k)) atTop (𝓝 b₀) := continuous_snd.tendsto _ |>.comp hφ_tend
  have ha₀_norm : ‖a₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hab_mem.1
  have hb₀_norm : ‖b₀‖ ≤ ‖T‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hab_mem.2
  have hsum_tend : Tendsto (fun k ↦ y' (φ k) ((G + ω • T) (x (φ k)))) atTop (𝓝 (a₀ + ω * b₀)) := by
    have heq (k : ℕ) : y' (φ k) ((G + ω • T) (x (φ k))) = a (φ k) + ω * b (φ k) := by
      rw [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    simpa only [heq] using ha_tend.add (hb_tend.const_mul ω)
  have hlim_eq : ((1 + ‖T‖ : ℝ) : 𝕜) = a₀ + ω * b₀ :=
    tendsto_nhds_unique (ht_tend.comp hφ_mono.tendsto_atTop) hsum_tend
  have hle_tri : 1 + ‖T‖ ≤ ‖a₀‖ + ‖b₀‖ := by
    have h1 : ‖((1 + ‖T‖ : ℝ) : 𝕜)‖ = 1 + ‖T‖ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (by linarith [norm_nonneg T])]
    calc 1 + ‖T‖ = ‖((1 + ‖T‖ : ℝ) : 𝕜)‖ := h1.symm
      _ = ‖a₀ + ω * b₀‖ := by rw [hlim_eq]
      _ ≤ ‖a₀‖ + ‖ω * b₀‖ := norm_add_le _ _
      _ = ‖a₀‖ + ‖b₀‖ := by rw [norm_mul, mem_unitCircle_iff.mp hω, one_mul]
  have ha₀_eq : ‖a₀‖ = 1 := by linarith
  have hb₀_eq : ‖b₀‖ = ‖T‖ := by linarith
  obtain ⟨ω₀, hω₀, hω₀a⟩ := exists_unitCircle_mul_eq_norm a₀
  have hω₀a1 : ω₀ * a₀ = 1 := by simpa [ha₀_eq] using hω₀a
  let z' : ℕ → StrongDual 𝕜 Y := fun k ↦ ω₀ • y' (φ k)
  have hz'_norm (k : ℕ) : ‖z' k‖ = 1 := by
    simp [z', norm_smul, mem_unitCircle_iff.mp hω₀, hy' (φ k)]
  have hG_re : Tendsto (fun k ↦ RCLike.re (z' k (G (x (φ k))))) atTop (𝓝 1) := by
    have heq (k : ℕ) : z' k (G (x (φ k))) = ω₀ * a (φ k) := by
      simp [z', a, smul_eq_mul]
    have hzG : Tendsto (fun k ↦ z' k (G (x (φ k)))) atTop (𝓝 1) := by
      simpa only [heq, hω₀a1] using ha_tend.const_mul ω₀
    simpa [Function.comp_def] using (RCLike.continuous_re.tendsto 1).comp hzG
  have hT_lim : Tendsto (fun k ↦ z' k (T (x (φ k)))) atTop (𝓝 (ω₀ * b₀)) := by
    have heq (k : ℕ) : z' k (T (x (φ k))) = ω₀ * b (φ k) := by
      simp [z', b, smul_eq_mul]
    simpa only [heq] using hb_tend.const_mul ω₀
  have hmem : ω₀ * b₀ ∈ relNumericalRange G T := by
    rw [relNumericalRange_eq_seqLimits hG.1 T]
    exact ⟨fun k ↦ x (φ k), z', fun k ↦ hx (φ k), hz'_norm, hG_re, hT_lim⟩
  calc ‖T‖ = ‖b₀‖ := hb₀_eq.symm
    _ = ‖ω₀ * b₀‖ := by rw [norm_mul, mem_unitCircle_iff.mp hω₀, one_mul]
    _ ≤ relNumericalRadius G T := norm_le_relNumericalRadius hmem

/-- Every spear operator is a relative spear operator. -/
theorem IsSpearOperator.isRelativeSpearOperator {G : X →L[𝕜] Y} (hG : IsSpearOperator G) :
    IsRelativeSpearOperator G :=
  ⟨hG.1, fun T ↦ le_antisymm (relNumericalRadius_le_gNorm G T)
    ((gNorm_le_opNorm G T).trans_eq (hG.relNumericalRadius_eq_opNorm T).symm)⟩

end RelativeSpearChar

/-! ### Example on `ℓ_1^2`: relative spear operator that is not a spear operator -/

section EllOneTwoExample

variable (𝕜 : Type*) [RCLike 𝕜]

/-- First standard basis vector `e_0 = (1, 0)` in `ℓ_1^2`. -/
def ellOneTwoE0 : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) := PiLp.single 1 0 1

/-- Second standard basis vector `e_1 = (0, 1)` in `ℓ_1^2`. -/
def ellOneTwoE1 : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) := PiLp.single 1 1 1

@[simp]
theorem norm_ellOneTwoE0 : ‖ellOneTwoE0 𝕜‖ = 1 := by
  simp [ellOneTwoE0]

@[simp]
theorem norm_ellOneTwoE1 : ‖ellOneTwoE1 𝕜‖ = 1 := by
  simp [ellOneTwoE1]

theorem eq_smul_e0_add_smul_e1 (x : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) :
    x = x 0 • ellOneTwoE0 𝕜 + x 1 • ellOneTwoE1 𝕜 := by
  ext i
  fin_cases i <;> simp [ellOneTwoE0, ellOneTwoE1]

/-- The projection `G(x_0, x_1) = (x_0, 0)` on `ℓ_1^2`. -/
def exampleProjG :
    PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ PiLp.single 1 0 (x 0)
      map_add' := fun x y ↦ by simp [PiLp.single_add]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp }
    1 fun x ↦ by
      change ‖(PiLp.single 1 0 (x 0) : PiLp 1 (fun _ : Fin 2 ↦ 𝕜))‖ ≤ 1 * ‖x‖
      rw [one_mul, PiLp.norm_single, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      exact le_add_of_nonneg_right (norm_nonneg _)

@[simp]
theorem exampleProjG_apply (x : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) :
    exampleProjG 𝕜 x = PiLp.single 1 0 (x 0) := rfl

theorem norm_exampleProjG_apply (x : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) :
    ‖exampleProjG 𝕜 x‖ = ‖x 0‖ := by
  rw [exampleProjG_apply, PiLp.norm_single]

/-- The projection `G(x_0, x_1) = (x_0, 0)` on `ℓ_1^2` has operator norm `1`. -/
theorem norm_exampleProjG : ‖exampleProjG 𝕜‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact (exampleProjG 𝕜).opNorm_le_bound zero_le_one fun x ↦ by
      rw [one_mul, norm_exampleProjG_apply, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      exact le_add_of_nonneg_right (norm_nonneg _)
  · calc (1 : ℝ) = ‖exampleProjG 𝕜 (ellOneTwoE0 𝕜)‖ := by
          rw [norm_exampleProjG_apply]; simp [ellOneTwoE0]
      _ ≤ ‖exampleProjG 𝕜‖ * ‖ellOneTwoE0 𝕜‖ := (exampleProjG 𝕜).le_opNorm _
      _ = ‖exampleProjG 𝕜‖ := by simp

/-- Exact formula `‖T‖_G = ‖(T e_0)_0‖ + ‖(T e_0)_1‖` for `G(x_0, x_1) = (x_0, 0)` on `ℓ_1^2`. -/
theorem gNorm_exampleProjG
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) :
    gNorm (exampleProjG 𝕜) T =
      ‖(T (ellOneTwoE0 𝕜)).ofLp 0‖ + ‖(T (ellOneTwoE0 𝕜)).ofLp 1‖ := by
  have hT_norm : ‖T (ellOneTwoE0 𝕜)‖ =
      ‖(T (ellOneTwoE0 𝕜)).ofLp 0‖ + ‖(T (ellOneTwoE0 𝕜)).ofLp 1‖ := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  rw [← hT_norm]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (‖T‖ + 1)
    have hδ : 0 < δ := by positivity
    calc gNorm (exampleProjG 𝕜) T ≤
          sSup {‖T x‖ | (x : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) (_ : ‖x‖ = 1)
            (_ : 1 - δ < ‖exampleProjG 𝕜 x‖)} := by
          rw [gNorm_def]
          refine csInf_le ⟨0, ?_⟩ ⟨δ, hδ, rfl⟩
          rintro _ ⟨δ', _, rfl⟩
          exact Real.sSup_nonneg (by rintro _ ⟨x, -, -, rfl⟩; exact norm_nonneg _)
      _ ≤ ‖T (ellOneTwoE0 𝕜)‖ + δ * ‖T‖ := by
          refine csSup_le ⟨‖T (ellOneTwoE0 𝕜)‖, ellOneTwoE0 𝕜, norm_ellOneTwoE0 𝕜, ?_, rfl⟩ ?_
          · have he0_G : ‖exampleProjG 𝕜 (ellOneTwoE0 𝕜)‖ = 1 := by
              rw [norm_exampleProjG_apply]; simp [ellOneTwoE0]
            rw [he0_G]; linarith
          · rintro _ ⟨x, hx, hGx, rfl⟩
            have hx_sum : ‖x 0‖ + ‖x 1‖ = 1 := by
              simpa [PiLp.norm_eq_of_L1, Fin.sum_univ_two] using hx
            rw [norm_exampleProjG_apply] at hGx
            have hx0_le : ‖x 0‖ ≤ 1 := by linarith [norm_nonneg (x 1)]
            have hx1_lt : ‖x 1‖ < δ := by linarith
            have hdecomp : T x = x 0 • T (ellOneTwoE0 𝕜) + x 1 • T (ellOneTwoE1 𝕜) := by
              conv_lhs => rw [eq_smul_e0_add_smul_e1 𝕜 x]
              simp [map_add, map_smul]
            calc ‖T x‖ = ‖x 0 • T (ellOneTwoE0 𝕜) + x 1 • T (ellOneTwoE1 𝕜)‖ := by rw [hdecomp]
              _ ≤ ‖x 0 • T (ellOneTwoE0 𝕜)‖ + ‖x 1 • T (ellOneTwoE1 𝕜)‖ := norm_add_le _ _
              _ = ‖x 0‖ * ‖T (ellOneTwoE0 𝕜)‖ + ‖x 1‖ * ‖T (ellOneTwoE1 𝕜)‖ := by
                  rw [norm_smul, norm_smul]
              _ ≤ 1 * ‖T (ellOneTwoE0 𝕜)‖ + δ * (‖T‖ * ‖ellOneTwoE1 𝕜‖) :=
                  add_le_add (mul_le_mul_of_nonneg_right hx0_le (norm_nonneg _))
                    (mul_le_mul hx1_lt.le (T.le_opNorm _) (norm_nonneg _) hδ.le)
              _ = ‖T (ellOneTwoE0 𝕜)‖ + δ * ‖T‖ := by simp
      _ < ‖T (ellOneTwoE0 𝕜)‖ + ε := by
          have hlt : δ * ‖T‖ < ε := by
            calc δ * ‖T‖ = (ε / (‖T‖ + 1)) * ‖T‖ := rfl
              _ < (ε / (‖T‖ + 1)) * (‖T‖ + 1) :=
                  mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
              _ = ε := div_mul_cancel₀ ε (by positivity)
          linarith
  · rw [gNorm_def]
    refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨δ, hδ, rfl⟩
    have hδ' : 0 < δ := hδ
    have hbdd : BddAbove {‖T x‖ | (x : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) (_ : ‖x‖ = 1)
        (_ : 1 - δ < ‖exampleProjG 𝕜 x‖)} :=
      ⟨‖T‖, by rintro _ ⟨x, hx, -, rfl⟩; exact (T.le_opNorm x).trans_eq (by rw [hx, mul_one])⟩
    have hmem_e0 : 1 - δ < ‖exampleProjG 𝕜 (ellOneTwoE0 𝕜)‖ := by
      have he0_G : ‖exampleProjG 𝕜 (ellOneTwoE0 𝕜)‖ = 1 := by
        rw [norm_exampleProjG_apply]; simp [ellOneTwoE0]
      rw [he0_G]; linarith
    exact le_csSup hbdd ⟨ellOneTwoE0 𝕜, norm_ellOneTwoE0 𝕜, hmem_e0, rfl⟩

/-- Exact formula `ν_G(T) = ‖(T e_0)_0‖ + ‖(T e_0)_1‖` for `G(x_0, x_1) = (x_0, 0)` on `ℓ_1^2`. -/
theorem relNumericalRadius_exampleProjG
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) :
    relNumericalRadius (exampleProjG 𝕜) T =
      ‖(T (ellOneTwoE0 𝕜)).ofLp 0‖ + ‖(T (ellOneTwoE0 𝕜)).ofLp 1‖ := by
  refine le_antisymm ((relNumericalRadius_le_gNorm _ _).trans_eq (gNorm_exampleProjG 𝕜 T)) ?_
  let u := T (ellOneTwoE0 𝕜)
  obtain ⟨ω₀, hω₀, hω₀u⟩ := exists_unitCircle_mul_eq_norm (u.ofLp 0)
  obtain ⟨ω₁, hω₁, hω₁u⟩ := exists_unitCircle_mul_eq_norm (u.ofLp 1)
  have hω₀_ne : ω₀ ≠ 0 := by
    intro h0; have := mem_unitCircle_iff.mp hω₀; simp [h0] at this
  let α : 𝕜 := ω₀⁻¹ * ω₁
  have hα_norm : ‖α‖ = 1 := by
    simp [α, mem_unitCircle_iff.mp hω₀, mem_unitCircle_iff.mp hω₁]
  let y' : StrongDual 𝕜 (PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ z 0 + α * z 1
        map_add' := fun z w ↦ by simp only [PiLp.add_apply]; ring
        map_smul' := fun c z ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      1 fun z ↦ by
        rw [one_mul, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        calc ‖z 0 + α * z 1‖ ≤ ‖z 0‖ + ‖α * z 1‖ := norm_add_le _ _
          _ = ‖z 0‖ + ‖z 1‖ := by rw [norm_mul, hα_norm, one_mul]
  have hy'_e0 : y' (ellOneTwoE0 𝕜) = 1 := by
    simp [y', ellOneTwoE0]
  have hy'_norm : ‖y'‖ = 1 := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
    calc (1 : ℝ) = ‖y' (ellOneTwoE0 𝕜)‖ := by simp [hy'_e0]
      _ ≤ ‖y'‖ * ‖ellOneTwoE0 𝕜‖ := y'.le_opNorm _
      _ = ‖y'‖ := by simp
  have hmem : y' u ∈ relNumericalRange (exampleProjG 𝕜) T := by
    rw [mem_relNumericalRange_iff]
    intro δ hδ
    refine subset_closure ?_
    refine ⟨ellOneTwoE0 𝕜, y', norm_ellOneTwoE0 𝕜, hy'_norm, ?_, rfl⟩
    have hGe0 : exampleProjG 𝕜 (ellOneTwoE0 𝕜) = ellOneTwoE0 𝕜 := by
      ext i; fin_cases i <;> simp [ellOneTwoE0]
    rw [hGe0, hy'_e0]
    simp [hδ]
  have hval : ‖y' u‖ = ‖u.ofLp 0‖ + ‖u.ofLp 1‖ := by
    have hmul : ω₀ * y' u = ((‖u.ofLp 0‖ + ‖u.ofLp 1‖ : ℝ) : 𝕜) := by
      have hyu : y' u = u.ofLp 0 + α * u.ofLp 1 := rfl
      rw [hyu, mul_add, ← mul_assoc, show ω₀ * α = ω₁ from mul_inv_cancel_left₀ hω₀_ne ω₁,
        hω₀u, hω₁u]
      push_cast; rfl
    calc ‖y' u‖ = ‖ω₀‖ * ‖y' u‖ := by rw [mem_unitCircle_iff.mp hω₀, one_mul]
      _ = ‖ω₀ * y' u‖ := (norm_mul _ _).symm
      _ = ‖((‖u.ofLp 0‖ + ‖u.ofLp 1‖ : ℝ) : 𝕜)‖ := by rw [hmul]
      _ = ‖u.ofLp 0‖ + ‖u.ofLp 1‖ := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ‖u.ofLp 0‖ + ‖u.ofLp 1‖ = ‖y' u‖ := hval.symm
    _ ≤ relNumericalRadius (exampleProjG 𝕜) T := norm_le_relNumericalRadius hmem

/-- `G(x_0, x_1) = (x_0, 0)` is a relative spear operator on `ℓ_1^2`. -/
theorem isRelativeSpearOperator_exampleProjG :
    IsRelativeSpearOperator (exampleProjG 𝕜) := by
  refine ⟨norm_exampleProjG 𝕜, fun T ↦ ?_⟩
  rw [relNumericalRadius_exampleProjG, gNorm_exampleProjG]

/-- The operator `T(x_0, x_1) = (0, x_1)` on `ℓ_1^2` witnessing that `exampleProjG` is not a
spear operator. -/
def exampleCounterT :
    PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ PiLp.single 1 1 (x 1)
      map_add' := fun x y ↦ by simp [PiLp.single_add]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp }
    1 fun x ↦ by
      change ‖(PiLp.single 1 1 (x 1) : PiLp 1 (fun _ : Fin 2 ↦ 𝕜))‖ ≤ 1 * ‖x‖
      rw [one_mul, PiLp.norm_single, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      exact le_add_of_nonneg_left (norm_nonneg _)

@[simp]
theorem exampleCounterT_apply (x : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) :
    exampleCounterT 𝕜 x = PiLp.single 1 1 (x 1) := rfl

/-- The complementary projection `T(x_0, x_1) = (0, x_1)` on `ℓ_1^2` has operator norm `1`. -/
theorem norm_exampleCounterT : ‖exampleCounterT 𝕜‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact (exampleCounterT 𝕜).opNorm_le_bound zero_le_one fun x ↦ by
      rw [one_mul, exampleCounterT_apply, PiLp.norm_single, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      exact le_add_of_nonneg_left (norm_nonneg _)
  · calc (1 : ℝ) = ‖exampleCounterT 𝕜 (ellOneTwoE1 𝕜)‖ := by
          rw [exampleCounterT_apply, PiLp.norm_single]; simp [ellOneTwoE1]
      _ ≤ ‖exampleCounterT 𝕜‖ * ‖ellOneTwoE1 𝕜‖ := (exampleCounterT 𝕜).le_opNorm _
      _ = ‖exampleCounterT 𝕜‖ := by simp

/-- For every `ω ∈ S^1`, `G + ω • T` acts isometrically on `ℓ_1^2` and hence has norm `1`. -/
theorem norm_exampleProjG_add_smul_exampleCounterT {ω : 𝕜} (hω : ω ∈ unitCircle 𝕜) :
    ‖exampleProjG 𝕜 + ω • exampleCounterT 𝕜‖ = 1 := by
  have hnorm_apply (x : PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) :
      ‖(exampleProjG 𝕜 + ω • exampleCounterT 𝕜) x‖ = ‖x‖ := by
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [norm_mul, mem_unitCircle_iff.mp hω]
  refine le_antisymm ?_ ?_
  · exact (exampleProjG 𝕜 + ω • exampleCounterT 𝕜).opNorm_le_bound zero_le_one fun x ↦ by
      rw [one_mul, hnorm_apply]
  · calc (1 : ℝ) = ‖(exampleProjG 𝕜 + ω • exampleCounterT 𝕜) (ellOneTwoE0 𝕜)‖ := by
          rw [hnorm_apply, norm_ellOneTwoE0]
      _ ≤ ‖exampleProjG 𝕜 + ω • exampleCounterT 𝕜‖ * ‖ellOneTwoE0 𝕜‖ :=
          (exampleProjG 𝕜 + ω • exampleCounterT 𝕜).le_opNorm _
      _ = ‖exampleProjG 𝕜 + ω • exampleCounterT 𝕜‖ := by simp

/-- `G(x_0, x_1) = (x_0, 0)` on `ℓ_1^2` is not a spear operator. -/
theorem not_isSpearOperator_exampleProjG : ¬ IsSpearOperator (exampleProjG 𝕜) := by
  rintro ⟨_, hspear⟩
  obtain ⟨ω, hω, hEq⟩ := hspear (exampleCounterT 𝕜)
  rw [norm_exampleProjG_add_smul_exampleCounterT 𝕜 hω, norm_exampleCounterT] at hEq
  norm_num at hEq

/-- The projection `exampleProjG` does not induce a genuine norm (`IsGNorm`), since
`‖exampleCounterT‖_G = 0` while `exampleCounterT ≠ 0`. -/
theorem not_isGNorm_exampleProjG :
    ¬ IsGNorm (PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) (exampleProjG 𝕜) := by
  intro hN
  have hzero : gNorm (exampleProjG 𝕜) (exampleCounterT 𝕜) = 0 := by
    rw [gNorm_exampleProjG]; simp [ellOneTwoE0]
  have hT0 := hN (exampleCounterT 𝕜) hzero
  have h1 : ‖exampleCounterT 𝕜‖ = 1 := norm_exampleCounterT 𝕜
  simp [hT0] at h1

/-- The identity operator on `ℓ_1^2` satisfies `IsGNorm`. -/
theorem isGNorm_id_ellOneTwo :
    IsGNorm (PiLp 1 (fun _ : Fin 2 ↦ 𝕜))
      (ContinuousLinearMap.id 𝕜 (PiLp 1 (fun _ : Fin 2 ↦ 𝕜))) :=
  isGNorm_id

/-- The identity operator on `ℓ_1^2` is a spear operator (`n(ℓ_1^2) = 1`). -/
theorem isSpearOperator_id_ellOneTwo :
    IsSpearOperator (ContinuousLinearMap.id 𝕜 (PiLp 1 (fun _ : Fin 2 ↦ 𝕜))) := by
  let idOp : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜) :=
    ContinuousLinearMap.id 𝕜 (PiLp 1 (fun _ : Fin 2 ↦ 𝕜))
  have hid_norm : ‖idOp‖ = 1 := ContinuousLinearMap.norm_id
  refine ⟨hid_norm, fun T ↦ ?_⟩
  have hle_max : ‖T‖ ≤ max ‖T (ellOneTwoE0 𝕜)‖ ‖T (ellOneTwoE1 𝕜)‖ := by
    refine T.opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) fun x ↦ ?_
    have hdecomp : T x = x 0 • T (ellOneTwoE0 𝕜) + x 1 • T (ellOneTwoE1 𝕜) := by
      conv_lhs => rw [eq_smul_e0_add_smul_e1 𝕜 x]
      simp [map_add, map_smul]
    calc ‖T x‖ ≤ ‖x 0 • T (ellOneTwoE0 𝕜)‖ + ‖x 1 • T (ellOneTwoE1 𝕜)‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ = ‖x 0‖ * ‖T (ellOneTwoE0 𝕜)‖ + ‖x 1‖ * ‖T (ellOneTwoE1 𝕜)‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ ‖x 0‖ * max ‖T (ellOneTwoE0 𝕜)‖ ‖T (ellOneTwoE1 𝕜)‖ +
            ‖x 1‖ * max ‖T (ellOneTwoE0 𝕜)‖ ‖T (ellOneTwoE1 𝕜)‖ := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = (‖x 0‖ + ‖x 1‖) * max ‖T (ellOneTwoE0 𝕜)‖ ‖T (ellOneTwoE1 𝕜)‖ := by ring
      _ = max ‖T (ellOneTwoE0 𝕜)‖ ‖T (ellOneTwoE1 𝕜)‖ * ‖x‖ := by
          rw [mul_comm, PiLp.norm_eq_of_L1 x, Fin.sum_univ_two]
  have he0_le : ‖T (ellOneTwoE0 𝕜)‖ ≤ ‖T‖ := by
    simpa [norm_ellOneTwoE0] using T.le_opNorm (ellOneTwoE0 𝕜)
  have he1_le : ‖T (ellOneTwoE1 𝕜)‖ ≤ ‖T‖ := by
    simpa [norm_ellOneTwoE1] using T.le_opNorm (ellOneTwoE1 𝕜)
  have hmax_eq : max ‖T (ellOneTwoE0 𝕜)‖ ‖T (ellOneTwoE1 𝕜)‖ = ‖T‖ :=
    le_antisymm (max_le he0_le he1_le) hle_max
  rcases le_total ‖T (ellOneTwoE1 𝕜)‖ ‖T (ellOneTwoE0 𝕜)‖ with h01 | h10
  · have hT_eq : ‖T‖ = ‖T (ellOneTwoE0 𝕜)‖ := by rw [← hmax_eq, max_eq_left h01]
    obtain ⟨ω, hω, hωval⟩ := exists_unitCircle_mul_eq_norm ((T (ellOneTwoE0 𝕜)).ofLp 0)
    refine ⟨ω, hω, le_antisymm ?_ ?_⟩
    · calc ‖idOp + ω • T‖ ≤ ‖idOp‖ + ‖ω • T‖ := norm_add_le _ _
        _ = 1 + ‖T‖ := by rw [hid_norm, norm_smul, mem_unitCircle_iff.mp hω, one_mul]
    · have hnorm_at : ‖(idOp + ω • T) (ellOneTwoE0 𝕜)‖ = 1 + ‖T‖ := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, add_apply,
          ContinuousLinearMap.id_apply, smul_apply, PiLp.add_apply,
          PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        have h0 : (ellOneTwoE0 𝕜).ofLp 0 = 1 := by simp [ellOneTwoE0]
        have h1 : (ellOneTwoE0 𝕜).ofLp 1 = 0 := by simp [ellOneTwoE0]
        change ‖(ellOneTwoE0 𝕜).ofLp 0 + ω * (T (ellOneTwoE0 𝕜)).ofLp 0‖ +
            ‖(ellOneTwoE0 𝕜).ofLp 1 + ω * (T (ellOneTwoE0 𝕜)).ofLp 1‖ = 1 + ‖T‖
        rw [h0, h1, zero_add, hωval, norm_mul, mem_unitCircle_iff.mp hω, one_mul]
        have hre : ‖(1 : 𝕜) + (‖(T (ellOneTwoE0 𝕜)).ofLp 0‖ : 𝕜)‖ =
            1 + ‖(T (ellOneTwoE0 𝕜)).ofLp 0‖ := by
          have heq : (1 : 𝕜) + (‖(T (ellOneTwoE0 𝕜)).ofLp 0‖ : 𝕜) =
              ((1 + ‖(T (ellOneTwoE0 𝕜)).ofLp 0‖ : ℝ) : 𝕜) := by push_cast; rfl
          rw [heq, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        rw [hre, add_assoc, ← Fin.sum_univ_two (f := fun i ↦ ‖(T (ellOneTwoE0 𝕜)).ofLp i‖),
          ← PiLp.norm_eq_of_L1, hT_eq]
      calc 1 + ‖T‖ = ‖(idOp + ω • T) (ellOneTwoE0 𝕜)‖ := hnorm_at.symm
        _ ≤ ‖idOp + ω • T‖ * ‖ellOneTwoE0 𝕜‖ := (idOp + ω • T).le_opNorm _
        _ = ‖idOp + ω • T‖ := by simp
  · have hT_eq : ‖T‖ = ‖T (ellOneTwoE1 𝕜)‖ := by rw [← hmax_eq, max_eq_right h10]
    obtain ⟨ω, hω, hωval⟩ := exists_unitCircle_mul_eq_norm ((T (ellOneTwoE1 𝕜)).ofLp 1)
    refine ⟨ω, hω, le_antisymm ?_ ?_⟩
    · calc ‖idOp + ω • T‖ ≤ ‖idOp‖ + ‖ω • T‖ := norm_add_le _ _
        _ = 1 + ‖T‖ := by rw [hid_norm, norm_smul, mem_unitCircle_iff.mp hω, one_mul]
    · have hnorm_at : ‖(idOp + ω • T) (ellOneTwoE1 𝕜)‖ = 1 + ‖T‖ := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, add_apply,
          ContinuousLinearMap.id_apply, smul_apply, PiLp.add_apply,
          PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        have h0 : (ellOneTwoE1 𝕜).ofLp 0 = 0 := by simp [ellOneTwoE1]
        have h1 : (ellOneTwoE1 𝕜).ofLp 1 = 1 := by simp [ellOneTwoE1]
        change ‖(ellOneTwoE1 𝕜).ofLp 0 + ω * (T (ellOneTwoE1 𝕜)).ofLp 0‖ +
            ‖(ellOneTwoE1 𝕜).ofLp 1 + ω * (T (ellOneTwoE1 𝕜)).ofLp 1‖ = 1 + ‖T‖
        rw [h0, h1, zero_add, hωval, norm_mul, mem_unitCircle_iff.mp hω, one_mul]
        have hre : ‖(1 : 𝕜) + (‖(T (ellOneTwoE1 𝕜)).ofLp 1‖ : 𝕜)‖ =
            1 + ‖(T (ellOneTwoE1 𝕜)).ofLp 1‖ := by
          have heq : (1 : 𝕜) + (‖(T (ellOneTwoE1 𝕜)).ofLp 1‖ : 𝕜) =
              ((1 + ‖(T (ellOneTwoE1 𝕜)).ofLp 1‖ : ℝ) : 𝕜) := by push_cast; rfl
          rw [heq, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        rw [hre]
        have hsum : ‖(T (ellOneTwoE1 𝕜)).ofLp 0‖ + (1 + ‖(T (ellOneTwoE1 𝕜)).ofLp 1‖) =
            1 + (‖(T (ellOneTwoE1 𝕜)).ofLp 0‖ + ‖(T (ellOneTwoE1 𝕜)).ofLp 1‖) := by ring
        rw [hsum, ← Fin.sum_univ_two (f := fun i ↦ ‖(T (ellOneTwoE1 𝕜)).ofLp i‖),
          ← PiLp.norm_eq_of_L1, hT_eq]
      calc 1 + ‖T‖ = ‖(idOp + ω • T) (ellOneTwoE1 𝕜)‖ := hnorm_at.symm
        _ ≤ ‖idOp + ω • T‖ * ‖ellOneTwoE1 𝕜‖ := (idOp + ω • T).le_opNorm _
        _ = ‖idOp + ω • T‖ := by simp

/-- The identity operator on `ℓ_1^2` is a relative spear operator (and induces a genuine norm). -/
theorem isRelativeSpearOperator_id_ellOneTwo :
    IsRelativeSpearOperator (ContinuousLinearMap.id 𝕜 (PiLp 1 (fun _ : Fin 2 ↦ 𝕜))) :=
  (isSpearOperator_id_ellOneTwo 𝕜).isRelativeSpearOperator

/-- For every operator `T` on `ℓ_1^2`, the numerical radius relative to `id` equals `‖T‖`. -/
theorem relNumericalRadius_id_ellOneTwo
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) :
    relNumericalRadius (ContinuousLinearMap.id 𝕜 _) T = ‖T‖ :=
  (isSpearOperator_id_ellOneTwo 𝕜).relNumericalRadius_eq_opNorm T

end EllOneTwoExample

/-! ### Preservation under surjective isometries and isometric isomorphisms -/

section IsometryPreservation

variable {𝕜 X Y Z Z' X' Y' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z']
  [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
  [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']

private lemma norm_comp_of_isometry {U : Y →L[𝕜] Z} (hU : Isometry U) (y : Y) :
    ‖U y‖ = ‖y‖ := by
  simpa [dist_zero_right] using hU.dist_eq y 0

/-- Postcomposing a continuous linear map `G` with a linear isometry `U` preserves its
operator norm. -/
theorem opNorm_comp_left_of_isometry {G : X →L[𝕜] Y} {U : Y →L[𝕜] Z} (hU : Isometry U) :
    ‖U.comp G‖ = ‖G‖ := by
  refine le_antisymm ?_ ?_
  · refine (U.comp G).opNorm_le_bound (norm_nonneg G) fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, norm_comp_of_isometry hU]
    exact G.le_opNorm x
  · refine G.opNorm_le_bound (norm_nonneg (U.comp G)) fun x ↦ ?_
    rw [← norm_comp_of_isometry hU]
    exact (U.comp G).le_opNorm x

/-- Left-composing `G` with a linear isometry `U` leaves `‖T‖_G` unchanged. -/
theorem gNorm_comp_left_of_isometry {G : X →L[𝕜] Y} {U : Y →L[𝕜] Z} (hU : Isometry U)
    (T : X →L[𝕜] Z') :
    gNorm (U.comp G) T = gNorm G T := by
  simp only [gNorm_def, ContinuousLinearMap.comp_apply, norm_comp_of_isometry hU]

/-- Left-composing both `G` and `M` with a linear isometry `U` preserves `‖M‖_G`. -/
theorem gNorm_comp_comp_of_isometry {G : X →L[𝕜] Y} {U : Y →L[𝕜] Z} (hU : Isometry U)
    (M : X →L[𝕜] Y) :
    gNorm (U.comp G) (U.comp M) = gNorm G M := by
  simp only [gNorm_def, ContinuousLinearMap.comp_apply, norm_comp_of_isometry hU]

/-- Relative spear operators are preserved under postcomposition by a surjective linear
isometry. -/
theorem IsRelativeSpearOperator.comp_left_of_isometry_surjective
    {G : X →L[𝕜] Y} (hG : IsRelativeSpearOperator G)
    {U : Y →L[𝕜] Z} (hU_iso : Isometry U) (hU_surj : Function.Surjective U) :
    IsRelativeSpearOperator (U.comp G) := by
  let Uli : Y →ₗᵢ[𝕜] Z := ⟨U.toLinearMap, fun y ↦ norm_comp_of_isometry hU_iso y⟩
  let Ue : Y ≃ₗᵢ[𝕜] Z := LinearIsometryEquiv.ofSurjective Uli hU_surj
  have hUG_norm : ‖U.comp G‖ = 1 := (opNorm_comp_left_of_isometry hU_iso).trans hG.1
  rw [isRelativeSpearOperator_iff_forall_exists_gNorm_add_eq hUG_norm]
  intro T
  let M : X →L[𝕜] Y := Ue.symm.toLinearIsometry.toContinuousLinearMap.comp T
  have hUM : U.comp M = T := by
    ext x
    change U (Ue.symm (T x)) = T x
    have hUe (y : Y) : U y = Ue y := rfl
    rw [hUe, Ue.apply_symm_apply]
  obtain ⟨ω, hω, hEq⟩ :=
    (isRelativeSpearOperator_iff_forall_exists_gNorm_add_eq hG.1).mp hG M
  refine ⟨ω, hω, ?_⟩
  have hcomp_add : U.comp G + ω • T = U.comp (G + ω • M) := by
    ext x
    simp [← hUM]
  rw [hcomp_add, gNorm_comp_comp_of_isometry hU_iso, hEq, ← hUM,
    gNorm_comp_comp_of_isometry hU_iso]

/-- Relative spear operators are preserved under postcomposition by a `LinearIsometryEquiv`. -/
theorem IsRelativeSpearOperator.comp_linearIsometryEquiv
    {G : X →L[𝕜] Y} (hG : IsRelativeSpearOperator G) (U : Y ≃ₗᵢ[𝕜] Z) :
    IsRelativeSpearOperator (U.toLinearIsometry.toContinuousLinearMap.comp G) :=
  hG.comp_left_of_isometry_surjective U.isometry U.surjective

/-- Conjugating `G` and `T` by isometric isomorphisms preserves `‖T‖_G`. -/
theorem gNorm_congr_linearIsometryEquiv
    (U₁ : X ≃ₗᵢ[𝕜] X') (U₂ : Y ≃ₗᵢ[𝕜] Y') (G T : X →L[𝕜] Y) :
    gNorm (U₂.toLinearIsometry.toContinuousLinearMap.comp
        (G.comp U₁.symm.toLinearIsometry.toContinuousLinearMap))
      (U₂.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)) = gNorm G T := by
  let G' := U₂.toLinearIsometry.toContinuousLinearMap.comp
    (G.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)
  let T' := U₂.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)
  change gNorm G' T' = gNorm G T
  have hslice (δ : ℝ) :
      {‖T' x'‖ | (x' : X') (_ : ‖x'‖ = 1) (_ : 1 - δ < ‖G' x'‖)} =
        {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)} := by
    ext r
    constructor
    · rintro ⟨x', hx', hG'x', rfl⟩
      refine ⟨U₁.symm x', ?_, ?_, ?_⟩
      · simpa using hx'
      · simpa [G'] using hG'x'
      · simp [T']
    · rintro ⟨x, hx, hGx, rfl⟩
      refine ⟨U₁ x, ?_, ?_, ?_⟩
      · simpa using hx
      · simpa [G'] using hGx
      · simp [T']
  simp only [gNorm_def, hslice]

private lemma strongDual_precomp_norm {U : Y ≃ₗᵢ[𝕜] Y'} (y' : StrongDual 𝕜 Y) :
    ‖y'.comp U.symm.toLinearIsometry.toContinuousLinearMap‖ = ‖y'‖ := by
  let y'' := y'.comp U.symm.toLinearIsometry.toContinuousLinearMap
  refine le_antisymm ?_ ?_
  · refine y''.opNorm_le_bound (norm_nonneg y') fun z ↦ ?_
    simpa [y''] using y'.le_opNorm (U.symm z)
  · refine y'.opNorm_le_bound (norm_nonneg y'') fun y ↦ ?_
    have hy : y = U.symm (U y) := (U.symm_apply_apply y).symm
    calc ‖y' y‖ = ‖y'' (U y)‖ := by simp [y'']
      _ ≤ ‖y''‖ * ‖U y‖ := y''.le_opNorm _
      _ = ‖y''‖ * ‖y‖ := by simp

private lemma strongDual_precomp_norm' {U : Y ≃ₗᵢ[𝕜] Y'} (y'' : StrongDual 𝕜 Y') :
    ‖y''.comp U.toLinearIsometry.toContinuousLinearMap‖ = ‖y''‖ := by
  simpa using strongDual_precomp_norm (U := U.symm) y''

/-- Conjugating `G` and `T` by isometric isomorphisms preserves `V_G(T)`. -/
theorem relNumericalRange_congr_linearIsometryEquiv
    (U₁ : X ≃ₗᵢ[𝕜] X') (U₂ : Y ≃ₗᵢ[𝕜] Y') (G T : X →L[𝕜] Y) :
    relNumericalRange
      (U₂.toLinearIsometry.toContinuousLinearMap.comp
        (G.comp U₁.symm.toLinearIsometry.toContinuousLinearMap))
      (U₂.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)) =
      relNumericalRange G T := by
  let G' := U₂.toLinearIsometry.toContinuousLinearMap.comp
    (G.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)
  let T' := U₂.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)
  change relNumericalRange G' T' = relNumericalRange G T
  have happrox (δ : ℝ) :
      {z : 𝕜 | ∃ (x' : X') (y'' : StrongDual 𝕜 Y'),
        ‖x'‖ = 1 ∧ ‖y''‖ = 1 ∧ 1 - δ < RCLike.re (y'' (G' x')) ∧ y'' (T' x') = z} =
      {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
        ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < RCLike.re (y' (G x)) ∧ y' (T x) = z} := by
    ext z
    constructor
    · rintro ⟨x', y'', hx', hy'', hre, rfl⟩
      refine ⟨U₁.symm x', y''.comp U₂.toLinearIsometry.toContinuousLinearMap, ?_, ?_, ?_, ?_⟩
      · simpa using hx'
      · simpa [strongDual_precomp_norm'] using hy''
      · simpa [G'] using hre
      · simp [T']
    · rintro ⟨x, y', hx, hy', hre, rfl⟩
      refine ⟨U₁ x, y'.comp U₂.symm.toLinearIsometry.toContinuousLinearMap, ?_, ?_, ?_, ?_⟩
      · simpa using hx
      · simpa [strongDual_precomp_norm] using hy'
      · simpa [G'] using hre
      · simp [T']
  simp only [relNumericalRange_def, happrox]

/-- Conjugating `G` and `T` by isometric isomorphisms preserves `ν_G(T)`. -/
theorem relNumericalRadius_congr_linearIsometryEquiv
    (U₁ : X ≃ₗᵢ[𝕜] X') (U₂ : Y ≃ₗᵢ[𝕜] Y') (G T : X →L[𝕜] Y) :
    relNumericalRadius
      (U₂.toLinearIsometry.toContinuousLinearMap.comp
        (G.comp U₁.symm.toLinearIsometry.toContinuousLinearMap))
      (U₂.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)) =
      relNumericalRadius G T := by
  simp only [relNumericalRadius_def, relNumericalRange_congr_linearIsometryEquiv]

/-- The second relative numerical index `n_G^(2)` is invariant under isometric isomorphisms. -/
theorem relNumericalIndexTwo_congr_linearIsometryEquiv
    (U₁ : X ≃ₗᵢ[𝕜] X') (U₂ : Y ≃ₗᵢ[𝕜] Y') (G : X →L[𝕜] Y) :
    relNumericalIndexTwo
      (U₂.toLinearIsometry.toContinuousLinearMap.comp
        (G.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)) =
      relNumericalIndexTwo G := by
  let G' := U₂.toLinearIsometry.toContinuousLinearMap.comp
    (G.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)
  change relNumericalIndexTwo G' = relNumericalIndexTwo G
  let conj : (X →L[𝕜] Y) → (X' →L[𝕜] Y') := fun T ↦
    U₂.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp U₁.symm.toLinearIsometry.toContinuousLinearMap)
  let unconj : (X' →L[𝕜] Y') → (X →L[𝕜] Y) := fun T' ↦
    U₂.symm.toLinearIsometry.toContinuousLinearMap.comp
      (T'.comp U₁.toLinearIsometry.toContinuousLinearMap)
  have hright (T' : X' →L[𝕜] Y') : conj (unconj T') = T' := by
    ext x'; simp [conj, unconj]
  have himg :
      ((fun T' : X' →L[𝕜] Y' ↦ relNumericalRadius G' T') '' {T' | gNorm G' T' = 1}) =
        ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T | gNorm G T = 1}) := by
    ext r
    constructor
    · rintro ⟨T', (hT' : gNorm G' T' = 1), rfl⟩
      refine ⟨unconj T', ?_, ?_⟩
      · change gNorm G (unconj T') = 1
        rw [← gNorm_congr_linearIsometryEquiv U₁ U₂ G (unconj T')]
        change gNorm G' (conj (unconj T')) = 1
        rwa [hright]
      · dsimp only
        rw [← relNumericalRadius_congr_linearIsometryEquiv U₁ U₂ G (unconj T')]
        change relNumericalRadius G' (conj (unconj T')) = relNumericalRadius G' T'
        rw [hright]
    · rintro ⟨T, (hT : gNorm G T = 1), rfl⟩
      refine ⟨conj T, ?_, ?_⟩
      · change gNorm G' (conj T) = 1
        rwa [gNorm_congr_linearIsometryEquiv U₁ U₂ G T]
      · exact relNumericalRadius_congr_linearIsometryEquiv U₁ U₂ G T
  rw [relNumericalIndexTwo_def, relNumericalIndexTwo_def, himg]

/-- Variant of `relNumericalIndexTwo_congr_linearIsometryEquiv` for unbundled surjective
isometries `U₁ : X →L[𝕜] X'` and `U₂ : Y →L[𝕜] Y'` satisfying `G' ∘ U₁ = U₂ ∘ G`. -/
theorem relNumericalIndexTwo_congr_of_isometry_surjective
    {U₁ : X →L[𝕜] X'} (hU₁_iso : Isometry U₁) (hU₁_surj : Function.Surjective U₁)
    {U₂ : Y →L[𝕜] Y'} (hU₂_iso : Isometry U₂) (hU₂_surj : Function.Surjective U₂)
    (G : X →L[𝕜] Y) (G' : X' →L[𝕜] Y') (hGG' : G'.comp U₁ = U₂.comp G) :
    relNumericalIndexTwo G' = relNumericalIndexTwo G := by
  let U₁li : X →ₗᵢ[𝕜] X' := ⟨U₁.toLinearMap, fun x ↦ norm_comp_of_isometry hU₁_iso x⟩
  let U₂li : Y →ₗᵢ[𝕜] Y' := ⟨U₂.toLinearMap, fun y ↦ norm_comp_of_isometry hU₂_iso y⟩
  let U₁e : X ≃ₗᵢ[𝕜] X' := LinearIsometryEquiv.ofSurjective U₁li hU₁_surj
  let U₂e : Y ≃ₗᵢ[𝕜] Y' := LinearIsometryEquiv.ofSurjective U₂li hU₂_surj
  have hEq : G' = U₂e.toLinearIsometry.toContinuousLinearMap.comp
      (G.comp U₁e.symm.toLinearIsometry.toContinuousLinearMap) := by
    ext x'
    have h1 : U₁ (U₁e.symm x') = x' := U₁e.apply_symm_apply x'
    calc G' x' = G' (U₁ (U₁e.symm x')) := by rw [h1]
      _ = U₂ (G (U₁e.symm x')) := by
          simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hGG' (U₁e.symm x')
      _ = U₂e (G (U₁e.symm x')) := rfl
  rw [hEq]
  exact relNumericalIndexTwo_congr_linearIsometryEquiv U₁e U₂e G

end IsometryPreservation

/-! ### Inequalities among relative numerical indices -/

section IndexInequalities

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Multiplicative lower bound `n_G^(1)(X, Y) * n_G^(2)(X, Y) ≤ n_G(X, Y)` for `‖G‖ = 1`. -/
theorem relNumericalIndexOne_mul_relNumericalIndexTwo_le
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    relNumericalIndexOne G * relNumericalIndexTwo G ≤ relNumericalIndex G := by
  refine (isGreatest_relNumericalIndex hG).2 ?_
  refine ⟨mul_nonneg (relNumericalIndexOne_nonneg G) (relNumericalIndexTwo_nonneg G), fun T ↦ ?_⟩
  have h1 := (isGreatest_relNumericalIndexOne hG).1.2 T
  have h2 := (isGreatest_relNumericalIndexTwo hG).1.2 T
  calc (relNumericalIndexOne G * relNumericalIndexTwo G) * ‖T‖ =
        relNumericalIndexTwo G * (relNumericalIndexOne G * ‖T‖) := by ring
    _ ≤ relNumericalIndexTwo G * gNorm G T :=
        mul_le_mul_of_nonneg_left h1 (relNumericalIndexTwo_nonneg G)
    _ ≤ relNumericalRadius G T := h2

/-- When `n_G^(2)(X, Y) = 1`, the indices `n_G^(1)(X, Y)` and `n_G(X, Y)` coincide. -/
theorem relNumericalIndexOne_eq_relNumericalIndex_of_relNumericalIndexTwo_eq_one
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (h2 : relNumericalIndexTwo G = 1) :
    relNumericalIndexOne G = relNumericalIndex G := by
  refine le_antisymm ?_ (relNumericalIndex_le_relNumericalIndexOne hG)
  simpa [h2, mul_one] using relNumericalIndexOne_mul_relNumericalIndexTwo_le hG

end IndexInequalities

/-! ### $G$-norm comparison theorem -/

section GNormComparison

variable {𝕜 X Y Z W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- General comparison criterion: if `‖G₁ x‖ ≥ t` implies `‖G₂ x‖ ≥ φ(t)` on `S_X` for
`t ∈ (0, 1)` with `φ(t) → 1` as `t → 1⁻`, then `‖T‖_{G₁} ≤ ‖T‖_{G₂}`. -/
theorem gNorm_le_of_phi_tendsto {G₁ : X →L[𝕜] Y} {G₂ : X →L[𝕜] Z}
    (hG₁ : ‖G₁‖ = 1) (hG₂ : ‖G₂‖ = 1) {φ : ℝ → ℝ}
    (hφ_lim : Tendsto φ (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1))
    (hφ_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X, ‖x‖ = 1 → t ≤ ‖G₁ x‖ → φ t ≤ ‖G₂ x‖)
    (T : X →L[𝕜] W) :
    gNorm G₁ T ≤ gNorm G₂ T := by
  obtain ⟨x, hx, hG₁_tend, hT_tend⟩ := exists_seq_norm_gNorm hG₁ T
  have hG₂_tend : Tendsto (fun n ↦ ‖G₂ (x n)‖) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem : Set.Ioo (1 - ε) (1 + ε) ∈ 𝓝 (1 : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hφ_lim hmem)
    let t₀ : ℝ := max (1 / 2 : ℝ) (1 - δ / 2)
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht₀_lt : t₀ < 1 := max_lt (by norm_num) (by linarith)
    have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht₀_pos, ht₀_lt⟩
    have ht₀_ball : t₀ ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have : 1 - δ / 2 ≤ t₀ := le_max_right _ _
      linarith
    have hφt₀ : 1 - ε < φ t₀ := (hδ_sub ⟨ht₀_ball, ht₀_mem⟩).1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hG₁_tend (1 - t₀) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist1 : |‖G₁ (x n)‖ - 1| < 1 - t₀ := by simpa [Real.dist_eq] using hN n hn
    have ht₀_le : t₀ ≤ ‖G₁ (x n)‖ := by linarith [(abs_lt.mp hdist1).1]
    have hG₂_lb : 1 - ε < ‖G₂ (x n)‖ := lt_of_lt_of_le hφt₀ (hφ_le t₀ ht₀_mem (x n) (hx n) ht₀_le)
    have hG₂_ub : ‖G₂ (x n)‖ ≤ 1 :=
      (G₂.le_opNorm (x n)).trans_eq (by rw [hG₂, hx n, mul_one])
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hmem : gNorm G₁ T ∈ gNormSet G₂ T := by
    rw [gNormSet_eq_seqLimits hG₂ T]
    exact ⟨x, hx, hG₂_tend, hT_tend⟩
  exact (isGreatest_gNormSet hG₂ T).2 hmem

/-- Specialization of `gNorm_le_of_phi_tendsto` to `φ : (0, 1] → (0, 1]` and `G₁, G₂, T ∈ L(X)`. -/
theorem gNorm_le_of_comparison_fun {G₁ G₂ : X →L[𝕜] X}
    (hG₁ : ‖G₁‖ = 1) (hG₂ : ‖G₂‖ = 1)
    (φ : Set.Ioc (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1)
    (hφ_lim : Tendsto (fun t : Set.Ioc (0 : ℝ) 1 ↦ (φ t : ℝ))
      (𝓝[≠] ⟨1, zero_lt_one, le_rfl⟩) (𝓝 1))
    (hφ_le : ∀ t : Set.Ioc (0 : ℝ) 1, ∀ x : X, ‖x‖ = 1 → (t : ℝ) ≤ ‖G₁ x‖ →
      (φ t : ℝ) ≤ ‖G₂ x‖)
    (T : X →L[𝕜] X) :
    gNorm G₁ T ≤ gNorm G₂ T := by
  let ψ : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ioc (0 : ℝ) 1 then (φ ⟨t, ht⟩ : ℝ) else 1
  have hψ_val {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : ψ t = (φ ⟨t, ht⟩ : ℝ) := by
    change (if h : t ∈ Set.Ioc (0 : ℝ) 1 then (φ ⟨t, h⟩ : ℝ) else 1) = (φ ⟨t, ht⟩ : ℝ)
    split_ifs
    rfl
  have hψ_lim : Tendsto ψ (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ_lim ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have ht_ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hne : (⟨t, ht_ioc⟩ : Set.Ioc (0 : ℝ) 1) ≠ ⟨1, zero_lt_one, le_rfl⟩ := by
      intro heq
      exact ht.2.ne (congrArg Subtype.val heq)
    rw [hψ_val ht_ioc]
    exact hδ_lim hne (by simpa [Subtype.dist_eq] using hdist)
  exact gNorm_le_of_phi_tendsto hG₁ hG₂ hψ_lim
    (fun t ht x hx hG₁x ↦ (hψ_val ⟨ht.1, ht.2.le⟩).symm ▸ hφ_le ⟨t, ⟨ht.1, ht.2.le⟩⟩ x hx hG₁x) T

end GNormComparison

/-- Concrete non-vacuity witness for `gNorm_le_of_comparison_fun` on `ℓ_1^2`: taking
`G₁(x_0, x_1) = (x_0, 0)`, `G₂ = id`, and `φ(t) = t` for `t < 1` with `φ(1) = 1/2 ≠ 1`
satisfies all hypotheses of `gNorm_le_of_comparison_fun` with `G₁ ≠ G₂` and `φ(1) ≠ 1`. -/
theorem witness_gNorm_le_of_comparison_fun (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (G₁ G₂ : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜))
      (φ : Set.Ioc (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1),
      G₁ ≠ G₂ ∧ ‖G₁‖ = 1 ∧ ‖G₂‖ = 1 ∧ (φ ⟨1, zero_lt_one, le_rfl⟩ : ℝ) ≠ 1 ∧
        Tendsto (fun t : Set.Ioc (0 : ℝ) 1 ↦ (φ t : ℝ))
          (𝓝[≠] ⟨1, zero_lt_one, le_rfl⟩) (𝓝 1) ∧
        (∀ t : Set.Ioc (0 : ℝ) 1, ∀ x : PiLp 1 (fun _ : Fin 2 ↦ 𝕜), ‖x‖ = 1 →
          (t : ℝ) ≤ ‖G₁ x‖ → (φ t : ℝ) ≤ ‖G₂ x‖) ∧
        ∀ T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜),
          gNorm G₁ T ≤ gNorm G₂ T := by
  let G₁ : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜) := exampleProjG 𝕜
  let G₂ : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin 2 ↦ 𝕜) :=
    ContinuousLinearMap.id 𝕜 (PiLp 1 (fun _ : Fin 2 ↦ 𝕜))
  let φ : Set.Ioc (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1 :=
    fun t ↦ if t.1 < 1 then t else ⟨1 / 2, by norm_num, by norm_num⟩
  have hG₁ : ‖G₁‖ = 1 := norm_exampleProjG 𝕜
  have hG₂ : ‖G₂‖ = 1 := ContinuousLinearMap.norm_id
  have hφ_lim : Tendsto (fun t : Set.Ioc (0 : ℝ) 1 ↦ (φ t : ℝ))
      (𝓝[≠] ⟨1, zero_lt_one, le_rfl⟩) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε, hε, fun t ht hdist ↦ ?_⟩
    have ht_lt : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht (Subtype.ext h))
    have hφt : (φ t : ℝ) = t.1 := by
      change ((if t.1 < 1 then t else ⟨1 / 2, by norm_num, by norm_num⟩ : Set.Ioc (0 : ℝ) 1) : ℝ) =
        t.1
      simp [ht_lt]
    rw [hφt]
    simpa [Subtype.dist_eq] using hdist
  have hφ_le : ∀ t : Set.Ioc (0 : ℝ) 1, ∀ x : PiLp 1 (fun _ : Fin 2 ↦ 𝕜), ‖x‖ = 1 →
      (t : ℝ) ≤ ‖G₁ x‖ → (φ t : ℝ) ≤ ‖G₂ x‖ := by
    intro t x hx _
    have hG₂x : ‖G₂ x‖ = 1 := by simp [G₂, hx]
    rw [hG₂x]
    exact (φ t).2.2
  refine ⟨G₁, G₂, φ, ?_, hG₁, hG₂, ?_, hφ_lim, hφ_le,
    gNorm_le_of_comparison_fun hG₁ hG₂ φ hφ_lim hφ_le⟩
  · intro hEq
    have h0 : (G₁ (ellOneTwoE1 𝕜)).ofLp 1 = (G₂ (ellOneTwoE1 𝕜)).ofLp 1 :=
      congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) ↦ v.ofLp 1)
        (DFunLike.congr_fun hEq (ellOneTwoE1 𝕜))
    have h1 : (G₁ (ellOneTwoE1 𝕜)).ofLp 1 = 0 := by simp [G₁, ellOneTwoE1]
    have h2 : (G₂ (ellOneTwoE1 𝕜)).ofLp 1 = 1 := by simp [G₂, ellOneTwoE1]
    rw [h1, h2] at h0
    exact zero_ne_one h0
  · change ((if (1 : ℝ) < 1 then (⟨1, zero_lt_one, le_rfl⟩ : Set.Ioc (0 : ℝ) 1)
      else ⟨1 / 2, by norm_num, by norm_num⟩ : Set.Ioc (0 : ℝ) 1) : ℝ) ≠ 1
    norm_num

end Papers.arxiv_2603_20796
