module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Topological
   shadowing for linear operators", arXiv:2608.12862 (v1), https://arxiv.org/abs/2608.12862v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.TopologicalShadowing
public import Papers.arxiv_2608_12862.HyperbolicShadowing

import PaperLib.Dynamics.LinearDynamics.Expansivity.Obstructions
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniformly Expansive Linear Operators with Topological Shadowing

This module formalizes Lemma 8 and Theorem B of Y. Yang and
C. A. Morales, *"Topological shadowing for linear operators"* (`arXiv:2608.12862v1`):

1. **Hyperbolicity from uniform expansivity and topological shadowing
   (`isHyperbolicCLM_of_isUniformlyExpansiveCLM`)**:
   if `L : X ≃L[ℂ] X` on a complex Banach space is uniformly expansive
   (`Dynamics.IsUniformlyExpansiveCLM L`) and has the topological shadowing property, then `L` is
   hyperbolic (`Dynamics.IsHyperbolicCLM L`).
2. **Spectral dichotomy for uniformly expansive operators
   (`spectrum_subset_ball_or_compl_closedBall_of_isUniformlyExpansiveCLM`)**:
   every uniformly expansive continuous linear automorphism `L : X ≃L[ℂ] X` on a complex Banach
   space with the topological shadowing property has complex spectrum contained either in
   `Metric.ball 0 1` or in `(Metric.closedBall 0 1)ᶜ`.

## Main declarations

- `Papers.arxiv_2608_12862.isHyperbolicCLM_of_isUniformlyExpansiveCLM`: uniform expansivity plus
  topological shadowing implies hyperbolicity on complex Banach spaces (Lemma 8).
- `Papers.arxiv_2608_12862.spectrum_subset_ball_or_compl_closedBall_of_isUniformlyExpansiveCLM`:
  spectral dichotomy for uniformly expansive linear operators with topological shadowing
  (Theorem B).

## Source correspondence

Corresponds to Section 2 of
`topological_shadowing_for_linear_operators_arxiv1.tex`
(`arXiv:2608.12862v1`):
- `\label{putin}` (Lemma 8, lines 519–599):
  `Papers.arxiv_2608_12862.isHyperbolicCLM_of_isUniformlyExpansiveCLM`.
- `\label{c-1}` (Theorem B, lines 601–605):
  `Papers.arxiv_2608_12862.spectrum_subset_ball_or_compl_closedBall_of_isUniformlyExpansiveCLM`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12862

open Complex Dynamics Filter Function Metric Set Topology
open scoped NNReal Real Topology

section UniformlyExpansiveSection

private lemma cle_one_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (x : X) : (1 : X ≃L[𝕜] X) x = x :=
  rfl

private lemma cle_mul_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L₁ L₂ : X ≃L[𝕜] X) (x : X) : (L₁ * L₂) x = L₁ (L₂ x) :=
  rfl

private lemma cle_pow_toCLM {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℕ) :
    ((L ^ n : X ≃L[𝕜] X) : X →L[𝕜] X) = (L : X →L[𝕜] X) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    ext x
    change L ((L ^ k) x) = ((L : X →L[𝕜] X) * ((L : X →L[𝕜] X) ^ k)) x
    rw [mul_apply_eq_comp, ← ih]
    rfl

private lemma cle_zpow_symm_natCast {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℕ) :
    (L ^ (- (n : ℤ))) = (L.symm ^ n) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  rfl

private lemma zpow_symm_eq_neg {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℤ) :
    L.symm ^ n = L ^ (-n) := by
  have hinv : L.symm = L⁻¹ := rfl
  rw [hinv, inv_zpow, ← zpow_neg]

private lemma coe_toEquiv_zpow_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℤ) (x : X) :
    (L.toEquiv ^ n) x = (L ^ n) x := by
  let φ : (X ≃L[𝕜] X) →* (X ≃ X) :=
    { toFun := fun Q ↦ Q.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact DFunLike.congr_fun (map_zpow φ L n).symm x

private lemma isUnit_sub_of_norm_pow_le {A : Type*} [NormedRing A] [CompleteSpace A]
    (B : A) {C lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpow : ∀ n : ℕ, ‖B ^ n‖ ≤ C * lam ^ n) :
    IsUnit (1 - B) := by
  have hnorm_sum : Summable fun n : ℕ ↦ ‖B ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow
      ((summable_geometric_of_lt_one hlam0 hlam1).mul_left C)
  have hsum : Summable fun n : ℕ ↦ B ^ n := hnorm_sum.of_norm
  let S : A := ∑' n : ℕ, B ^ n
  have hBS : B * S = ∑' n : ℕ, B ^ (n + 1) := by
    simpa only [pow_succ'] using (hsum.tsum_mul_left B).symm
  have hSB : S * B = ∑' n : ℕ, B ^ (n + 1) := by
    simpa only [pow_succ] using (hsum.tsum_mul_right B).symm
  have hS_eq : S = 1 + ∑' n : ℕ, B ^ (n + 1) := by
    simpa only [pow_zero] using hsum.tsum_eq_zero_add
  refine ⟨⟨1 - B, S, ?_, ?_⟩, rfl⟩
  · calc (1 - B) * S = S - B * S := by rw [sub_mul, one_mul]
      _ = (1 + ∑' n : ℕ, B ^ (n + 1)) - ∑' n : ℕ, B ^ (n + 1) := by rw [← hS_eq, ← hBS]
      _ = 1 := add_sub_cancel_right _ _
  · calc S * (1 - B) = S - S * B := by rw [mul_sub, mul_one]
      _ = (1 + ∑' n : ℕ, B ^ (n + 1)) - ∑' n : ℕ, B ^ (n + 1) := by rw [← hS_eq, ← hSB]
      _ = 1 := add_sub_cancel_right _ _

private def forwardBoundedSubmodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X ≃L[ℂ] X) : Submodule ℂ X where
  carrier := {x : X | Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) x)}
  zero_mem' := by
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) 0)
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp
  add_mem' := fun {x y} hx hy ↦ by
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) (x + y))
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) x) at hx
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) y) at hy
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)] at hx hy ⊢
    obtain ⟨Cx, hCx⟩ := hx
    obtain ⟨Cy, hCy⟩ := hy
    refine ⟨Cx + Cy, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only
    rw [map_add]
    have hx' : ‖(L ^ n) x‖ ≤ Cx := by simpa using hCx ⟨n, rfl⟩
    have hy' : ‖(L ^ n) y‖ ≤ Cy := by simpa using hCy ⟨n, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add hx' hy')
  smul_mem' := fun a {x} hx ↦ by
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) (a • x))
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) x) at hx
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)] at hx ⊢
    obtain ⟨Cx, hCx⟩ := hx
    refine ⟨‖a‖ * Cx, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only
    rw [map_smul, norm_smul]
    have hx' : ‖(L ^ n) x‖ ≤ Cx := by simpa using hCx ⟨n, rfl⟩
    exact mul_le_mul_of_nonneg_left hx' (norm_nonneg a)

private lemma exists_closed_submodule_splitting_of_isUniformlyExpansiveCLM {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {L : X ≃L[ℂ] X} (hue : IsUniformlyExpansiveCLM L)
    (hs : HasTopologicalShadowing L.toEquiv) :
    ∃ (E F : Submodule ℂ X) (C lam : ℝ),
      IsClosed (E : Set X) ∧ IsClosed (F : Set X) ∧
      (∀ x ∈ E, L x ∈ E) ∧ (∀ x ∈ E, L.symm x ∈ E) ∧
      (∀ x ∈ F, L x ∈ F) ∧ (∀ x ∈ F, L.symm x ∈ F) ∧
      1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
      (∀ x ∈ E, ∀ n : ℕ, ‖(L ^ n) x‖ ≤ C * lam ^ n * ‖x‖) ∧
      (∀ x ∈ F, ∀ n : ℕ, ‖(L.symm ^ n) x‖ ≤ C * lam ^ n * ‖x‖) ∧
      Disjoint E F ∧ E ⊔ F = ⊤ := by
  obtain ⟨c, r, hc_pos, hr_gt1, hgrowth⟩ := hue.exists_exp_orbit_growth
  let E : Submodule ℂ X := forwardBoundedSubmodule L
  let F : Submodule ℂ X := forwardBoundedSubmodule L.symm
  let C : ℝ := max c⁻¹ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  let lam : ℝ := r⁻¹
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hlam_pos : 0 < lam := inv_pos.mpr hr_pos
  have hlam_lt : lam < 1 := inv_lt_one_of_one_lt₀ hr_gt1
  have hE_decay : ∀ x ∈ E, ∀ k : ℕ, ‖(L ^ k) x‖ ≤ C * lam ^ k * ‖x‖ := by
    intro x hx k
    by_cases hzk : (L ^ k) x = 0
    · rw [hzk, norm_zero]
      positivity
    · have hzk_pos : 0 < ‖(L ^ k) x‖ := norm_pos_iff.mpr hzk
      rcases hgrowth ((L ^ k) x) with hfwd | hbwd
      · exfalso
        change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) x) at hx
        obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (0 : X) |>.mp hx
        have htend : Tendsto (fun n : ℕ ↦ c * r ^ n * ‖(L ^ k) x‖) atTop atTop :=
          ((tendsto_pow_atTop_atTop_of_one_lt hr_gt1).const_mul_atTop hc_pos).atTop_mul_const
            hzk_pos
        obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop M).exists
        have hle1 : c * r ^ n * ‖(L ^ k) x‖ ≤ ‖(L ^ n) ((L ^ k) x)‖ := hfwd n
        have hle2 : ‖(L ^ n) ((L ^ k) x)‖ ≤ M := by
          rw [← cle_mul_apply, ← pow_add]
          simpa using hM ⟨n + k, rfl⟩
        linarith
      · have hle : c * r ^ k * ‖(L ^ k) x‖ ≤ ‖(L.symm ^ k) ((L ^ k) x)‖ := hbwd k
        have hinv : (L.symm ^ k) ((L ^ k) x) = x := by
          change (L.symm ^ (k : ℤ)) ((L ^ (k : ℤ)) x) = x
          rw [zpow_symm_eq_neg, ← cle_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            cle_one_apply]
        rw [hinv] at hle
        have hcr_pos : 0 < c * r ^ k := mul_pos hc_pos (pow_pos hr_pos k)
        have hinv_le : ‖(L ^ k) x‖ ≤ (c * r ^ k)⁻¹ * ‖x‖ :=
          (le_inv_mul_iff₀ hcr_pos).mpr (by simpa [mul_assoc] using hle)
        calc ‖(L ^ k) x‖ ≤ (c * r ^ k)⁻¹ * ‖x‖ := hinv_le
          _ = c⁻¹ * lam ^ k * ‖x‖ := by
              rw [mul_inv, ← inv_pow]
          _ ≤ C * lam ^ k * ‖x‖ := by
              gcongr
              exact le_max_left _ _
  have hF_decay : ∀ x ∈ F, ∀ k : ℕ, ‖(L.symm ^ k) x‖ ≤ C * lam ^ k * ‖x‖ := by
    intro x hx k
    by_cases hzk : (L.symm ^ k) x = 0
    · rw [hzk, norm_zero]
      positivity
    · have hzk_pos : 0 < ‖(L.symm ^ k) x‖ := norm_pos_iff.mpr hzk
      rcases hgrowth ((L.symm ^ k) x) with hfwd | hbwd
      · have hle : c * r ^ k * ‖(L.symm ^ k) x‖ ≤ ‖(L ^ k) ((L.symm ^ k) x)‖ := hfwd k
        have hinv : (L ^ k) ((L.symm ^ k) x) = x := by
          change (L ^ (k : ℤ)) ((L.symm ^ (k : ℤ)) x) = x
          rw [zpow_symm_eq_neg, ← cle_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
            cle_one_apply]
        rw [hinv] at hle
        have hcr_pos : 0 < c * r ^ k := mul_pos hc_pos (pow_pos hr_pos k)
        have hinv_le : ‖(L.symm ^ k) x‖ ≤ (c * r ^ k)⁻¹ * ‖x‖ :=
          (le_inv_mul_iff₀ hcr_pos).mpr (by simpa [mul_assoc] using hle)
        calc ‖(L.symm ^ k) x‖ ≤ (c * r ^ k)⁻¹ * ‖x‖ := hinv_le
          _ = c⁻¹ * lam ^ k * ‖x‖ := by
              rw [mul_inv, ← inv_pow]
          _ ≤ C * lam ^ k * ‖x‖ := by
              gcongr
              exact le_max_left _ _
      · exfalso
        change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L.symm ^ n) x) at hx
        obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (0 : X) |>.mp hx
        have htend : Tendsto (fun n : ℕ ↦ c * r ^ n * ‖(L.symm ^ k) x‖) atTop atTop :=
          ((tendsto_pow_atTop_atTop_of_one_lt hr_gt1).const_mul_atTop hc_pos).atTop_mul_const
            hzk_pos
        obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop M).exists
        have hle1 : c * r ^ n * ‖(L.symm ^ k) x‖ ≤ ‖(L.symm ^ n) ((L.symm ^ k) x)‖ := hbwd n
        have hle2 : ‖(L.symm ^ n) ((L.symm ^ k) x)‖ ≤ M := by
          rw [← cle_mul_apply, ← pow_add]
          simpa using hM ⟨n + k, rfl⟩
        linarith
  have hE_cl : IsClosed (E : Set X) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) x)
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨C * ‖x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcont : Continuous (fun y : X ↦ ‖(L ^ k) y‖) := (L ^ k).continuous.norm
    have hbound_E : ∀ y ∈ (E : Set X), ‖(L ^ k) y‖ ≤ C * ‖y‖ := fun y hy ↦ by
      calc ‖(L ^ k) y‖ ≤ C * lam ^ k * ‖y‖ := hE_decay y hy k
        _ ≤ C * 1 * ‖y‖ := by
            gcongr
            exact pow_le_one₀ hlam_pos.le hlam_lt.le
        _ = C * ‖y‖ := by ring
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hx
    have h1 : Tendsto (fun m : ℕ ↦ ‖(L ^ k) (seq m)‖) atTop (𝓝 ‖(L ^ k) x‖) :=
      hcont.continuousAt.tendsto.comp hseq_tend
    have h2 : Tendsto (fun m : ℕ ↦ C * ‖seq m‖) atTop (𝓝 (C * ‖x‖)) :=
      (continuous_const.mul continuous_norm).continuousAt.tendsto.comp hseq_tend
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun m ↦ hbound_E (seq m) (hseq_mem m))
  have hF_cl : IsClosed (F : Set X) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L.symm ^ n) x)
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨C * ‖x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcont : Continuous (fun y : X ↦ ‖(L.symm ^ k) y‖) := (L.symm ^ k).continuous.norm
    have hbound_F : ∀ y ∈ (F : Set X), ‖(L.symm ^ k) y‖ ≤ C * ‖y‖ := fun y hy ↦ by
      calc ‖(L.symm ^ k) y‖ ≤ C * lam ^ k * ‖y‖ := hF_decay y hy k
        _ ≤ C * 1 * ‖y‖ := by
            gcongr
            exact pow_le_one₀ hlam_pos.le hlam_lt.le
        _ = C * ‖y‖ := by ring
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hx
    have h1 : Tendsto (fun m : ℕ ↦ ‖(L.symm ^ k) (seq m)‖) atTop (𝓝 ‖(L.symm ^ k) x‖) :=
      hcont.continuousAt.tendsto.comp hseq_tend
    have h2 : Tendsto (fun m : ℕ ↦ C * ‖seq m‖) atTop (𝓝 (C * ‖x‖)) :=
      (continuous_const.mul continuous_norm).continuousAt.tendsto.comp hseq_tend
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun m ↦ hbound_F (seq m) (hseq_mem m))
  have hE_maps : ∀ x ∈ E, L x ∈ E := fun x hx ↦ by
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) (L x))
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨C * ‖x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only
    rw [← cle_mul_apply, ← pow_succ]
    calc ‖(L ^ (k + 1)) x‖ ≤ C * lam ^ (k + 1) * ‖x‖ := hE_decay x hx (k + 1)
      _ ≤ C * 1 * ‖x‖ := by
          gcongr
          exact pow_le_one₀ hlam_pos.le hlam_lt.le
      _ = C * ‖x‖ := by ring
  have hE_symm_maps : ∀ x ∈ E, L.symm x ∈ E := fun x hx ↦ by
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) (L.symm x))
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨max ‖L.symm x‖ (C * ‖x‖), ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only
    cases k with
    | zero =>
      rw [pow_zero, cle_one_apply]
      exact le_max_left _ _
    | succ m =>
      have hpow : (L ^ (m + 1)) (L.symm x) = (L ^ m) x := by
        rw [pow_succ, cle_mul_apply, L.apply_symm_apply]
      rw [hpow]
      refine le_trans ?_ (le_max_right _ _)
      calc ‖(L ^ m) x‖ ≤ C * lam ^ m * ‖x‖ := hE_decay x hx m
        _ ≤ C * 1 * ‖x‖ := by
            gcongr
            exact pow_le_one₀ hlam_pos.le hlam_lt.le
        _ = C * ‖x‖ := by ring
  have hF_symm_maps : ∀ x ∈ F, L.symm x ∈ F := fun x hx ↦ by
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L.symm ^ n) (L.symm x))
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨C * ‖x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only
    rw [← cle_mul_apply, ← pow_succ]
    calc ‖(L.symm ^ (k + 1)) x‖ ≤ C * lam ^ (k + 1) * ‖x‖ := hF_decay x hx (k + 1)
      _ ≤ C * 1 * ‖x‖ := by
          gcongr
          exact pow_le_one₀ hlam_pos.le hlam_lt.le
      _ = C * ‖x‖ := by ring
  have hF_maps : ∀ x ∈ F, L x ∈ F := fun x hx ↦ by
    change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L.symm ^ n) (L x))
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨max ‖L x‖ (C * ‖x‖), ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only
    cases k with
    | zero =>
      rw [pow_zero, cle_one_apply]
      exact le_max_left _ _
    | succ m =>
      have hpow : (L.symm ^ (m + 1)) (L x) = (L.symm ^ m) x := by
        rw [pow_succ, cle_mul_apply, L.symm_apply_apply]
      rw [hpow]
      refine le_trans ?_ (le_max_right _ _)
      calc ‖(L.symm ^ m) x‖ ≤ C * lam ^ m * ‖x‖ := hF_decay x hx m
        _ ≤ C * 1 * ‖x‖ := by
            gcongr
            exact pow_le_one₀ hlam_pos.le hlam_lt.le
        _ = C * ‖x‖ := by ring
  have hdisj : Disjoint E F := by
    rw [Submodule.disjoint_def]
    intro x hxE hxF
    have hbound : ∀ k : ℕ, ‖x‖ ≤ (C * C * ‖x‖) * (lam * lam) ^ k := fun k ↦ by
      have hLkF : (L ^ k) x ∈ F := by
        induction k with
        | zero =>
          rw [pow_zero, cle_one_apply]
          exact hxF
        | succ m ihm =>
          rw [pow_succ', cle_mul_apply]
          exact hF_maps _ ihm
      have hinv : (L.symm ^ k) ((L ^ k) x) = x := by
        change (L.symm ^ (k : ℤ)) ((L ^ (k : ℤ)) x) = x
        rw [zpow_symm_eq_neg, ← cle_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          cle_one_apply]
      calc ‖x‖ = ‖(L.symm ^ k) ((L ^ k) x)‖ := by rw [hinv]
        _ ≤ C * lam ^ k * ‖(L ^ k) x‖ := hF_decay ((L ^ k) x) hLkF k
        _ ≤ C * lam ^ k * (C * lam ^ k * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hE_decay x hxE k)
              (mul_nonneg (by positivity) (pow_nonneg hlam_pos.le k))
        _ = (C * C * ‖x‖) * (lam * lam) ^ k := by rw [mul_pow]; ring
    have hlam2_nn : 0 ≤ lam * lam := mul_nonneg hlam_pos.le hlam_pos.le
    have hlam2_lt : lam * lam < 1 := by nlinarith
    have htend : Tendsto (fun k : ℕ ↦ (C * C * ‖x‖) * (lam * lam) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam2_nn hlam2_lt).const_mul (C * C * ‖x‖)
    have hle0 : ‖x‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
    exact norm_le_zero_iff.mp hle0
  have hsup : E ⊔ F = ⊤ := by
    obtain ⟨delta, hdelta⟩ := (hasTopologicalShadowing_iff.mp hs)
      (PositiveContinuousMap.const 1 zero_lt_one)
    obtain ⟨deltaBar, hdeltaBar⟩ := exists_posContinuousMap_dist_lt delta
    let rBall : ℝ := min (deltaBar 0) 1
    have hrBall_pos : 0 < rBall := lt_min (deltaBar.pos 0) zero_lt_one
    have hball_sub : Metric.ball (0 : X) rBall ⊆ ((E ⊔ F : Submodule ℂ X) : Set X) := by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      have hx_d : ‖x‖ < deltaBar 0 := lt_of_lt_of_le hx (min_le_left _ _)
      have hx_1 : ‖x‖ < 1 := lt_of_lt_of_le hx (min_le_right _ _)
      let z : ℤ → X := fun n ↦ if n < 0 then (L ^ n) x else 0
      have hz_po : IsTopologicalPseudoOrbit L.toEquiv delta z := by
        rw [isTopologicalPseudoOrbit_iff]
        intro n
        change dist (L (z n)) (z (n + 1)) < delta (L (z n))
        rcases lt_trichotomy (n + 1) 0 with hn1 | hn1 | hn1
        · have hn : n < 0 := by omega
          have hLzn : L (z n) = (L ^ (n + 1)) x := by
            simp only [z, hn, ite_true]
            rw [add_comm n 1, zpow_add, zpow_one, cle_mul_apply]
          have hzn1 : z (n + 1) = (L ^ (n + 1)) x := by simp only [z, hn1, ite_true]
          rw [hLzn, hzn1, dist_self]
          exact delta.pos _
        · have hn : n < 0 := by omega
          have hnot : ¬ (n + 1 < 0) := by omega
          have hLzn : L (z n) = (L ^ (n + 1)) x := by
            simp only [z, hn, ite_true]
            rw [add_comm n 1, zpow_add, zpow_one, cle_mul_apply]
          have hzn1 : z (n + 1) = 0 := by simp only [z, hnot, ite_false]
          rw [hLzn, hzn1, hn1, zpow_zero, cle_one_apply, dist_comm]
          exact hdeltaBar 0 x (by simpa [dist_comm, dist_zero_right] using hx_d)
        · have hn : ¬ (n < 0) := by omega
          have hnot : ¬ (n + 1 < 0) := by omega
          have hLzn : L (z n) = 0 := by simp only [z, hn, ite_false, map_zero]
          have hzn1 : z (n + 1) = 0 := by simp only [z, hnot, ite_false]
          rw [hLzn, hzn1, dist_self]
          exact delta.pos 0
      obtain ⟨w, hw⟩ := hdelta z hz_po
      rw [topologicalShadows_iff] at hw
      have hwE : w ∈ E := by
        change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L ^ n) w)
        rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
        refine ⟨1, ?_⟩
        rintro _ ⟨n, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hwn := hw (n : ℤ)
        have hnot : ¬ ((n : ℤ) < 0) := by omega
        have hzn : z (n : ℤ) = 0 := by simp only [z, hnot, ite_false]
        rw [coe_toEquiv_zpow_apply, zpow_natCast, hzn, dist_zero_right,
          PositiveContinuousMap.const_apply] at hwn
        exact hwn.le
      have hxwF : x - w ∈ F := by
        change Bornology.IsBounded (Set.range fun n : ℕ ↦ (L.symm ^ n) (x - w))
        rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
        refine ⟨2, ?_⟩
        rintro _ ⟨n, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only
        cases n with
        | zero =>
          rw [pow_zero, cle_one_apply]
          have hw0 := hw 0
          have hnot : ¬ ((0 : ℤ) < 0) := by omega
          have hz0 : z 0 = 0 := by simp only [z, hnot, ite_false]
          rw [coe_toEquiv_zpow_apply, zpow_zero, cle_one_apply, hz0, dist_zero_right,
            PositiveContinuousMap.const_apply] at hw0
          linarith [norm_sub_le x w]
        | succ m =>
          let k : ℤ := - ((m + 1 : ℕ) : ℤ)
          have hk_lt : k < 0 := by omega
          have hwk := hw k
          have hzk : z k = (L ^ k) x := by simp only [z, hk_lt, ite_true]
          rw [coe_toEquiv_zpow_apply, hzk, dist_eq_norm, PositiveContinuousMap.const_apply] at hwk
          have heq : (L.symm ^ (m + 1)) (x - w) = (L ^ k) x - (L ^ k) w := by
            dsimp [k]
            rw [← cle_zpow_symm_natCast, map_sub]
            simp only [Nat.cast_add, Nat.cast_one]
          rw [heq, norm_sub_rev]
          linarith [hwk]
      have hsplit : x = w + (x - w) := by abel
      rw [SetLike.mem_coe, hsplit]
      exact Submodule.add_mem_sup hwE hxwF
    rw [eq_top_iff]
    intro y _
    by_cases hy : y = 0
    · subst hy
      exact Submodule.zero_mem _
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let r0 : ℝ := rBall / (2 * ‖y‖)
      have hr0_pos : 0 < r0 := div_pos hrBall_pos (by positivity)
      have hr0y_mem : ((r0 : ℂ) • y) ∈ Metric.ball (0 : X) rBall := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0_pos.le]
        dsimp [r0]
        have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
        calc (rBall / (2 * ‖y‖)) * ‖y‖ = rBall / 2 := by field_simp [hy_ne]
          _ < rBall := half_lt_self hrBall_pos
      have hmem1 : (r0 : ℂ) • y ∈ E ⊔ F := hball_sub hr0y_mem
      have hmem2 : ((r0 : ℂ)⁻¹) • ((r0 : ℂ) • y) ∈ E ⊔ F := Submodule.smul_mem _ _ hmem1
      have hr0c_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0_pos.ne'
      rw [smul_smul, inv_mul_cancel₀ hr0c_ne, one_smul] at hmem2
      exact hmem2
  exact ⟨E, F, C, lam, hE_cl, hF_cl, hE_maps, hE_symm_maps, hF_maps, hF_symm_maps,
    hC1, hlam_pos, hlam_lt, hE_decay, hF_decay, hdisj, hsup⟩

/-- Every uniformly expansive continuous linear automorphism on a complex Banach space with the
topological shadowing property is hyperbolic (`Dynamics.IsHyperbolicCLM L`). -/
theorem isHyperbolicCLM_of_isUniformlyExpansiveCLM {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L : X ≃L[ℂ] X} (hue : IsUniformlyExpansiveCLM L)
    (hs : HasTopologicalShadowing L.toEquiv) :
    IsHyperbolicCLM L := by
  obtain ⟨E, F, C, lam, hE_cl, hF_cl, hE_maps, hE_symm_maps, hF_maps, hF_symm_maps,
    hC1, hlam_pos, hlam_lt, hE_decay, hF_decay, hdisj, hsup⟩ :=
    exists_closed_submodule_splitting_of_isUniformlyExpansiveCLM hue hs
  have : CompleteSpace E := hE_cl.completeSpace_coe
  have : CompleteSpace F := hF_cl.completeSpace_coe
  rw [isHyperbolicCLM_iff_forall_norm_ne_one]
  intro mu hmu hmu_norm
  have hmu_ne : mu ≠ 0 := fun h0 ↦ by simp [h0] at hmu_norm
  have hC0 : 0 ≤ C := (zero_lt_one.trans_le hC1).le
  let LE : E ≃L[ℂ] E :=
    { toFun := fun x ↦ ⟨L x, hE_maps x x.2⟩
      invFun := fun x ↦ ⟨L.symm x, hE_symm_maps x x.2⟩
      left_inv := fun x ↦ Subtype.ext (L.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (L.apply_symm_apply x.1)
      map_add' := fun x y ↦ Subtype.ext (L.map_add x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (L.map_smul a x.1)
      continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let LF : F ≃L[ℂ] F :=
    { toFun := fun x ↦ ⟨L x, hF_maps x x.2⟩
      invFun := fun x ↦ ⟨L.symm x, hF_symm_maps x x.2⟩
      left_inv := fun x ↦ Subtype.ext (L.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (L.apply_symm_apply x.1)
      map_add' := fun x y ↦ Subtype.ext (L.map_add x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (L.map_smul a x.1)
      continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hLE_pow : ∀ (n : ℕ) (x : E), ((LE ^ n) x : X) = (L ^ n) (x : X) := fun n x ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change L ((LE ^ k) x : X) = L ((L ^ k) (x : X))
      rw [ih]
  have hLF_symm_pow : ∀ (n : ℕ) (x : F), ((LF.symm ^ n) x : X) = (L.symm ^ n) (x : X) :=
    fun n x ↦ by
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ']
        change L.symm ((LF.symm ^ k) x : X) = L.symm ((L.symm ^ k) (x : X))
        rw [ih]
  let BE : E →L[ℂ] E := mu⁻¹ • (LE : E →L[ℂ] E)
  have hBE_pow : ∀ n : ℕ, ‖BE ^ n‖ ≤ C * lam ^ n := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (pow_nonneg hlam_pos.le n))
      fun x ↦ ?_
    have h1 : (BE ^ n) x = (mu⁻¹ ^ n) • (LE ^ n) x := by
      dsimp [BE]
      rw [smul_pow, smul_apply, ← cle_pow_toCLM]
      rfl
    rw [h1, norm_smul, norm_pow, norm_inv, hmu_norm, inv_one, one_pow, one_mul]
    change ‖((LE ^ n) x : X)‖ ≤ C * lam ^ n * ‖(x : X)‖
    rw [hLE_pow]
    exact hE_decay (x : X) x.2 n
  obtain ⟨uE, huE⟩ := isUnit_sub_of_norm_pow_le BE hlam_pos.le hlam_lt hBE_pow
  let BF : F →L[ℂ] F := mu • (LF.symm : F →L[ℂ] F)
  have hBF_pow : ∀ n : ℕ, ‖BF ^ n‖ ≤ C * lam ^ n := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (pow_nonneg hlam_pos.le n))
      fun x ↦ ?_
    have h1 : (BF ^ n) x = (mu ^ n) • (LF.symm ^ n) x := by
      dsimp [BF]
      rw [smul_pow, smul_apply, ← cle_pow_toCLM]
      rfl
    rw [h1, norm_smul, norm_pow, hmu_norm, one_pow, one_mul]
    change ‖((LF.symm ^ n) x : X)‖ ≤ C * lam ^ n * ‖(x : X)‖
    rw [hLF_symm_pow]
    exact hF_decay (x : X) x.2 n
  obtain ⟨uF, huF⟩ := isUnit_sub_of_norm_pow_le BF hlam_pos.le hlam_lt hBF_pow
  let Tmu : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) mu - (L : X →L[ℂ] X)
  have hTmu_E : ∀ x : E, (Tmu (x : X) = 0) → x = 0 := fun x hx ↦ by
    have h1 : ((1 - BE) x : X) = mu⁻¹ • Tmu (x : X) := by
      change (x : X) - mu⁻¹ • L (x : X) = mu⁻¹ • (mu • (x : X) - L (x : X))
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]
    have h2 : (1 - BE) x = 0 := Subtype.ext (by rw [h1, hx, smul_zero]; rfl)
    have h3 : (((uE⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (1 - BE)) x = 0 := by
      rw [mul_apply_eq_comp, h2, map_zero]
    rwa [← huE, uE.inv_mul, one_apply_eq_self] at h3
  have hTmu_E_surj : ∀ y : E, ∃ x : E, Tmu (x : X) = (y : X) := fun y ↦ by
    let x : E := ((uE⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) (mu⁻¹ • y)
    refine ⟨x, ?_⟩
    have hx_eq : (1 - BE) x = mu⁻¹ • y := by
      have h1 : ((1 - BE) * ((uE⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) (mu⁻¹ • y) = mu⁻¹ • y := by
        rw [← huE, uE.mul_inv, one_apply_eq_self]
      exact h1
    have hcoe : (x : X) - mu⁻¹ • L (x : X) = mu⁻¹ • (y : X) := congrArg Subtype.val hx_eq
    change mu • (x : X) - L (x : X) = (y : X)
    calc mu • (x : X) - L (x : X)
        = mu • ((x : X) - mu⁻¹ • L (x : X)) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hmu_ne, one_smul]
      _ = mu • (mu⁻¹ • (y : X)) := by rw [hcoe]
      _ = (y : X) := by rw [smul_smul, mul_inv_cancel₀ hmu_ne, one_smul]
  have hTmu_F : ∀ x : F, (Tmu (x : X) = 0) → x = 0 := fun x hx ↦ by
    have h1 : ((1 - BF) (LF x) : X) = - Tmu (x : X) := by
      change L (x : X) - mu • L.symm (L (x : X)) = -(mu • (x : X) - L (x : X))
      rw [L.symm_apply_apply]
      abel
    have h2 : (1 - BF) (LF x) = 0 := Subtype.ext (by rw [h1, hx, neg_zero]; rfl)
    have h3 : (((uF⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F) * (1 - BF)) (LF x) = 0 := by
      rw [mul_apply_eq_comp, h2, map_zero]
    rw [← huF, uF.inv_mul, one_apply_eq_self] at h3
    exact LF.injective (h3.trans LF.map_zero.symm)
  have hTmu_F_surj : ∀ y : F, ∃ x : F, Tmu (x : X) = (y : X) := fun y ↦ by
    let w : F := ((uF⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F) y
    refine ⟨- LF.symm w, ?_⟩
    have hw_eq : (1 - BF) w = y := by
      have h1 : ((1 - BF) * ((uF⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F)) y = y := by
        rw [← huF, uF.mul_inv, one_apply_eq_self]
      exact h1
    have hcoe : (w : X) - mu • L.symm (w : X) = (y : X) := congrArg Subtype.val hw_eq
    change mu • (-(L.symm (w : X))) - L (-(L.symm (w : X))) = (y : X)
    rw [smul_neg, map_neg, L.apply_symm_apply, sub_neg_eq_add, neg_add_eq_sub]
    exact hcoe
  have hTmu_bij : Function.Bijective Tmu := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · have hsub : Tmu (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
      have hmem : x₁ - x₂ ∈ E ⊔ F := hsup ▸ Submodule.mem_top
      obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp hmem
      have hTmu_e_mem : Tmu e ∈ E := by
        change mu • e - L e ∈ E
        exact E.sub_mem (E.smul_mem mu he) (hE_maps e he)
      have hTmu_f_mem : Tmu f ∈ F := by
        change mu • f - L f ∈ F
        exact F.sub_mem (F.smul_mem mu hf) (hF_maps f hf)
      have hTmu_eq : Tmu e = - Tmu f := by
        have hsum : Tmu e + Tmu f = 0 := by rw [← map_add, hef, hsub]
        exact eq_neg_of_add_eq_zero_left hsum
      have hzero_mem : Tmu e ∈ E ⊓ F := ⟨hTmu_e_mem, hTmu_eq ▸ F.neg_mem hTmu_f_mem⟩
      rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hzero_mem
      have he0 : (⟨e, he⟩ : E) = 0 := hTmu_E ⟨e, he⟩ hzero_mem
      have hf0 : (⟨f, hf⟩ : F) = 0 :=
        hTmu_F ⟨f, hf⟩ (by rw [← neg_zero, ← hzero_mem, hTmu_eq, neg_neg])
      have he_val : e = 0 := congrArg Subtype.val he0
      have hf_val : f = 0 := congrArg Subtype.val hf0
      rw [he_val, hf_val, add_zero] at hef
      exact sub_eq_zero.mp hef.symm
    · have hmem : y ∈ E ⊔ F := hsup ▸ Submodule.mem_top
      obtain ⟨e, he, f, hf, rfl⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨e', he'⟩ := hTmu_E_surj ⟨e, he⟩
      obtain ⟨f', hf'⟩ := hTmu_F_surj ⟨f, hf⟩
      refine ⟨(e' : X) + (f' : X), ?_⟩
      rw [map_add, he', hf']
  exact hmu (ContinuousLinearMap.isUnit_iff_bijective.mpr hTmu_bij)

/-- The spectrum of every uniformly expansive continuous linear automorphism on a complex Banach
space with the topological shadowing property lies either inside `Metric.ball 0 1` or inside
`(Metric.closedBall 0 1)ᶜ`. -/
theorem spectrum_subset_ball_or_compl_closedBall_of_isUniformlyExpansiveCLM {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L : X ≃L[ℂ] X} (hue : IsUniformlyExpansiveCLM L)
    (hs : HasTopologicalShadowing L.toEquiv) :
    spectrum ℂ (L : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 ∨
      spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ :=
  spectrum_subset_ball_or_compl_closedBall_of_isHyperbolicCLM
    (isHyperbolicCLM_of_isUniformlyExpansiveCLM hue hs) hs

end UniformlyExpansiveSection

end Papers.arxiv_2608_12862
