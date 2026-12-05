module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haripada Sau, "On de Branges--Rovnyak
   Kernels Admitting a Complete Pick Factor", arXiv:2606.09680,
   https://arxiv.org/abs/2606.09680. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_09680/README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Papers.arxiv_2606_09680.CompletePick
public import Papers.arxiv_2606_09680.Realization

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Sub-Bergman Complete Pick Characterization and Leech Realization

This module proves the Luo--Zhu characterization of sub-Bergman kernels admitting the complete
Pick property via the lurking isometry method: for a holomorphic self-map `φ` of the open unit
disk `Metric.ball (0 : ℂ) 1`, the de Branges--Rovnyak kernel `s₂^φ` associated to the Bergman
kernel is a complete Pick kernel if and only if `φ` is a biholomorphic automorphism of the open
unit disk.
It also formalizes the complete Pick factorization of `s₂^φ` over the Szegő kernel, the concrete
Leech transfer-function realization for contractive multipliers, and the auxiliary kernel `k̃`
whose `φ`-de Branges--Rovnyak kernel recovers the Szegő kernel, all under standard Lean axioms.

## Main declarations

- `isBiholomorphicOn_diskMoebius`: for `‖a‖ < 1`, `diskMoebius a` is a biholomorphic automorphism
  of `Metric.ball (0 : ℂ) 1`.
- `isCompletePickKernel_deBrangesRovnyak_bergmanKernel_iff`: `s₂^φ` on `Metric.ball (0 : ℂ) 1` is
  a complete Pick kernel if and only if `φ` is biholomorphic on `Metric.ball (0 : ℂ) 1`.
- `deBrangesRovnyak_bergmanKernel_eq_mul_szegoKernel`: pointwise factorization
  `s₂^φ(z, w) = s^φ(z, w) · s(z, w)`.
- `isPosSemidefKernel_deBrangesRovnyak_szegoKernel`: positive semi-definiteness of `s^φ` on the
  open unit disk for holomorphic contractive `φ`.
- `exists_subBergman_szego_factorization`: Kolmogorov feature-map factorization
  `s₂^φ(z, w) = ⟪v w, v z⟫_ℂ / (1 - z conj w)` over the Szegő kernel.
- `exists_example35_leech_realization`: Leech Gram identity and explicit `1`-variable contractive
  holomorphic transfer-function realization mapping `boldU z ↦ boldV z` at `φ z`.
- `example35_auxKernel_properties`: positive semi-definiteness, non-vanishing, normalization, and
  Szegő de Branges--Rovnyak identity for the auxiliary kernel
  `((1 - φ z conj (φ w)) (1 - z conj w))⁻¹`.

## Source correspondence

In `deBR.tex` (`arXiv:2606.09680v1`):

- Section 3.2, Theorem 3.4: `isCompletePickKernel_deBrangesRovnyak_bergmanKernel_iff`.
- Section 3.2, Example 3.5: `deBrangesRovnyak_bergmanKernel_eq_mul_szegoKernel`,
  `isPosSemidefKernel_deBrangesRovnyak_szegoKernel`, `exists_subBergman_szego_factorization`,
  `exists_example35_leech_realization`, `example35_auxKernel_properties`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2606_09680

universe u

/-! ### Disk automorphisms and auxiliary biholomorphism lemmas -/

private lemma one_sub_mul_conj_ne_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    1 - a * starRingEnd ℂ b ≠ 0 := by
  intro h0
  have heq : a * starRingEnd ℂ b = 1 := (sub_eq_zero.mp h0).symm
  have hlt : ‖a * starRingEnd ℂ b‖ < 1 := by
    calc ‖a * starRingEnd ℂ b‖ = ‖a‖ * ‖b‖ := by simp
      _ < 1 * 1 := mul_lt_mul'' ha hb (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- For `‖a‖ < 1`, the scalar Möbius transformation `diskMoebius a` is a biholomorphic
automorphism of the open unit disk `Metric.ball (0 : ℂ) 1`. -/
lemma isBiholomorphicOn_diskMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    Complex.IsBiholomorphicOn (diskMoebius a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hna : ‖-a‖ < 1 := by simpa using ha
  have hfn : diskMoebius a = fun z : ℂ ↦ (z - a) / (1 - starRingEnd ℂ a * z) :=
    funext (diskMoebius_apply a)
  have hfn_neg : diskMoebius (-a) = fun z : ℂ ↦ (z - -a) / (1 - starRingEnd ℂ (-a) * z) :=
    funext (diskMoebius_apply (-a))
  have hfn_neg_neg :
      diskMoebius a = fun z : ℂ ↦ (z - - -a) / (1 - starRingEnd ℂ (- -a) * z) := by
    simpa [neg_neg] using hfn
  refine Complex.IsBiholomorphicOn.of_inv (g := diskMoebius (-a)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hfn]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  · rw [hfn_neg]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hna
  · rw [hfn]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha
  · rw [hfn_neg]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna
  · rw [hfn, hfn_neg]
    exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  · change LeftInvOn (diskMoebius a) (diskMoebius (-a)) (ball (0 : ℂ) 1)
    rw [hfn_neg_neg, hfn_neg]
    exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hna

private lemma isBiholomorphicOn_congr {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {f₁ f₂ : E₁ → E₂} {U : Set E₁} {V : Set E₂}
    (hf₁ : Complex.IsBiholomorphicOn f₁ U V) (heq : EqOn f₁ f₂ U) :
    Complex.IsBiholomorphicOn f₂ U V := by
  rw [Complex.isBiholomorphicOn_iff] at hf₁ ⊢
  rcases hf₁ with ⟨hdiff, hbij, g, hg_diff, hleft, hright⟩
  have hg_maps : MapsTo g V U := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    simpa only [hleft hz] using hz
  refine ⟨hdiff.congr heq.symm, hbij.congr heq, g, hg_diff, ?_, ?_⟩
  · intro x hx
    rw [← heq hx]
    exact hleft hx
  · intro y hy
    rw [← heq (hg_maps hy)]
    exact hright hy

private lemma isBiholomorphicOn_mul_unit {c : ℂ} (hc : ‖c‖ = 1) :
    Complex.IsBiholomorphicOn (fun z : ℂ ↦ c * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hmul_conj : c * starRingEnd ℂ c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hconj_mul : starRingEnd ℂ c * c = 1 := by rwa [mul_comm]
  refine Complex.IsBiholomorphicOn.of_inv (g := fun w : ℂ ↦ starRingEnd ℂ c * w)
    (differentiable_id.const_mul c).differentiableOn
    (differentiable_id.const_mul (starRingEnd ℂ c)).differentiableOn
    (fun z hz ↦ ?_) (fun w hw ↦ ?_) (fun z _ ↦ ?_) (fun w _ ↦ ?_)
  · rw [mem_ball_zero_iff, norm_mul, hc, one_mul]
    exact mem_ball_zero_iff.mp hz
  · rw [mem_ball_zero_iff, norm_mul, RCLike.norm_conj, hc, one_mul]
    exact mem_ball_zero_iff.mp hw
  · dsimp only
    rw [← mul_assoc, hconj_mul, one_mul]
  · dsimp only
    rw [← mul_assoc, hmul_conj, one_mul]

private lemma eq_rotation_of_isBiholomorphicOn_zero {φ₀ : ℂ → ℂ}
    (hbihol : Complex.IsBiholomorphicOn φ₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hφ₀_zero : φ₀ 0 = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, φ₀ z = c * z := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  rw [Complex.isBiholomorphicOn_iff] at hbihol
  rcases hbihol with ⟨hφ₀_diff, hφ₀_bij, g₀, hg₀_diff, hleft, _⟩
  have hg₀_maps : MapsTo g₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hφ₀_bij.surjOn hw
    simpa only [hleft hz] using hz
  have hg₀_zero : g₀ 0 = 0 := by
    have h := hleft h0_mem
    rwa [hφ₀_zero] at h
  have hnorm_eq : ∀ z ∈ ball (0 : ℂ) 1, ‖φ₀ z‖ = ‖z‖ := by
    intro z hz
    have hle1 : ‖φ₀ z‖ ≤ ‖z‖ :=
      Complex.norm_le_norm_of_mapsTo_ball hφ₀_diff
        (hφ₀_bij.mapsTo.mono_right ball_subset_closedBall) hφ₀_zero (mem_ball_zero_iff.mp hz)
    have hφz_mem : φ₀ z ∈ ball (0 : ℂ) 1 := hφ₀_bij.mapsTo hz
    have hle2 : ‖g₀ (φ₀ z)‖ ≤ ‖φ₀ z‖ :=
      Complex.norm_le_norm_of_mapsTo_ball hg₀_diff
        (hg₀_maps.mono_right ball_subset_closedBall) hg₀_zero (mem_ball_zero_iff.mp hφz_mem)
    rw [hleft hz] at hle2
    exact le_antisymm hle1 hle2
  let ψ₀ : ℂ → ℂ := dslope φ₀ 0
  have hψ₀_diff : DifferentiableOn ℂ ψ₀ (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hφ₀_diff
  have hmul : ∀ z : ℂ, z * ψ₀ z = φ₀ z := fun z ↦ by
    simpa [ψ₀] using sub_smul_dslope_of_zero hφ₀_zero z
  have hψ₀_norm_ne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖ψ₀ z‖ = 1 := by
    intro z hz hz0
    have h1 : ‖z‖ * ‖ψ₀ z‖ = ‖z‖ * 1 := by
      rw [← norm_mul, hmul z, hnorm_eq z hz, mul_one]
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hz0) h1
  have hψ₀_cont0 : ContinuousAt ψ₀ 0 :=
    (hψ₀_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
  have hψ₀_norm0 : ‖ψ₀ 0‖ = 1 := by
    have hev : (fun z : ℂ ↦ ‖ψ₀ z‖) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
      eventually_nhdsWithin_iff.mpr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun z hz hz0 ↦
          hψ₀_norm_ne z hz hz0)
    have hcont_norm : Tendsto (fun z : ℂ ↦ ‖ψ₀ z‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖ψ₀ 0‖) :=
      (continuous_norm.continuousAt.comp hψ₀_cont0).continuousWithinAt
    exact tendsto_nhds_unique hcont_norm (tendsto_const_nhds.congr' hev.symm)
  have hmax : IsMaxOn (norm ∘ ψ₀) (ball (0 : ℂ) 1) 0 := by
    intro z hz
    change ‖ψ₀ z‖ ≤ ‖ψ₀ 0‖
    by_cases hz0 : z = 0
    · rw [hz0]
    · rw [hψ₀_norm_ne z hz hz0, hψ₀_norm0]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hψ₀_diff h0_mem hmax
  refine ⟨ψ₀ 0, hψ₀_norm0, fun z hz ↦ ?_⟩
  have hz_eq : ψ₀ z = ψ₀ 0 := hconst hz
  rw [← hmul z, hz_eq, mul_comm]

/-! ### Sub-Bergman complete Pick characterization -/

private lemma norm_dslope_zero_le_one {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hφ0 : φ 0 = 0)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖dslope φ 0 ζ‖ ≤ 1 := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hψ₀_diff : DifferentiableOn ℂ (dslope φ 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hφ_diff
  have hψ₀_cont0 : ContinuousAt (dslope φ 0) 0 :=
    (hψ₀_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
  have hne : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → ‖dslope φ 0 w‖ ≤ 1 := by
    intro w hw hw0
    have hle : ‖φ w‖ ≤ ‖w‖ :=
      Complex.norm_le_norm_of_mapsTo_ball hφ_diff
        (hφ_maps.mono_right ball_subset_closedBall) hφ0 (mem_ball_zero_iff.mp hw)
    have hmul : φ w = w * dslope φ 0 w := by
      simpa using (sub_smul_dslope_of_zero hφ0 w).symm
    rw [hmul, norm_mul] at hle
    exact le_of_mul_le_mul_left (by simpa using hle) (norm_pos_iff.mpr hw0)
  by_cases hζ0 : ζ = 0
  · rw [hζ0]
    have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖dslope φ 0 w‖ ≤ 1 :=
      eventually_nhdsWithin_iff.mpr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun w hw hw0 ↦ hne w hw hw0)
    exact le_of_tendsto (continuous_norm.continuousAt.comp hψ₀_cont0).continuousWithinAt hev
  · exact hne ζ hζ hζ0

private lemma exists_bergman_zero_reduced_feature {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hφ0 : φ 0 = 0)
    (hcp : IsCompletePickKernel
      (fun z w : ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ bergmanKernel z.1 w.1)) :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
      (u_tilde : ℂ → U),
      ContinuousAt u_tilde 0 ∧
      (∀ z : ball (0 : ℂ) 1, ‖(z.1 : ℂ) • u_tilde z.1‖ < 1) ∧
      ‖dslope φ 0 0‖ ^ 2 + ‖u_tilde 0‖ ^ 2 ≤ 2 ∧
      ∀ z w : ball (0 : ℂ) 1, z.1 ≠ 0 → w.1 ≠ 0 →
        2 + φ z.1 * starRingEnd ℂ (φ w.1) * ⟪u_tilde w.1, u_tilde z.1⟫_ℂ =
          dslope φ 0 z.1 * starRingEnd ℂ (dslope φ 0 w.1) + z.1 * starRingEnd ℂ w.1 +
            ⟪u_tilde w.1, u_tilde z.1⟫_ℂ := by
  let X := ball (0 : ℂ) 1
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hnorm : IsNormalizedAt
      (fun z w : X ↦ deBrangesRovnyakKernel φ bergmanKernel z.1 w.1) ⟨0, h0_mem⟩ :=
    isNormalizedAt_iff.mpr fun z ↦ by
      simp [deBrangesRovnyakKernel_apply, bergmanKernel_apply, hφ0]
  rcases isNormalizedCompletePickKernel_iff.mp (hnorm.isCompletePickKernel_iff.mp hcp) with
    ⟨U, i1, i2, i3, u, _, hu_lt, heq⟩
  have hcross : ∀ z w : X,
      2 * z.1 * starRingEnd ℂ w.1 + φ z.1 * starRingEnd ℂ (φ w.1) * ⟪u w, u z⟫_ℂ =
        φ z.1 * starRingEnd ℂ (φ w.1) + z.1 ^ 2 * starRingEnd ℂ w.1 ^ 2 + ⟪u w, u z⟫_ℂ := by
    intro z w
    have hzw_ne : (1 - z.1 * starRingEnd ℂ w.1) ^ 2 ≠ 0 :=
      pow_ne_zero 2
        (one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp z.2) (mem_ball_zero_iff.mp w.2))
    have hu_ne : 1 - ⟪u w, u z⟫_ℂ ≠ 0 := fun h0 ↦
      (isNonvanishingKernel_inv_one_sub_inner hu_lt).apply z w (by simp [h0])
    have h1 := heq z w
    rw [deBrangesRovnyakKernel_apply, bergmanKernel_apply] at h1
    have hmul : (1 - φ z.1 * starRingEnd ℂ (φ w.1)) * (1 - ⟪u w, u z⟫_ℂ) =
        (1 - z.1 * starRingEnd ℂ w.1) ^ 2 := by
      calc (1 - φ z.1 * starRingEnd ℂ (φ w.1)) * (1 - ⟪u w, u z⟫_ℂ)
          = (1 - φ z.1 * starRingEnd ℂ (φ w.1)) * ((1 - z.1 * starRingEnd ℂ w.1) ^ 2)⁻¹ *
              (1 - z.1 * starRingEnd ℂ w.1) ^ 2 * (1 - ⟪u w, u z⟫_ℂ) := by
            rw [mul_assoc _ _ ((1 - z.1 * starRingEnd ℂ w.1) ^ 2),
              inv_mul_cancel₀ hzw_ne, mul_one]
        _ = (1 - ⟪u w, u z⟫_ℂ)⁻¹ * (1 - z.1 * starRingEnd ℂ w.1) ^ 2 *
              (1 - ⟪u w, u z⟫_ℂ) := by rw [h1]
        _ = (1 - z.1 * starRingEnd ℂ w.1) ^ 2 := by
            rw [mul_right_comm, inv_mul_cancel₀ hu_ne, one_mul]
    linear_combination hmul
  let ξ₁ : X → WithLp 2 (ℂ × U) :=
    fun z ↦ WithLp.toLp 2 (((Real.sqrt 2 : ℝ) : ℂ) * z.1, φ z.1 • u z)
  let ξ₂ : X → WithLp 2 (WithLp 2 (ℂ × ℂ) × U) :=
    fun z ↦ WithLp.toLp 2 (WithLp.toLp 2 (φ z.1, z.1 ^ 2), u z)
  have hgram : ∀ z w : X, ⟪ξ₁ w, ξ₁ z⟫_ℂ = ⟪ξ₂ w, ξ₂ z⟫_ℂ := fun z w ↦ by
    simp only [ξ₁, ξ₂, WithLp.prod_inner_apply, RCLike.inner_apply,
      inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal, map_pow]
    linear_combination (z.1 * starRingEnd ℂ w.1) * sqrt_two_mul_self + hcross z w
  obtain ⟨V, hV_norm, hV_eq⟩ := exists_contractive_lurking_isometry hgram
  let A : ℂ →L[ℂ] WithLp 2 (ℂ × ℂ) := block11 V
  let B : U →L[ℂ] WithLp 2 (ℂ × ℂ) := block12 V
  let C : ℂ →L[ℂ] U := block21 V
  let D : U →L[ℂ] U := block22 V
  have hblk_eq : blockOp A B C D = V := blockOp_blocks V
  have hblk_norm : ‖blockOp A B C D‖ ≤ 1 := by rwa [hblk_eq]
  have hD : ‖D‖ ≤ 1 := norm_block22_le_one hblk_norm
  let a₁ : ℂ := (A 1).fst
  let c : U := C 1
  have hac_le : ‖a₁‖ ^ 2 + ‖c‖ ^ 2 ≤ 1 := by
    have hcol := norm_sq_block_col1_le hblk_norm (1 : ℂ)
    rw [WithLp.prod_norm_sq_eq_of_L2 (A 1), norm_one, one_pow] at hcol
    linarith [sq_nonneg ‖(A 1).snd‖]
  let u_tilde : ℂ → U := fun ζ ↦ ((Real.sqrt 2 : ℝ) : ℂ) • Ring.inverse (1 - φ ζ • D) c
  have hres_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ Ring.inverse ((1 : U →L[ℂ] U) - w • D) c) (ball (0 : ℂ) 1) := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hwD : ‖w • D‖ < 1 := by
      calc ‖w • D‖ = ‖w‖ * ‖D‖ := norm_smul w D
        _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hD (norm_nonneg w)
        _ < 1 := by linarith
    have h1 : DifferentiableWithinAt ℂ (fun ζ : ℂ ↦ (1 : U →L[ℂ] U) - ζ • D)
        (ball (0 : ℂ) 1) w := by fun_prop
    exact (ContinuousLinearMap.apply ℂ U c).differentiableAt.comp_differentiableWithinAt w
      (h1.inverse (isUnit_one_sub_of_norm_lt_one hwD))
  have hu_tilde_cont0 : ContinuousAt u_tilde 0 :=
    (continuousOn_const.smul
      (hres_diff.continuousOn.comp hφ_diff.continuousOn hφ_maps)).continuousAt
      (isOpen_ball.mem_nhds h0_mem)
  have hu_eq : ∀ z : X, u z = z.1 • u_tilde z.1 := by
    intro z
    have hφz : ‖φ z.1‖ < 1 := mem_ball_zero_iff.mp (hφ_maps z.2)
    have hφD : ‖φ z.1 • D‖ < 1 := by
      calc ‖φ z.1 • D‖ = ‖φ z.1‖ * ‖D‖ := norm_smul (φ z.1) D
        _ ≤ ‖φ z.1‖ * 1 := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
        _ < 1 := by linarith
    have hblk_z : blockOp A B C D (ξ₁ z) = ξ₂ z := by rw [hblk_eq, hV_eq z]
    have hsnd : C (((Real.sqrt 2 : ℝ) : ℂ) * z.1) + (φ z.1 • D) (u z) = u z := by
      simpa [ξ₁, ξ₂, map_smul] using congr_arg WithLp.snd hblk_z
    have hC_eq : C (((Real.sqrt 2 : ℝ) : ℂ) * z.1) = z.1 • (((Real.sqrt 2 : ℝ) : ℂ) • c) := by
      have h1 : ((Real.sqrt 2 : ℝ) : ℂ) * z.1 =
          (z.1 * ((Real.sqrt 2 : ℝ) : ℂ)) • (1 : ℂ) := by simp [mul_comm]
      rw [h1, map_smul, mul_smul]
    rw [(eq_inverse_one_sub_iff hφD).mp hsnd, hC_eq, map_smul, map_smul]
  let ψ₀ : ℂ → ℂ := dslope φ 0
  have hψ₀_cont0 : ContinuousAt ψ₀ 0 :=
    (((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr
      hφ_diff).differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
  have hφ_mul : ∀ ζ : ℂ, φ ζ = ζ * ψ₀ ζ := fun ζ ↦ by
    simpa [ψ₀] using (sub_smul_dslope_of_zero hφ0 ζ).symm
  have hψ₀_zero_eq : ψ₀ 0 = ((Real.sqrt 2 : ℝ) : ℂ) * a₁ := by
    let g : ℂ → ℂ := fun ζ ↦
      ((Real.sqrt 2 : ℝ) : ℂ) * a₁ + ψ₀ ζ * (B (ζ • u_tilde ζ)).fst
    have hgeq : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → g ζ = ψ₀ ζ := by
      intro ζ hζ hζ0
      let z : X := ⟨ζ, hζ⟩
      have hblk_z : blockOp A B C D (ξ₁ z) = ξ₂ z := by rw [hblk_eq, hV_eq z]
      dsimp only [ξ₁, ξ₂] at hblk_z
      rw [blockOp_apply] at hblk_z
      have hfst : (A (((Real.sqrt 2 : ℝ) : ℂ) * ζ) + B (φ ζ • u z)).fst = φ ζ :=
        congr_arg (fun p ↦ p.fst.fst) hblk_z
      have hA_ζ : (A (((Real.sqrt 2 : ℝ) : ℂ) * ζ)).fst =
          ζ * (((Real.sqrt 2 : ℝ) : ℂ) * a₁) := by
        have h1 : ((Real.sqrt 2 : ℝ) : ℂ) * ζ = (((Real.sqrt 2 : ℝ) : ℂ) * ζ) • (1 : ℂ) := by
          simp
        rw [h1, map_smul]
        change (((Real.sqrt 2 : ℝ) : ℂ) * ζ) * a₁ = _
        ring
      have hB_ζ : (B (φ ζ • u z)).fst = ζ * (ψ₀ ζ * (B (ζ • u_tilde ζ)).fst) := by
        rw [hu_eq z, hφ_mul ζ, map_smul]
        change (ζ * ψ₀ ζ) * (B (ζ • u_tilde ζ)).fst = _
        ring
      rw [WithLp.add_fst, hA_ζ, hB_ζ, hφ_mul ζ, ← mul_add] at hfst
      exact mul_left_cancel₀ hζ0 hfst
    have hg_cont0 : ContinuousAt g 0 :=
      continuousAt_const.add (hψ₀_cont0.mul
        (((WithLp.fstL 2 ℂ ℂ ℂ).continuous.comp B.continuous).continuousAt.comp
          (continuousAt_id.smul hu_tilde_cont0)))
    have hev : g =ᶠ[𝓝[≠] (0 : ℂ)] ψ₀ :=
      eventually_nhdsWithin_iff.mpr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun ζ hζ hζ0 ↦ hgeq ζ hζ hζ0)
    simpa [g] using
      (tendsto_nhds_unique (hg_cont0.continuousWithinAt.congr' hev)
        hψ₀_cont0.continuousWithinAt).symm
  refine ⟨U, i1, i2, i3, u_tilde, hu_tilde_cont0, fun z ↦ hu_eq z ▸ hu_lt z, ?_, ?_⟩
  · have hψ0_sq : ‖ψ₀ 0‖ ^ 2 = 2 * ‖a₁‖ ^ 2 := by
      rw [hψ₀_zero_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        mul_pow, Real.sq_sqrt (by norm_num)]
    have hut0_sq : ‖u_tilde 0‖ ^ 2 = 2 * ‖c‖ ^ 2 := by
      have hut0 : u_tilde 0 = ((Real.sqrt 2 : ℝ) : ℂ) • c := by simp [u_tilde, hφ0]
      rw [hut0, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [hac_le]
  · intro z w hz0 hw0
    have hp_ne : z.1 * starRingEnd ℂ w.1 ≠ 0 := mul_ne_zero hz0 (star_ne_zero.mpr hw0)
    have hc := hcross z w
    have hu_inn : ⟪u w, u z⟫_ℂ =
        (z.1 * starRingEnd ℂ w.1) * ⟪u_tilde w.1, u_tilde z.1⟫_ℂ := by
      rw [hu_eq w, hu_eq z, inner_smul_left, inner_smul_right]
      ring
    have hφ_prod : φ z.1 * starRingEnd ℂ (φ w.1) =
        (z.1 * starRingEnd ℂ w.1) * (ψ₀ z.1 * starRingEnd ℂ (ψ₀ w.1)) := by
      conv_lhs => rw [hφ_mul z.1, hφ_mul w.1]
      rw [map_mul]
      ring
    rw [hu_inn] at hc
    conv_rhs at hc => rw [hφ_prod]
    apply mul_left_cancel₀ hp_ne
    linear_combination hc

private lemma isBiholomorphicOn_of_isCompletePick_bergman_zero {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hφ0 : φ 0 = 0)
    (hcp : IsCompletePickKernel
      (fun z w : ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ bergmanKernel z.1 w.1)) :
    Complex.IsBiholomorphicOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  obtain ⟨U, _, _, _, u_tilde, hu_tilde_cont0, hu_lt, hsum_sq_le, hdiv_id⟩ :=
    exists_bergman_zero_reduced_feature hφ_diff hφ_maps hφ0 hcp
  let ψ₀ : ℂ → ℂ := dslope φ 0
  have hψ₀_diff : DifferentiableOn ℂ ψ₀ (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hφ_diff
  have hψ₀_cont0 : ContinuousAt ψ₀ 0 :=
    (hψ₀_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
  have hφ_mul : ∀ ζ : ℂ, φ ζ = ζ * ψ₀ ζ := fun ζ ↦ by
    simpa [ψ₀] using (sub_smul_dslope_of_zero hφ0 ζ).symm
  have hradial : ∀ r : ℝ, 0 < r → r < 1 →
      2 * r ≤ r * ‖ψ₀ 0‖ + ‖u_tilde 0‖ := by
    intro r hr0 hr1
    have hrmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1
    let zr : ball (0 : ℂ) 1 := ⟨(r : ℂ), hrmem⟩
    have hzr_ne : zr.1 ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    let L : ℂ → ℂ := fun ζ ↦
      2 + φ (r : ℂ) * starRingEnd ℂ (φ ζ) * ⟪u_tilde ζ, u_tilde (r : ℂ)⟫_ℂ
    let R : ℂ → ℂ := fun ζ ↦
      ψ₀ (r : ℂ) * starRingEnd ℂ (ψ₀ ζ) + (r : ℂ) * starRingEnd ℂ ζ +
        ⟪u_tilde ζ, u_tilde (r : ℂ)⟫_ℂ
    have hφ_cont0 : ContinuousAt φ 0 :=
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
    have hcont_inn : ContinuousAt (fun ζ : ℂ ↦ ⟪u_tilde ζ, u_tilde (r : ℂ)⟫_ℂ) 0 :=
      continuous_inner.continuousAt.comp (hu_tilde_cont0.prodMk continuousAt_const)
    have hL_cont0 : ContinuousAt L 0 :=
      continuousAt_const.add
        ((continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp hφ_cont0)).mul
          hcont_inn)
    have hR_cont0 : ContinuousAt R 0 :=
      ((continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp hψ₀_cont0)).add
        (continuousAt_const.mul Complex.continuous_conj.continuousAt)).add hcont_inn
    have hev : L =ᶠ[𝓝[≠] (0 : ℂ)] R :=
      eventually_nhdsWithin_iff.mpr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun ζ hζ hζ0 ↦
          hdiv_id zr ⟨ζ, hζ⟩ hzr_ne hζ0)
    have hLR0 : L 0 = R 0 :=
      tendsto_nhds_unique (hL_cont0.continuousWithinAt.congr' hev) hR_cont0.continuousWithinAt
    have h2_eq : (2 : ℂ) = ψ₀ (r : ℂ) * starRingEnd ℂ (ψ₀ 0) +
        ⟪u_tilde 0, u_tilde (r : ℂ)⟫_ℂ := by
      simpa [L, R, hφ0] using hLR0
    have hnorm2 : (2 : ℝ) ≤ ‖ψ₀ (r : ℂ)‖ * ‖ψ₀ 0‖ + ‖u_tilde 0‖ * ‖u_tilde (r : ℂ)‖ := by
      have h1 : ‖(2 : ℂ)‖ ≤
          ‖ψ₀ (r : ℂ) * starRingEnd ℂ (ψ₀ 0)‖ + ‖⟪u_tilde 0, u_tilde (r : ℂ)⟫_ℂ‖ := by
        rw [h2_eq]
        exact norm_add_le _ _
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2, norm_mul, RCLike.norm_conj] at h1
      linarith [norm_inner_le_norm (𝕜 := ℂ) (u_tilde 0) (u_tilde (r : ℂ))]
    have hr_ut : r * ‖u_tilde (r : ℂ)‖ ≤ 1 := by
      have hur : ‖(zr.1 : ℂ) • u_tilde zr.1‖ < 1 := hu_lt zr
      change ‖(r : ℂ) • u_tilde (r : ℂ)‖ < 1 at hur
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hur
      exact hur.le
    have hψr : ‖ψ₀ (r : ℂ)‖ ≤ 1 := norm_dslope_zero_le_one hφ_diff hφ_maps hφ0 hrmem
    have hterm1 : r * (‖ψ₀ (r : ℂ)‖ * ‖ψ₀ 0‖) ≤ r * ‖ψ₀ 0‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0.le hψr) (norm_nonneg _)
    have hterm2 : r * (‖u_tilde 0‖ * ‖u_tilde (r : ℂ)‖) ≤ ‖u_tilde 0‖ := by
      have hcomm : r * (‖u_tilde 0‖ * ‖u_tilde (r : ℂ)‖) =
          ‖u_tilde 0‖ * (r * ‖u_tilde (r : ℂ)‖) := by ring
      rw [hcomm]
      exact mul_le_of_le_one_right (norm_nonneg _) hr_ut
    have hmul_r := mul_le_mul_of_nonneg_left hnorm2 hr0.le
    linarith
  have hsum_ge : 2 ≤ ‖ψ₀ 0‖ + ‖u_tilde 0‖ := by
    by_contra! hlt
    set S : ℝ := ‖ψ₀ 0‖ + ‖u_tilde 0‖
    let ε : ℝ := min (1 / 2) ((2 - S) / 4)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_S : ε ≤ (2 - S) / 4 := min_le_right _ _
    have hr_ineq := hradial (1 - ε) (by linarith) (by linarith)
    have hle_S : (1 - ε) * ‖ψ₀ 0‖ + ‖u_tilde 0‖ ≤ S := by
      nlinarith [norm_nonneg (ψ₀ 0)]
    linarith
  have hψ0_norm1 : ‖ψ₀ 0‖ = 1 := by
    nlinarith [sq_nonneg (‖ψ₀ 0‖ - 1), sq_nonneg (‖u_tilde 0‖ - 1)]
  have hmax : IsMaxOn (norm ∘ ψ₀) (ball (0 : ℂ) 1) 0 := by
    intro ζ hζ
    change ‖ψ₀ ζ‖ ≤ ‖ψ₀ 0‖
    rw [hψ0_norm1]
    exact norm_dslope_zero_le_one hφ_diff hφ_maps hφ0 hζ
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hψ₀_diff h0_mem hmax
  refine isBiholomorphicOn_congr (isBiholomorphicOn_mul_unit hψ0_norm1) fun ζ hζ ↦ ?_
  have hζ_eq : ψ₀ ζ = ψ₀ 0 := hconst hζ
  rw [hφ_mul ζ, hζ_eq, mul_comm]

/-- A holomorphic self-map `φ` of the open unit disk `Metric.ball (0 : ℂ) 1` induces a complete
Pick sub-Bergman kernel `s₂^φ` if and only if `φ` is a biholomorphic automorphism of
`Metric.ball (0 : ℂ) 1`. -/
theorem isCompletePickKernel_deBrangesRovnyak_bergmanKernel_iff
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsCompletePickKernel
      (fun z w : ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ bergmanKernel z.1 w.1) ↔
      Complex.IsBiholomorphicOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  let a : ℂ := φ 0
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hφ_maps h0_mem)
  let φ₀ : ℂ → ℂ := diskMoebius a ∘ φ
  let φ_sub : ball (0 : ℂ) 1 → ℂ := fun z ↦ φ z.1
  let k_sub : ball (0 : ℂ) 1 → ball (0 : ℂ) 1 → ℂ := fun z w ↦ bergmanKernel z.1 w.1
  have hφ_lt : ∀ z : ball (0 : ℂ) 1, ‖φ_sub z‖ < 1 :=
    fun z ↦ mem_ball_zero_iff.mp (hφ_maps z.2)
  have hmob_bihol := isBiholomorphicOn_diskMoebius ha
  have hφ₀_zero : φ₀ 0 = 0 := by simp [φ₀, a]
  constructor
  · intro hcp
    have hmob_iff := Complex.isBiholomorphicOn_iff.mp hmob_bihol
    have hφ₀_diff : DifferentiableOn ℂ φ₀ (ball (0 : ℂ) 1) :=
      hmob_iff.1.comp hφ_diff hφ_maps
    have hφ₀_maps : MapsTo φ₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      hmob_iff.2.1.mapsTo.comp hφ_maps
    have hcp_sub : IsCompletePickKernel (deBrangesRovnyakKernel φ_sub k_sub) :=
      hcp.congr fun z w ↦ by simp [φ_sub, k_sub]
    have hcp_comp :=
      (isCompletePickKernel_deBrangesRovnyak_comp_diskMoebius_iff ha hφ_lt).mpr hcp_sub
    have hcp₀ : IsCompletePickKernel
        (fun z w : ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ₀ bergmanKernel z.1 w.1) :=
      hcp_comp.congr fun z w ↦ by simp [φ₀, φ_sub, k_sub]
    have hbihol₀ :=
      isBiholomorphicOn_of_isCompletePick_bergman_zero hφ₀_diff hφ₀_maps hφ₀_zero hcp₀
    have hinv_comp := (isBiholomorphicOn_diskMoebius (a := -a) (by simpa using ha)).comp hbihol₀
    refine isBiholomorphicOn_congr hinv_comp fun z hz ↦ ?_
    have hleft := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha (hφ_maps hz)
    simpa [φ₀, diskMoebius_apply] using hleft
  · intro hbihol
    obtain ⟨c, hc, hφ₀_rot⟩ :=
      eq_rotation_of_isBiholomorphicOn_zero (hmob_bihol.comp hbihol) hφ₀_zero
    have hcc : c * starRingEnd ℂ c = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    have hcp_comp : IsCompletePickKernel
        (deBrangesRovnyakKernel (diskMoebius a ∘ φ_sub) k_sub) := by
      refine isNormalizedCompletePickKernel_szegoKernel.isCompletePickKernel.congr fun z w ↦ ?_
      have hzw_ne : 1 - z.1 * starRingEnd ℂ w.1 ≠ 0 :=
        one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp z.2) (mem_ball_zero_iff.mp w.2)
      have hz_eq : diskMoebius a (φ z.1) = c * z.1 := hφ₀_rot z.1 z.2
      have hw_eq : diskMoebius a (φ w.1) = c * w.1 := hφ₀_rot w.1 w.2
      simp only [Function.comp_apply, φ_sub, k_sub, deBrangesRovnyakKernel_apply,
        bergmanKernel_apply, szegoKernel_apply, hz_eq, hw_eq, map_mul]
      have hnum : 1 - c * z.1 * (starRingEnd ℂ c * starRingEnd ℂ w.1) =
          1 - z.1 * starRingEnd ℂ w.1 := by
        calc 1 - c * z.1 * (starRingEnd ℂ c * starRingEnd ℂ w.1)
            = 1 - (c * starRingEnd ℂ c) * (z.1 * starRingEnd ℂ w.1) := by ring
          _ = 1 - z.1 * starRingEnd ℂ w.1 := by rw [hcc, one_mul]
      rw [hnum]
      field_simp [hzw_ne]
    have hcp_sub :=
      (isCompletePickKernel_deBrangesRovnyak_comp_diskMoebius_iff ha hφ_lt).mp hcp_comp
    exact hcp_sub.congr fun z w ↦ by simp [φ_sub, k_sub]

/-! ### Sub-Bergman complete Pick factorization and Leech realization -/

/-- Pointwise factorization `s₂^φ(z, w) = s^φ(z, w) · s(z, w)` expressing the sub-Bergman kernel
as the product of the Szegő de Branges--Rovnyak kernel and the Szegő kernel. -/
theorem deBrangesRovnyak_bergmanKernel_eq_mul_szegoKernel (φ : ℂ → ℂ) (z w : ℂ) :
    deBrangesRovnyakKernel φ bergmanKernel z w =
      deBrangesRovnyakKernel φ szegoKernel z w * szegoKernel z w := by
  simp only [deBrangesRovnyakKernel_apply, bergmanKernel_apply, szegoKernel_apply, sq, mul_inv]
  ring

/-- For any holomorphic function `φ : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` bounded by `1` in norm,
the Szegő de Branges--Rovnyak kernel `s^φ` is positive semi-definite on
`Metric.ball (0 : ℂ) 1`. -/
theorem isPosSemidefKernel_deBrangesRovnyak_szegoKernel {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) :
    IsPosSemidefKernel
      (fun z w : ball (0 : ℂ) 1 ↦ deBrangesRovnyakKernel φ szegoKernel z.1 w.1) := by
  let Θ : ℂ → ℂ →L[ℂ] ℂ := fun w ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (φ w)
  have hΘ_diff : DifferentiableOn ℂ Θ (ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).differentiable.comp_differentiableOn
      hφ_diff
  have hΘ_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1 := fun z hz ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp only [Θ, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        smul_eq_mul, norm_mul, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg x) (hφ_le z hz)
  have hpsd := isPosSemidefKernel_schurPick hΘ_diff hΘ_norm
    (φ := fun z : ball (0 : ℂ) 1 ↦ z.1) (fun z ↦ mem_ball_zero_iff.mp z.2) (fun _ ↦ (1 : ℂ))
  refine hpsd.congr fun z w ↦ ?_
  simp [Θ, deBrangesRovnyakKernel_apply, szegoKernel_apply, RCLike.inner_apply, div_eq_mul_inv]

/-- Every holomorphic contractive multiplier `φ` on `Metric.ball (0 : ℂ) 1` admits a Hilbert space
`D_φ` and feature map `v : Metric.ball (0 : ℂ) 1 → D_φ` factoring `s^φ(z, w) = ⟪v w, v z⟫_ℂ` and
exhibiting the Szegő kernel as a complete Pick factor
`s₂^φ(z, w) = ⟪v w, v z⟫_ℂ / (1 - z conj w)` of the sub-Bergman kernel. -/
theorem exists_subBergman_szego_factorization {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) :
    ∃ (D_φ : Type) (_ : NormedAddCommGroup D_φ) (_ : InnerProductSpace ℂ D_φ)
      (_ : CompleteSpace D_φ) (v : ball (0 : ℂ) 1 → D_φ),
      (∀ z w : ball (0 : ℂ) 1,
        deBrangesRovnyakKernel φ szegoKernel z.1 w.1 = ⟪v w, v z⟫_ℂ) ∧
      (∀ z w : ball (0 : ℂ) 1,
        deBrangesRovnyakKernel φ bergmanKernel z.1 w.1 =
          ⟪v w, v z⟫_ℂ / (1 - z.1 * starRingEnd ℂ w.1)) ∧
      ((∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ < 1) → IsNonvanishingVec v) ∧
      (φ 0 = 0 → IsNormalizedVecAt v ⟨0, mem_ball_self zero_lt_one⟩) := by
  obtain ⟨D_φ, i1, i2, i3, v, hv⟩ := exists_kolmogorov_decomposition
    (isPosSemidefKernel_deBrangesRovnyak_szegoKernel hφ_diff hφ_le)
  refine ⟨D_φ, i1, i2, i3, v, hv, fun z w ↦ ?_, fun hlt ↦ ?_, fun h0 ↦ ?_⟩
  · rw [deBrangesRovnyak_bergmanKernel_eq_mul_szegoKernel, hv z w, szegoKernel_apply,
      div_eq_mul_inv]
  · refine isNonvanishingVec_iff.mpr fun z w ↦ ?_
    rw [← hv z w, deBrangesRovnyakKernel_apply, szegoKernel_apply]
    exact mul_ne_zero (one_sub_mul_conj_ne_zero (hlt z.1 z.2) (hlt w.1 w.2))
      (inv_ne_zero (one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp z.2)
        (mem_ball_zero_iff.mp w.2)))
  · refine isNormalizedVecAt_iff.mpr fun z ↦ ?_
    rw [← hv z ⟨0, mem_ball_self zero_lt_one⟩]
    simp [deBrangesRovnyakKernel_apply, szegoKernel_apply, h0]

/-- Given a strict contraction `φ` into `Metric.ball (0 : ℂ) 1` on `Metric.ball (0 : ℂ) 1` and any
Hilbert-space Kolmogorov factorization `s^φ(z, w) = ⟪v w, v z⟫_ℂ`, the vectors
`boldU z = (1, √2 z · v z)` and `boldV z = (φ z, (v z, z² · v z))` satisfy the Leech identity and
admit a `1`-variable contractive holomorphic transfer-function realization `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ (φ z) (boldU z) = boldV z`. -/
theorem exists_example35_leech_realization {D_φ : Type u}
    [NormedAddCommGroup D_φ] [InnerProductSpace ℂ D_φ] [CompleteSpace D_φ]
    {φ : ℂ → ℂ} (hφ_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ < 1)
    {v : ball (0 : ℂ) 1 → D_φ}
    (hv : ∀ z w : ball (0 : ℂ) 1,
      deBrangesRovnyakKernel φ szegoKernel z.1 w.1 = ⟪v w, v z⟫_ℂ) :
    let E₁ := WithLp 2 (ℂ × D_φ)
    let E₂ := WithLp 2 (ℂ × WithLp 2 (D_φ × D_φ))
    let boldU : ball (0 : ℂ) 1 → E₁ :=
      fun z ↦ WithLp.toLp 2 (1, (((Real.sqrt 2 : ℝ) : ℂ) * z.1) • v z)
    let boldV : ball (0 : ℂ) 1 → E₂ :=
      fun z ↦ WithLp.toLp 2 (φ z.1, WithLp.toLp 2 (v z, z.1 ^ 2 • v z))
    (∀ z w : ball (0 : ℂ) 1,
      (⟪boldU w, boldU z⟫_ℂ - ⟪boldV w, boldV z⟫_ℂ) /
        (1 - φ z.1 * starRingEnd ℂ (φ w.1)) = z.1 * starRingEnd ℂ w.1) ∧
    ∃ (A : E₁ →L[ℂ] E₂) (B : ℂ →L[ℂ] E₂) (C : E₁ →L[ℂ] ℂ) (D : ℂ →L[ℂ] ℂ),
      ‖blockOp A B C D‖ ≤ 1 ∧
      DifferentiableOn ℂ (realization1D A B C D) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖realization1D A B C D w‖ ≤ 1) ∧
      ∀ z : ball (0 : ℂ) 1,
        realization1D A B C D (φ z.1) (boldU z) = boldV z := by
  intro E₁ E₂ boldU boldV
  have hdiff_inner : ∀ z w : ball (0 : ℂ) 1,
      ⟪boldU w, boldU z⟫_ℂ - ⟪boldV w, boldV z⟫_ℂ =
        (z.1 * starRingEnd ℂ w.1) * (1 - φ z.1 * starRingEnd ℂ (φ w.1)) := by
    intro z w
    have hzw_ne : 1 - z.1 * starRingEnd ℂ w.1 ≠ 0 :=
      one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp z.2) (mem_ball_zero_iff.mp w.2)
    have hv_eq : (1 - z.1 * starRingEnd ℂ w.1) * ⟪v w, v z⟫_ℂ =
        1 - φ z.1 * starRingEnd ℂ (φ w.1) := by
      rw [← hv z w, deBrangesRovnyakKernel_apply, szegoKernel_apply]
      field_simp [hzw_ne]
    dsimp only [E₁, E₂, boldU, boldV]
    simp only [WithLp.prod_inner_apply, RCLike.inner_apply, inner_smul_left, inner_smul_right,
      map_one, mul_one, map_mul, Complex.conj_ofReal, map_pow]
    linear_combination
      (z.1 * starRingEnd ℂ w.1 * ⟪v w, v z⟫_ℂ) * sqrt_two_mul_self -
        (1 - z.1 * starRingEnd ℂ w.1) * hv_eq
  refine ⟨fun z w ↦ ?_, ?_⟩
  · have hφ_ne : 1 - φ z.1 * starRingEnd ℂ (φ w.1) ≠ 0 :=
      one_sub_mul_conj_ne_zero (hφ_lt z.1 z.2) (hφ_lt w.1 w.2)
    rw [hdiff_inner z w, mul_div_cancel_right₀ _ hφ_ne]
  · let ξ₁ : ball (0 : ℂ) 1 → WithLp 2 (E₁ × ℂ) :=
      fun z ↦ WithLp.toLp 2 (boldU z, φ z.1 • z.1)
    let ξ₂ : ball (0 : ℂ) 1 → WithLp 2 (E₂ × ℂ) :=
      fun z ↦ WithLp.toLp 2 (boldV z, z.1)
    have hgram : ∀ z w : ball (0 : ℂ) 1, ⟪ξ₁ w, ξ₁ z⟫_ℂ = ⟪ξ₂ w, ξ₂ z⟫_ℂ := by
      intro z w
      simp only [ξ₁, ξ₂, WithLp.prod_inner_apply, RCLike.inner_apply, smul_eq_mul, map_mul]
      linear_combination hdiff_inner z w
    obtain ⟨V, hV_norm, hV_eq⟩ := exists_contractive_lurking_isometry hgram
    let A : E₁ →L[ℂ] E₂ := block11 V
    let B : ℂ →L[ℂ] E₂ := block12 V
    let C : E₁ →L[ℂ] ℂ := block21 V
    let D : ℂ →L[ℂ] ℂ := block22 V
    have hblk_eq : blockOp A B C D = V := blockOp_blocks V
    have hblk_norm : ‖blockOp A B C D‖ ≤ 1 := by rwa [hblk_eq]
    have hD : ‖D‖ ≤ 1 := norm_block22_le_one hblk_norm
    refine ⟨A, B, C, D, hblk_norm, differentiableOn_realization1D A B C hD,
      fun w hw ↦ norm_realization1D_le_one hblk_norm hw, fun z ↦ ?_⟩
    have hblk_z : blockOp A B C D (WithLp.toLp 2 (boldU z, φ z.1 • z.1)) =
        WithLp.toLp 2 (boldV z, z.1) := by
      rw [hblk_eq]
      exact hV_eq z
    exact (realization1D_eval_of_blockOp hD (hφ_lt z.1 z.2) hblk_z).2

/-- For a map `φ : ℂ → ℂ` taking `Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1` with
`φ 0 = 0`, the auxiliary kernel `k̃(z, w) = ((1 - φ z conj (φ w)) (1 - z conj w))⁻¹` on
`Metric.ball (0 : ℂ) 1` is positive semi-definite, non-vanishing, and normalized at `0`, and its
`φ`-de Branges--Rovnyak kernel coincides with the Szegő kernel and is therefore a complete Pick
kernel. -/
theorem example35_auxKernel_properties {φ : ℂ → ℂ}
    (hφ_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ < 1) (hφ0 : φ 0 = 0) :
    let k_tilde : ball (0 : ℂ) 1 → ball (0 : ℂ) 1 → ℂ :=
      fun z w ↦ ((1 - φ z.1 * starRingEnd ℂ (φ w.1)) * (1 - z.1 * starRingEnd ℂ w.1))⁻¹
    let x₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
    let φ_sub : ball (0 : ℂ) 1 → ℂ := fun z ↦ φ z.1
    IsPosSemidefKernel k_tilde ∧
      IsNonvanishingKernel k_tilde ∧
      IsNormalizedAt k_tilde x₀ ∧
      (∀ z w : ball (0 : ℂ) 1,
        deBrangesRovnyakKernel φ_sub k_tilde z w = szegoKernel z.1 w.1) ∧
      IsCompletePickKernel (deBrangesRovnyakKernel φ_sub k_tilde) := by
  intro k_tilde x₀ φ_sub
  have hcp_φ : IsNormalizedCompletePickKernel x₀ (szegoTypeKernel φ_sub) :=
    isNormalizedCompletePickKernel_szegoTypeKernel (by simp [φ_sub, x₀, hφ0])
      (fun z ↦ hφ_lt z.1 z.2)
  have hk_eq : ∀ z w : ball (0 : ℂ) 1,
      szegoTypeKernel φ_sub z w * szegoKernel z.1 w.1 = k_tilde z w := by
    intro z w
    simp [k_tilde, φ_sub, szegoTypeKernel_apply, szegoKernel_apply, mul_comm]
  have hpsd : IsPosSemidefKernel k_tilde :=
    (hcp_φ.isPosSemidef.mul isPosSemidefKernel_szegoKernel).congr hk_eq
  have hnv : IsNonvanishingKernel k_tilde :=
    (hcp_φ.isNonvanishing.mul isNormalizedCompletePickKernel_szegoKernel.isNonvanishing).congr
      hk_eq
  have hnorm : IsNormalizedAt k_tilde x₀ :=
    (hcp_φ.isNormalizedAt.mul isNormalizedCompletePickKernel_szegoKernel.isNormalizedAt).congr
      hk_eq
  have hdbr : ∀ z w : ball (0 : ℂ) 1,
      deBrangesRovnyakKernel φ_sub k_tilde z w = szegoKernel z.1 w.1 := by
    intro z w
    have hφ_ne : 1 - φ z.1 * starRingEnd ℂ (φ w.1) ≠ 0 :=
      one_sub_mul_conj_ne_zero (hφ_lt z.1 z.2) (hφ_lt w.1 w.2)
    simp only [deBrangesRovnyakKernel_apply, k_tilde, φ_sub, szegoKernel_apply, mul_inv]
    rw [← mul_assoc, mul_inv_cancel₀ hφ_ne, one_mul]
  refine ⟨hpsd, hnv, hnorm, hdbr,
    isNormalizedCompletePickKernel_szegoKernel.isCompletePickKernel.congr fun z w ↦
      (hdbr z w).symm⟩

end Papers.arxiv_2606_09680
