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

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2606_09680.CompletePick
public import Papers.arxiv_2606_09680.Realization

import Mathlib.Tactic.TFAE

/-!
# De Branges--Rovnyak Kernels Admitting a Complete Pick Factor

This module formalizes the main characterizations of de Branges--Rovnyak kernels `k^φ` admitting
a complete Pick factor when `1 - 1 / k(x, y) = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ`, under standard Lean
axioms. We first establish the Ahmed--Das--Panja complete Pick characterization of `k^φ` via
contractive holomorphic operator-valued interpolation on the open unit disk, then prove the
three-way equivalence between complete Pick factorizations of `k^φ`, contractive holomorphic
operator-valued interpolation in completed Hilbert tensor products, and the complete Pick property
of an auxiliary de Branges--Rovnyak kernel `(k̃)^φ`. We also formalize the explicit `3 × 2` block
operator lift recovering the Ahmed--Das--Panja sufficiency from the main equivalence, together
with the motivational coordinate-projection examples on the `3`-polydisk Szegő kernel and the
`2`-bidisk Bergman kernel.

## Main declarations

- `auxFeatureG`, `auxFeatureF`, `one_sub_inner_auxFeatureG_add_auxFeatureF`: auxiliary Hilbert
  tensor feature maps `g̃(x) = (1, w(x) ⊗ g(x))` and `f̃(x) = (w(x), w(x) ⊗ f(x))` and their inner
  product factorization identity.
- `isCompletePickKernel_deBrangesRovnyak_iff`: complete Pick characterization of `k^φ` via
  contractive holomorphic operator interpolation `Ψ(φ(x)) g(x) = (φ(x), f(x))`.
- `AdmitsCompletePickFactor`, `AdmitsOperatorInterpolation`, `AdmitsAuxiliaryCompletePick`:
  the three equivalent conditions for `k^φ` to admit a complete Pick factor.
- `completePickFactor_vec_iff_operatorInterpolation`,
  `operatorInterpolation_iff_auxiliaryCompletePick_vec`: factor-specific equivalences for a fixed
  non-vanishing normalized feature map `v : X → V` with `ℓ(x, y) = ⟪v y, v x⟫_ℂ` and
  `k̃(x, y) = k(x, y) / ⟪v y, v x⟫_ℂ`.
- `deBrangesRovnyak_completePickFactor_tfae`,
  `admitsCompletePickFactor_iff_operatorInterpolation`,
  `admitsCompletePickFactor_iff_auxiliaryCompletePick`,
  `admitsOperatorInterpolation_iff_auxiliaryCompletePick`: the main three-way `List.TFAE`
  characterization and pairwise equivalences.
- `adpBlockLift`, `adp_from_mainTheorem`: explicit `3 × 2` block lift `Ψ ↦ Ψ̃` with
  `(V, v) = (ℂ, 1)` recovering the complete Pick sufficiency from the main theorem.
- `polydiskSzego3`, `deBrangesRovnyakKernel_polydiskSzego3_fst`,
  `admitsCompletePickFactor_polydiskSzego3_fst`, `bidiskBergman2`,
  `deBrangesRovnyakKernel_bidiskBergman2_fst`, `admitsCompletePickFactor_bidiskBergman2_fst`:
  coordinate-projection examples on `𝔻³` and `𝔻²`.

## Source correspondence

In `deBR.tex` (`arXiv:2606.09680v1`):

- Section 1.2 (`L180–183`): `polydiskSzego3`, `admitsCompletePickFactor_polydiskSzego3_fst`,
  `bidiskBergman2`, `admitsCompletePickFactor_bidiskBergman2_fst`.
- Section 2, Theorem 2.1 (`\label{T:ADP}`, `L234–252`):
  `isCompletePickKernel_deBrangesRovnyak_iff`.
- Section 2, Theorem 2.3 (`\label{T:Main}`,
  `L259–443`): `auxFeatureG`, `auxFeatureF`, `one_sub_inner_auxFeatureG_add_auxFeatureF`,
  `AdmitsCompletePickFactor`, `AdmitsOperatorInterpolation`, `AdmitsAuxiliaryCompletePick`,
  `completePickFactor_vec_iff_operatorInterpolation`,
  `operatorInterpolation_iff_auxiliaryCompletePick_vec`,
  `deBrangesRovnyak_completePickFactor_tfae`.
- Section 2, Remark 2.5 (`\label{R:ADP}`, `L454–504`): `adpBlockLift`, `adp_from_mainTheorem`.

## Formalization Notes

- Errata Item 1 (`README.md#formalization-notes`): in
  `deBR.tex` (`arXiv:2606.09680v1`, Theorem 2.3(2), `L270–290`),
  the displayed statement omits the contractivity condition `‖Ψ(z)‖ ≤ 1` for `z ∈ 𝔻`, although
  the proof of `(1) ⇒ (2)` (`L395–397`) explicitly establishes contractivity via the realization
  formula and the proof of `(2) ⇒ (1)` (`L411`) explicitly invokes contractivity of `Ψ`. Without
  contractivity, `(2) ⇒ (1)` fails; `AdmitsOperatorInterpolation` includes
  `∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1`.
-/

public section

open Metric Set
open scoped InnerProductSpace

namespace Papers.arxiv_2606_09680

universe u

/-! ### Auxiliary feature maps and inner product identities -/

/-- Auxiliary input feature map `g̃(x) = (1, w(x) ⊗ g(x))` in `ℂ ⊕₂ (W ⊗̂ G)`. -/
noncomputable def auxFeatureG {X W G : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (w : X → W) (g : X → G) (x : X) : WithLp 2 (ℂ × HilbertTensor ℂ W G) :=
  WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (w x) (g x))

lemma auxFeatureG_def {X W G : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (w : X → W) (g : X → G) :
    auxFeatureG w g = fun x ↦ WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (w x) (g x)) := by rfl

@[simp, grind =]
lemma auxFeatureG_apply {X W G : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (w : X → W) (g : X → G) (x : X) :
    auxFeatureG w g x = WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (w x) (g x)) := by rfl

/-- Auxiliary output feature map `f̃(x) = (w(x), w(x) ⊗ f(x))` in `W ⊕₂ (W ⊗̂ F)`. -/
noncomputable def auxFeatureF {X W F : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (w : X → W) (f : X → F) (x : X) : WithLp 2 (W × HilbertTensor ℂ W F) :=
  WithLp.toLp 2 (w x, HilbertTensor.tmul ℂ (w x) (f x))

lemma auxFeatureF_def {X W F : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (w : X → W) (f : X → F) :
    auxFeatureF w f = fun x ↦ WithLp.toLp 2 (w x, HilbertTensor.tmul ℂ (w x) (f x)) := by rfl

@[simp, grind =]
lemma auxFeatureF_apply {X W F : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (w : X → W) (f : X → F) (x : X) :
    auxFeatureF w f x = WithLp.toLp 2 (w x, HilbertTensor.tmul ℂ (w x) (f x)) := by rfl

/-- Algebraic factorization identity
`1 - ⟪g̃ y, g̃ x⟫_ℂ + ⟪f̃ y, f̃ x⟫_ℂ = ⟪w y, w x⟫_ℂ * (1 - ⟪g y, g x⟫_ℂ + ⟪f y, f x⟫_ℂ)`. -/
theorem one_sub_inner_auxFeatureG_add_auxFeatureF {X W F G : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (w : X → W) (f : X → F) (g : X → G) (x y : X) :
    1 - ⟪auxFeatureG w g y, auxFeatureG w g x⟫_ℂ + ⟪auxFeatureF w f y, auxFeatureF w f x⟫_ℂ =
      ⟪w y, w x⟫_ℂ * (1 - ⟪g y, g x⟫_ℂ + ⟪f y, f x⟫_ℂ) := by
  simp only [auxFeatureG_apply, auxFeatureF_apply, WithLp.prod_inner_apply,
    HilbertTensor.inner_tmul, RCLike.inner_apply, map_one]
  ring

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

private lemma one_sub_inner_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a b : H} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 1 - ⟪b, a⟫_ℂ ≠ 0 := by
  intro h0
  have heq : ⟪b, a⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
  have hlt : ‖⟪b, a⟫_ℂ‖ < 1 := by
    calc ‖⟪b, a⟫_ℂ‖ ≤ ‖b‖ * ‖a‖ := norm_inner_le_norm b a
      _ < 1 * 1 := mul_lt_mul'' hb ha (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma isNormalizedAt_deBrangesRovnyakKernel {X : Type*} {x₀ : X} {k : X → X → ℂ}
    (hk_norm : IsNormalizedAt k x₀) {φ : X → ℂ} (hφ0 : φ x₀ = 0) :
    IsNormalizedAt (deBrangesRovnyakKernel φ k) x₀ :=
  isNormalizedAt_iff.mpr fun x ↦ by
    simp [deBrangesRovnyakKernel_apply, hφ0, hk_norm.apply_right x]

private lemma inv_re_pos_of_posSemidef {X : Type*} {k : X → X → ℂ}
    (hk_psd : IsPosSemidefKernel k) (hk_nv : IsNonvanishingKernel k) (x : X) :
    0 < ((k x x)⁻¹).re := by
  have hdiag_im : (k x x).im = 0 := hk_psd.diag_im_zero x
  have hdiag_pos : 0 < (k x x).re := hk_psd.diag_re_pos_of_ne_zero (hk_nv.apply x x)
  rw [Complex.inv_re, Complex.normSq_apply, hdiag_im, mul_zero, add_zero]
  exact div_pos hdiag_pos (mul_pos hdiag_pos hdiag_pos)

/-! ### Complete Pick characterization of de Branges--Rovnyak kernels -/

/-- **Ahmed--Das--Panja complete Pick characterization**: for a non-vanishing positive
semi-definite kernel `k` normalized at `x₀` satisfying
`1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ` and `φ : X → ℂ` with `‖φ x‖ < 1` and `φ x₀ = 0`,
`deBrangesRovnyakKernel φ k` is a complete Pick kernel if and only if there exists a contractive
holomorphic operator-valued function `Ψ : ℂ → (G →L[ℂ] WithLp 2 (ℂ × F))` on `Metric.ball 0 1`
such that `Ψ (φ x) (g x) = (φ x, f x)` for all `x : X`. -/
theorem isCompletePickKernel_deBrangesRovnyak_iff {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk_psd : IsPosSemidefKernel k) (hk_nv : IsNonvanishingKernel k)
    (hk_norm : IsNormalizedAt k x₀) {F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {f : X → F} {g : X → G}
    (hk_eq : ∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ)
    {φ : X → ℂ} (hφ : ∀ x : X, ‖φ x‖ < 1) (hφ0 : φ x₀ = 0) :
    IsCompletePickKernel (deBrangesRovnyakKernel φ k) ↔
      ∃ Ψ : ℂ → (G →L[ℂ] WithLp 2 (ℂ × F)),
        DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1) ∧
          ∀ x : X, Ψ (φ x) (g x) = WithLp.toLp 2 (φ x, f x) := by
  have hdbr_norm : IsNormalizedAt (deBrangesRovnyakKernel φ k) x₀ :=
    isNormalizedAt_deBrangesRovnyakKernel hk_norm hφ0
  constructor
  · intro hcp
    have hncp := (hdbr_norm.isCompletePickKernel_iff).mp hcp
    rcases isNormalizedCompletePickKernel_iff.mp hncp with ⟨U, _, _, _, u, _, hu, heq⟩
    let ξ₁ : X → WithLp 2 (G × U) := fun x ↦ WithLp.toLp 2 (g x, φ x • u x)
    let ξ₂ : X → WithLp 2 (WithLp 2 (ℂ × F) × U) :=
      fun x ↦ WithLp.toLp 2 (WithLp.toLp 2 (φ x, f x), u x)
    have hgram : ∀ x y : X, ⟪ξ₁ y, ξ₁ x⟫_ℂ = ⟪ξ₂ y, ξ₂ x⟫_ℂ := by
      intro x y
      have hne_u : 1 - ⟪u y, u x⟫_ℂ ≠ 0 := one_sub_inner_ne_zero (hu x) (hu y)
      have hkxy : k x y ≠ 0 := hk_nv.apply x y
      have hdbr := heq x y
      rw [deBrangesRovnyakKernel_apply] at hdbr
      have hmul1 : (1 - φ x * starRingEnd ℂ (φ y)) * k x y * (1 - ⟪u y, u x⟫_ℂ) = 1 := by
        rw [hdbr, inv_mul_cancel₀ hne_u]
      have hmul2 : (1 - φ x * starRingEnd ℂ (φ y)) * (1 - ⟪u y, u x⟫_ℂ) = (k x y)⁻¹ := by
        calc (1 - φ x * starRingEnd ℂ (φ y)) * (1 - ⟪u y, u x⟫_ℂ)
            = ((1 - φ x * starRingEnd ℂ (φ y)) * k x y * (1 - ⟪u y, u x⟫_ℂ)) * (k x y)⁻¹ := by
                field_simp [hkxy]
          _ = (k x y)⁻¹ := by rw [hmul1, one_mul]
      have hkinv : (k x y)⁻¹ = 1 - ⟪g y, g x⟫_ℂ + ⟪f y, f x⟫_ℂ := by
        linear_combination -(hk_eq x y)
      rw [hkinv] at hmul2
      simp only [ξ₁, ξ₂, WithLp.prod_inner_apply, inner_smul_left, inner_smul_right,
        RCLike.inner_apply]
      linear_combination hmul2
    obtain ⟨V, hV_norm, hV_eval⟩ := exists_contractive_lurking_isometry hgram
    let A := block11 V
    let B := block12 V
    let C := block21 V
    let D := block22 V
    have hblk_eq : blockOp A B C D = V := blockOp_blocks V
    have hblk_norm : ‖blockOp A B C D‖ ≤ 1 := hblk_eq.symm ▸ hV_norm
    have hD : ‖D‖ ≤ 1 := norm_block22_le_one hblk_norm
    refine ⟨realization1D A B C D, differentiableOn_realization1D A B C hD,
      fun z hz ↦ norm_realization1D_le_one hblk_norm hz, fun x ↦ ?_⟩
    exact (realization1D_eval_of_blockOp hD (hφ x) (by rw [hblk_eq]; exact hV_eval x)).2
  · rintro ⟨Ψ, hΨ_diff, hΨ_norm, hΨ_eval⟩
    have hsp := isPosSemidefKernel_schurPick hΨ_diff hΨ_norm hφ g
    have hKu_psd : IsPosSemidefKernel fun x y ↦ 1 - (deBrangesRovnyakKernel φ k x y)⁻¹ := by
      refine hsp.congr fun x y ↦ ?_
      have hne_φ : 1 - φ x * starRingEnd ℂ (φ y) ≠ 0 := one_sub_mul_conj_ne_zero (hφ x) (hφ y)
      have hkxy : k x y ≠ 0 := hk_nv.apply x y
      rw [hΨ_eval y, hΨ_eval x, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
        RCLike.inner_apply, deBrangesRovnyakKernel_apply]
      have hgf : ⟪g y, g x⟫_ℂ - (φ x * starRingEnd ℂ (φ y) + ⟪f y, f x⟫_ℂ) =
          (1 - φ x * starRingEnd ℂ (φ y)) - (k x y)⁻¹ := by
        linear_combination -(hk_eq x y)
      rw [hgf]
      field_simp [hne_φ, hkxy]
    obtain ⟨U, _, _, _, u, hu⟩ := exists_kolmogorov_decomposition hKu_psd
    have hu0 : u x₀ = 0 := by
      have h0 : ⟪u x₀, u x₀⟫_ℂ = 0 := by
        rw [← hu x₀ x₀, hdbr_norm.apply_diag, inv_one, sub_self]
      exact inner_self_eq_zero.mp h0
    have hunorm : ∀ x : X, ‖u x‖ < 1 := by
      intro x
      have h1 := congr_arg Complex.re (hu x x)
      have huxx : (⟪u x, u x⟫_ℂ).re = ‖u x‖ ^ 2 := by
        have h' : ⟪u x, u x⟫_ℂ = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
        rw [h', Complex.ofReal_re]
      have hφxx : 1 - φ x * starRingEnd ℂ (φ x) = (((1 - ‖φ x‖ ^ 2 : ℝ)) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      have hφ_pos : 0 < 1 - ‖φ x‖ ^ 2 := by nlinarith [norm_nonneg (φ x), hφ x]
      have hk_pos : 0 < ((k x x)⁻¹).re := inv_re_pos_of_posSemidef hk_psd hk_nv x
      have hdbr_inv_re : ((deBrangesRovnyakKernel φ k x x)⁻¹).re =
          ((k x x)⁻¹).re / (1 - ‖φ x‖ ^ 2) := by
        rw [deBrangesRovnyakKernel_apply, hφxx, mul_inv, ← div_eq_inv_mul, Complex.div_ofReal_re]
      rw [Complex.sub_re, Complex.one_re, huxx, hdbr_inv_re] at h1
      have hpos : 0 < ((k x x)⁻¹).re / (1 - ‖φ x‖ ^ 2) := div_pos hk_pos hφ_pos
      nlinarith [norm_nonneg (u x)]
    have hncp : IsNormalizedCompletePickKernel x₀ (deBrangesRovnyakKernel φ k) := by
      refine isNormalizedCompletePickKernel_iff.mpr
        ⟨U, inferInstance, inferInstance, inferInstance, u, hu0, hunorm, fun x y ↦ ?_⟩
      have hxy : 1 - ⟪u y, u x⟫_ℂ = (deBrangesRovnyakKernel φ k x y)⁻¹ := by
        linear_combination hu x y
      rw [hxy, inv_inv]
    exact hncp.isCompletePickKernel

/-! ### Unitary equivalence `V ⊗̂ (ℂ ⊕₂ F) ≃ₗᵢ V ⊕₂ (V ⊗̂ F)` -/

section TensorSumIso

private noncomputable def tensorSumFwd (V F : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    HilbertTensor ℂ V (WithLp 2 (ℂ × F)) →L[ℂ] WithLp 2 (V × HilbertTensor ℂ V F) :=
  lpInlL V (HilbertTensor ℂ V F) ∘L
      (HilbertTensor.ridIsometry ℂ V).toLinearIsometry.toContinuousLinearMap ∘L
      HilbertTensor.mapL (.id ℂ V) (WithLp.fstL 2 ℂ ℂ F) +
    lpInrL V (HilbertTensor ℂ V F) ∘L
      HilbertTensor.mapL (.id ℂ V) (WithLp.sndL 2 ℂ ℂ F)

private lemma tensorSumFwd_tmul {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (v : V) (p : WithLp 2 (ℂ × F)) :
    tensorSumFwd V F (HilbertTensor.tmul ℂ v p) =
      WithLp.toLp 2 (p.fst • v, HilbertTensor.tmul ℂ v p.snd) := by
  apply (WithLp.equiv 2 _).injective
  ext <;> simp [tensorSumFwd]

private noncomputable def tensorSumBwd (V F : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    WithLp 2 (V × HilbertTensor ℂ V F) →L[ℂ] HilbertTensor ℂ V (WithLp 2 (ℂ × F)) :=
  HilbertTensor.mapL (.id ℂ V) (lpInlL ℂ F) ∘L
      (HilbertTensor.ridIsometry ℂ V).symm.toLinearIsometry.toContinuousLinearMap ∘L
      WithLp.fstL 2 ℂ V (HilbertTensor ℂ V F) +
    HilbertTensor.mapL (.id ℂ V) (lpInrL ℂ F) ∘L
      WithLp.sndL 2 ℂ V (HilbertTensor ℂ V F)

private lemma tensorSumBwd_comp_fwd (V F : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    tensorSumBwd V F ∘L tensorSumFwd V F = .id ℂ (HilbertTensor ℂ V (WithLp 2 (ℂ × F))) := by
  refine HilbertTensor.hom_ext fun v p ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, tensorSumFwd_tmul,
    tensorSumBwd, add_apply, WithLp.fstL_apply, WithLp.toLp_fst, WithLp.sndL_apply,
    WithLp.toLp_snd, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, map_smul, HilbertTensor.ridIsometry_symm_apply,
    HilbertTensor.mapL_tmul, lpInlL_apply, lpInrL_apply, ← HilbertTensor.tmul_smul,
    ← HilbertTensor.tmul_add]
  congr 1
  apply (WithLp.equiv 2 _).injective
  ext <;> simp

private lemma tensorSumFwd_comp_bwd (V F : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    tensorSumFwd V F ∘L tensorSumBwd V F = .id ℂ (WithLp 2 (V × HilbertTensor ℂ V F)) := by
  have hinl : (tensorSumFwd V F ∘L tensorSumBwd V F) ∘L lpInlL V (HilbertTensor ℂ V F) =
      lpInlL V (HilbertTensor ℂ V F) := by
    ext v
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [tensorSumBwd, tensorSumFwd_tmul]
  have hinr : (tensorSumFwd V F ∘L tensorSumBwd V F) ∘L lpInrL V (HilbertTensor ℂ V F) =
      lpInrL V (HilbertTensor ℂ V F) := by
    refine HilbertTensor.hom_ext fun v y ↦ ?_
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [tensorSumBwd, tensorSumFwd_tmul]
  ext q
  have hq : q = lpInlL V (HilbertTensor ℂ V F) q.fst + lpInrL V (HilbertTensor ℂ V F) q.snd :=
    (WithLp.equiv 2 _).injective (by ext <;> simp)
  conv_lhs => rw [hq, map_add]
  have h1 := DFunLike.congr_fun hinl q.fst
  have h2 := DFunLike.congr_fun hinr q.snd
  simp only [ContinuousLinearMap.comp_apply] at h1 h2 ⊢
  rw [h1, h2, ← hq]
  rfl

private lemma inner_tensorSumFwd {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (z₁ z₂ : HilbertTensor ℂ V (WithLp 2 (ℂ × F))) :
    ⟪tensorSumFwd V F z₁, tensorSumFwd V F z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ := by
  have hpure : ∀ (v₁ v₂ : V) (p₁ p₂ : WithLp 2 (ℂ × F)),
      ⟪tensorSumFwd V F (HilbertTensor.tmul ℂ v₁ p₁),
          tensorSumFwd V F (HilbertTensor.tmul ℂ v₂ p₂)⟫_ℂ =
        ⟪HilbertTensor.tmul ℂ v₁ p₁, HilbertTensor.tmul ℂ v₂ p₂⟫_ℂ := by
    intro v₁ v₂ p₁ p₂
    rw [tensorSumFwd_tmul, tensorSumFwd_tmul, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
      inner_smul_left, inner_smul_right, HilbertTensor.inner_tmul, HilbertTensor.inner_tmul,
      WithLp.prod_inner_apply, RCLike.inner_apply]
    dsimp only [WithLp.fst, WithLp.snd]
    ring
  have hleft_pure : ∀ (v₁ : V) (p₁ : WithLp 2 (ℂ × F))
      (w : HilbertTensor ℂ V (WithLp 2 (ℂ × F))),
      ⟪tensorSumFwd V F (HilbertTensor.tmul ℂ v₁ p₁), tensorSumFwd V F w⟫_ℂ =
        ⟪HilbertTensor.tmul ℂ v₁ p₁, w⟫_ℂ := by
    intro v₁ p₁ w
    have hSL : (innerSL ℂ (tensorSumFwd V F (HilbertTensor.tmul ℂ v₁ p₁))).comp
        (tensorSumFwd V F) = innerSL ℂ (HilbertTensor.tmul ℂ v₁ p₁) :=
      HilbertTensor.hom_ext fun v₂ p₂ ↦ hpure v₁ v₂ p₁ p₂
    exact DFunLike.congr_fun hSL w
  have hright_pure : ∀ (w : HilbertTensor ℂ V (WithLp 2 (ℂ × F)))
      (v₂ : V) (p₂ : WithLp 2 (ℂ × F)),
      ⟪tensorSumFwd V F w, tensorSumFwd V F (HilbertTensor.tmul ℂ v₂ p₂)⟫_ℂ =
        ⟪w, HilbertTensor.tmul ℂ v₂ p₂⟫_ℂ := by
    intro w v₂ p₂
    rw [← inner_conj_symm (tensorSumFwd V F w) (tensorSumFwd V F (HilbertTensor.tmul ℂ v₂ p₂)),
      hleft_pure v₂ p₂ w, inner_conj_symm]
  have hSL : (innerSL ℂ (tensorSumFwd V F z₁)).comp (tensorSumFwd V F) = innerSL ℂ z₁ :=
    HilbertTensor.hom_ext fun v₂ p₂ ↦ hright_pure z₁ v₂ p₂
  exact DFunLike.congr_fun hSL z₂

private noncomputable def tensorSumIso (V F : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    HilbertTensor ℂ V (WithLp 2 (ℂ × F)) ≃ₗᵢ[ℂ] WithLp 2 (V × HilbertTensor ℂ V F) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (tensorSumFwd V F).toLinearMap (tensorSumBwd V F).toLinearMap
    (LinearMap.ext fun q ↦ DFunLike.congr_fun (tensorSumFwd_comp_bwd V F) q)
    (LinearMap.ext fun p ↦ DFunLike.congr_fun (tensorSumBwd_comp_fwd V F) p)
  norm_map' z := by
    have hin := congr_arg Complex.re (inner_tensorSumFwd z z)
    have h1 : (⟪tensorSumFwd V F z, tensorSumFwd V F z⟫_ℂ).re = ‖tensorSumFwd V F z‖ ^ 2 := by
      have h' : ⟪tensorSumFwd V F z, tensorSumFwd V F z⟫_ℂ =
          ((‖tensorSumFwd V F z‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [h', Complex.ofReal_re]
    have h2 : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := by
      have h' : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [h', Complex.ofReal_re]
    change ‖tensorSumFwd V F z‖ = ‖z‖
    rw [h1, h2] at hin
    nlinarith [norm_nonneg (tensorSumFwd V F z), norm_nonneg z]

private lemma tensorSumIso_tmul {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (v : V) (c : ℂ) (y : F) :
    tensorSumIso V F (HilbertTensor.tmul ℂ v (WithLp.toLp 2 (c, y))) =
      WithLp.toLp 2 (c • v, HilbertTensor.tmul ℂ v y) :=
  tensorSumFwd_tmul v (WithLp.toLp 2 (c, y))

private noncomputable def targetSumIso (V F : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × F))) ≃ₗᵢ[ℂ]
      WithLp 2 (ℂ × WithLp 2 (V × HilbertTensor ℂ V F)) where
  toLinearEquiv :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.fst, tensorSumIso V F p.snd)
      invFun := fun q ↦ WithLp.toLp 2 (q.fst, (tensorSumIso V F).symm q.snd)
      left_inv := fun _ ↦ (WithLp.equiv 2 _).injective (by ext <;> simp)
      right_inv := fun _ ↦ (WithLp.equiv 2 _).injective (by ext <;> simp)
      map_add' := fun _ _ ↦ (WithLp.equiv 2 _).injective (by ext <;> simp)
      map_smul' := fun _ _ ↦ (WithLp.equiv 2 _).injective (by ext <;> simp) }
  norm_map' p := by
    let q := WithLp.toLp 2 (p.fst, tensorSumIso V F p.snd)
    change ‖q‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2 q,
      WithLp.prod_norm_sq_eq_of_L2 p]
    simp [q]

private lemma targetSumIso_apply {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (c : ℂ) (t : HilbertTensor ℂ V (WithLp 2 (ℂ × F))) :
    targetSumIso V F (WithLp.toLp 2 (c, t)) = WithLp.toLp 2 (c, tensorSumIso V F t) := rfl

private lemma targetSumIso_symm_apply {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (c : ℂ) (q : WithLp 2 (V × HilbertTensor ℂ V F)) :
    (targetSumIso V F).symm (WithLp.toLp 2 (c, q)) =
      WithLp.toLp 2 (c, (tensorSumIso V F).symm q) := rfl

end TensorSumIso

/-! ### Main three-way equivalence for complete Pick factors -/

/-- A de Branges--Rovnyak kernel `deBrangesRovnyakKernel φ k` admits a complete Pick factor at
basepoint `x₀ : X` if there exist a non-vanishing positive semi-definite kernel `ℓ` normalized at
`x₀`, a Hilbert space `U`, and a map `u : X → U` with `‖u x‖ < 1` such that
`deBrangesRovnyakKernel φ k x y = ℓ x y / (1 - ⟪u y, u x⟫_ℂ)` for all `x, y : X`. -/
def AdmitsCompletePickFactor {X : Type u} (x₀ : X) (φ : X → ℂ) (k : X → X → ℂ) : Prop :=
  ∃ (ℓ : X → X → ℂ) (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U)
    (_ : CompleteSpace U) (u : X → U),
    IsPosSemidefKernel ℓ ∧ IsNonvanishingKernel ℓ ∧ IsNormalizedAt ℓ x₀ ∧
      (∀ x : X, ‖u x‖ < 1) ∧
      ∀ x y : X, deBrangesRovnyakKernel φ k x y = ℓ x y / (1 - ⟪u y, u x⟫_ℂ)

lemma admitsCompletePickFactor_def {X : Type u} (x₀ : X) (φ : X → ℂ) (k : X → X → ℂ) :
    AdmitsCompletePickFactor x₀ φ k =
      (∃ (ℓ : X → X → ℂ) (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U)
        (_ : CompleteSpace U) (u : X → U),
        IsPosSemidefKernel ℓ ∧ IsNonvanishingKernel ℓ ∧ IsNormalizedAt ℓ x₀ ∧
          (∀ x : X, ‖u x‖ < 1) ∧
          ∀ x y : X, deBrangesRovnyakKernel φ k x y = ℓ x y / (1 - ⟪u y, u x⟫_ℂ)) := by rfl

@[simp, grind =]
lemma admitsCompletePickFactor_iff {X : Type u} {x₀ : X} {φ : X → ℂ} {k : X → X → ℂ} :
    AdmitsCompletePickFactor x₀ φ k ↔
      ∃ (ℓ : X → X → ℂ) (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U)
        (_ : CompleteSpace U) (u : X → U),
        IsPosSemidefKernel ℓ ∧ IsNonvanishingKernel ℓ ∧ IsNormalizedAt ℓ x₀ ∧
          (∀ x : X, ‖u x‖ < 1) ∧
          ∀ x y : X, deBrangesRovnyakKernel φ k x y = ℓ x y / (1 - ⟪u y, u x⟫_ℂ) := by rfl

/-- When `k` and `ℓ` are normalized at `x₀` and `φ x₀ = 0`, any complete Pick factorization
`deBrangesRovnyakKernel φ k x y = ℓ x y / (1 - ⟪u y, u x⟫_ℂ)` automatically forces `u x₀ = 0`. -/
theorem basepoint_eq_zero_of_deBrangesRovnyak_factor {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x₀ : X} {k ℓ : X → X → ℂ} {φ : X → ℂ} {u : X → H}
    (hk_norm : IsNormalizedAt k x₀) (hφ0 : φ x₀ = 0) (hℓ_norm : IsNormalizedAt ℓ x₀)
    (hfac : ∀ x y : X, deBrangesRovnyakKernel φ k x y = ℓ x y / (1 - ⟪u y, u x⟫_ℂ)) :
    u x₀ = 0 := by
  have h00 := hfac x₀ x₀
  rw [deBrangesRovnyakKernel_apply, hφ0, hk_norm.apply_diag, hℓ_norm.apply_diag] at h00
  simp only [zero_mul, sub_zero, mul_one, one_div] at h00
  have hinv : 1 - ⟪u x₀, u x₀⟫_ℂ = 1 := by
    simpa using (congr_arg Inv.inv h00).symm
  have hinner : ⟪u x₀, u x₀⟫_ℂ = 0 := by linear_combination -hinv
  exact inner_self_eq_zero.mp hinner

/-- Operator-valued holomorphic interpolation condition in completed Hilbert tensor products:
there exist a Hilbert space `V`, a non-vanishing map `v : X → V` normalized at `x₀`, and a
contractive holomorphic `Ψ : ℂ → (ℂ ⊕₂ (V ⊗̂ G) →L[ℂ] ℂ ⊕₂ (V ⊗̂ (ℂ ⊕₂ F)))` on `Metric.ball 0 1`
mapping `(1, v(x) ⊗ g(x)) ↦ (φ(x), v(x) ⊗ (1, f(x)))` at `φ(x)`. -/
def AdmitsOperatorInterpolation {X F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (x₀ : X) (f : X → F) (g : X → G) (φ : X → ℂ) : Prop :=
  ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
    (v : X → V)
    (Ψ : ℂ → (WithLp 2 (ℂ × HilbertTensor ℂ V G) →L[ℂ]
      WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × F))))),
    IsNonvanishingVec v ∧ IsNormalizedVecAt v x₀ ∧
      DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1) ∧
      ∀ x : X,
        Ψ (φ x) (WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (v x) (g x))) =
          WithLp.toLp 2 (φ x, HilbertTensor.tmul ℂ (v x) (WithLp.toLp 2 (1, f x)))

lemma admitsOperatorInterpolation_def {X F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (x₀ : X) (f : X → F) (g : X → G) (φ : X → ℂ) :
    AdmitsOperatorInterpolation x₀ f g φ =
      (∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
        (v : X → V)
        (Ψ : ℂ → (WithLp 2 (ℂ × HilbertTensor ℂ V G) →L[ℂ]
          WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × F))))),
        IsNonvanishingVec v ∧ IsNormalizedVecAt v x₀ ∧
          DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1) ∧
          ∀ x : X,
            Ψ (φ x) (WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (v x) (g x))) =
              WithLp.toLp 2 (φ x, HilbertTensor.tmul ℂ (v x) (WithLp.toLp 2 (1, f x)))) := by rfl

@[simp, grind =]
lemma admitsOperatorInterpolation_iff {X F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {x₀ : X} {f : X → F} {g : X → G} {φ : X → ℂ} :
    AdmitsOperatorInterpolation x₀ f g φ ↔
      ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
        (v : X → V)
        (Ψ : ℂ → (WithLp 2 (ℂ × HilbertTensor ℂ V G) →L[ℂ]
          WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × F))))),
        IsNonvanishingVec v ∧ IsNormalizedVecAt v x₀ ∧
          DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1) ∧
          ∀ x : X,
            Ψ (φ x) (WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (v x) (g x))) =
              WithLp.toLp 2 (φ x, HilbertTensor.tmul ℂ (v x) (WithLp.toLp 2 (1, f x))) := by rfl

/-- Auxiliary complete Pick kernel condition: there exist a Hilbert space `W`, a non-vanishing
map `w : X → W` normalized at `x₀`, and a non-vanishing positive semi-definite kernel `k_tilde`
normalized at `x₀` satisfying
`1 - (k_tilde x y)⁻¹ = ⟪auxFeatureG w g y, auxFeatureG w g x⟫_ℂ -
  ⟪auxFeatureF w f y, auxFeatureF w f x⟫_ℂ`
such that `deBrangesRovnyakKernel φ k_tilde` is a complete Pick kernel. -/
def AdmitsAuxiliaryCompletePick {X F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (x₀ : X) (f : X → F) (g : X → G) (φ : X → ℂ) : Prop :=
  ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : CompleteSpace W)
    (w : X → W) (k_tilde : X → X → ℂ),
    IsNonvanishingVec w ∧ IsNormalizedVecAt w x₀ ∧
      IsPosSemidefKernel k_tilde ∧ IsNonvanishingKernel k_tilde ∧ IsNormalizedAt k_tilde x₀ ∧
      (∀ x y : X, 1 - (k_tilde x y)⁻¹ =
        ⟪auxFeatureG w g y, auxFeatureG w g x⟫_ℂ - ⟪auxFeatureF w f y, auxFeatureF w f x⟫_ℂ) ∧
      IsCompletePickKernel (deBrangesRovnyakKernel φ k_tilde)

lemma admitsAuxiliaryCompletePick_def {X F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (x₀ : X) (f : X → F) (g : X → G) (φ : X → ℂ) :
    AdmitsAuxiliaryCompletePick x₀ f g φ =
      (∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : CompleteSpace W)
        (w : X → W) (k_tilde : X → X → ℂ),
        IsNonvanishingVec w ∧ IsNormalizedVecAt w x₀ ∧
          IsPosSemidefKernel k_tilde ∧ IsNonvanishingKernel k_tilde ∧ IsNormalizedAt k_tilde x₀ ∧
          (∀ x y : X, 1 - (k_tilde x y)⁻¹ =
            ⟪auxFeatureG w g y, auxFeatureG w g x⟫_ℂ - ⟪auxFeatureF w f y, auxFeatureF w f x⟫_ℂ) ∧
          IsCompletePickKernel (deBrangesRovnyakKernel φ k_tilde)) := by rfl

@[simp, grind =]
lemma admitsAuxiliaryCompletePick_iff {X F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {x₀ : X} {f : X → F} {g : X → G} {φ : X → ℂ} :
    AdmitsAuxiliaryCompletePick x₀ f g φ ↔
      ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : CompleteSpace W)
        (w : X → W) (k_tilde : X → X → ℂ),
        IsNonvanishingVec w ∧ IsNormalizedVecAt w x₀ ∧
          IsPosSemidefKernel k_tilde ∧ IsNonvanishingKernel k_tilde ∧ IsNormalizedAt k_tilde x₀ ∧
          (∀ x y : X, 1 - (k_tilde x y)⁻¹ =
            ⟪auxFeatureG w g y, auxFeatureG w g x⟫_ℂ - ⟪auxFeatureF w f y, auxFeatureF w f x⟫_ℂ) ∧
          IsCompletePickKernel (deBrangesRovnyakKernel φ k_tilde) := by rfl

/-- Any non-vanishing kernel `k_tilde` satisfying the auxiliary difference-of-inner-products
identity for `(w, f, g)` is uniquely given by `k_tilde x y = k x y / ⟪w y, w x⟫_ℂ`. -/
theorem auxKernel_eq_div_inner {X W F G : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {k k_tilde : X → X → ℂ} (hk_nv : IsNonvanishingKernel k)
    (hk_tilde_nv : IsNonvanishingKernel k_tilde)
    {f : X → F} {g : X → G}
    (hk_eq : ∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ)
    {w : X → W} (hw_nv : IsNonvanishingVec w)
    (hk_tilde_eq : ∀ x y : X, 1 - (k_tilde x y)⁻¹ =
      ⟪auxFeatureG w g y, auxFeatureG w g x⟫_ℂ - ⟪auxFeatureF w f y, auxFeatureF w f x⟫_ℂ)
    (x y : X) :
    k_tilde x y = k x y / ⟪w y, w x⟫_ℂ := by
  have hkinv : 1 - ⟪g y, g x⟫_ℂ + ⟪f y, f x⟫_ℂ = (k x y)⁻¹ := by
    linear_combination hk_eq x y
  have hktinv : (k_tilde x y)⁻¹ = ⟪w y, w x⟫_ℂ * (k x y)⁻¹ := by
    calc (k_tilde x y)⁻¹
        = 1 - ⟪auxFeatureG w g y, auxFeatureG w g x⟫_ℂ +
            ⟪auxFeatureF w f y, auxFeatureF w f x⟫_ℂ := by
          linear_combination -(hk_tilde_eq x y)
      _ = ⟪w y, w x⟫_ℂ * (1 - ⟪g y, g x⟫_ℂ + ⟪f y, f x⟫_ℂ) :=
          one_sub_inner_auxFeatureG_add_auxFeatureF w f g x y
      _ = ⟪w y, w x⟫_ℂ * (k x y)⁻¹ := by rw [hkinv]
  have hkt_ne : k_tilde x y ≠ 0 := hk_tilde_nv.apply x y
  have hk_ne : k x y ≠ 0 := hk_nv.apply x y
  have hw_ne : ⟪w y, w x⟫_ℂ ≠ 0 := hw_nv.apply x y
  have hinv := congr_arg Inv.inv hktinv
  rw [inv_inv, mul_inv, inv_inv] at hinv
  rw [hinv, div_eq_mul_inv, mul_comm]

/-- Factor-specific equivalence for a fixed non-vanishing feature map `v : X → V`:
`deBrangesRovnyakKernel φ k` factors as `⟪v y, v x⟫_ℂ / (1 - ⟪u y, u x⟫_ℂ)` with `‖u x‖ < 1` if
and only if there exists a contractive holomorphic operator-valued function `Ψ` on
`Metric.ball 0 1` interpolating `(1, v(x) ⊗ g(x)) ↦ (φ(x), v(x) ⊗ (1, f(x)))` at `φ(x)`. -/
theorem completePickFactor_vec_iff_operatorInterpolation {X : Type u} {k : X → X → ℂ}
    (hk_psd : IsPosSemidefKernel k) (hk_nv : IsNonvanishingKernel k)
    {F G V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {f : X → F} {g : X → G}
    (hk_eq : ∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ)
    {φ : X → ℂ} (hφ : ∀ x : X, ‖φ x‖ < 1)
    {v : X → V} (hv_nv : IsNonvanishingVec v) :
    (∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
        (u : X → U),
        (∀ x : X, ‖u x‖ < 1) ∧
          ∀ x y : X, deBrangesRovnyakKernel φ k x y = ⟪v y, v x⟫_ℂ / (1 - ⟪u y, u x⟫_ℂ)) ↔
      ∃ Ψ : ℂ → (WithLp 2 (ℂ × HilbertTensor ℂ V G) →L[ℂ]
          WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × F)))),
        DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1) ∧
          ∀ x : X,
            Ψ (φ x) (WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (v x) (g x))) =
              WithLp.toLp 2 (φ x, HilbertTensor.tmul ℂ (v x) (WithLp.toLp 2 (1, f x))) := by
  constructor
  · rintro ⟨U, _, _, _, u, hu, hfac⟩
    let ξ₁ : X → WithLp 2 (WithLp 2 (ℂ × HilbertTensor ℂ V G) × U) :=
      fun x ↦ WithLp.toLp 2 (WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (v x) (g x)), φ x • u x)
    let ξ₂ : X → WithLp 2 (WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × F))) × U) :=
      fun x ↦ WithLp.toLp 2
        (WithLp.toLp 2 (φ x, HilbertTensor.tmul ℂ (v x) (WithLp.toLp 2 (1, f x))), u x)
    have hgram : ∀ x y : X, ⟪ξ₁ y, ξ₁ x⟫_ℂ = ⟪ξ₂ y, ξ₂ x⟫_ℂ := by
      intro x y
      have hne_u : 1 - ⟪u y, u x⟫_ℂ ≠ 0 := one_sub_inner_ne_zero (hu x) (hu y)
      have hkxy : k x y ≠ 0 := hk_nv.apply x y
      have hdbr := hfac x y
      rw [deBrangesRovnyakKernel_apply, eq_div_iff hne_u] at hdbr
      have hmul : (1 - φ x * starRingEnd ℂ (φ y)) * (1 - ⟪u y, u x⟫_ℂ) =
          ⟪v y, v x⟫_ℂ * (k x y)⁻¹ := by
        calc (1 - φ x * starRingEnd ℂ (φ y)) * (1 - ⟪u y, u x⟫_ℂ)
            = ((1 - φ x * starRingEnd ℂ (φ y)) * k x y * (1 - ⟪u y, u x⟫_ℂ)) * (k x y)⁻¹ := by
                field_simp [hkxy]
          _ = ⟪v y, v x⟫_ℂ * (k x y)⁻¹ := by rw [hdbr]
      have hkinv : (k x y)⁻¹ = 1 - ⟪g y, g x⟫_ℂ + ⟪f y, f x⟫_ℂ := by
        linear_combination -(hk_eq x y)
      rw [hkinv] at hmul
      simp only [ξ₁, ξ₂, WithLp.prod_inner_apply, HilbertTensor.inner_tmul, inner_smul_left,
        inner_smul_right, RCLike.inner_apply, map_one]
      linear_combination hmul
    obtain ⟨Wop, hW_norm, hW_eval⟩ := exists_contractive_lurking_isometry hgram
    let A := block11 Wop
    let B := block12 Wop
    let C := block21 Wop
    let D := block22 Wop
    have hblk_eq : blockOp A B C D = Wop := blockOp_blocks Wop
    have hblk_norm : ‖blockOp A B C D‖ ≤ 1 := hblk_eq.symm ▸ hW_norm
    have hD : ‖D‖ ≤ 1 := norm_block22_le_one hblk_norm
    refine ⟨realization1D A B C D, differentiableOn_realization1D A B C hD,
      fun z hz ↦ norm_realization1D_le_one hblk_norm hz, fun x ↦ ?_⟩
    exact (realization1D_eval_of_blockOp hD (hφ x) (by rw [hblk_eq]; exact hW_eval x)).2
  · rintro ⟨Ψ, hΨ_diff, hΨ_norm, hΨ_eval⟩
    let k' : X → X → ℂ := fun x y ↦ deBrangesRovnyakKernel φ k x y / ⟪v y, v x⟫_ℂ
    have hsp := isPosSemidefKernel_schurPick hΨ_diff hΨ_norm hφ (auxFeatureG v g)
    have hKu_psd : IsPosSemidefKernel fun x y ↦ 1 - (k' x y)⁻¹ := by
      refine hsp.congr fun x y ↦ ?_
      have hne_φ : 1 - φ x * starRingEnd ℂ (φ y) ≠ 0 := one_sub_mul_conj_ne_zero (hφ x) (hφ y)
      have hkxy : k x y ≠ 0 := hk_nv.apply x y
      have hvxy : ⟪v y, v x⟫_ℂ ≠ 0 := hv_nv.apply x y
      simp only [auxFeatureG_apply] at hsp ⊢
      rw [hΨ_eval y, hΨ_eval x]
      simp only [WithLp.prod_inner_apply, HilbertTensor.inner_tmul,
        RCLike.inner_apply, map_one, mul_one, k', deBrangesRovnyakKernel_apply]
      have hkinv : (k x y)⁻¹ = 1 - ⟪g y, g x⟫_ℂ + ⟪f y, f x⟫_ℂ := by
        linear_combination -(hk_eq x y)
      have hnum : (1 + ⟪v y, v x⟫_ℂ * ⟪g y, g x⟫_ℂ) -
          (φ x * starRingEnd ℂ (φ y) + ⟪v y, v x⟫_ℂ * (1 + ⟪f y, f x⟫_ℂ)) =
          (1 - φ x * starRingEnd ℂ (φ y)) - ⟪v y, v x⟫_ℂ * (k x y)⁻¹ := by
        rw [hkinv]
        ring
      rw [hnum]
      field_simp [hne_φ, hkxy, hvxy]
    obtain ⟨U, _, _, _, u, hu⟩ := exists_kolmogorov_decomposition hKu_psd
    have hunorm : ∀ x : X, ‖u x‖ < 1 := by
      intro x
      have h1 := congr_arg Complex.re (hu x x)
      have huxx : (⟪u x, u x⟫_ℂ).re = ‖u x‖ ^ 2 := by
        have h' : ⟪u x, u x⟫_ℂ = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
        rw [h', Complex.ofReal_re]
      have hvxx : ⟪v x, v x⟫_ℂ = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K]
      have hφxx : 1 - φ x * starRingEnd ℂ (φ x) = (((1 - ‖φ x‖ ^ 2 : ℝ)) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      have hφ_pos : 0 < 1 - ‖φ x‖ ^ 2 := by nlinarith [norm_nonneg (φ x), hφ x]
      have hv_pos : 0 < ‖v x‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hv_nv.apply_ne_zero x))
      have hk_pos : 0 < ((k x x)⁻¹).re := inv_re_pos_of_posSemidef hk_psd hk_nv x
      have hk'_inv : (k' x x)⁻¹ =
          ((‖v x‖ ^ 2 : ℝ) : ℂ) * (k x x)⁻¹ / (((1 - ‖φ x‖ ^ 2 : ℝ)) : ℂ) := by
        have hne_φ : 1 - φ x * starRingEnd ℂ (φ x) ≠ 0 := one_sub_mul_conj_ne_zero (hφ x) (hφ x)
        have hkxx : k x x ≠ 0 := hk_nv.apply x x
        have hvxx_ne : ⟪v x, v x⟫_ℂ ≠ 0 := hv_nv.apply x x
        dsimp [k']
        rw [deBrangesRovnyakKernel_apply]
        have htmp : (((1 - φ x * starRingEnd ℂ (φ x)) * k x x) / ⟪v x, v x⟫_ℂ)⁻¹ =
            ⟪v x, v x⟫_ℂ * (k x x)⁻¹ / (1 - φ x * starRingEnd ℂ (φ x)) := by
          field_simp [hne_φ, hkxx, hvxx_ne]
        rw [htmp, hvxx, hφxx]
      have hk'_re : ((k' x x)⁻¹).re = ‖v x‖ ^ 2 * ((k x x)⁻¹).re / (1 - ‖φ x‖ ^ 2) := by
        rw [hk'_inv, Complex.div_ofReal_re, Complex.re_ofReal_mul]
      rw [Complex.sub_re, Complex.one_re, huxx, hk'_re] at h1
      have hpos : 0 < ‖v x‖ ^ 2 * ((k x x)⁻¹).re / (1 - ‖φ x‖ ^ 2) :=
        div_pos (mul_pos hv_pos hk_pos) hφ_pos
      nlinarith [norm_nonneg (u x)]
    refine ⟨U, inferInstance, inferInstance, inferInstance, u, hunorm, fun x y ↦ ?_⟩
    have hvxy : ⟪v y, v x⟫_ℂ ≠ 0 := hv_nv.apply x y
    have hxy : 1 - ⟪u y, u x⟫_ℂ = (k' x y)⁻¹ := by linear_combination hu x y
    have hk'_eq : k' x y = (1 - ⟪u y, u x⟫_ℂ)⁻¹ := by rw [hxy, inv_inv]
    dsimp [k'] at hk'_eq
    rw [div_eq_iff hvxy] at hk'_eq
    rw [hk'_eq, mul_comm, ← div_eq_mul_inv]

/-- Factor-specific equivalence between operator-valued holomorphic interpolation and the
auxiliary complete Pick condition for a fixed non-vanishing feature map `v : X → V` normalized at
`x₀`, with auxiliary kernel `k_tilde(x, y) = k x y / ⟪v y, v x⟫_ℂ`. -/
theorem operatorInterpolation_iff_auxiliaryCompletePick_vec {X : Type u} {x₀ : X}
    {k : X → X → ℂ} (hk_psd : IsPosSemidefKernel k) (hk_nv : IsNonvanishingKernel k)
    (hk_norm : IsNormalizedAt k x₀) {F G V : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f : X → F} {g : X → G}
    (hk_eq : ∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ)
    {φ : X → ℂ} (hφ : ∀ x : X, ‖φ x‖ < 1) (hφ0 : φ x₀ = 0)
    {v : X → V} (hv_nv : IsNonvanishingVec v) (hv_norm : IsNormalizedVecAt v x₀) :
    (∃ Ψ : ℂ → (WithLp 2 (ℂ × HilbertTensor ℂ V G) →L[ℂ]
        WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × F)))),
      DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1) ∧
        ∀ x : X,
          Ψ (φ x) (WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (v x) (g x))) =
            WithLp.toLp 2 (φ x, HilbertTensor.tmul ℂ (v x) (WithLp.toLp 2 (1, f x)))) ↔
      (IsPosSemidefKernel (fun x y ↦ k x y / ⟪v y, v x⟫_ℂ) ∧
        IsCompletePickKernel (deBrangesRovnyakKernel φ fun x y ↦ k x y / ⟪v y, v x⟫_ℂ)) := by
  let k_tilde : X → X → ℂ := fun x y ↦ k x y / ⟪v y, v x⟫_ℂ
  have hkt_nv : IsNonvanishingKernel k_tilde :=
    isNonvanishingKernel_iff.mpr fun x y ↦ div_ne_zero (hk_nv.apply x y) (hv_nv.apply x y)
  have hkt_norm : IsNormalizedAt k_tilde x₀ :=
    isNormalizedAt_iff.mpr fun x ↦ by simp [k_tilde, hk_norm.apply_right x, hv_norm.apply x]
  have hkt_eq : ∀ x y : X, 1 - (k_tilde x y)⁻¹ =
      ⟪auxFeatureG v g y, auxFeatureG v g x⟫_ℂ - ⟪auxFeatureF v f y, auxFeatureF v f x⟫_ℂ := by
    intro x y
    have hk_ne : k x y ≠ 0 := hk_nv.apply x y
    have hv_ne : ⟪v y, v x⟫_ℂ ≠ 0 := hv_nv.apply x y
    have hkinv : (k x y)⁻¹ = 1 - ⟪g y, g x⟫_ℂ + ⟪f y, f x⟫_ℂ := by
      linear_combination -(hk_eq x y)
    have hkt_inv : (k_tilde x y)⁻¹ = ⟪v y, v x⟫_ℂ * (k x y)⁻¹ := by
      dsimp [k_tilde]
      field_simp [hk_ne, hv_ne]
    have haux := one_sub_inner_auxFeatureG_add_auxFeatureF v f g x y
    rw [hkt_inv, hkinv]
    linear_combination haux
  let Uiso := targetSumIso V F
  constructor
  · intro h2
    obtain ⟨U, _, _, _, u, hu, hfac⟩ :=
      (completePickFactor_vec_iff_operatorInterpolation hk_psd hk_nv hk_eq hφ hv_nv).mpr h2
    have hkt_psd : IsPosSemidefKernel k_tilde := by
      have hφ_psd : IsPosSemidefKernel fun x y ↦ (1 - φ x * starRingEnd ℂ (φ y))⁻¹ :=
        (isPosSemidefKernel_inv_one_sub_inner (H := ℂ) hφ).congr fun x y ↦ by
          simp [RCLike.inner_apply]
      have hu_psd : IsPosSemidefKernel fun x y ↦ (1 - ⟪u y, u x⟫_ℂ)⁻¹ :=
        isPosSemidefKernel_inv_one_sub_inner hu
      refine (hφ_psd.mul hu_psd).congr fun x y ↦ ?_
      have hne_φ : 1 - φ x * starRingEnd ℂ (φ y) ≠ 0 := one_sub_mul_conj_ne_zero (hφ x) (hφ y)
      have hv_ne : ⟪v y, v x⟫_ℂ ≠ 0 := hv_nv.apply x y
      have hne_u : 1 - ⟪u y, u x⟫_ℂ ≠ 0 := one_sub_inner_ne_zero (hu x) (hu y)
      have hdbr := hfac x y
      rw [deBrangesRovnyakKernel_apply, eq_div_iff hne_u] at hdbr
      dsimp [k_tilde]
      field_simp [hne_φ, hv_ne, hne_u]
      linear_combination -hdbr
    refine ⟨hkt_psd, (isCompletePickKernel_deBrangesRovnyak_iff hkt_psd hkt_nv hkt_norm hkt_eq
      hφ hφ0).mpr ?_⟩
    rcases h2 with ⟨Ψ, hΨ_diff, hΨ_norm, hΨ_eval⟩
    let L := Uiso.toLinearIsometry.toContinuousLinearMap
    let CL : (WithLp 2 (ℂ × HilbertTensor ℂ V G) →L[ℂ]
        WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × F)))) →L[ℂ]
        (WithLp 2 (ℂ × HilbertTensor ℂ V G) →L[ℂ]
          WithLp 2 (ℂ × WithLp 2 (V × HilbertTensor ℂ V F))) :=
      ContinuousLinearMap.compL ℂ _ _ _ L
    refine ⟨fun z ↦ L ∘L Ψ z, CL.differentiableOn.fun_comp hΨ_diff (mapsTo_univ _ _), ?_,
      fun x ↦ ?_⟩
    · intro z hz
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e ↦ ?_
      rw [ContinuousLinearMap.comp_apply, one_mul]
      calc ‖L (Ψ z e)‖ = ‖Ψ z e‖ := Uiso.norm_map _
        _ ≤ ‖Ψ z‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right (hΨ_norm z hz) (norm_nonneg e)
        _ = ‖e‖ := one_mul _
    · change Uiso (Ψ (φ x) (auxFeatureG v g x)) = WithLp.toLp 2 (φ x, auxFeatureF v f x)
      rw [auxFeatureG_apply, hΨ_eval x, targetSumIso_apply, tensorSumIso_tmul, one_smul,
        auxFeatureF_apply]
  · rintro ⟨hkt_psd, hcp⟩
    obtain ⟨Ψ_tilde, hΨ_diff, hΨ_norm, hΨ_eval⟩ :=
      (isCompletePickKernel_deBrangesRovnyak_iff hkt_psd hkt_nv hkt_norm hkt_eq hφ hφ0).mp hcp
    let Linv := Uiso.symm.toLinearIsometry.toContinuousLinearMap
    let CLinv : (WithLp 2 (ℂ × HilbertTensor ℂ V G) →L[ℂ]
        WithLp 2 (ℂ × WithLp 2 (V × HilbertTensor ℂ V F))) →L[ℂ]
        (WithLp 2 (ℂ × HilbertTensor ℂ V G) →L[ℂ]
          WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × F)))) :=
      ContinuousLinearMap.compL ℂ _ _ _ Linv
    refine ⟨fun z ↦ Linv ∘L Ψ_tilde z, CLinv.differentiableOn.fun_comp hΨ_diff (mapsTo_univ _ _),
      ?_, fun x ↦ ?_⟩
    · intro z hz
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e ↦ ?_
      rw [ContinuousLinearMap.comp_apply, one_mul]
      calc ‖Linv (Ψ_tilde z e)‖ = ‖Ψ_tilde z e‖ := Uiso.symm.norm_map _
        _ ≤ ‖Ψ_tilde z‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right (hΨ_norm z hz) (norm_nonneg e)
        _ = ‖e‖ := one_mul _
    · change Uiso.symm (Ψ_tilde (φ x) (WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (v x) (g x)))) = _
      rw [← auxFeatureG_apply, hΨ_eval x, targetSumIso_symm_apply]
      congr 2
      apply (tensorSumIso V F).injective
      rw [LinearIsometryEquiv.apply_symm_apply, tensorSumIso_tmul, one_smul, auxFeatureF_apply]

/-- **Main theorem**: for a non-vanishing positive semi-definite kernel `k` normalized at `x₀`
with `1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ` and `φ : X → ℂ` satisfying `‖φ x‖ < 1` and
`φ x₀ = 0`, the following three conditions are equivalent:
1. `AdmitsCompletePickFactor x₀ φ k`: `k^φ` factors as `ℓ / (1 - ⟪u y, u x⟫_ℂ)` with `ℓ`
   positive semi-definite, non-vanishing, and normalized at `x₀` and `‖u x‖ < 1`.
2. `AdmitsOperatorInterpolation x₀ f g φ`: contractive holomorphic operator-valued interpolation
   `Ψ(φ(x)) (1, v(x) ⊗ g(x)) = (φ(x), v(x) ⊗ (1, f(x)))` on `Metric.ball 0 1`.
3. `AdmitsAuxiliaryCompletePick x₀ f g φ`: complete Pick property of `deBrangesRovnyakKernel φ k̃`
   for an auxiliary kernel `k̃` associated to `(w, f̃, g̃)`. -/
theorem deBrangesRovnyak_completePickFactor_tfae {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk_psd : IsPosSemidefKernel k) (hk_nv : IsNonvanishingKernel k)
    (hk_norm : IsNormalizedAt k x₀) {F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {f : X → F} {g : X → G}
    (hk_eq : ∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ)
    {φ : X → ℂ} (hφ : ∀ x : X, ‖φ x‖ < 1) (hφ0 : φ x₀ = 0) :
    List.TFAE
      [AdmitsCompletePickFactor x₀ φ k,
       AdmitsOperatorInterpolation x₀ f g φ,
       AdmitsAuxiliaryCompletePick x₀ f g φ] := by
  tfae_have 1 → 2 := by
    rintro ⟨ℓ, U, i1, i2, i3, u, hℓ_psd, hℓ_nv, hℓ_norm, hu, hfac⟩
    obtain ⟨V, _, _, _, v, hv⟩ := exists_kolmogorov_decomposition hℓ_psd
    have hv_nv : IsNonvanishingVec v :=
      isNonvanishingVec_iff.mpr fun x y ↦ hv x y ▸ hℓ_nv.apply x y
    have hv_norm : IsNormalizedVecAt v x₀ :=
      isNormalizedVecAt_iff.mpr fun x ↦ (hv x x₀).symm.trans (hℓ_norm.apply_right x)
    obtain ⟨Ψ, hΨ_diff, hΨ_norm, hΨ_eval⟩ :=
      (completePickFactor_vec_iff_operatorInterpolation hk_psd hk_nv hk_eq hφ hv_nv).mp
        ⟨U, i1, i2, i3, u, hu, fun x y ↦ by rw [hfac x y, hv x y]⟩
    exact ⟨V, inferInstance, inferInstance, inferInstance, v, Ψ, hv_nv, hv_norm, hΨ_diff,
      hΨ_norm, hΨ_eval⟩
  tfae_have 2 → 3 := by
    rintro ⟨V, _, _, _, v, Ψ, hv_nv, hv_norm, hΨ_diff, hΨ_norm, hΨ_eval⟩
    obtain ⟨hkt_psd, hcp⟩ :=
      (operatorInterpolation_iff_auxiliaryCompletePick_vec hk_psd hk_nv hk_norm hk_eq hφ hφ0
        hv_nv hv_norm).mp ⟨Ψ, hΨ_diff, hΨ_norm, hΨ_eval⟩
    let k_tilde : X → X → ℂ := fun x y ↦ k x y / ⟪v y, v x⟫_ℂ
    have hkt_nv : IsNonvanishingKernel k_tilde :=
      isNonvanishingKernel_iff.mpr fun x y ↦ div_ne_zero (hk_nv.apply x y) (hv_nv.apply x y)
    have hkt_norm : IsNormalizedAt k_tilde x₀ :=
      isNormalizedAt_iff.mpr fun x ↦ by simp [k_tilde, hk_norm.apply_right x, hv_norm.apply x]
    have hkt_eq : ∀ x y : X, 1 - (k_tilde x y)⁻¹ =
        ⟪auxFeatureG v g y, auxFeatureG v g x⟫_ℂ - ⟪auxFeatureF v f y, auxFeatureF v f x⟫_ℂ := by
      intro x y
      have hk_ne : k x y ≠ 0 := hk_nv.apply x y
      have hv_ne : ⟪v y, v x⟫_ℂ ≠ 0 := hv_nv.apply x y
      have hkinv : (k x y)⁻¹ = 1 - ⟪g y, g x⟫_ℂ + ⟪f y, f x⟫_ℂ := by
        linear_combination -(hk_eq x y)
      have hkt_inv : (k_tilde x y)⁻¹ = ⟪v y, v x⟫_ℂ * (k x y)⁻¹ := by
        dsimp [k_tilde]
        field_simp [hk_ne, hv_ne]
      have haux := one_sub_inner_auxFeatureG_add_auxFeatureF v f g x y
      rw [hkt_inv, hkinv]
      linear_combination haux
    exact ⟨V, inferInstance, inferInstance, inferInstance, v, k_tilde, hv_nv, hv_norm, hkt_psd,
      hkt_nv, hkt_norm, hkt_eq, hcp⟩
  tfae_have 3 → 1 := by
    rintro ⟨W, _, _, _, w, k_tilde, hw_nv, hw_norm, hkt_psd, hkt_nv, _, hkt_eq, hcp⟩
    have hkt_avatar : ∀ x y : X, k_tilde x y = k x y / ⟪w y, w x⟫_ℂ :=
      auxKernel_eq_div_inner hk_nv hkt_nv hk_eq hw_nv hkt_eq
    have h2 := (operatorInterpolation_iff_auxiliaryCompletePick_vec hk_psd hk_nv hk_norm hk_eq
      hφ hφ0 hw_nv hw_norm).mpr
      ⟨hkt_psd.congr hkt_avatar, hcp.congr fun x y ↦ by simp [hkt_avatar x y]⟩
    obtain ⟨U, i1, i2, i3, u, hu, hfac⟩ :=
      (completePickFactor_vec_iff_operatorInterpolation hk_psd hk_nv hk_eq hφ hw_nv).mpr h2
    exact ⟨fun x y ↦ ⟪w y, w x⟫_ℂ, U, i1, i2, i3, u, isPosSemidefKernel_inner w,
      hw_nv.isNonvanishingKernel, hw_norm.isNormalizedAt, hu, hfac⟩
  tfae_finish

/-- Equivalence between admitting a complete Pick factor and operator-valued holomorphic
interpolation in completed Hilbert tensor products. -/
theorem admitsCompletePickFactor_iff_operatorInterpolation {X : Type u} {x₀ : X}
    {k : X → X → ℂ} (hk_psd : IsPosSemidefKernel k) (hk_nv : IsNonvanishingKernel k)
    (hk_norm : IsNormalizedAt k x₀) {F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {f : X → F} {g : X → G}
    (hk_eq : ∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ)
    {φ : X → ℂ} (hφ : ∀ x : X, ‖φ x‖ < 1) (hφ0 : φ x₀ = 0) :
    AdmitsCompletePickFactor x₀ φ k ↔ AdmitsOperatorInterpolation x₀ f g φ :=
  (deBrangesRovnyak_completePickFactor_tfae hk_psd hk_nv hk_norm hk_eq hφ hφ0).out 1 2

/-- Equivalence between admitting a complete Pick factor and the complete Pick property of the
auxiliary de Branges--Rovnyak kernel. -/
theorem admitsCompletePickFactor_iff_auxiliaryCompletePick {X : Type u} {x₀ : X}
    {k : X → X → ℂ} (hk_psd : IsPosSemidefKernel k) (hk_nv : IsNonvanishingKernel k)
    (hk_norm : IsNormalizedAt k x₀) {F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {f : X → F} {g : X → G}
    (hk_eq : ∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ)
    {φ : X → ℂ} (hφ : ∀ x : X, ‖φ x‖ < 1) (hφ0 : φ x₀ = 0) :
    AdmitsCompletePickFactor x₀ φ k ↔ AdmitsAuxiliaryCompletePick x₀ f g φ :=
  (deBrangesRovnyak_completePickFactor_tfae hk_psd hk_nv hk_norm hk_eq hφ hφ0).out 1 3

/-- Equivalence between operator-valued holomorphic interpolation in completed Hilbert tensor
products and the complete Pick property of the auxiliary de Branges--Rovnyak kernel. -/
theorem admitsOperatorInterpolation_iff_auxiliaryCompletePick {X : Type u} {x₀ : X}
    {k : X → X → ℂ} (hk_psd : IsPosSemidefKernel k) (hk_nv : IsNonvanishingKernel k)
    (hk_norm : IsNormalizedAt k x₀) {F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {f : X → F} {g : X → G}
    (hk_eq : ∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ)
    {φ : X → ℂ} (hφ : ∀ x : X, ‖φ x‖ < 1) (hφ0 : φ x₀ = 0) :
    AdmitsOperatorInterpolation x₀ f g φ ↔ AdmitsAuxiliaryCompletePick x₀ f g φ :=
  (deBrangesRovnyak_completePickFactor_tfae hk_psd hk_nv hk_norm hk_eq hφ hφ0).out 2 3

/-! ### Recovering complete Pick sufficiency via the `3 × 2` block lift -/

/-- Block operator lift `Ψ ↦ Ψ̃` sending `Ψ : ℂ → (G →L[ℂ] ℂ ⊕₂ F)` to the operator family
`[[0, Ψ₁(z)], [1, 0], [0, Ψ₂(z)]]` on `ℂ ⊕₂ (ℂ ⊗̂ G) → ℂ ⊕₂ (ℂ ⊗̂ (ℂ ⊕₂ F))` corresponding to
`(V, v) = (ℂ, 1)`. -/
noncomputable def adpBlockLift {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (Ψ : ℂ → (G →L[ℂ] WithLp 2 (ℂ × F))) (z : ℂ) :
    WithLp 2 (ℂ × HilbertTensor ℂ ℂ G) →L[ℂ]
      WithLp 2 (ℂ × HilbertTensor ℂ ℂ (WithLp 2 (ℂ × F))) :=
  blockOp 0
    (WithLp.fstL 2 ℂ ℂ F ∘L Ψ z ∘L
      (HilbertTensor.lidIsometry ℂ G).toLinearIsometry.toContinuousLinearMap)
    ((HilbertTensor.lidIsometry ℂ (WithLp 2 (ℂ × F))).symm.toLinearIsometry.toContinuousLinearMap
      ∘L lpInlL ℂ F)
    ((HilbertTensor.lidIsometry ℂ (WithLp 2 (ℂ × F))).symm.toLinearIsometry.toContinuousLinearMap
      ∘L lpInrL ℂ F ∘L WithLp.sndL 2 ℂ ℂ F ∘L Ψ z ∘L
      (HilbertTensor.lidIsometry ℂ G).toLinearIsometry.toContinuousLinearMap)

lemma adpBlockLift_def {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (Ψ : ℂ → (G →L[ℂ] WithLp 2 (ℂ × F))) (z : ℂ) :
    adpBlockLift Ψ z =
      blockOp 0
        (WithLp.fstL 2 ℂ ℂ F ∘L Ψ z ∘L
          (HilbertTensor.lidIsometry ℂ G).toLinearIsometry.toContinuousLinearMap)
        ((HilbertTensor.lidIsometry ℂ
            (WithLp 2 (ℂ × F))).symm.toLinearIsometry.toContinuousLinearMap ∘L lpInlL ℂ F)
        ((HilbertTensor.lidIsometry ℂ
            (WithLp 2 (ℂ × F))).symm.toLinearIsometry.toContinuousLinearMap ∘L
          lpInrL ℂ F ∘L WithLp.sndL 2 ℂ ℂ F ∘L Ψ z ∘L
          (HilbertTensor.lidIsometry ℂ G).toLinearIsometry.toContinuousLinearMap) := by rfl

@[simp, grind =]
lemma adpBlockLift_apply {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (Ψ : ℂ → (G →L[ℂ] WithLp 2 (ℂ × F))) (z c : ℂ) (t : HilbertTensor ℂ ℂ G) :
    adpBlockLift Ψ z (WithLp.toLp 2 (c, t)) =
      WithLp.toLp 2 ((Ψ z (HilbertTensor.lidIsometry ℂ G t)).fst,
        HilbertTensor.tmul ℂ 1
          (WithLp.toLp 2 (c, (Ψ z (HilbertTensor.lidIsometry ℂ G t)).snd))) := by
  rw [adpBlockLift_def, blockOp_apply]
  simp only [zero_apply, zero_add, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    WithLp.fstL_apply, WithLp.sndL_apply, lpInlL_apply, lpInrL_apply,
    HilbertTensor.lidIsometry_symm_apply, ← HilbertTensor.tmul_add]
  congr 3
  apply (WithLp.equiv 2 _).injective
  ext <;> simp

/-- If `Ψ` is holomorphic on `s`, then `adpBlockLift Ψ` is holomorphic on `s`. -/
theorem differentiableOn_adpBlockLift {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {Ψ : ℂ → (G →L[ℂ] WithLp 2 (ℂ × F))} {s : Set ℂ} (hΨ : DifferentiableOn ℂ Ψ s) :
    DifferentiableOn ℂ (adpBlockLift Ψ) s := by
  let H_out := HilbertTensor ℂ ℂ (WithLp 2 (ℂ × F))
  let E_in := WithLp 2 (ℂ × HilbertTensor ℂ ℂ G)
  let E_out := WithLp 2 (ℂ × H_out)
  let inlOut : ℂ →L[ℂ] E_out :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H_out).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℂ ℂ H_out
  let inrOut : H_out →L[ℂ] E_out :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H_out).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℂ ℂ H_out
  let P_in : E_in →L[ℂ] G :=
    (HilbertTensor.lidIsometry ℂ G).toLinearIsometry.toContinuousLinearMap ∘L
      WithLp.sndL 2 ℂ ℂ (HilbertTensor ℂ ℂ G)
  let Q₁ : WithLp 2 (ℂ × F) →L[ℂ] E_out :=
    inlOut ∘L WithLp.fstL 2 ℂ ℂ F +
      inrOut ∘L
        (HilbertTensor.lidIsometry ℂ
          (WithLp 2 (ℂ × F))).symm.toLinearIsometry.toContinuousLinearMap ∘L
        lpInrL ℂ F ∘L WithLp.sndL 2 ℂ ℂ F
  let Q₀ : E_in →L[ℂ] E_out :=
    inrOut ∘L
      (HilbertTensor.lidIsometry ℂ
        (WithLp 2 (ℂ × F))).symm.toLinearIsometry.toContinuousLinearMap ∘L
      lpInlL ℂ F ∘L WithLp.fstL 2 ℂ ℂ (HilbertTensor ℂ ℂ G)
  have heq : adpBlockLift Ψ = fun z ↦ Q₀ + (Q₁ ∘L Ψ z) ∘L P_in := by
    ext z p
    have hp : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
    rw [hp, adpBlockLift_apply]
    apply (WithLp.equiv 2 _).injective
    ext
    · change (Ψ z (HilbertTensor.lidIsometry ℂ G p.snd)).fst =
        0 + ((Ψ z (HilbertTensor.lidIsometry ℂ G p.snd)).fst + 0)
      ring
    · change HilbertTensor.tmul ℂ 1
          (WithLp.toLp 2 (p.fst, (Ψ z (HilbertTensor.lidIsometry ℂ G p.snd)).snd)) =
        (HilbertTensor.lidIsometry ℂ (WithLp 2 (ℂ × F))).symm (lpInlL ℂ F p.fst) +
          (0 + (HilbertTensor.lidIsometry ℂ (WithLp 2 (ℂ × F))).symm
            (lpInrL ℂ F (Ψ z (HilbertTensor.lidIsometry ℂ G p.snd)).snd))
      rw [zero_add, lpInlL_apply, lpInrL_apply, HilbertTensor.lidIsometry_symm_apply,
        HilbertTensor.lidIsometry_symm_apply, ← HilbertTensor.tmul_add]
      congr 1
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
  rw [heq]
  let M : (G →L[ℂ] WithLp 2 (ℂ × F)) →L[ℂ] (E_in →L[ℂ] E_out) :=
    Q₁.postcomp E_in ∘L P_in.precomp (WithLp 2 (ℂ × F))
  have hM0 : DifferentiableOn ℂ (fun z ↦ M (Ψ z)) s :=
    M.differentiableOn.fun_comp hΨ (mapsTo_univ _ _)
  have hM : DifferentiableOn ℂ (fun z ↦ (Q₁ ∘L Ψ z) ∘L P_in) s :=
    hM0.congr fun z _ ↦ by
      ext p
      simp [M]
  intro z hz
  obtain ⟨f', hf'⟩ := hM z hz
  refine ⟨f', .of_isLittleOTVS ?_⟩
  exact hf'.isLittleOTVS.congr_left fun w ↦ by rw [add_sub_add_left_eq_sub]

/-- If `‖Ψ z‖ ≤ 1`, then `‖adpBlockLift Ψ z‖ ≤ 1`. -/
theorem norm_adpBlockLift_le_one {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {Ψ : ℂ → (G →L[ℂ] WithLp 2 (ℂ × F))} {z : ℂ} (hΨ : ‖Ψ z‖ ≤ 1) :
    ‖adpBlockLift Ψ z‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul]
  have hp : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
  let g := HilbertTensor.lidIsometry ℂ G p.snd
  have hg_norm : ‖g‖ = ‖p.snd‖ := (HilbertTensor.lidIsometry ℂ G).norm_map p.snd
  have hΨg : ‖Ψ z g‖ ≤ ‖g‖ := by
    calc ‖Ψ z g‖ ≤ ‖Ψ z‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hΨ (norm_nonneg g)
      _ = ‖g‖ := one_mul _
  have hΨg_sq : ‖(Ψ z g).fst‖ ^ 2 + ‖(Ψ z g).snd‖ ^ 2 ≤ ‖p.snd‖ ^ 2 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2 (Ψ z g), ← hg_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hΨg 2
  have hlhs : ‖adpBlockLift Ψ z p‖ ^ 2 =
      ‖(Ψ z g).fst‖ ^ 2 + (‖p.fst‖ ^ 2 + ‖(Ψ z g).snd‖ ^ 2) := by
    conv_lhs => rw [hp, adpBlockLift_apply]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, HilbertTensor.norm_tmul, norm_one, one_mul,
      WithLp.prod_norm_sq_eq_of_L2, g]
  have hrhs : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
  have hsq : ‖adpBlockLift Ψ z p‖ ^ 2 ≤ ‖p‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (adpBlockLift Ψ z p), norm_nonneg p]

/-- **Recovering complete Pick sufficiency from the main theorem**: given a contractive
holomorphic `Ψ : ℂ → (G →L[ℂ] WithLp 2 (ℂ × F))` on `Metric.ball 0 1` satisfying
`Ψ (φ x) (g x) = (φ x, f x)`, its `3 × 2` block lift `adpBlockLift Ψ` witnesses the operator
interpolation condition with `(V, v) = (ℂ, fun _ ↦ 1)`, and the factor-specific main equivalence
recovers `IsCompletePickKernel (deBrangesRovnyakKernel φ k)`. -/
theorem adp_from_mainTheorem {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk_psd : IsPosSemidefKernel k) (hk_nv : IsNonvanishingKernel k)
    (hk_norm : IsNormalizedAt k x₀) {F G : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {f : X → F} {g : X → G}
    (hk_eq : ∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ)
    {φ : X → ℂ} (hφ : ∀ x : X, ‖φ x‖ < 1) (hφ0 : φ x₀ = 0)
    (hΨ_ex : ∃ Ψ : ℂ → (G →L[ℂ] WithLp 2 (ℂ × F)),
      DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1) ∧
        ∀ x : X, Ψ (φ x) (g x) = WithLp.toLp 2 (φ x, f x)) :
    AdmitsOperatorInterpolation x₀ f g φ ∧
      IsCompletePickKernel (deBrangesRovnyakKernel φ k) := by
  rcases hΨ_ex with ⟨Ψ, hΨ_diff, hΨ_norm, hΨ_eval⟩
  have hv₁_nv : IsNonvanishingVec (fun _ : X ↦ (1 : ℂ)) :=
    isNonvanishingVec_iff.mpr fun _ _ ↦ by simp
  have hv₁_norm : IsNormalizedVecAt (fun _ : X ↦ (1 : ℂ)) x₀ :=
    isNormalizedVecAt_iff.mpr fun _ ↦ by simp
  have hlift_eval : ∀ x : X,
      adpBlockLift Ψ (φ x) (WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (1 : ℂ) (g x))) =
        WithLp.toLp 2 (φ x, HilbertTensor.tmul ℂ (1 : ℂ) (WithLp.toLp 2 (1, f x))) := by
    intro x
    rw [adpBlockLift_apply, HilbertTensor.lidIsometry_tmul, one_smul, hΨ_eval x]
    rfl
  obtain ⟨U, _, _, _, u, hu, hfac⟩ :=
    (completePickFactor_vec_iff_operatorInterpolation (X := X) (F := F) (G := G) (V := ℂ)
      hk_psd hk_nv hk_eq hφ hv₁_nv).mpr
      ⟨adpBlockLift Ψ, differentiableOn_adpBlockLift hΨ_diff,
        fun z hz ↦ norm_adpBlockLift_le_one (hΨ_norm z hz), hlift_eval⟩
  have hℓ1 : IsNormalizedAt (fun _ _ : X ↦ ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) x₀ :=
    hv₁_norm.isNormalizedAt
  have hu0 : u x₀ = 0 :=
    basepoint_eq_zero_of_deBrangesRovnyak_factor hk_norm hφ0 hℓ1 hfac
  have hncp : IsNormalizedCompletePickKernel x₀ (deBrangesRovnyakKernel φ k) := by
    refine isNormalizedCompletePickKernel_iff.mpr
      ⟨U, inferInstance, inferInstance, inferInstance, u, hu0, hu, fun x y ↦ ?_⟩
    rw [hfac x y]
    simp [div_eq_mul_inv]
  have hcp : IsCompletePickKernel (deBrangesRovnyakKernel φ k) := hncp.isCompletePickKernel
  have hadm_fac : AdmitsCompletePickFactor x₀ φ k := by
    refine admitsCompletePickFactor_iff.mpr
      ⟨fun _ _ ↦ 1, U, inferInstance, inferInstance, inferInstance, u,
        isPosSemidefKernel_const_one,
        isNonvanishingKernel_iff.mpr fun _ _ ↦ one_ne_zero,
        isNormalizedAt_iff.mpr fun _ ↦ rfl, hu, fun x y ↦ ?_⟩
    simpa using hfac x y
  exact ⟨(admitsCompletePickFactor_iff_operatorInterpolation hk_psd hk_nv hk_norm hk_eq
    hφ hφ0).mp hadm_fac, hcp⟩

/-! ### Coordinate-projection examples on the `3`-polydisk and `2`-bidisk -/

section CoordinateExamples

/-- The Szegő kernel `k₃(z, w) = s(z₁, w₁) s(z₂, w₂) s(z₃, w₃)` on the `3`-polydisk `𝔻³`. -/
noncomputable def polydiskSzego3
    (z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 × ball (0 : ℂ) 1) : ℂ :=
  szegoKernel z.1.1 w.1.1 * szegoKernel z.2.1.1 w.2.1.1 * szegoKernel z.2.2.1 w.2.2.1

lemma polydiskSzego3_def :
    polydiskSzego3 =
      fun z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 × ball (0 : ℂ) 1 ↦
        szegoKernel z.1.1 w.1.1 * szegoKernel z.2.1.1 w.2.1.1 * szegoKernel z.2.2.1 w.2.2.1 := by
  rfl

@[simp, grind =]
lemma polydiskSzego3_apply (z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 × ball (0 : ℂ) 1) :
    polydiskSzego3 z w =
      szegoKernel z.1.1 w.1.1 * szegoKernel z.2.1.1 w.2.1.1 * szegoKernel z.2.2.1 w.2.2.1 := by
  rfl

/-- For the first-coordinate projection `φ(z₁, z₂, z₃) = z₁` on `𝔻³`, the de Branges--Rovnyak
kernel of `polydiskSzego3` reduces to the product `s(z₂, w₂) s(z₃, w₃)`. -/
theorem deBrangesRovnyakKernel_polydiskSzego3_fst
    (z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 × ball (0 : ℂ) 1) :
    deBrangesRovnyakKernel (fun p ↦ p.1.1) polydiskSzego3 z w =
      szegoKernel z.2.1.1 w.2.1.1 * szegoKernel z.2.2.1 w.2.2.1 := by
  have hne : 1 - z.1.1 * starRingEnd ℂ w.1.1 ≠ 0 :=
    one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp z.1.2) (mem_ball_zero_iff.mp w.1.2)
  rw [deBrangesRovnyakKernel_apply, polydiskSzego3_apply, szegoKernel_apply z.1.1 w.1.1]
  field_simp [hne]

/-- On `𝔻³`, `deBrangesRovnyakKernel (fun p ↦ p.1.1) polydiskSzego3` admits the complete Pick
factor `s(z₃, w₃)` with positive semi-definite non-vanishing normalized factor `s(z₂, w₂)`. -/
theorem admitsCompletePickFactor_polydiskSzego3_fst :
    let d₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
    AdmitsCompletePickFactor (d₀, d₀, d₀) (fun p ↦ p.1.1) polydiskSzego3 := by
  intro d₀
  refine admitsCompletePickFactor_iff.mpr
    ⟨fun z w ↦ szegoKernel z.2.1.1 w.2.1.1, ℂ, inferInstance, inferInstance, inferInstance,
      fun z ↦ z.2.2.1,
      isPosSemidefKernel_szegoKernel.comp
        (fun z : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 × ball (0 : ℂ) 1 ↦ z.2.1),
      isNonvanishingKernel_iff.mpr fun z w ↦
        isNormalizedCompletePickKernel_szegoKernel.isNonvanishing.apply z.2.1 w.2.1,
      isNormalizedAt_iff.mpr fun z ↦ by simp [d₀, szegoKernel_apply],
      fun z ↦ mem_ball_zero_iff.mp z.2.2.2,
      fun z w ↦ ?_⟩
  rw [deBrangesRovnyakKernel_polydiskSzego3_fst, szegoKernel_apply z.2.2.1 w.2.2.1,
    RCLike.inner_apply, div_eq_mul_inv]

/-- The Bergman kernel `b₂(z, w) = s₂(z₁, w₁) s₂(z₂, w₂)` on the `2`-bidisk `𝔻²`. -/
noncomputable def bidiskBergman2 (z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1) : ℂ :=
  bergmanKernel z.1.1 w.1.1 * bergmanKernel z.2.1 w.2.1

lemma bidiskBergman2_def :
    bidiskBergman2 =
      fun z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 ↦
        bergmanKernel z.1.1 w.1.1 * bergmanKernel z.2.1 w.2.1 := by rfl

@[simp, grind =]
lemma bidiskBergman2_apply (z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1) :
    bidiskBergman2 z w = bergmanKernel z.1.1 w.1.1 * bergmanKernel z.2.1 w.2.1 := by rfl

/-- For the first-coordinate projection `φ(z₁, z₂) = z₁` on `𝔻²`, the de Branges--Rovnyak kernel
of `bidiskBergman2` factors as `(s(z₁, w₁) s(z₂, w₂)) s(z₂, w₂)`. -/
theorem deBrangesRovnyakKernel_bidiskBergman2_fst
    (z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1) :
    deBrangesRovnyakKernel (fun p ↦ p.1.1) bidiskBergman2 z w =
      (szegoKernel z.1.1 w.1.1 * szegoKernel z.2.1 w.2.1) * szegoKernel z.2.1 w.2.1 := by
  have hne1 : 1 - z.1.1 * starRingEnd ℂ w.1.1 ≠ 0 :=
    one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp z.1.2) (mem_ball_zero_iff.mp w.1.2)
  have hne2 : 1 - z.2.1 * starRingEnd ℂ w.2.1 ≠ 0 :=
    one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp z.2.2) (mem_ball_zero_iff.mp w.2.2)
  rw [deBrangesRovnyakKernel_apply, bidiskBergman2_apply, bergmanKernel_apply,
    bergmanKernel_apply, szegoKernel_apply, szegoKernel_apply]
  field_simp [hne1, hne2]

/-- On `𝔻²`, `deBrangesRovnyakKernel (fun p ↦ p.1.1) bidiskBergman2` admits the complete Pick
factor `s(z₂, w₂)` with positive semi-definite non-vanishing normalized factor
`s(z₁, w₁) s(z₂, w₂)`. -/
theorem admitsCompletePickFactor_bidiskBergman2_fst :
    let d₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
    AdmitsCompletePickFactor (d₀, d₀) (fun p ↦ p.1.1) bidiskBergman2 := by
  intro d₀
  have hℓ_psd : IsPosSemidefKernel
      (fun z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 ↦
        szegoKernel z.1.1 w.1.1 * szegoKernel z.2.1 w.2.1) :=
    (isPosSemidefKernel_szegoKernel.comp Prod.fst).mul
      (isPosSemidefKernel_szegoKernel.comp Prod.snd)
  have hℓ_nv : IsNonvanishingKernel
      (fun z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 ↦
        szegoKernel z.1.1 w.1.1 * szegoKernel z.2.1 w.2.1) :=
    isNonvanishingKernel_iff.mpr fun z w ↦
      mul_ne_zero
        (isNormalizedCompletePickKernel_szegoKernel.isNonvanishing.apply z.1 w.1)
        (isNormalizedCompletePickKernel_szegoKernel.isNonvanishing.apply z.2 w.2)
  have hℓ_norm : IsNormalizedAt
      (fun z w : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 ↦
        szegoKernel z.1.1 w.1.1 * szegoKernel z.2.1 w.2.1) (d₀, d₀) :=
    isNormalizedAt_iff.mpr fun z ↦ by simp [d₀, szegoKernel_apply]
  refine admitsCompletePickFactor_iff.mpr
    ⟨_, ℂ, inferInstance, inferInstance, inferInstance, fun z ↦ z.2.1,
      hℓ_psd, hℓ_nv, hℓ_norm, fun z ↦ mem_ball_zero_iff.mp z.2.2, fun z w ↦ ?_⟩
  rw [deBrangesRovnyakKernel_bidiskBergman2_fst, szegoKernel_apply z.2.1 w.2.1,
    RCLike.inner_apply, div_eq_mul_inv]

end CoordinateExamples

end Papers.arxiv_2606_09680
