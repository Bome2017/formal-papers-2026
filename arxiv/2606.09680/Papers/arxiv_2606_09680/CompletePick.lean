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

public import PaperLib.Analysis.ReproducingKernel.NevanlinnaPick
public import Papers.arxiv_2606_09680.Kernels
public import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Complete Pick Kernels, Classical Kernels, and Möbius Rescaling

This module defines normalized and general complete Pick kernels, bridges them to
`RKHS.IsNormalizedCompleteNPKernel`, proves basepoint normalization equivalence via Hilbert-ball
Möbius automorphisms, proves the Agler--McCarthy `1 - 1 / k ⪰ 0` criterion, defines
de Branges--Rovnyak kernels, Szegő-type kernels, and the Szegő and Bergman kernels on the unit
disk, and establishes Möbius rescaling invariance of complete Pick de Branges--Rovnyak kernels.

## Main declarations

- `IsNormalizedCompletePickKernel`, `IsCompletePickKernel`,
  `isNormalizedCompletePickKernel_iff_rkhs`: normalized and general complete Pick kernels and their
  equivalence with `RKHS.IsNormalizedCompleteNPKernel` for positive semi-definite kernels.
- `hilbertBallMobius`, `isCompletePickKernel_iff_isNormalizedCompletePickKernel`,
  `IsNormalizedAt.isCompletePickKernel_iff`: basepoint normalization equivalence.
- `isNormalizedCompletePickKernel_iff_posSemidef`: Agler--McCarthy positivity criterion.
- `deBrangesRovnyakKernel`, `szegoTypeKernel`, `szegoKernel`, `bergmanKernel`: classical kernels.
- `diskMoebius`, `deBrangesRovnyakKernel_comp_diskMoebius`,
  `isCompletePickKernel_deBrangesRovnyak_comp_diskMoebius_iff`: Möbius rescaling of
  de Branges--Rovnyak kernels.
- `bergmanKernel_decomposition`: difference-of-inner-products formula for `1 - (s₂(z, w))⁻¹`.

## Source correspondence

In `deBR.tex` (`arXiv:2606.09680v1`):

- Section 1.1 (`\label{CompletePick}`, Definition 1.1): `IsNormalizedCompletePickKernel`,
  `isNormalizedCompletePickKernel_iff_posSemidef`, `deBrangesRovnyakKernel`, `szegoTypeKernel`,
  `szegoKernel`, `bergmanKernel`.
- Section 2 (Remark 2.4 `\label{R:Normalization}`): `IsCompletePickKernel`,
  `isCompletePickKernel_iff_isNormalizedCompletePickKernel`,
  `isCompletePickKernel_deBrangesRovnyak_comp_diskMoebius_iff`.
- Section 3.2: `bergmanKernel_decomposition`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2606_09680

universe u

/-! ### Complete Pick kernels -/

/-- A kernel `k` on `X` is a normalized complete Pick kernel at `x₀ : X` if there exist a Hilbert
space `U` and a map `u : X → U` with `u x₀ = 0` and `‖u x‖ < 1` for all `x : X` such that
`k x y = (1 - ⟪u y, u x⟫_ℂ)⁻¹` for all `x, y : X`. -/
def IsNormalizedCompletePickKernel {X : Type u} (x₀ : X) (k : X → X → ℂ) : Prop :=
  ∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
    (u : X → U), u x₀ = 0 ∧ (∀ x : X, ‖u x‖ < 1) ∧ ∀ x y : X, k x y = (1 - ⟪u y, u x⟫_ℂ)⁻¹

lemma isNormalizedCompletePickKernel_def {X : Type u} (x₀ : X) (k : X → X → ℂ) :
    IsNormalizedCompletePickKernel x₀ k =
      (∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
        (u : X → U), u x₀ = 0 ∧ (∀ x : X, ‖u x‖ < 1) ∧
          ∀ x y : X, k x y = (1 - ⟪u y, u x⟫_ℂ)⁻¹) := by rfl

@[simp, grind =]
lemma isNormalizedCompletePickKernel_iff {X : Type u} {x₀ : X} {k : X → X → ℂ} :
    IsNormalizedCompletePickKernel x₀ k ↔
      ∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
        (u : X → U), u x₀ = 0 ∧ (∀ x : X, ‖u x‖ < 1) ∧
          ∀ x y : X, k x y = (1 - ⟪u y, u x⟫_ℂ)⁻¹ := by rfl

/-- A kernel `k` on `X` is a complete Pick kernel if there exist a Hilbert space `U`, a
non-vanishing scalar function `δ : X → ℂ`, and a map `u : X → U` with `‖u x‖ < 1` for all `x : X`
such that `k x y = δ x * conj (δ y) / (1 - ⟪u y, u x⟫_ℂ)` for all `x, y : X`. -/
def IsCompletePickKernel {X : Type u} (k : X → X → ℂ) : Prop :=
  ∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
    (δ : X → ℂ) (u : X → U),
    (∀ x : X, δ x ≠ 0) ∧ (∀ x : X, ‖u x‖ < 1) ∧
      ∀ x y : X, k x y = δ x * starRingEnd ℂ (δ y) / (1 - ⟪u y, u x⟫_ℂ)

lemma isCompletePickKernel_def {X : Type u} (k : X → X → ℂ) :
    IsCompletePickKernel k =
      (∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
        (δ : X → ℂ) (u : X → U),
        (∀ x : X, δ x ≠ 0) ∧ (∀ x : X, ‖u x‖ < 1) ∧
          ∀ x y : X, k x y = δ x * starRingEnd ℂ (δ y) / (1 - ⟪u y, u x⟫_ℂ)) := by rfl

@[simp, grind =]
lemma isCompletePickKernel_iff {X : Type u} {k : X → X → ℂ} :
    IsCompletePickKernel k ↔
      ∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
        (δ : X → ℂ) (u : X → U),
        (∀ x : X, δ x ≠ 0) ∧ (∀ x : X, ‖u x‖ < 1) ∧
          ∀ x y : X, k x y = δ x * starRingEnd ℂ (δ y) / (1 - ⟪u y, u x⟫_ℂ) := by rfl

lemma IsNormalizedCompletePickKernel.congr {X : Type u} {x₀ : X} {k₁ k₂ : X → X → ℂ}
    (hk : IsNormalizedCompletePickKernel x₀ k₁) (h : ∀ x y, k₁ x y = k₂ x y) :
    IsNormalizedCompletePickKernel x₀ k₂ := by
  rcases hk with ⟨U, i1, i2, i3, u, hu0, hu, heq⟩
  exact ⟨U, i1, i2, i3, u, hu0, hu, fun x y ↦ (h x y).symm.trans (heq x y)⟩

lemma IsCompletePickKernel.congr {X : Type u} {k₁ k₂ : X → X → ℂ}
    (hk : IsCompletePickKernel k₁) (h : ∀ x y, k₁ x y = k₂ x y) :
    IsCompletePickKernel k₂ := by
  rcases hk with ⟨U, i1, i2, i3, δ, u, hδ, hu, heq⟩
  exact ⟨U, i1, i2, i3, δ, u, hδ, hu, fun x y ↦ (h x y).symm.trans (heq x y)⟩

lemma IsNormalizedCompletePickKernel.isCompletePickKernel {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompletePickKernel x₀ k) : IsCompletePickKernel k := by
  rcases hk with ⟨U, _, _, _, u, _, hu, heq⟩
  refine ⟨U, inferInstance, inferInstance, inferInstance, fun _ ↦ 1, u,
    fun _ ↦ one_ne_zero, hu, fun x y ↦ ?_⟩
  simp [heq x y, div_eq_mul_inv]

lemma IsNormalizedCompletePickKernel.isNormalizedAt {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompletePickKernel x₀ k) : IsNormalizedAt k x₀ := by
  rcases hk with ⟨U, _, _, _, u, hu0, _, heq⟩
  exact isNormalizedAt_iff.mpr fun x ↦ by simp [heq x x₀, hu0]

lemma IsNormalizedCompletePickKernel.isNonvanishing {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompletePickKernel x₀ k) : IsNonvanishingKernel k := by
  rcases hk with ⟨U, _, _, _, u, _, hu, heq⟩
  exact (isNonvanishingKernel_inv_one_sub_inner hu).congr fun x y ↦ (heq x y).symm

lemma IsNormalizedCompletePickKernel.isPosSemidef {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompletePickKernel x₀ k) : IsPosSemidefKernel k := by
  rcases hk with ⟨U, _, _, _, u, _, hu, heq⟩
  exact (isPosSemidefKernel_inv_one_sub_inner hu).congr fun x y ↦ (heq x y).symm

/-- Equivalence between `IsNormalizedCompletePickKernel x₀ k` and the conjunction of positive
semi-definiteness with `RKHS.IsNormalizedCompleteNPKernel x₀ k`. -/
theorem isNormalizedCompletePickKernel_iff_rkhs {X : Type u} {x₀ : X} {k : X → X → ℂ} :
    IsNormalizedCompletePickKernel x₀ k ↔
      IsPosSemidefKernel k ∧ RKHS.IsNormalizedCompleteNPKernel x₀ k := by
  rw [RKHS.isNormalizedCompleteNPKernel_iff]
  constructor
  · intro hk
    refine ⟨hk.isPosSemidef, ?_⟩
    rcases hk with ⟨U, i1, i2, i3, u, hu0, hu, heq⟩
    refine ⟨U, i1, i2, i3, u, hu0, fun x y h0 ↦ ?_, heq⟩
    exact (isNonvanishingKernel_inv_one_sub_inner hu).apply x y (by simp [h0])
  · rintro ⟨hk_psd, U, i1, i2, i3, u, hu0, hne, heq⟩
    refine ⟨U, i1, i2, i3, u, hu0, fun x ↦ ?_, heq⟩
    have hkx_ne : k x x ≠ 0 := by
      rw [heq x x]
      exact inv_ne_zero (hne x x)
    have hkx_pos : 0 < (k x x).re := hk_psd.diag_re_pos_of_ne_zero hkx_ne
    have huxx : 1 - ⟪u x, u x⟫_ℂ = (((1 - ‖u x‖ ^ 2 : ℝ)) : ℂ) := by
      have h' : ⟪u x, u x⟫_ℂ = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [h']
      push_cast
      ring
    rw [heq x x, huxx, ← Complex.ofReal_inv, Complex.ofReal_re, inv_pos] at hkx_pos
    nlinarith [norm_nonneg (u x)]

lemma IsCompletePickKernel.isNonvanishing {X : Type u} {k : X → X → ℂ}
    (hk : IsCompletePickKernel k) : IsNonvanishingKernel k := by
  rcases hk with ⟨U, _, _, _, δ, u, hδ, hu, heq⟩
  refine isNonvanishingKernel_iff.mpr fun x y ↦ ?_
  rw [heq x y, div_eq_mul_inv]
  exact mul_ne_zero (mul_ne_zero (hδ x) (star_ne_zero.mpr (hδ y)))
    ((isNonvanishingKernel_inv_one_sub_inner hu).apply x y)

lemma IsCompletePickKernel.isPosSemidef {X : Type u} {k : X → X → ℂ}
    (hk : IsCompletePickKernel k) : IsPosSemidefKernel k := by
  rcases hk with ⟨U, _, _, _, δ, u, _, hu, heq⟩
  have h1 := isPosSemidefKernel_inner (fun x : X ↦ (δ x : ℂ))
  have h2 := isPosSemidefKernel_inv_one_sub_inner hu
  refine (h1.mul h2).congr fun x y ↦ ?_
  simp [heq, div_eq_mul_inv, RCLike.inner_apply, mul_comm]

lemma IsCompletePickKernel.mul_factor {X : Type u} {k : X → X → ℂ}
    (hk : IsCompletePickKernel k) {f : X → ℂ} (hf : ∀ x : X, f x ≠ 0) :
    IsCompletePickKernel fun x y ↦ f x * starRingEnd ℂ (f y) * k x y := by
  rcases hk with ⟨U, _, _, _, δ, u, hδ, hu, heq⟩
  refine ⟨U, inferInstance, inferInstance, inferInstance, fun x ↦ f x * δ x, u,
    fun x ↦ mul_ne_zero (hf x) (hδ x), hu, fun x y ↦ ?_⟩
  dsimp only
  rw [heq x y, map_mul]
  ring

section HilbertBallMobius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Automorphism of the open unit ball of a Hilbert space `H` sending `a` (`‖a‖ < 1`) to `0`. -/
noncomputable def hilbertBallMobius (a w : H) : H :=
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  (1 - ⟪a, w⟫_ℂ)⁻¹ • (a - (s : ℂ) • w - (((1 + s)⁻¹ : ℝ) * ⟪a, w⟫_ℂ) • a)

lemma hilbertBallMobius_def (a w : H) :
    hilbertBallMobius a w =
      let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
      (1 - ⟪a, w⟫_ℂ)⁻¹ • (a - (s : ℂ) • w - (((1 + s)⁻¹ : ℝ) * ⟪a, w⟫_ℂ) • a) := by rfl

lemma hilbertBallMobius_self {a : H} (ha : ‖a‖ < 1) : hilbertBallMobius a a = 0 := by
  have hs_sq : Real.sqrt (1 - ‖a‖ ^ 2) ^ 2 = 1 - ‖a‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg a])
  have hs_pos : 0 < Real.sqrt (1 - ‖a‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a])
  have h1s : (1 : ℝ) + Real.sqrt (1 - ‖a‖ ^ 2) ≠ 0 := by linarith
  simp only [hilbertBallMobius]
  have hinner : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hinner]
  set s := Real.sqrt (1 - ‖a‖ ^ 2)
  have hcomb : a - (s : ℂ) • a - (((1 + s)⁻¹ : ℝ) * ((‖a‖ ^ 2 : ℝ) : ℂ)) • a =
      (((1 - s - (1 + s)⁻¹ * ‖a‖ ^ 2 : ℝ)) : ℂ) • a := by
    rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      sub_smul, sub_smul, one_smul]
  have hcoeff : (1 : ℝ) - s - (1 + s)⁻¹ * ‖a‖ ^ 2 = 0 := by
    field_simp [h1s]
    linarith [hs_sq]
  rw [hcomb, hcoeff, Complex.ofReal_zero, zero_smul, smul_zero]

lemma inner_hilbertBallMobius {a w v : H} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) (hv : ‖v‖ < 1) :
    1 - ⟪hilbertBallMobius a w, hilbertBallMobius a v⟫_ℂ =
      (((1 - ‖a‖ ^ 2 : ℝ)) : ℂ) * (1 - ⟪w, v⟫_ℂ) /
        ((1 - ⟪w, a⟫_ℂ) * (1 - ⟪a, v⟫_ℂ)) := by
  set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_sq : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg a])
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a])
  have h1s : (1 : ℝ) + s ≠ 0 := by linarith
  set c : ℂ := (((1 + s)⁻¹ : ℝ) : ℂ)
  set Nw : H := a - (s : ℂ) • w - (c * ⟪a, w⟫_ℂ) • a
  set Nv : H := a - (s : ℂ) • v - (c * ⟪a, v⟫_ℂ) • a
  have haa : ⟪a, a⟫_ℂ = ((1 - s ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [h1]
    norm_cast
    linarith [hs_sq]
  have hc_real : starRingEnd ℂ c = c := Complex.conj_ofReal _
  have hwa : starRingEnd ℂ ⟪a, w⟫_ℂ = ⟪w, a⟫_ℂ := inner_conj_symm w a
  have hc1 : (((1 - s ^ 2 : ℝ)) : ℂ) * c = 1 - (s : ℂ) := by
    dsimp [c]
    norm_cast
    field_simp [h1s]
    ring
  have hc2 : (((1 - s ^ 2 : ℝ)) : ℂ) * (c * c) = (1 - (s : ℂ)) * c := by
    rw [← mul_assoc, hc1]
  have hc3 : (2 : ℂ) * (s : ℂ) * c + (1 - (s : ℂ)) * c = 1 := by
    dsimp [c]
    norm_cast
    field_simp [h1s]
    ring
  have hN : ⟪Nw, Nv⟫_ℂ =
      (1 - ⟪w, a⟫_ℂ) * (1 - ⟪a, v⟫_ℂ) - ((s ^ 2 : ℝ) : ℂ) * (1 - ⟪w, v⟫_ℂ) := by
    change ⟪a - (s : ℂ) • w - (c * ⟪a, w⟫_ℂ) • a, a - (s : ℂ) • v - (c * ⟪a, v⟫_ℂ) • a⟫_ℂ = _
    rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_sub_right, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, map_mul, hc_real, hwa, haa,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.conj_ofReal]
    have hc1' : (1 - (s : ℂ) ^ 2) * c = 1 - (s : ℂ) := by
      simpa [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using hc1
    have hc2' : (1 - (s : ℂ) ^ 2) * (c * c) = (1 - (s : ℂ)) * c := by
      simpa [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using hc2
    linear_combination
      (⟪w, a⟫_ℂ * ⟪a, v⟫_ℂ) * hc3 + (⟪w, a⟫_ℂ * ⟪a, v⟫_ℂ) * hc2' -
        (⟪a, v⟫_ℂ + ⟪w, a⟫_ℂ) * hc1'
  have hMob : ⟪hilbertBallMobius a w, hilbertBallMobius a v⟫_ℂ =
      (1 - ⟪w, a⟫_ℂ)⁻¹ * (1 - ⟪a, v⟫_ℂ)⁻¹ * ⟪Nw, Nv⟫_ℂ := by
    change ⟪(1 - ⟪a, w⟫_ℂ)⁻¹ • Nw, (1 - ⟪a, v⟫_ℂ)⁻¹ • Nv⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, map_inv₀, map_sub, map_one, hwa]
    ring
  have hne1 : 1 - ⟪w, a⟫_ℂ ≠ 0 := by
    intro h0
    have heq : ⟪w, a⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
    have hlt := calc ‖⟪w, a⟫_ℂ‖ ≤ ‖w‖ * ‖a‖ := norm_inner_le_norm w a
      _ < 1 * 1 := mul_lt_mul'' hw ha (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hne2 : 1 - ⟪a, v⟫_ℂ ≠ 0 := by
    intro h0
    have heq : ⟪a, v⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
    have hlt := calc ‖⟪a, v⟫_ℂ‖ ≤ ‖a‖ * ‖v‖ := norm_inner_le_norm a v
      _ < 1 * 1 := mul_lt_mul'' ha hv (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  rw [hMob, hN, hs_sq]
  field_simp [hne1, hne2]
  push_cast
  ring

lemma norm_hilbertBallMobius_lt_one {a w : H} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    ‖hilbertBallMobius a w‖ < 1 := by
  have hinner := inner_hilbertBallMobius ha hw hw
  have hre : 1 - ‖hilbertBallMobius a w‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - ⟪w, a⟫_ℂ‖ ^ 2 := by
    have h1 := congr_arg Complex.re hinner
    have hnorm1 : (⟪hilbertBallMobius a w, hilbertBallMobius a w⟫_ℂ).re =
        ‖hilbertBallMobius a w‖ ^ 2 := by
      have h' : ⟪hilbertBallMobius a w, hilbertBallMobius a w⟫_ℂ =
          ((‖hilbertBallMobius a w‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [h', Complex.ofReal_re]
    rw [Complex.sub_re, Complex.one_re, hnorm1] at h1
    have hden : (1 - ⟪w, a⟫_ℂ) * (1 - ⟪a, w⟫_ℂ) = ((‖1 - ⟪w, a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : 1 - ⟪a, w⟫_ℂ = starRingEnd ℂ (1 - ⟪w, a⟫_ℂ) := by
        rw [map_sub, map_one, inner_conj_symm]
      rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hnum : (((1 - ‖a‖ ^ 2 : ℝ)) : ℂ) * (1 - ⟪w, w⟫_ℂ) =
        (((1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) : ℝ) : ℂ) := by
      have hww : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [hww]
      push_cast
      ring
    rw [hden, hnum, ← Complex.ofReal_div, Complex.ofReal_re] at h1
    exact h1
  have hne : 1 - ⟪w, a⟫_ℂ ≠ 0 := by
    intro h0
    have heq : ⟪w, a⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
    have hlt := calc ‖⟪w, a⟫_ℂ‖ ≤ ‖w‖ * ‖a‖ := norm_inner_le_norm w a
      _ < 1 * 1 := mul_lt_mul'' hw ha (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hpos : 0 < 1 - ‖hilbertBallMobius a w‖ ^ 2 := by
    rw [hre]
    refine div_pos (mul_pos ?_ ?_) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
    · nlinarith [norm_nonneg a]
    · nlinarith [norm_nonneg w]
  nlinarith [norm_nonneg (hilbertBallMobius a w)]

end HilbertBallMobius

/-! ### Normalization and Agler--McCarthy characterization -/

/-- A non-vanishing positive semi-definite kernel `k` on `X` is a complete Pick kernel if and only
if its basepoint normalization `(x, y) ↦ k x y * k x₀ x₀ / (k x x₀ * k x₀ y)` at `x₀ : X` is a
normalized complete Pick kernel. -/
theorem isCompletePickKernel_iff_isNormalizedCompletePickKernel {X : Type u} (x₀ : X)
    {k : X → X → ℂ} (hk : IsPosSemidefKernel k) (hnv : IsNonvanishingKernel k) :
    IsCompletePickKernel k ↔
      IsNormalizedCompletePickKernel x₀ fun x y ↦ k x y * k x₀ x₀ / (k x x₀ * k x₀ y) := by
  constructor
  · rintro ⟨U, _, _, _, δ, u, hδ, hu, heq⟩
    let a : U := u x₀
    have ha : ‖a‖ < 1 := hu x₀
    have ha_norm : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
    refine ⟨U, inferInstance, inferInstance, inferInstance,
      fun x ↦ hilbertBallMobius a (u x), hilbertBallMobius_self ha,
      fun x ↦ norm_hilbertBallMobius_lt_one ha (hu x), fun x y ↦ ?_⟩
    dsimp only
    have hmob := inner_hilbertBallMobius ha (hu y) (hu x)
    have h1a : 1 - ⟪u x₀, u x⟫_ℂ ≠ 0 := by
      intro h0
      have h1 : ⟪u x₀, u x⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
      have hlt := calc ‖⟪u x₀, u x⟫_ℂ‖ ≤ ‖u x₀‖ * ‖u x‖ := norm_inner_le_norm _ _
        _ < 1 * 1 := mul_lt_mul'' (hu x₀) (hu x) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := mul_one 1
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have h1b : 1 - ⟪u y, u x₀⟫_ℂ ≠ 0 := by
      intro h0
      have h1 : ⟪u y, u x₀⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
      have hlt := calc ‖⟪u y, u x₀⟫_ℂ‖ ≤ ‖u y‖ * ‖u x₀‖ := norm_inner_le_norm _ _
        _ < 1 * 1 := mul_lt_mul'' (hu y) (hu x₀) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := mul_one 1
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have h1c : 1 - ⟪u y, u x⟫_ℂ ≠ 0 := by
      intro h0
      have h1 : ⟪u y, u x⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
      have hlt := calc ‖⟪u y, u x⟫_ℂ‖ ≤ ‖u y‖ * ‖u x‖ := norm_inner_le_norm _ _
        _ < 1 * 1 := mul_lt_mul'' (hu y) (hu x) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := mul_one 1
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have ha_cast : (((1 - ‖a‖ ^ 2 : ℝ)) : ℂ) = 1 - ⟪u x₀, u x₀⟫_ℂ := by
      dsimp [a]
      have hxx : ⟪u x₀, u x₀⟫_ℂ = ((‖u x₀‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [hxx]
      push_cast
      ring
    have h1d : 1 - ⟪u x₀, u x₀⟫_ℂ ≠ 0 := by
      rw [← ha_cast]
      exact Complex.ofReal_ne_zero.mpr ha_norm
    rw [hmob, heq x y, heq x₀ x₀, heq x x₀, heq x₀ y]
    have hδ0 : δ x₀ ≠ 0 := hδ x₀
    have hδ0' : starRingEnd ℂ (δ x₀) ≠ 0 := star_ne_zero.mpr hδ0
    have hδx : δ x ≠ 0 := hδ x
    have hδy : starRingEnd ℂ (δ y) ≠ 0 := star_ne_zero.mpr (hδ y)
    rw [ha_cast]
    dsimp [a]
    field_simp [h1a, h1b, h1c, h1d, hδ0, hδ0', hδx, hδy]
  · rintro ⟨U, _, _, _, u, _, hu, heq⟩
    have h00 : k x₀ x₀ ≠ 0 := hnv.apply x₀ x₀
    have h00_pos : 0 < (k x₀ x₀).re := hk.diag_re_pos_of_ne_zero h00
    let c₀ : ℝ := Real.sqrt (k x₀ x₀).re
    have hc₀_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h00_pos).ne'
    have hc₀_sq : ((c₀ : ℂ)) * starRingEnd ℂ (c₀ : ℂ) = k x₀ x₀ := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h00_pos.le,
        ← hk.diag_eq_re x₀]
    refine ⟨U, inferInstance, inferInstance, inferInstance,
      fun x ↦ k x x₀ / (c₀ : ℂ), u,
      fun x ↦ div_ne_zero (hnv.apply x x₀) hc₀_ne, hu, fun x y ↦ ?_⟩
    have hx0 : k x x₀ ≠ 0 := hnv.apply x x₀
    have h0y : k x₀ y ≠ 0 := hnv.apply x₀ y
    have hsym : starRingEnd ℂ (k y x₀) = k x₀ y := (hk.conj_symm y x₀).symm
    have hnorm := heq x y
    rw [div_eq_iff (mul_ne_zero hx0 h0y)] at hnorm
    calc k x y = (k x y * k x₀ x₀) / k x₀ x₀ := by field_simp [h00]
      _ = ((1 - ⟪u y, u x⟫_ℂ)⁻¹ * (k x x₀ * k x₀ y)) / k x₀ x₀ := by rw [hnorm]
      _ = (k x x₀ / (c₀ : ℂ)) * starRingEnd ℂ (k y x₀ / (c₀ : ℂ)) / (1 - ⟪u y, u x⟫_ℂ) := by
          rw [map_div₀, hsym, ← hc₀_sq]
          field_simp [hc₀_ne]

/-- For a kernel `k` already normalized at `x₀`, being a complete Pick kernel is equivalent to
being a normalized complete Pick kernel at `x₀`. -/
theorem IsNormalizedAt.isCompletePickKernel_iff {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hnorm : IsNormalizedAt k x₀) :
    IsCompletePickKernel k ↔ IsNormalizedCompletePickKernel x₀ k := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk.isCompletePickKernel⟩
  have h1 := (isCompletePickKernel_iff_isNormalizedCompletePickKernel x₀
    hk.isPosSemidef hk.isNonvanishing).mp hk
  refine h1.congr fun x y ↦ ?_
  rw [hnorm.apply_right x, hnorm.apply_left hk.isPosSemidef y, hnorm.apply_diag]
  simp

/-- **Agler--McCarthy characterization**: a non-vanishing positive semi-definite kernel `k`
normalized at `x₀ : X` is a normalized complete Pick kernel if and only if
`(x, y) ↦ 1 - (k x y)⁻¹` is positive semi-definite. -/
theorem isNormalizedCompletePickKernel_iff_posSemidef {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsPosSemidefKernel k) (hnv : IsNonvanishingKernel k) (hnorm : IsNormalizedAt k x₀) :
    IsNormalizedCompletePickKernel x₀ k ↔ IsPosSemidefKernel fun x y ↦ 1 - (k x y)⁻¹ := by
  constructor
  · rintro ⟨U, _, _, _, u, _, _, heq⟩
    exact (isPosSemidefKernel_inner u).congr fun x y ↦ by simp [heq]
  · intro hpsd
    obtain ⟨U, _, _, _, u, hu⟩ := exists_kolmogorov_decomposition hpsd
    have hu0 : u x₀ = 0 := by
      have h0 : ⟪u x₀, u x₀⟫_ℂ = 0 := by
        rw [← hu x₀ x₀, hnorm.apply_diag, inv_one, sub_self]
      exact inner_self_eq_zero.mp h0
    have hunorm : ∀ x : X, ‖u x‖ < 1 := by
      intro x
      have hre : ‖u x‖ ^ 2 = 1 - ((k x x)⁻¹).re := by
        have h1 := congr_arg Complex.re (hu x x)
        have hnorm1 : (⟪u x, u x⟫_ℂ).re = ‖u x‖ ^ 2 := by
          have h' : ⟪u x, u x⟫_ℂ = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
            simp [inner_self_eq_norm_sq_to_K]
          rw [h', Complex.ofReal_re]
        rw [Complex.sub_re, Complex.one_re, hnorm1] at h1
        exact h1.symm
      have hdiag_im : (k x x).im = 0 := hk.diag_im_zero x
      have hdiag_pos : 0 < (k x x).re := hk.diag_re_pos_of_ne_zero (hnv.apply x x)
      have hpos : 0 < ((k x x)⁻¹).re := by
        rw [Complex.inv_re, Complex.normSq_apply, hdiag_im, mul_zero, add_zero]
        exact div_pos hdiag_pos (mul_pos hdiag_pos hdiag_pos)
      nlinarith [norm_nonneg (u x)]
    refine ⟨U, inferInstance, inferInstance, inferInstance, u, hu0, hunorm, fun x y ↦ ?_⟩
    have hxy : 1 - ⟪u y, u x⟫_ℂ = (k x y)⁻¹ := by
      rw [← hu x y]
      ring
    rw [hxy, inv_inv]

/-! ### Classical kernels and Möbius invariance -/

/-- The de Branges--Rovnyak kernel `k^φ(x, y) = (1 - φ(x) conj(φ(y))) k(x, y)` associated to a base
kernel `k` and a function `φ : X → ℂ`. -/
def deBrangesRovnyakKernel {X : Type*} (φ : X → ℂ) (k : X → X → ℂ) (x y : X) : ℂ :=
  (1 - φ x * starRingEnd ℂ (φ y)) * k x y

lemma deBrangesRovnyakKernel_def {X : Type*} (φ : X → ℂ) (k : X → X → ℂ) :
    deBrangesRovnyakKernel φ k = fun x y ↦ (1 - φ x * starRingEnd ℂ (φ y)) * k x y := by rfl

@[simp, grind =]
lemma deBrangesRovnyakKernel_apply {X : Type*} (φ : X → ℂ) (k : X → X → ℂ) (x y : X) :
    deBrangesRovnyakKernel φ k x y = (1 - φ x * starRingEnd ℂ (φ y)) * k x y := by rfl

/-- The Szegő-type kernel `k_g(x, y) = (1 - g(x) conj(g(y)))⁻¹` associated to `g : X → ℂ`. -/
noncomputable def szegoTypeKernel {X : Type*} (g : X → ℂ) (x y : X) : ℂ :=
  (1 - g x * starRingEnd ℂ (g y))⁻¹

lemma szegoTypeKernel_def {X : Type*} (g : X → ℂ) :
    szegoTypeKernel g = fun x y ↦ (1 - g x * starRingEnd ℂ (g y))⁻¹ := by rfl

@[simp, grind =]
lemma szegoTypeKernel_apply {X : Type*} (g : X → ℂ) (x y : X) :
    szegoTypeKernel g x y = (1 - g x * starRingEnd ℂ (g y))⁻¹ := by rfl

/-- The Szegő kernel `s(z, w) = (1 - z conj(w))⁻¹` on the complex plane / open unit disk. -/
noncomputable def szegoKernel (z w : ℂ) : ℂ :=
  (1 - z * starRingEnd ℂ w)⁻¹

lemma szegoKernel_def : szegoKernel = fun z w : ℂ ↦ (1 - z * starRingEnd ℂ w)⁻¹ := by rfl

@[simp, grind =]
lemma szegoKernel_apply (z w : ℂ) : szegoKernel z w = (1 - z * starRingEnd ℂ w)⁻¹ := by rfl

/-- The Bergman kernel `s₂(z, w) = ((1 - z conj(w)) ^ 2)⁻¹` on the complex plane / open unit
disk. -/
noncomputable def bergmanKernel (z w : ℂ) : ℂ :=
  ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹

lemma bergmanKernel_def : bergmanKernel = fun z w : ℂ ↦ ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹ := by rfl

@[simp, grind =]
lemma bergmanKernel_apply (z w : ℂ) : bergmanKernel z w = ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹ := by
  rfl

/-- The scalar Möbius automorphism `m_a(z) = (z - a) / (1 - conj(a) z)` of the open unit disk
vanishing at `a`. -/
noncomputable def diskMoebius (a z : ℂ) : ℂ :=
  (z - a) / (1 - starRingEnd ℂ a * z)

lemma diskMoebius_def (a z : ℂ) : diskMoebius a z = (z - a) / (1 - starRingEnd ℂ a * z) := by rfl

@[simp, grind =]
lemma diskMoebius_apply (a z : ℂ) : diskMoebius a z = (z - a) / (1 - starRingEnd ℂ a * z) := by rfl

lemma diskMoebius_self (a : ℂ) : diskMoebius a a = 0 := by simp

lemma diskMoebius_eq_unitDiscMoebius (a z : Complex.UnitDisc) :
    diskMoebius (a : ℂ) (z : ℂ) = (TauCeti.unitDiscMoebius a z : ℂ) := by
  simp [diskMoebius]

lemma norm_diskMoebius_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskMoebius a z‖ < 1 := by
  have h := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha
    (mem_ball_zero_iff.mpr hz)
  simpa [diskMoebius, mem_ball_zero_iff] using h

/-- Pointwise rescaling identity `k^(m_a ∘ φ)(x, y) = f(x) conj(f(y)) k^φ(x, y)` with
`f(x) = √(1 - ‖a‖ ^ 2) / (1 - conj(a) φ(x))`. -/
theorem deBrangesRovnyakKernel_comp_diskMoebius {X : Type*} {a : ℂ} (ha : ‖a‖ < 1)
    {φ : X → ℂ} (hφ : ∀ x, ‖φ x‖ < 1) (k : X → X → ℂ) (x y : X) :
    deBrangesRovnyakKernel (diskMoebius a ∘ φ) k x y =
      let f : X → ℂ := fun t ↦ ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ a * φ t)
      f x * starRingEnd ℂ (f y) * deBrangesRovnyakKernel φ k x y := by
  have hx : 1 - starRingEnd ℂ a * φ x ≠ 0 := by
    intro h0
    have heq : starRingEnd ℂ a * φ x = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖starRingEnd ℂ a * φ x‖ < 1 := by
      calc ‖starRingEnd ℂ a * φ x‖ = ‖a‖ * ‖φ x‖ := by simp
        _ < 1 * 1 := mul_lt_mul'' ha (hφ x) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := mul_one 1
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hy : 1 - a * starRingEnd ℂ (φ y) ≠ 0 := by
    intro h0
    have heq : a * starRingEnd ℂ (φ y) = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖a * starRingEnd ℂ (φ y)‖ < 1 := by
      calc ‖a * starRingEnd ℂ (φ y)‖ = ‖a‖ * ‖φ y‖ := by simp
        _ < 1 * 1 := mul_lt_mul'' ha (hφ y) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := mul_one 1
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hsq : ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) =
      1 - a * starRingEnd ℂ a := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [norm_nonneg a]),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp only [Function.comp_apply, deBrangesRovnyakKernel_apply, diskMoebius_apply,
    map_div₀, map_sub, map_one, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
  have hx' : 1 - φ x * starRingEnd ℂ a ≠ 0 := by rwa [mul_comm]
  have hy' : 1 - starRingEnd ℂ (φ y) * a ≠ 0 := by rwa [mul_comm]
  field_simp [hx, hx', hy, hy']
  linear_combination -(hsq * (1 - φ x * starRingEnd ℂ (φ y)) * k x y)

/-- Post-composing `φ : X → 𝔻` with the disk automorphism `diskMoebius a` (`‖a‖ < 1`) preserves the
complete Pick property of `k^φ`. -/
theorem isCompletePickKernel_deBrangesRovnyak_comp_diskMoebius_iff {X : Type u} {a : ℂ}
    (ha : ‖a‖ < 1) {φ : X → ℂ} (hφ : ∀ x, ‖φ x‖ < 1) {k : X → X → ℂ} :
    IsCompletePickKernel (deBrangesRovnyakKernel (diskMoebius a ∘ φ) k) ↔
      IsCompletePickKernel (deBrangesRovnyakKernel φ k) := by
  let f : X → ℂ := fun t ↦ ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ a * φ t)
  have hf : ∀ t : X, f t ≠ 0 := by
    intro t
    refine div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (by nlinarith [norm_nonneg a])).ne') ?_
    intro h0
    have heq : starRingEnd ℂ a * φ t = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖starRingEnd ℂ a * φ t‖ < 1 := by
      calc ‖starRingEnd ℂ a * φ t‖ = ‖a‖ * ‖φ t‖ := by simp
        _ < 1 * 1 := mul_lt_mul'' ha (hφ t) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := mul_one 1
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  constructor
  · intro hcomp
    have hmul := hcomp.mul_factor fun t ↦ inv_ne_zero (hf t)
    refine hmul.congr fun x y ↦ ?_
    rw [deBrangesRovnyakKernel_comp_diskMoebius ha hφ k x y]
    have hfx : f x ≠ 0 := hf x
    have hfy : starRingEnd ℂ (f y) ≠ 0 := star_ne_zero.mpr (hf y)
    change (f x)⁻¹ * starRingEnd ℂ (f y)⁻¹ *
        (f x * starRingEnd ℂ (f y) * deBrangesRovnyakKernel φ k x y) =
      deBrangesRovnyakKernel φ k x y
    rw [map_inv₀]
    field_simp [hfx, hfy]
  · intro hk
    exact (hk.mul_factor hf).congr fun x y ↦
      (deBrangesRovnyakKernel_comp_diskMoebius ha hφ k x y).symm

lemma isNormalizedCompletePickKernel_szegoTypeKernel {X : Type u} {x₀ : X} {g : X → ℂ}
    (hg0 : g x₀ = 0) (hg : ∀ x, ‖g x‖ < 1) :
    IsNormalizedCompletePickKernel x₀ (szegoTypeKernel g) := by
  have hk_psd : IsPosSemidefKernel (szegoTypeKernel g) := by
    refine (isPosSemidefKernel_inv_one_sub_inner (H := ℂ) hg).congr fun x y ↦ ?_
    simp [szegoTypeKernel_apply, RCLike.inner_apply]
  have hnv : IsNonvanishingKernel (szegoTypeKernel g) := by
    refine (isNonvanishingKernel_inv_one_sub_inner (H := ℂ) hg).congr fun x y ↦ ?_
    simp [szegoTypeKernel_apply, RCLike.inner_apply]
  have hnorm : IsNormalizedAt (szegoTypeKernel g) x₀ :=
    isNormalizedAt_iff.mpr fun x ↦ by simp [szegoTypeKernel_apply, hg0]
  rw [isNormalizedCompletePickKernel_iff_posSemidef hk_psd hnv hnorm]
  refine (isPosSemidefKernel_inner (H := ℂ) g).congr fun x y ↦ ?_
  simp [szegoTypeKernel_apply, RCLike.inner_apply]

lemma isNormalizedCompletePickKernel_szegoKernel :
    IsNormalizedCompletePickKernel (⟨0, Metric.mem_ball_self zero_lt_one⟩ : Metric.ball (0 : ℂ) 1)
      fun z w : Metric.ball (0 : ℂ) 1 ↦ szegoKernel z.1 w.1 := by
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, fun z ↦ z.1, rfl,
    fun z ↦ mem_ball_zero_iff.mp z.2, fun z w ↦ ?_⟩
  simp [szegoKernel, RCLike.inner_apply]

lemma isPosSemidefKernel_szegoKernel :
    IsPosSemidefKernel fun z w : Metric.ball (0 : ℂ) 1 ↦ szegoKernel z.1 w.1 :=
  isNormalizedCompletePickKernel_szegoKernel.isPosSemidef

lemma isPosSemidefKernel_bergmanKernel :
    IsPosSemidefKernel fun z w : Metric.ball (0 : ℂ) 1 ↦ bergmanKernel z.1 w.1 := by
  have h := isPosSemidefKernel_szegoKernel.mul isPosSemidefKernel_szegoKernel
  refine h.congr fun z w ↦ ?_
  simp [bergmanKernel, szegoKernel, sq]

lemma isNonvanishingKernel_bergmanKernel :
    IsNonvanishingKernel fun z w : Metric.ball (0 : ℂ) 1 ↦ bergmanKernel z.1 w.1 := by
  refine isNonvanishingKernel_iff.mpr fun z w ↦ ?_
  apply inv_ne_zero
  apply pow_ne_zero
  intro h0
  have heq : z.1 * starRingEnd ℂ w.1 = 1 := (sub_eq_zero.mp h0).symm
  have hz : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  have hw : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
  have hlt := calc ‖z.1 * starRingEnd ℂ w.1‖ = ‖z.1‖ * ‖w.1‖ := by simp
    _ < 1 * 1 := mul_lt_mul'' hz hw (norm_nonneg _) (norm_nonneg _)
    _ = 1 := mul_one 1
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

lemma isNormalizedAt_bergmanKernel :
    IsNormalizedAt (fun z w : Metric.ball (0 : ℂ) 1 ↦ bergmanKernel z.1 w.1)
      ⟨0, Metric.mem_ball_self zero_lt_one⟩ :=
  isNormalizedAt_iff.mpr fun z ↦ by simp [bergmanKernel]

/-- Difference-of-inner-products representation of `1 - 1 / s₂(z, w)` for the Bergman kernel:
`1 - (s₂(z, w))⁻¹ = ⟪√2 · w, √2 · z⟫_ℂ - ⟪w ^ 2, z ^ 2⟫_ℂ`. -/
lemma bergmanKernel_decomposition (z w : ℂ) :
    1 - (bergmanKernel z w)⁻¹ =
      ⟪((Real.sqrt 2 : ℝ) : ℂ) * w, ((Real.sqrt 2 : ℝ) : ℂ) * z⟫_ℂ -
        ⟪w ^ 2, z ^ 2⟫_ℂ := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [bergmanKernel, inv_inv, RCLike.inner_apply, map_mul, Complex.conj_ofReal, map_pow]
  calc
    1 - (1 - z * starRingEnd ℂ w) ^ 2
      = 2 * (z * starRingEnd ℂ w) - z ^ 2 * starRingEnd ℂ w ^ 2 := by ring
    _ = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * (z * starRingEnd ℂ w) -
          z ^ 2 * starRingEnd ℂ w ^ 2 := by rw [hsq]
    _ = ((Real.sqrt 2 : ℝ) : ℂ) * z * (((Real.sqrt 2 : ℝ) : ℂ) * starRingEnd ℂ w) -
          z ^ 2 * starRingEnd ℂ w ^ 2 := by ring

end Papers.arxiv_2606_09680
