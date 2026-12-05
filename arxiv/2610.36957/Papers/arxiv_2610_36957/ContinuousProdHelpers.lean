module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36957.ContinuousStep2To3

/-!
# Helper Lemmas for Continuous Product Characterization (Steps 7–9)

This module provides the constant-distribution action, Dirac-action inner-product identity,
and multiplicative complex-character continuity and classification helpers used in Section 3
Steps 7–9 of `Fourier_Char.tex` (`arXiv:2610.36957v1`), valid
for every dimension `n : ℕ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36957.T_tensorVec_innerProj`,
  `Papers.arxiv_2610_36957.tConst_inner_smul`,
  `Papers.arxiv_2610_36957.T'_smul_deltaCoord`,
  `Papers.arxiv_2610_36957.inner_T_apply_eq_tConst`: action of `T` and `T'` on rank-one
  tensors, constant distributions, and Dirac coordinates.
* `Papers.arxiv_2610_36957.beta_eq_id_or_conj_of_add_mul_conj`,
  `Papers.arxiv_2610_36957.continuousAt_arctan_polar`,
  `Papers.arxiv_2610_36957.eq_of_norm_eq_inner_eq`,
  `Papers.arxiv_2610_36957.beta_continuous_of_real_circle`: complex multiplicative-map and
  Hilbert-norm equality helpers for Steps 7–9.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 3 Steps 7–9 (`L883-1325`).

## Formalization Notes

None in this module.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Convolution FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2610_36957

section Helpers7To9

/-- Action of `T` on `tensorVec (innerProj v φ) d` in terms of `tConst`. -/
theorem T_tensorVec_innerProj {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (tConst : H → H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H} (hT_bij : Function.Bijective T)
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (htConst : ∀ u : H, T' (constDist u) = constDist (tConst u))
    (v d : H) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    T (tensorVec (innerProj v φ) d) = tensorVec (innerProj (tConst v) (T φ)) (tConst d) := by
  have hassoc (v₀ d₀ : H) (φ₀ ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
      distTripleProd (embedSchwartz (tensorVec (innerProj v₀ φ₀) d₀)) ψ₁ ψ₂ =
        distTripleProd (constDist d₀) (prodSubalgebraElem (constDist_mem_inProdSubalgebra v₀)
          φ₀ ψ₁) ψ₂ := by
    rw [distTripleProd_embedSchwartz, prodSubalgebraElem_constDist_eq]; ext f
    rw [embedSchwartz_apply, distTripleProd_apply, constDist_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [scalarVecMul_apply, hilbertProd_apply, tensorVec_apply, innerProj_apply,
      reflectCLM_apply, neg_neg, conjSchwartz_apply, inner_smul_left, inner_smul_right,
      map_mul, inner_conj_symm]
    ring
  apply embedSchwartz_injective; rw [distTripleProd_eq_iff]; intro F G
  obtain ⟨ψ₁, rfl⟩ := hT_bij.surjective F
  obtain ⟨ψ₂, rfl⟩ := hT_bij.surjective G
  have hsub : T (prodSubalgebraElem (constDist_mem_inProdSubalgebra v) φ ψ₁) =
      prodSubalgebraElem (constDist_mem_inProdSubalgebra (tConst v)) (T φ) (T ψ₁) := by
    apply embedSchwartz_injective
    rw [← hext, embedSchwartz_prodSubalgebraElem, hprod, htConst, embedSchwartz_prodSubalgebraElem]
  have hT_eq := congrArg T' (hassoc v d φ ψ₁ ψ₂)
  rwa [hprod, hext, hprod, htConst, hsub,
    ← hassoc (tConst v) (tConst d) (T φ) (T ψ₁) (T ψ₂)] at hT_eq

/-- Compatibility of `tConst` with scalar-multiplied inner products. -/
theorem tConst_inner_smul {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (tConst : H → H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H} (hT_bij : Function.Bijective T)
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (htConst : ∀ u : H, T' (constDist u) = constDist (tConst u)) (c d v : H) :
    tConst (inner ℂ d c • v) = inner ℂ (tConst d) (tConst c) • tConst v := by
  have hassoc (c₀ d₀ v₀ : H) (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
      distTripleProd (constDist (n := n) (inner ℂ d₀ c₀ • v₀)) ψ₁ ψ₂ =
        distTripleProd (constDist c₀) (tensorVec (innerProj v₀ ψ₁) d₀) ψ₂ := by
    ext f; rw [distTripleProd_apply, constDist_apply, distTripleProd_apply, constDist_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply, tensorVec_apply,
      innerProj_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  apply constDist_injective (n := n); rw [distTripleProd_eq_iff]; intro F G
  obtain ⟨ψ₁, rfl⟩ := hT_bij.surjective F
  obtain ⟨ψ₂, rfl⟩ := hT_bij.surjective G
  have hT_eq := congrArg T' (hassoc c d v ψ₁ ψ₂)
  rwa [hprod, htConst, hprod, htConst,
    T_tensorVec_innerProj tConst hT_bij hext hprod htConst v d ψ₁,
    ← hassoc (tConst c) (tConst d) (tConst v) (T ψ₁) (T ψ₂)] at hT_eq

/-- Action of `T'` on scalar multiples `a • deltaCoord e x k`. -/
theorem T'_smul_deltaCoord {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) (tConst : H → H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H} (hT_bij : Function.Bijective T)
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (htConst : ∀ u : H, T' (constDist u) = constDist (tConst u))
    (h_ek : ∀ k, T' (constDist (e k)) = constDist (e k))
    (a : ℂ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    T' (a • deltaCoord e x k) = inner ℂ (e k) (tConst (a • e k)) • T' (deltaCoord e x k) := by
  have ht_ek : tConst (e k) = e k := constDist_injective ((htConst (e k)).symm.trans (h_ek k))
  have ht_vec : tConst (a • e k) = inner ℂ (e k) (tConst (a • e k)) • e k :=
    eq_inner_smul_of_ortho e k fun l hl ↦ by
      rw [← isOrthoTo_constDist_iff (n := n), ← htConst]
      exact h_ortho _ l ((isOrthoTo_constDist_iff _ _).mpr (by
        rw [inner_smul_right, e.orthonormal.2 hl, mul_zero]))
  have hassoc {Λ : SchwartzDual n H} (hΛ : ∀ l ≠ k, IsOrthoTo Λ (e l)) (b : ℂ)
      (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
      distTripleProd (b • Λ) ψ₁ ψ₂ =
        distTripleProd Λ (tensorVec (innerProj (e k) ψ₁) (b • e k)) ψ₂ := by
    ext f
    rw [distTripleProd_apply, distTripleProd_apply, smul_apply, smul_eq_mul,
      apply_eq_apply_proj_of_isOrthoTo e hΛ]
    have harg : scalarVecMul (hilbertProd f (reflectCLM _ H ψ₂))
        (reflectCLM _ H (tensorVec (innerProj (e k) ψ₁) (b • e k))) =
        b • tensorVec (innerProj (e k) (scalarVecMul (hilbertProd f (reflectCLM _ H ψ₂))
          (reflectCLM _ H ψ₁))) (e k) := by
      ext y
      simp only [scalarVecMul_apply, reflectCLM_apply, tensorVec_apply, innerProj_apply,
        smul_apply, inner_smul_right, smul_smul]
      congr 1; ring
    rw [harg, map_smul, smul_eq_mul]
  rw [distTripleProd_eq_iff]; intro F G
  obtain ⟨ψ₁, rfl⟩ := hT_bij.surjective F
  obtain ⟨ψ₂, rfl⟩ := hT_bij.surjective G
  have hT_eq := congrArg T' (hassoc (fun l hl ↦ isOrthoTo_deltaCoord e x hl) a ψ₁ ψ₂)
  rw [hprod, hprod, T_tensorVec_innerProj tConst hT_bij hext hprod htConst, ht_ek, ht_vec] at hT_eq
  rw [hT_eq]
  exact (hassoc (fun l hl ↦ h_ortho _ l (isOrthoTo_deltaCoord e x hl))
    (inner ℂ (e k) (tConst (a • e k))) (T ψ₁) (T ψ₂)).symm

/-- Pointwise inner-product transformation law along `u` from `T' (δ_x^0) = γ • δ_{u x}^0`. -/
theorem inner_T_apply_eq_tConst {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) (tConst : H → H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H} (hT_bij : Function.Bijective T)
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_refl : ∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f))
    (htConst : ∀ u : H, T' (constDist u) = constDist (tConst u))
    (h_ek : ∀ k, T' (constDist (e k)) = constDist (e k))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (γ : ℂ) (hγ : γ ≠ 0)
    (hdelta : ∀ x, T' (deltaCoord e x 0) = γ • deltaCoord e (u x) 0)
    (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℂ (T g (u x)) (T f (u x)) = inner ℂ (tConst (g x)) (tConst (f x)) := by
  have h_neg (g' : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
      inner ℂ (T g' (-u x)) (T f (u x)) = inner ℂ (tConst (g' (-x))) (tConst (f x)) := by
    let M (f₀ g₀ ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :=
      scalarVecMul (reflectCLM _ ℂ (hilbertProd f₀ g₀)) ψ₁
    have hM_eq (f₀ g₀ ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
        M f₀ g₀ ψ₁ = scalarVecMul (hilbertProd (reflectCLM _ H f₀) (reflectCLM _ H g₀)) ψ₁ := by
      simp [M, reflectCLM_hilbertProd]
    have hM_assoc (f₀ g₀ : 𝓢(EuclideanSpace ℝ (Fin n), H)) (y : EuclideanSpace ℝ (Fin n))
        (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
        distTripleProd (inner ℂ (g₀ (-y)) (f₀ y) • deltaCoord e y 0) ψ₁ ψ₂ =
          distTripleProd (deltaCoord e y 0) (M f₀ g₀ ψ₁) ψ₂ := by
      ext φ; simp [distTripleProd_apply, deltaCoord_apply, scalarVecMul_apply, hilbertProd_apply,
        reflectCLM_apply, M, inner_smul_right, mul_left_comm, mul_comm, mul_assoc]
    have hT_M (ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), H)) : T (M f g' ψ₁) = M (T f) (T g') (T ψ₁) := by
      apply embedSchwartz_injective
      conv_lhs => rw [← hext, hM_eq, ← distTripleProd_embedSchwartz, hprod, hext, h_refl,
        h_refl, distTripleProd_embedSchwartz, ← hM_eq]
    have hT'_eq : T' (inner ℂ (g' (-x)) (f x) • deltaCoord e x 0) =
        inner ℂ (T g' (-u x)) (T f (u x)) • T' (deltaCoord e x 0) := by
      rw [distTripleProd_eq_iff]; intro F G
      obtain ⟨ψ₁, rfl⟩ := hT_bij.surjective F
      obtain ⟨ψ₂, rfl⟩ := hT_bij.surjective G
      have h1 := congrArg T' (hM_assoc f g' x ψ₁ ψ₂)
      rwa [hprod, hprod, hT_M ψ₁, hdelta x, distTripleProd_smul_left,
        ← hM_assoc (T f) (T g') (u x) (T ψ₁) (T ψ₂), distTripleProd_smul_left, smul_smul,
        mul_comm γ, ← smul_smul, ← distTripleProd_smul_left, ← hdelta x,
        ← distTripleProd_smul_left] at h1
    have h32 := T'_smul_deltaCoord e tConst hT_bij hext hprod h_ortho htConst h_ek
      (inner ℂ (g' (-x)) (f x)) x 0
    have h31 := tConst_inner_smul tConst hT_bij hext hprod htConst (f x) (g' (-x)) (e 0)
    have ht0 : tConst (e 0) = e 0 := constDist_injective ((htConst (e 0)).symm.trans (h_ek 0))
    rw [h31, ht0, inner_smul_right, inner_basis_self, mul_one, hT'_eq, hdelta x] at h32
    have heval := congrArg (fun Λ : SchwartzDual n H ↦
      Λ (tensorVec (stdGaussianScalar n) (e 0))) h32
    simp only [smul_apply, deltaCoord_apply, tensorVec_apply, inner_smul_right, inner_basis_self,
      mul_one, smul_eq_mul] at heval
    exact mul_right_cancel₀ (mul_ne_zero hγ (stdGaussianScalar_ne_zero n (u x))) heval
  simpa [h_refl, reflectCLM_apply] using h_neg (reflectCLM _ H g)

/-- Classification of conjugate-commuting ring endomorphisms of `ℂ`. -/
theorem beta_eq_id_or_conj_of_add_mul_conj {β : ℂ → ℂ}
    (h1 : β 1 = 1) (hadd : ∀ a b, β (a + b) = β a + β b)
    (hmul : ∀ a b, β (a * b) = β a * β b)
    (hconj : ∀ a, β (starRingEnd ℂ a) = starRingEnd ℂ (β a)) :
    β = id ∨ β = starRingEnd ℂ := by
  have him_zero (r : ℝ) : (β (r : ℂ)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← hconj, Complex.conj_ofReal]
  let φ : ℝ → ℝ := fun r ↦ (β (r : ℂ)).re
  have hβ_real (r : ℝ) : β (r : ℂ) = (φ r : ℂ) := Complex.ext rfl (him_zero r)
  have hφ_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ φ r := by
    have hsq : (r : ℂ) = (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
    have h : β (r : ℂ) = (φ (Real.sqrt r) : ℂ) * (φ (Real.sqrt r) : ℂ) := by
      calc β (r : ℂ) = β ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) := by rw [hsq]
        _ = β (Real.sqrt r : ℂ) * β (Real.sqrt r : ℂ) := hmul _ _
        _ = (φ (Real.sqrt r) : ℂ) * (φ (Real.sqrt r) : ℂ) := by rw [hβ_real]
    have hre : φ r = (φ (Real.sqrt r)) ^ 2 := by
      simpa only [← Complex.ofReal_mul, Complex.ofReal_re, sq] using congrArg Complex.re h
    rw [hre]; exact sq_nonneg _
  let hφ_ring : ℝ →+* ℝ :=
    { toFun := φ
      map_one' := by simp [φ, h1]
      map_mul' := fun a b ↦ Complex.ofReal_injective (by
        rw [← hβ_real (a * b), Complex.ofReal_mul, hmul, hβ_real a, hβ_real b, Complex.ofReal_mul])
      map_zero' := by
        have h00 := hadd 0 0; rw [add_zero] at h00
        simp [φ, add_left_cancel (by rw [← h00, add_zero] : β 0 + β 0 = β 0 + 0)]
      map_add' := fun a b ↦ Complex.ofReal_injective (by
        rw [← hβ_real (a + b), Complex.ofReal_add, hadd, hβ_real a, hβ_real b,
          Complex.ofReal_add]) }
  have hφ_mono : Monotone φ := fun a b hab ↦ by
    have hsub := hφ_nonneg (sub_nonneg.mpr hab)
    have hsub_eq : φ (b - a) = φ b - φ a := hφ_ring.map_sub b a
    linarith
  have hφ_id (r : ℝ) : φ r = r := by
    apply le_antisymm
    · by_contra! hgt; obtain ⟨q, hq1, _⟩ := exists_rat_btwn hgt
      have hq_eq : φ (q : ℝ) = (q : ℝ) := map_ratCast hφ_ring q
      linarith [hφ_mono hq1.le]
    · by_contra! hlt; obtain ⟨q, _, hq2⟩ := exists_rat_btwn hlt
      have hq_eq : φ (q : ℝ) = (q : ℝ) := map_ratCast hφ_ring q
      linarith [hφ_mono hq2.le]
  have hI_sq : β Complex.I * β Complex.I = -1 := by
    rw [← hmul, Complex.I_mul_I, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, hβ_real, hφ_id]
  have hI : β Complex.I = Complex.I ∨ β Complex.I = -Complex.I := by
    have hfac : (β Complex.I - Complex.I) * (β Complex.I + Complex.I) = 0 := by
      calc (β Complex.I - Complex.I) * (β Complex.I + Complex.I)
          = β Complex.I * β Complex.I - Complex.I * Complex.I := by ring
        _ = 0 := by rw [hI_sq, Complex.I_mul_I]; ring
    exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases hI with hIpos | hIneg
  · left; ext c; conv_lhs => rw [← Complex.re_add_im c]
    rw [hadd, hmul, hβ_real, hβ_real, hφ_id, hφ_id, hIpos, Complex.re_add_im]; rfl
  · right; ext c; conv_lhs => rw [← Complex.re_add_im c]
    rw [hadd, hmul, hβ_real, hβ_real, hφ_id, hφ_id, hIneg]; apply Complex.ext <;> simp

/-- Polar form `‖z‖ * exp (i * arctan (z.im / z.re)) = z` on the right half-plane `z.re > 0`. -/
theorem continuousAt_arctan_polar {z : ℂ} (hz : z.re > 0) :
    (‖z‖ : ℂ) * Complex.exp (Complex.I * (Real.arctan (z.im / z.re) : ℂ)) = z := by
  have hz0 : z.re ≠ 0 := hz.ne'
  have hnorm_pos : 0 < ‖z‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact hz.false
  have hsq : ‖z‖ = z.re * Real.sqrt (1 + (z.im / z.re) ^ 2) := by
    have hnorm2 : ‖z‖ ^ 2 = (z.re * Real.sqrt (1 + (z.im / z.re) ^ 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow,
        Real.sq_sqrt (by positivity), mul_add, mul_one]; field_simp
    exact (sq_eq_sq₀ hnorm_pos.le (mul_nonneg hz.le (Real.sqrt_nonneg _))).mp hnorm2
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re, Real.cos_arctan, hsq]; field_simp
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im, Real.sin_arctan, hsq]; field_simp

/-- Equality of two vectors in a complex Hilbert space from equal norms and `⟨b, a⟩ = ‖b‖^2`. -/
theorem eq_of_norm_eq_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b : E} (hn : ‖a‖ = ‖b‖) (hi : inner ℂ b a = (‖b‖ ^ 2 : ℂ)) : a = b := by
  have hdiff : ‖a - b‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hn]
    have hre : RCLike.re (inner ℂ a b) = ‖b‖ ^ 2 := by
      change (inner ℂ a b).re = ‖b‖ ^ 2
      rw [← Complex.conj_re (inner ℂ a b), inner_conj_symm, hi, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

/-- Continuity of a multiplicative map `β : ℂ → ℂ` with `β 0 = 0` from continuity on `ℝ` and on
the unit circle `S¹`. -/
theorem beta_continuous_of_real_circle {β : ℂ → ℂ} (h0 : β 0 = 0)
    (hmul : ∀ a b, β (a * b) = β a * β b) (hreal : Continuous fun t : ℝ ↦ β (t : ℂ))
    (hcircle : Continuous fun θ : ℝ ↦ β (Complex.exp (Complex.I * (θ : ℂ)))) : Continuous β := by
  have hcont_one : ContinuousAt β 1 := by
    have hpolar : (fun z : ℂ ↦ β (‖z‖ : ℂ) *
        β (Complex.exp (Complex.I * (Real.arctan (z.im / z.re) : ℂ)))) =ᶠ[𝓝 1] β := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      have hre : 0 < z.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have h1 := (Complex.abs_re_le_norm (z - 1)).trans_lt hz
        rw [Complex.sub_re, Complex.one_re, abs_lt] at h1; linarith
      rw [← hmul, continuousAt_arctan_polar hre]
    exact ((hreal.comp continuous_norm).continuousAt.mul (hcircle.continuousAt.comp
      (Real.continuous_arctan.continuousAt.comp (Complex.continuous_im.continuousAt.div
        Complex.continuous_re.continuousAt (by norm_num))))).congr hpolar
  have hcont_zero : ContinuousAt β 0 := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcircle.continuousOn (s := Set.Icc (-Real.pi) Real.pi))
    have hbd : ∀ z : ℂ, ‖β z‖ ≤ max M 0 * ‖β (‖z‖ : ℂ)‖ := fun z ↦ by
      by_cases hz : z = 0
      · subst hz; simp [h0]
      · have hpolar : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := by
          rw [mul_comm (Complex.I : ℂ), Complex.norm_mul_exp_arg_mul_I]
        conv_lhs => rw [hpolar, hmul, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM z.arg ⟨(Complex.neg_pi_lt_arg z).le,
          Complex.arg_le_pi z⟩).trans (le_max_left M 0)) (norm_nonneg _)
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    have hc : Continuous (fun z : ℂ ↦ max M 0 * ‖β (‖z‖ : ℂ)‖) :=
      continuous_const.mul (hreal.norm.comp continuous_norm)
    simpa [ContinuousAt, h0] using hc.continuousAt (x := 0)
  rw [continuous_iff_continuousAt]; intro z₀
  by_cases hz0 : z₀ = 0
  · subst hz0; exact hcont_zero
  · have heq : (fun z : ℂ ↦ β z₀ * β (z / z₀)) = β := by
      ext z; rw [← hmul, mul_div_cancel₀ z hz0]
    rw [← heq]
    have h1' : ContinuousAt β (z₀ / z₀) := by rwa [div_self hz0]
    exact continuousAt_const.mul
      (ContinuousAt.comp (f := fun z : ℂ ↦ z / z₀) h1' (continuousAt_id.div_const z₀))

end Helpers7To9

end Papers.arxiv_2610_36957
