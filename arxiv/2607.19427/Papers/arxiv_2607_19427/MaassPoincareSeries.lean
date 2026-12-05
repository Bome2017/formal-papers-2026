module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Papers.arxiv_2607_19427.VectorForms
public import TauCeti.Analysis.Complex.Sqrt

/-!
# Harmonic Maass–Poincaré Series Construction and Modularity

Section 4 construction of the vector-valued harmonic Maass–Poincaré series $P_{-3/2, 8, 0}$ and
$P_{-3/2, 4, 2}$ for the Weil representation $\rho_2$ in Alex Shvets, *Integral magneticity of
the level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`),
proved under standard Lean axioms:

1. Metaplectic cocycle and dual weight-$-3/2$ slash operator (`weilDualSlash`) for $\rho_2$.
2. Incomplete-gamma Whittaker seed (`whittakerSeed`, `poincareSeed`), coprime bottom-row
   transversal $\Gamma_\infty \backslash \mathrm{SL}_2(\mathbb{Z})$ (`CoprimeBottomRow`,
   `bottomRowLift`), and harmonic Maass–Poincaré series (`maassPoincareVec`,
   `maassPoincare0Vec`, `maassPoincare2Vec`).
3. Uniform local convergence on vertical strips (`summable_poincareSummand_box`,
   `summable_poincareSummand`) and exact $\mathrm{SL}_2(\mathbb{Z})$ transformation laws
   (`maassPoincare0Vec_transform`, `maassPoincare2Vec_transform`).

## Main declarations
- `whittakerSeed`, `poincareSeed`: normalized lower-incomplete-gamma Whittaker factor and seed.
- `CoprimeBottomRow`, `bottomRowLift`: canonical transversal for
  $\Gamma_\infty \backslash \mathrm{SL}_2(\mathbb{Z})$.
- `maassPoincareVec`, `maassPoincare0Vec`, `maassPoincare2Vec`: vector-valued harmonic
  Maass–Poincaré series of weight $-3/2$ for $\rho_2$.
- `maassPoincare0Vec_transform`, `maassPoincare2Vec_transform`: exact $\mathrm{SL}_2(\mathbb{Z})$
  transformation laws of $P_{-3/2, 8, 0}$ and $P_{-3/2, 4, 2}$.

## Source correspondence
- `arXiv:2607.19427v1`: `\label{prop:Pexplicit}`, `\label{eq:P-identification}`.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset Real Set Topology UpperHalfPlane
open ModularForm ModularGroup Matrix.SpecialLinearGroup
open scoped BigOperators Manifold Matrix MatrixGroups ModularForm

public noncomputable section

/-! ### 1. Metaplectic Cocycle and Dual Weight-$-3/2$ Slash Operator -/

private lemma sqrt_mul_self_complex (w : ℂ) : Complex.sqrt w * Complex.sqrt w = w := by
  simpa [sq] using Complex.sq_sqrt w

/-- Norm of the principal complex square root: `‖Complex.sqrt w‖ = Real.sqrt ‖w‖`. -/
theorem norm_sqrt_complex (w : ℂ) : ‖Complex.sqrt w‖ = Real.sqrt ‖w‖ := by
  have hsq : ‖Complex.sqrt w‖ ^ 2 = ‖w‖ := by
    rw [← Complex.norm_pow, Complex.sq_sqrt]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Trivial action of `-1 : SL(2, ℤ)` on the upper half-plane. -/
theorem neg_one_smul_uhp (τ : ℍ) : (-1 : SL(2, ℤ)) • τ = τ := by
  ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp

private lemma denom_neg_one_uhp (τ : ℍ) : denom (-1 : SL(2, ℤ)) τ = -1 := by
  rw [ModularGroup.denom_apply]; simp

/-- Preconnectedness of the upper half-plane `{w : ℂ | 0 < w.im}`. -/
theorem isPreconnected_upperHalf : IsPreconnected {w : ℂ | 0 < w.im} := by
  refine Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hz₁ hz₂ ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp [hz₂]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₁) (mul_nonneg hb hz₂.le)

/-- Automorphy factor `c τ + d` for `γ : SL(2, ℤ)` acting on `τ : ℍ`. -/
abbrev slDenom (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := denom (mapGL ℝ γ) (τ : ℂ)

/-- Identification of `slDenom γ τ` with `denom γ τ`. -/
theorem slDenom_eq (γ : SL(2, ℤ)) (τ : ℍ) : slDenom γ τ = denom γ τ := rfl

/-- Nonvanishing of `slDenom γ τ` on the upper half-plane. -/
theorem slDenom_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : slDenom γ τ ≠ 0 :=
  UpperHalfPlane.denom_ne_zero γ τ

/-- Cocycle identity `slDenom (γ₁ * γ₂) z = slDenom γ₁ (γ₂ • z) * slDenom γ₂ z`. -/
theorem slDenom_mul (γ₁ γ₂ : SL(2, ℤ)) (z : ℍ) :
    slDenom (γ₁ * γ₂) z = slDenom γ₁ (γ₂ • z) * slDenom γ₂ z := by
  have hc := UpperHalfPlane.denom_cocycle_σ (mapGL ℝ γ₁) (mapGL ℝ γ₂) z
  rwa [← map_mul, show UpperHalfPlane.σ (mapGL ℝ γ₂) (denom (mapGL ℝ γ₁) ↑((mapGL ℝ γ₂) • z)) =
    denom (mapGL ℝ γ₁) ↑((mapGL ℝ γ₂) • z) by simp [UpperHalfPlane.σ]] at hc

private def weilJ (γ : SL(2, ℤ)) (τ : ℍ) (v : ZMod 4 → ℂ) (r : ZMod 4) : ℂ :=
  Complex.sqrt (slDenom γ τ) * ∑ s : ZMod 4, weilMatrix γ r s * v s

private lemma weilJ_smul (γ : SL(2, ℤ)) (τ : ℍ) (c : ℂ) (v : ZMod 4 → ℂ) (r : ZMod 4) :
    weilJ γ τ (fun s ↦ c * v s) r = c * weilJ γ τ v r := by
  dsimp only [weilJ]
  rw [show ∑ s : ZMod 4, weilMatrix γ r s * (c * v s) = c * ∑ s, weilMatrix γ r s * v s by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring]; ring

private lemma mdifferentiable_sqrt_denom (γ : SL(2, ℤ)) :
    MDiff (fun τ : ℍ ↦ Complex.sqrt (slDenom γ τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  set c : ℂ := (γ 1 0 : ℂ); set d : ℂ := (γ 1 1 : ℂ)
  have hev : (fun τ : ℍ ↦ Complex.sqrt (slDenom γ τ)) ∘ ofComplex =ᶠ[𝓝 w]
      fun z : ℂ ↦ Complex.sqrt (c * z + d) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with z hz
    have hd : slDenom γ ⟨z, hz⟩ = c * z + d := ModularGroup.denom_apply γ ⟨z, hz⟩
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz, hd]
  by_cases hc0 : γ 1 0 = 0
  · have hd_at : HasDerivAt (fun z : ℂ ↦ Complex.sqrt (c * z + d)) 0 w := by
      simp only [show c = 0 by simp [c, hc0], zero_mul, zero_add]
      exact hasDerivAt_const w (Complex.sqrt d)
    exact (hd_at.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  · have hw_im : (c * w + d).im ≠ 0 := by
      simp only [Complex.add_im, Complex.mul_im, c, d, Complex.intCast_im,
        Complex.intCast_re, zero_mul, add_zero]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hc0) hw.ne'
    have hlin : HasDerivAt (fun z : ℂ ↦ c * z + d) c w := by
      simpa using ((hasDerivAt_id w).const_mul c).add_const d
    exact (((Complex.hasDerivAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inr hw_im))).comp w
      hlin).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

private lemma sqrt_slDenom_ne_zero (γ : SL(2, ℤ)) (z : ℍ) :
    Complex.sqrt (slDenom γ z) ≠ 0 :=
  fun h ↦ slDenom_ne_zero γ z (by rw [← sqrt_mul_self_complex (slDenom γ z), h, mul_zero])

private lemma weilJ_cocycle_even (γ₁ γ₂ : SL(2, ℤ)) (τ : ℍ) {v : ZMod 4 → ℂ}
    (hv : ∀ s, v (-s) = v s) (r : ZMod 4) :
    weilJ (γ₁ * γ₂) τ v r = weilJ γ₁ (γ₂ • τ) (weilJ γ₂ τ v) r := by
  let A : ℍ → ℂ := fun z ↦ Complex.sqrt (slDenom (γ₁ * γ₂) z) *
    (Complex.sqrt (slDenom γ₁ (γ₂ • z)))⁻¹ * (Complex.sqrt (slDenom γ₂ z))⁻¹
  have hA_sq : ∀ z : ℍ, A z ^ 2 = 1 := fun z ↦ by
    have h1 := sqrt_mul_self_complex (slDenom (γ₁ * γ₂) z)
    have h2 := sqrt_mul_self_complex (slDenom γ₁ (γ₂ • z))
    have h3 := sqrt_mul_self_complex (slDenom γ₂ z)
    have h2n := sqrt_slDenom_ne_zero γ₁ (γ₂ • z)
    have h3n := sqrt_slDenom_ne_zero γ₂ z
    dsimp only [A]
    calc (Complex.sqrt (slDenom (γ₁ * γ₂) z) * (Complex.sqrt (slDenom γ₁ (γ₂ • z)))⁻¹ *
          (Complex.sqrt (slDenom γ₂ z))⁻¹) ^ 2
        = (Complex.sqrt (slDenom (γ₁ * γ₂) z) * Complex.sqrt (slDenom (γ₁ * γ₂) z)) *
          ((Complex.sqrt (slDenom γ₁ (γ₂ • z)) * Complex.sqrt (slDenom γ₁ (γ₂ • z)))⁻¹ *
           (Complex.sqrt (slDenom γ₂ z) * Complex.sqrt (slDenom γ₂ z))⁻¹) := by ring
      _ = slDenom (γ₁ * γ₂) z * ((slDenom γ₁ (γ₂ • z))⁻¹ * (slDenom γ₂ z)⁻¹) := by
          rw [h1, h2, h3]
      _ = 1 := by rw [slDenom_mul γ₁ γ₂ z]; field_simp [slDenom_ne_zero γ₁ (γ₂ • z),
          slDenom_ne_zero γ₂ z]
  have hA_cont : ContinuousOn (A ∘ ofComplex) {w : ℂ | 0 < w.im} := by
    have hsmul : MDiff (fun z : ℍ ↦ γ₂ • z) :=
      mdifferentiable_smul (by simp : (0 : ℝ) < (mapGL ℝ γ₂).det.val)
    have hmd : MDiff A := ((mdifferentiable_sqrt_denom (γ₁ * γ₂)).mul
      ((mdifferentiable_sqrt_denom γ₁).comp hsmul |>.inv fun z ↦
        sqrt_slDenom_ne_zero γ₁ (γ₂ • z))).mul
      ((mdifferentiable_sqrt_denom γ₂).inv fun z ↦ sqrt_slDenom_ne_zero γ₂ z)
    exact fun w hw ↦
      (UpperHalfPlane.mdifferentiableAt_iff.mp (hmd ⟨w, hw⟩)).continuousAt.continuousWithinAt
  have hA_const : ∀ z : ℍ, A z = A τ := by
    let U₁ : Set ℂ := {w : ℂ | 0 < w.im} ∩ (A ∘ ofComplex)⁻¹' {(-1 : ℂ)}ᶜ
    let U₂ : Set ℂ := {w : ℂ | 0 < w.im} ∩ (A ∘ ofComplex)⁻¹' {(1 : ℂ)}ᶜ
    have hU₁ : IsOpen U₁ :=
      hA_cont.isOpen_inter_preimage
        UpperHalfPlane.isOpen_upperHalfPlaneSet isClosed_singleton.isOpen_compl
    have hU₂ : IsOpen U₂ :=
      hA_cont.isOpen_inter_preimage
        UpperHalfPlane.isOpen_upperHalfPlaneSet isClosed_singleton.isOpen_compl
    have hcov : {w : ℂ | 0 < w.im} ⊆ U₁ ∪ U₂ := fun w hw ↦ by
      rcases sq_eq_one_iff.mp (hA_sq ⟨w, hw⟩) with h1 | hm1
      · exact Or.inl ⟨hw, by
          simp only [Set.mem_preimage, Function.comp_apply,
            UpperHalfPlane.ofComplex_apply_of_im_pos hw, h1, Set.mem_compl_iff,
            Set.mem_singleton_iff]; norm_num⟩
      · exact Or.inr ⟨hw, by
          simp only [Set.mem_preimage, Function.comp_apply,
            UpperHalfPlane.ofComplex_apply_of_im_pos hw, hm1, Set.mem_compl_iff,
            Set.mem_singleton_iff]; norm_num⟩
    have hdisj : Disjoint U₁ U₂ :=
      Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
        rcases sq_eq_one_iff.mp (hA_sq ⟨w, hw1.1⟩) with h1 | hm1
        · exact hw2.2 (by simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw1.1, h1])
        · exact hw1.2 (by simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw1.1, hm1])
    rcases isPreconnected_upperHalf.subset_or_subset hU₁ hU₂ hdisj hcov with hsub1 | hsub2
    · have hall : ∀ z : ℍ, A z = 1 := fun z ↦
        (sq_eq_one_iff.mp (hA_sq z)).resolve_right fun hm1 ↦ (hsub1 z.im_pos).2 (by simpa using hm1)
      intro z; rw [hall z, hall τ]
    · have hall : ∀ z : ℍ, A z = -1 := fun z ↦
        (sq_eq_one_iff.mp (hA_sq z)).resolve_left fun h1 ↦ (hsub2 z.im_pos).2 (by simpa using h1)
      intro z; rw [hall z, hall τ]
  set σ : ℂ := A τ
  have hsqrt_rel : ∀ z : ℍ, Complex.sqrt (slDenom (γ₁ * γ₂) z) =
      σ * (Complex.sqrt (slDenom γ₁ (γ₂ • z)) * Complex.sqrt (slDenom γ₂ z)) := fun z ↦ by
    have h := hA_const z
    dsimp only [A, σ] at h ⊢
    have h2n := sqrt_slDenom_ne_zero γ₁ (γ₂ • z)
    have h3n := sqrt_slDenom_ne_zero γ₂ z
    calc Complex.sqrt (slDenom (γ₁ * γ₂) z)
        = (Complex.sqrt (slDenom (γ₁ * γ₂) z) * (Complex.sqrt (slDenom γ₁ (γ₂ • z)))⁻¹ *
            (Complex.sqrt (slDenom γ₂ z))⁻¹) *
            (Complex.sqrt (slDenom γ₁ (γ₂ • z)) * Complex.sqrt (slDenom γ₂ z)) := by
          field_simp [h2n, h3n]
      _ = _ := by rw [h]
  let c : ZMod 4 → ℂ := fun t ↦
    σ * weilMatrix (γ₁ * γ₂) r t - ∑ s : ZMod 4, weilMatrix γ₁ r s * weilMatrix γ₂ s t
  have hθ_van : ∀ z : ℍ, ∑ t : ZMod 4, c t * thetaComp t z = 0 := fun z ↦ by
    have h1 : thetaComp r ((γ₁ * γ₂) • z) = weilJ (γ₁ * γ₂) z (fun t ↦ thetaComp t z) r := by
      simpa [weilJ, slDenom_eq] using thetaComp_transform (γ₁ * γ₂) r z
    have h2 : thetaComp r ((γ₁ * γ₂) • z) =
        weilJ γ₁ (γ₂ • z) (weilJ γ₂ z (fun t ↦ thetaComp t z)) r := by
      rw [mul_smul, thetaComp_transform γ₁ r (γ₂ • z)]
      dsimp only [weilJ]; rw [slDenom_eq]; congr 2; ext s
      rw [thetaComp_transform γ₂ s z]; rfl
    have heq := h1.symm.trans h2
    dsimp only [weilJ] at heq
    rw [hsqrt_rel z] at heq
    have hprod_ne : Complex.sqrt (slDenom γ₁ (γ₂ • z)) * Complex.sqrt (slDenom γ₂ z) ≠ 0 :=
      mul_ne_zero (sqrt_slDenom_ne_zero γ₁ (γ₂ • z)) (sqrt_slDenom_ne_zero γ₂ z)
    have hlhs : σ * (Complex.sqrt (slDenom γ₁ (γ₂ • z)) * Complex.sqrt (slDenom γ₂ z)) *
        ∑ t : ZMod 4, weilMatrix (γ₁ * γ₂) r t * thetaComp t z =
        (Complex.sqrt (slDenom γ₁ (γ₂ • z)) * Complex.sqrt (slDenom γ₂ z)) *
          ∑ t : ZMod 4, (σ * weilMatrix (γ₁ * γ₂) r t) * thetaComp t z := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hrhs : Complex.sqrt (slDenom γ₁ (γ₂ • z)) *
        ∑ s : ZMod 4, weilMatrix γ₁ r s *
          (Complex.sqrt (slDenom γ₂ z) * ∑ t : ZMod 4, weilMatrix γ₂ s t * thetaComp t z) =
        (Complex.sqrt (slDenom γ₁ (γ₂ • z)) * Complex.sqrt (slDenom γ₂ z)) *
          ∑ t : ZMod 4, (∑ s : ZMod 4, weilMatrix γ₁ r s * weilMatrix γ₂ s t) * thetaComp t z := by
      calc Complex.sqrt (slDenom γ₁ (γ₂ • z)) *
              ∑ s : ZMod 4, weilMatrix γ₁ r s *
                (Complex.sqrt (slDenom γ₂ z) * ∑ t : ZMod 4, weilMatrix γ₂ s t * thetaComp t z)
          = ∑ s : ZMod 4, ∑ t : ZMod 4,
              (Complex.sqrt (slDenom γ₁ (γ₂ • z)) * Complex.sqrt (slDenom γ₂ z)) *
                (weilMatrix γ₁ r s * weilMatrix γ₂ s t * thetaComp t z) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ t : ZMod 4, ∑ s : ZMod 4,
              (Complex.sqrt (slDenom γ₁ (γ₂ • z)) * Complex.sqrt (slDenom γ₂ z)) *
                (weilMatrix γ₁ r s * weilMatrix γ₂ s t * thetaComp t z) := Finset.sum_comm
        _ = _ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
    rw [hlhs, hrhs] at heq
    have hsum_eq := mul_left_cancel₀ hprod_ne heq
    simp only [c, sub_mul, Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hθ_lin : ∀ z : ℍ, c 0 * thetaComp 0 z + (c 1 + c 3) * thetaComp 1 z +
      c 2 * thetaComp 2 z = 0 := fun z ↦ by
    have h := hθ_van z
    change ∑ t : Fin 4, c t * thetaComp t z = 0 at h
    rw [Fin.sum_univ_four] at h
    change c 0 * thetaComp 0 z + c 1 * thetaComp 1 z + c 2 * thetaComp 2 z +
      c 3 * thetaComp 3 z = 0 at h
    rw [thetaComp_three z] at h; linear_combination h
  have htend0 : ∀ j : ZMod 4, Tendsto (thetaComp j) atImInfty (𝓝 (thetaCoeff j 0)) := fun j ↦
    UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion (by norm_num : (0 : ℝ) < 8)
      (c := thetaCoeff j) (f := thetaComp j) (hasSum_thetaComp_q8 j)
  have htend_shift : ∀ (j : ZMod 4) (k : ℕ), (∀ m < k, thetaCoeff j m = 0) →
      Tendsto (fun z : ℍ ↦ (q8 z ^ k)⁻¹ * thetaComp j z) atImInfty (𝓝 (thetaCoeff j k)) :=
    fun j k hzero ↦ by
      have h := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion (by norm_num : (0 : ℝ) < 8)
        (c := fun m ↦ thetaCoeff j (m + k)) (f := fun z ↦ (q8 z ^ k)⁻¹ * thetaComp j z)
        fun z ↦ by
          have hs := (hasSum_nat_add_iff' k (f := fun m : ℕ ↦ thetaCoeff j m * q8 z ^ m)).mpr
            (hasSum_thetaComp_q8 j z)
          rw [Finset.sum_eq_zero (fun m hm ↦ by rw [hzero m (Finset.mem_range.mp hm), zero_mul]),
            sub_zero] at hs
          have hq8 : q8 z ≠ 0 := by rw [q8_def]; exact Function.Periodic.qParam_ne_zero _
          refine (hs.mul_left (q8 z ^ k)⁻¹).congr_fun fun m ↦ ?_
          rw [smul_eq_mul, pow_add, ← q8_def]; field_simp [hq8]
      rwa [Nat.zero_add] at h
  have h00 : thetaCoeff 0 0 = 1 := by rw [thetaCoeff_def]; simp
  have h10 : thetaCoeff 1 0 = 0 := by
    rw [thetaCoeff_def]; simp [show (1 : ZMod 4) ≠ 0 by decide]
  have h20 : thetaCoeff 2 0 = 0 := by
    rw [thetaCoeff_def]; simp [show (2 : ZMod 4) ≠ 0 by decide]
  have h11 : thetaCoeff 1 1 = 1 := by
    rw [thetaCoeff_def, ite_eq_right one_ne_zero,
      ite_eq_left (by rw [Nat.sqrt_one]), Nat.sqrt_one]
    push_cast
    rw [ite_eq_left rfl, ite_eq_right (by decide), add_zero]
  have h21 : thetaCoeff 2 1 = 0 := by
    rw [thetaCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [Nat.sqrt_one] at h; exact h) (by decide)),
      Nat.sqrt_one, ite_eq_right_iff.mpr (by decide),
      ite_eq_right_iff.mpr (by decide), add_zero]
  have hc0 : c 0 = 0 := by
    have hlim : Tendsto (fun z : ℍ ↦ c 0 * thetaComp 0 z + (c 1 + c 3) * thetaComp 1 z +
        c 2 * thetaComp 2 z) atImInfty
        (𝓝 (c 0 * thetaCoeff 0 0 + (c 1 + c 3) * thetaCoeff 1 0 + c 2 * thetaCoeff 2 0)) :=
      (((htend0 0).const_mul (c 0)).add ((htend0 1).const_mul (c 1 + c 3))).add
        ((htend0 2).const_mul (c 2))
    rw [tendsto_congr fun z ↦ hθ_lin z] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [h00, h10, h20] at heq; linear_combination heq
  have hc13 : c 1 + c 3 = 0 := by
    have hlim : Tendsto (fun z : ℍ ↦ (c 1 + c 3) * ((q8 z ^ 1)⁻¹ * thetaComp 1 z) +
        c 2 * ((q8 z ^ 1)⁻¹ * thetaComp 2 z)) atImInfty
        (𝓝 ((c 1 + c 3) * thetaCoeff 1 1 + c 2 * thetaCoeff 2 1)) :=
      ((htend_shift 1 1 fun m hm ↦ (Nat.lt_one_iff.mp hm) ▸ h10).const_mul (c 1 + c 3)).add
        ((htend_shift 2 1 fun m hm ↦ (Nat.lt_one_iff.mp hm) ▸ h20).const_mul (c 2))
    have hzero_fn : ∀ z : ℍ, (c 1 + c 3) * ((q8 z ^ 1)⁻¹ * thetaComp 1 z) +
        c 2 * ((q8 z ^ 1)⁻¹ * thetaComp 2 z) = 0 := fun z ↦ by
      have h := hθ_lin z; rw [hc0, zero_mul, zero_add] at h
      calc _ = (q8 z ^ 1)⁻¹ * ((c 1 + c 3) * thetaComp 1 z + c 2 * thetaComp 2 z) := by ring
        _ = 0 := by rw [h, mul_zero]
    rw [tendsto_congr hzero_fn] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [h11, h21] at heq; linear_combination heq
  have hc2 : c 2 = 0 := by
    have h22 : thetaCoeff 2 2 = 0 := by
      have hsq : Nat.sqrt 2 * Nat.sqrt 2 ≠ 2 := fun h ↦ by
        rcases hlt : Nat.sqrt 2 with _ | _ | k
        · rw [hlt] at h; norm_num at h
        · rw [hlt] at h; norm_num at h
        · rw [hlt] at h; nlinarith
      rw [thetaCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h two_ne_zero),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsq)]
    have h23 : thetaCoeff 2 3 = 0 := by
      have hsq : Nat.sqrt 3 * Nat.sqrt 3 ≠ 3 := fun h ↦ by
        rcases hlt : Nat.sqrt 3 with _ | _ | k
        · rw [hlt] at h; norm_num at h
        · rw [hlt] at h; norm_num at h
        · rw [hlt] at h; nlinarith
      rw [thetaCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsq)]
    have hlim : Tendsto (fun z : ℍ ↦ c 2 * ((q8 z ^ 4)⁻¹ * thetaComp 2 z)) atImInfty
        (𝓝 (c 2 * thetaCoeff 2 4)) :=
      (htend_shift 2 4 (fun m hm ↦ by
        interval_cases m <;> assumption)).const_mul (c 2)
    have hzero_fn : ∀ z : ℍ, c 2 * ((q8 z ^ 4)⁻¹ * thetaComp 2 z) = 0 := fun z ↦ by
      have h := hθ_lin z; rw [hc0, hc13, zero_mul, zero_mul, zero_add, zero_add] at h
      calc _ = (q8 z ^ 4)⁻¹ * (c 2 * thetaComp 2 z) := by ring
        _ = 0 := by rw [h, mul_zero]
    rw [tendsto_congr hzero_fn] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    have h24 : thetaCoeff 2 4 = 2 := by
      have h4 : Nat.sqrt 4 = 2 := by rw [show 4 = 2 * 2 from rfl, Nat.sqrt_eq]
      rw [thetaCoeff_def, ite_eq_right (by decide), ite_eq_left (by rw [h4]), h4]
      push_cast
      rw [ite_eq_left rfl, ite_eq_left (by decide)]
      norm_num
    rw [h24] at heq; linear_combination (1 / 2 : ℂ) * heq
  have hcv : ∑ t : ZMod 4, c t * v t = 0 := by
    have hv3 : v 3 = v 1 := by simpa [show -(1 : ZMod 4) = 3 by decide] using hv 1
    change ∑ t : Fin 4, c t * v t = 0
    rw [Fin.sum_univ_four]
    change c 0 * v 0 + c 1 * v 1 + c 2 * v 2 + c 3 * v 3 = 0
    rw [hv3, hc0, hc2]; linear_combination v 1 * hc13
  dsimp only [weilJ]
  rw [hsqrt_rel τ]
  have hsum_v : σ * ∑ t : ZMod 4, weilMatrix (γ₁ * γ₂) r t * v t =
      ∑ s : ZMod 4, weilMatrix γ₁ r s * ∑ t : ZMod 4, weilMatrix γ₂ s t * v t := by
    have hsub : (∑ t : ZMod 4, (σ * weilMatrix (γ₁ * γ₂) r t) * v t) -
        (∑ t : ZMod 4, (∑ s : ZMod 4, weilMatrix γ₁ r s * weilMatrix γ₂ s t) * v t) = 0 := by
      simpa only [c, sub_mul, Finset.sum_sub_distrib] using hcv
    have h1 : σ * ∑ t : ZMod 4, weilMatrix (γ₁ * γ₂) r t * v t =
        ∑ t : ZMod 4, (σ * weilMatrix (γ₁ * γ₂) r t) * v t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    have h2 : ∑ s : ZMod 4, weilMatrix γ₁ r s * ∑ t : ZMod 4, weilMatrix γ₂ s t * v t =
        ∑ t : ZMod 4, (∑ s : ZMod 4, weilMatrix γ₁ r s * weilMatrix γ₂ s t) * v t := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h1, h2]; exact sub_eq_zero.mp hsub
  calc σ * (Complex.sqrt (slDenom γ₁ (γ₂ • τ)) * Complex.sqrt (slDenom γ₂ τ)) *
        ∑ t : ZMod 4, weilMatrix (γ₁ * γ₂) r t * v t
      = (Complex.sqrt (slDenom γ₁ (γ₂ • τ)) * Complex.sqrt (slDenom γ₂ τ)) *
          (σ * ∑ t : ZMod 4, weilMatrix (γ₁ * γ₂) r t * v t) := by ring
    _ = _ := by
      rw [hsum_v, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Dual weight-$-3/2$ slash factor for the Weil representation $\rho_2$:
`(c τ + d)^2 (c τ + d)^{-1/2} ∑_s conj(ρ_2(γ)_{s,r}) w_s`. -/
@[expose] def weilDualSlash (γ : SL(2, ℤ)) (τ : ℍ) (w : ZMod 4 → ℂ) (r : ZMod 4) : ℂ :=
  slDenom γ τ ^ (2 : ℤ) * (Complex.sqrt (slDenom γ τ))⁻¹ *
    ∑ s : ZMod 4, starRingEnd ℂ (weilMatrix γ s r) * w s

/-- Explicit unfolding of `weilDualSlash`. -/
theorem weilDualSlash_def (γ : SL(2, ℤ)) (τ : ℍ) (w : ZMod 4 → ℂ) (r : ZMod 4) :
    weilDualSlash γ τ w r = slDenom γ τ ^ (2 : ℤ) * (Complex.sqrt (slDenom γ τ))⁻¹ *
      ∑ s : ZMod 4, starRingEnd ℂ (weilMatrix γ s r) * w s := rfl

private lemma weilJ_comp_weilDualSlash (γ : SL(2, ℤ)) (τ : ℍ) (w : ZMod 4 → ℂ) (r : ZMod 4) :
    slDenom γ τ ^ (-2 : ℤ) * weilJ γ τ (weilDualSlash γ τ w) r = w r := by
  set z : ℂ := slDenom γ τ
  have hz0 : z ≠ 0 := slDenom_ne_zero γ τ
  have hsq0 : Complex.sqrt z ≠ 0 := fun h ↦ hz0 (by rw [← sqrt_mul_self_complex z, h, mul_zero])
  dsimp only [weilJ, weilDualSlash]
  change z ^ (-2 : ℤ) * (Complex.sqrt z * ∑ s : ZMod 4, weilMatrix γ r s *
    (z ^ (2 : ℤ) * (Complex.sqrt z)⁻¹ * ∑ t : ZMod 4, starRingEnd ℂ (weilMatrix γ t s) * w t)) = w r
  have hsum : ∑ s : ZMod 4, weilMatrix γ r s *
      (z ^ (2 : ℤ) * (Complex.sqrt z)⁻¹ * ∑ t : ZMod 4, starRingEnd ℂ (weilMatrix γ t s) * w t) =
      z ^ (2 : ℤ) * (Complex.sqrt z)⁻¹ *
        ∑ t : ZMod 4,
          (∑ s : ZMod 4, weilMatrix γ r s * starRingEnd ℂ (weilMatrix γ t s)) * w t := by
    rw [Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum, Finset.mul_sum], Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum]; simp_rw [weilMatrix_unitary_row, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ r, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ r) h]
  calc z ^ (-2 : ℤ) * (Complex.sqrt z * (z ^ (2 : ℤ) * (Complex.sqrt z)⁻¹ * w r))
      = (z ^ (-2 : ℤ) * z ^ (2 : ℤ)) * (Complex.sqrt z * (Complex.sqrt z)⁻¹) * w r := by ring
    _ = w r := by rw [← zpow_add₀ hz0, show (-2 : ℤ) + 2 = 0 by omega, zpow_zero,
        mul_inv_cancel₀ hsq0, one_mul, one_mul]

/-- Even-symmetry preservation under `weilDualSlash`. -/
theorem weilDualSlash_even (γ : SL(2, ℤ)) (τ : ℍ) {w : ZMod 4 → ℂ}
    (hw : ∀ s, w (-s) = w s) (r : ZMod 4) :
    weilDualSlash γ τ w (-r) = weilDualSlash γ τ w r := by
  dsimp only [weilDualSlash]; congr 1; rw [← Equiv.sum_comp (Equiv.neg (ZMod 4))]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [weilMatrix_even_symm, hw]

private lemma weilDualSlash_comp_weilJ (γ : SL(2, ℤ)) (τ : ℍ) (v : ZMod 4 → ℂ) :
    weilDualSlash γ τ (fun t ↦ slDenom γ τ ^ (-2 : ℤ) * weilJ γ τ v t) = v := by
  ext s
  set z : ℂ := slDenom γ τ
  have hz0 : z ≠ 0 := slDenom_ne_zero γ τ
  have hsq0 : Complex.sqrt z ≠ 0 := fun h ↦ hz0 (by rw [← sqrt_mul_self_complex z, h, mul_zero])
  dsimp only [weilDualSlash, weilJ]
  change z ^ (2 : ℤ) * (Complex.sqrt z)⁻¹ * ∑ t : ZMod 4, starRingEnd ℂ (weilMatrix γ t s) *
    (z ^ (-2 : ℤ) * (Complex.sqrt z * ∑ a : ZMod 4, weilMatrix γ t a * v a)) = v s
  have hsum : ∑ t : ZMod 4, starRingEnd ℂ (weilMatrix γ t s) *
      (z ^ (-2 : ℤ) * (Complex.sqrt z * ∑ a : ZMod 4, weilMatrix γ t a * v a)) =
      z ^ (-2 : ℤ) * Complex.sqrt z *
        ∑ a : ZMod 4,
          (∑ t : ZMod 4, starRingEnd ℂ (weilMatrix γ t s) * weilMatrix γ t a) * v a := by
    rw [Finset.sum_congr rfl fun t _ ↦ by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum],
      Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsum]; simp_rw [weilMatrix_unitary_col, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ s, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ s) h]
  calc z ^ (2 : ℤ) * (Complex.sqrt z)⁻¹ * (z ^ (-2 : ℤ) * Complex.sqrt z * v s)
      = (z ^ (2 : ℤ) * z ^ (-2 : ℤ)) * ((Complex.sqrt z)⁻¹ * Complex.sqrt z) * v s := by ring
    _ = v s := by rw [← zpow_add₀ hz0, show (2 : ℤ) + -2 = 0 by omega, zpow_zero,
        inv_mul_cancel₀ hsq0, one_mul, one_mul]

/-- Left multiplication cocycle identity for `weilDualSlash` on even-symmetric vectors. -/
theorem weilDualSlash_mul_left (δ γ : SL(2, ℤ)) (τ : ℍ) {w : ZMod 4 → ℂ}
    (hw : ∀ s, w (-s) = w s) :
    weilDualSlash (δ * γ) τ w = weilDualSlash γ τ (weilDualSlash δ (γ • τ) w) := by
  let v₁ : ZMod 4 → ℂ := weilDualSlash (δ * γ) τ w
  let v₂ : ZMod 4 → ℂ := weilDualSlash γ τ (weilDualSlash δ (γ • τ) w)
  have hv2_even : ∀ s, v₂ (-s) = v₂ s :=
    weilDualSlash_even γ τ (weilDualSlash_even δ (γ • τ) hw)
  have hv_eq : (fun t ↦ slDenom (δ * γ) τ ^ (-2 : ℤ) * weilJ (δ * γ) τ v₁ t) =
      fun t ↦ slDenom (δ * γ) τ ^ (-2 : ℤ) * weilJ (δ * γ) τ v₂ t := by
    ext t
    rw [weilJ_comp_weilDualSlash, weilJ_cocycle_even δ γ τ hv2_even t, slDenom_mul δ γ τ,
      mul_zpow, show slDenom δ (γ • τ) ^ (-2 : ℤ) * slDenom γ τ ^ (-2 : ℤ) *
        weilJ δ (γ • τ) (weilJ γ τ v₂) t = slDenom δ (γ • τ) ^ (-2 : ℤ) *
        weilJ δ (γ • τ) (fun s ↦ slDenom γ τ ^ (-2 : ℤ) * weilJ γ τ v₂ s) t by
          rw [weilJ_smul]; ring]
    have hinner : (fun s ↦ slDenom γ τ ^ (-2 : ℤ) * weilJ γ τ v₂ s) =
        weilDualSlash δ (γ • τ) w := funext (weilJ_comp_weilDualSlash γ τ _)
    rw [hinner, weilJ_comp_weilDualSlash]
  change v₁ = v₂
  rw [← weilDualSlash_comp_weilJ (δ * γ) τ v₁, ← weilDualSlash_comp_weilJ (δ * γ) τ v₂, hv_eq]

/-- Right inverse multiplication identity for `weilDualSlash` on even-symmetric vectors. -/
theorem weilDualSlash_mul_inv_right (γ g : SL(2, ℤ)) (τ : ℍ) {w : ZMod 4 → ℂ}
    (hw : ∀ s, w (-s) = w s) (r : ZMod 4) :
    weilDualSlash (γ * g⁻¹) (g • τ) w r =
      slDenom g τ ^ (-2 : ℤ) * Complex.sqrt (slDenom g τ) *
        ∑ s : ZMod 4, weilMatrix g r s * weilDualSlash γ τ w s := by
  set u : ZMod 4 → ℂ := weilDualSlash γ τ w
  have hu_even : ∀ s, u (-s) = u s := weilDualSlash_even γ τ hw
  have hcoc_zpow : slDenom γ τ ^ (-2 : ℤ) =
      slDenom (γ * g⁻¹) (g • τ) ^ (-2 : ℤ) * slDenom g τ ^ (-2 : ℤ) := by
    have hc := slDenom_mul (γ * g⁻¹) g τ; rw [inv_mul_cancel_right] at hc; rw [hc, mul_zpow]
  let v₁ : ZMod 4 → ℂ := fun s ↦ slDenom g τ ^ (-2 : ℤ) * weilJ g τ u s
  let v₂ : ZMod 4 → ℂ := weilDualSlash (γ * g⁻¹) (g • τ) w
  have hv_eq : (fun t ↦ slDenom (γ * g⁻¹) (g • τ) ^ (-2 : ℤ) * weilJ (γ * g⁻¹) (g • τ) v₁ t) =
      fun t ↦ slDenom (γ * g⁻¹) (g • τ) ^ (-2 : ℤ) * weilJ (γ * g⁻¹) (g • τ) v₂ t := by
    ext t; rw [weilJ_comp_weilDualSlash, weilJ_smul]
    have hj := weilJ_cocycle_even (γ * g⁻¹) g τ hu_even t; rw [inv_mul_cancel_right] at hj
    rw [hj.symm, ← mul_assoc, ← hcoc_zpow]; exact weilJ_comp_weilDualSlash γ τ w t
  have hv12 : v₁ = v₂ := by
    rw [← weilDualSlash_comp_weilJ (γ * g⁻¹) (g • τ) v₁,
      ← weilDualSlash_comp_weilJ (γ * g⁻¹) (g • τ) v₂, hv_eq]
  simpa [v₁, v₂, weilJ, u, mul_assoc] using (congrFun hv12 r).symm

/-! ### 2. Whittaker Seed, Coprime Bottom Rows, and Harmonic Maass–Poincaré Series -/

/-- Normalized lower-incomplete-gamma Whittaker factor
$\Gamma(5/2)^{-1} \int_0^{4\pi \mu y} t^{3/2} e^{-t}\,dt$ of weight $-3/2$. -/
@[expose] def whittakerSeed (μ y : ℝ) : ℝ :=
  (Real.Gamma (5 / 2))⁻¹ * ∫ t in (0 : ℝ)..(4 * Real.pi * μ * y), t ^ (3 / 2 : ℝ) * Real.exp (-t)

/-- Explicit unfolding of `whittakerSeed`. -/
theorem whittakerSeed_def (μ y : ℝ) :
    whittakerSeed μ y = (Real.Gamma (5 / 2))⁻¹ *
      ∫ t in (0 : ℝ)..(4 * Real.pi * μ * y), t ^ (3 / 2 : ℝ) * Real.exp (-t) := rfl

/-- Identification of `whittakerSeed μ y` with
`TauCeti.regularizedGamma (5 / 2) (4 * π * μ * y)`. -/
theorem whittakerSeed_eq_regularizedGamma {μ y : ℝ} (hμ : 0 ≤ μ) (hy : 0 ≤ y) :
    whittakerSeed μ y = TauCeti.regularizedGamma (5 / 2) (4 * Real.pi * μ * y) := by
  have hx : 0 ≤ 4 * Real.pi * μ * y := by positivity
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx,
    whittakerSeed_def, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]; ring

/-- Uniform bounds `0 ≤ whittakerSeed μ y ≤ 1` and small-argument bound
`whittakerSeed μ y ≤ Γ(5/2)⁻¹ (4 π μ y)^{5/2}`. -/
theorem whittakerSeed_bounds {μ y : ℝ} (hμ : 0 ≤ μ) (hy : 0 < y) :
    0 ≤ whittakerSeed μ y ∧ whittakerSeed μ y ≤ 1 ∧
      whittakerSeed μ y ≤ (Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * μ * y) ^ (5 / 2 : ℝ) := by
  have hreg := whittakerSeed_eq_regularizedGamma hμ hy.le
  refine ⟨hreg ▸ TauCeti.regularizedGamma_nonneg _ _,
    hreg ▸ TauCeti.regularizedGamma_le_one _ _, ?_⟩
  set X : ℝ := 4 * Real.pi * μ * y
  have hX : 0 ≤ X := by positivity
  rw [whittakerSeed_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by norm_num)).le)
  have hmono := intervalIntegral.integral_mono_on hX
    (TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := 3 / 2) (by norm_num) 0 X)
    intervalIntegrable_const fun t ht ↦ calc t ^ (3 / 2 : ℝ) * Real.exp (-t)
      _ ≤ t ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by linarith [ht.1])) (Real.rpow_nonneg ht.1 _)
      _ ≤ X ^ (3 / 2 : ℝ) := by rw [mul_one]; exact Real.rpow_le_rpow ht.1 ht.2 (by norm_num)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  refine hmono.trans_eq ?_
  calc X * X ^ (3 / 2 : ℝ) = X ^ (1 : ℝ) * X ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
    _ = X ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add_of_nonneg hX zero_le_one (by norm_num)]; norm_num

/-- Harmonic Maass–Poincaré seed at $i\infty$ with index $(m, \beta)$ and normalization $2$. -/
@[expose] def poincareSeed (m : ℕ) (β r : ZMod 4) (τ : ℍ) : ℂ :=
  if r = β then 2 * (whittakerSeed ((m : ℝ) / 8) τ.im : ℂ) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (τ : ℂ))
  else 0

/-- Explicit unfolding of `poincareSeed`. -/
theorem poincareSeed_def (m : ℕ) (β r : ZMod 4) (τ : ℍ) :
    poincareSeed m β r τ = if r = β then 2 * (whittakerSeed ((m : ℝ) / 8) τ.im : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (τ : ℂ)) else 0 := rfl

/-- Evaluation of `poincareSeed`. -/
@[simp] theorem poincareSeed_apply (m : ℕ) (β r : ZMod 4) (τ : ℍ) :
    poincareSeed m β r τ = if r = β then 2 * (whittakerSeed ((m : ℝ) / 8) τ.im : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (τ : ℂ)) else 0 := rfl

/-- Canonical transversal for $\Gamma_\infty \backslash \mathrm{SL}_2(\mathbb{Z})$ consisting of
coprime integer bottom rows $(c, d)$ normalized by $c > 0$ or $(c, d) = (0, 1)$. -/
@[expose] def CoprimeBottomRow : Type :=
  {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1 ∧ (0 < p.1 ∨ (p.1 = 0 ∧ p.2 = 1))}

/-- Lift of a normalized coprime bottom row $p = (c, d)$ to $\mathrm{SL}_2(\mathbb{Z})$, sending
$(0, 1)$ to $1$. -/
@[expose] def bottomRowLift (p : CoprimeBottomRow) : SL(2, ℤ) :=
  if p.1.1 = 0 then 1
  else Classical.choose ((Int.isCoprime_iff_gcd_eq_one.mpr p.2.1).exists_SL2_row 1)

/-- Explicit unfolding of `bottomRowLift`. -/
theorem bottomRowLift_def (p : CoprimeBottomRow) :
    bottomRowLift p = if p.1.1 = 0 then 1
      else Classical.choose ((Int.isCoprime_iff_gcd_eq_one.mpr p.2.1).exists_SL2_row 1) := rfl

/-- Bottom row of `bottomRowLift p` agrees with `p.1`. -/
theorem bottomRowLift_row (p : CoprimeBottomRow) :
    bottomRowLift p 1 0 = p.1.1 ∧ bottomRowLift p 1 1 = p.1.2 := by
  dsimp only [bottomRowLift]
  split_ifs with hp0
  · rcases p.2.2 with hc | ⟨_, hd⟩ <;> [omega; simp [hp0, hd]]
  · exact Classical.choose_spec ((Int.isCoprime_iff_gcd_eq_one.mpr p.2.1).exists_SL2_row 1)

/-- Lift of the base row `(0, 1)` is `1 : SL(2, ℤ)`. -/
theorem bottomRowLift_base : bottomRowLift ⟨(0, 1), by decide⟩ = 1 := by
  simp [bottomRowLift]

/-- Vector-valued harmonic Maass–Poincaré series $P_{-3/2, m, \beta}$ of weight $-3/2$ for
$\rho_2$, summed over $\Gamma_\infty \backslash \mathrm{SL}_2(\mathbb{Z})$. -/
@[expose] def maassPoincareVec (m : ℕ) (β r : ZMod 4) (τ : ℍ) : ℂ :=
  ∑' p : CoprimeBottomRow,
    let γ := bottomRowLift p
    denom γ τ ^ (2 : ℤ) * (Complex.sqrt (denom γ τ))⁻¹ *
      starRingEnd ℂ (weilMatrix γ β r) * poincareSeed m β β (γ • τ)

/-- Explicit unfolding of `maassPoincareVec`. -/
theorem maassPoincareVec_def (m : ℕ) (β r : ZMod 4) (τ : ℍ) :
    maassPoincareVec m β r τ = ∑' p : CoprimeBottomRow,
      let γ := bottomRowLift p
      denom γ τ ^ (2 : ℤ) * (Complex.sqrt (denom γ τ))⁻¹ *
        starRingEnd ℂ (weilMatrix γ β r) * poincareSeed m β β (γ • τ) := rfl

/-- Harmonic Maass–Poincaré series $P_{-3/2, 8, 0}$ for the Weil representation $\rho_2$. -/
@[expose] def maassPoincare0Vec : ZMod 4 → ℍ → ℂ := maassPoincareVec 8 0

/-- Explicit unfolding of `maassPoincare0Vec`. -/
theorem maassPoincare0Vec_def : maassPoincare0Vec = maassPoincareVec 8 0 := rfl

/-- Evaluation of `maassPoincare0Vec`. -/
@[simp] theorem maassPoincare0Vec_apply (r : ZMod 4) (τ : ℍ) :
    maassPoincare0Vec r τ = maassPoincareVec 8 0 r τ := rfl

/-- Harmonic Maass–Poincaré series $P_{-3/2, 4, 2}$ for the Weil representation $\rho_2$. -/
@[expose] def maassPoincare2Vec : ZMod 4 → ℍ → ℂ := maassPoincareVec 4 2

/-- Explicit unfolding of `maassPoincare2Vec`. -/
theorem maassPoincare2Vec_def : maassPoincare2Vec = maassPoincareVec 4 2 := rfl

/-- Evaluation of `maassPoincare2Vec`. -/
@[simp] theorem maassPoincare2Vec_apply (r : ZMod 4) (τ : ℍ) :
    maassPoincare2Vec r τ = maassPoincareVec 4 2 r τ := rfl

/-- Individual `SL(2, ℤ)` summand of the harmonic Maass–Poincaré series `maassPoincareVec`. -/
@[expose] def poincareSummand (m : ℕ) (β : ZMod 4) (γ : SL(2, ℤ)) (τ : ℍ) (r : ZMod 4) : ℂ :=
  weilDualSlash γ τ (fun s ↦ poincareSeed m β s (γ • τ)) r

/-- Explicit unfolding of `poincareSummand`. -/
theorem poincareSummand_def (m : ℕ) (β : ZMod 4) (γ : SL(2, ℤ)) (τ : ℍ) (r : ZMod 4) :
    poincareSummand m β γ τ r = weilDualSlash γ τ (fun s ↦ poincareSeed m β s (γ • τ)) r := rfl

/-- Closed-form expression for `poincareSummand m β γ τ r`. -/
theorem poincareSummand_eq (m : ℕ) (β : ZMod 4) (γ : SL(2, ℤ)) (τ : ℍ) (r : ZMod 4) :
    poincareSummand m β γ τ r = denom γ τ ^ (2 : ℤ) * (Complex.sqrt (denom γ τ))⁻¹ *
      starRingEnd ℂ (weilMatrix γ β r) * poincareSeed m β β (γ • τ) := by
  dsimp only [poincareSummand, weilDualSlash]; rw [slDenom_eq]
  rw [Finset.sum_eq_single β (fun s _ hs ↦ by simp [poincareSeed, hs]) (by simp)]; ring

/-- Expression of `maassPoincareVec` as a `tsum` over `CoprimeBottomRow`. -/
theorem maassPoincareVec_eq_tsum (m : ℕ) (β r : ZMod 4) (τ : ℍ) :
    maassPoincareVec m β r τ =
      ∑' p : CoprimeBottomRow, poincareSummand m β (bottomRowLift p) τ r :=
  tsum_congr fun p ↦ (poincareSummand_eq m β (bottomRowLift p) τ r).symm

private lemma poincareSeed_even {m : ℕ} {β : ZMod 4} (hβ : -β = β) (τ : ℍ) (s : ZMod 4) :
    poincareSeed m β (-s) τ = poincareSeed m β s τ := by
  have hiff : (-s = β) ↔ (s = β) := ⟨fun h ↦ by rw [← neg_neg s, h, hβ], fun h ↦ by rw [h, hβ]⟩
  simp [poincareSeed, hiff]

private lemma weilDualSlash_T_seed {m : ℕ} {β : ZMod 4}
    (hmod : 8 ∣ (m + β.val ^ 2)) (z : ℍ) :
    weilDualSlash ModularGroup.T z (fun s ↦ poincareSeed m β s (ModularGroup.T • z)) =
      fun s ↦ poincareSeed m β s z := by
  ext r; dsimp only [weilDualSlash]
  have hden : slDenom ModularGroup.T z = 1 := by
    rw [slDenom_eq, ModularGroup.denom_apply]; simp [ModularGroup.T]
  have hT_smul : ModularGroup.T • z = (1 : ℝ) +ᵥ z := UpperHalfPlane.modular_T_smul z
  have him : (ModularGroup.T • z).im = z.im := by rw [hT_smul]; simp
  have hcoe : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by rw [hT_smul]; simp [add_comm]
  rw [hden, one_zpow, Complex.sqrt_one, inv_one, mul_one, one_mul,
    Finset.sum_eq_single β (fun s _ hs ↦ by simp [poincareSeed, hs]) (by simp)]
  simp only [weilMatrix_T, poincareSeed_apply, ↓reduceIte, him, hcoe]
  by_cases hr : r = β
  · subst hr; simp only [↓reduceIte, ← Complex.exp_conj]
    obtain ⟨k, hk⟩ := hmod
    have hexp : (starRingEnd ℂ) ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 / 4) +
        (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * ((z : ℂ) + 1)) =
        (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (z : ℂ)) +
        ((- (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hkC : (m : ℂ) + (r.val : ℂ) ^ 2 = 8 * (k : ℂ) := by exact_mod_cast hk
      simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast, map_ofNat]
      push_cast; linear_combination -(Real.pi : ℂ) * Complex.I / 4 * hkC
    calc _ = 2 * (whittakerSeed ((m : ℝ) / 8) z.im : ℂ) *
          (Complex.exp ((starRingEnd ℂ) ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 / 4)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * ((z : ℂ) + 1))) := by ring
      _ = _ := by
        rw [← Complex.exp_add, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [Ne.symm hr, hr]

private lemma weilDualSlash_neg_one_seed {m : ℕ} {β : ZMod 4} (hβ : -β = β) (z : ℍ) :
    weilDualSlash (-1) z (fun s ↦ poincareSeed m β s ((-1 : SL(2, ℤ)) • z)) =
      fun s ↦ poincareSeed m β s z := by
  ext r; dsimp only [weilDualSlash]
  rw [slDenom_eq, denom_neg_one_uhp, neg_one_smul_uhp, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
    Complex.sqrt_neg_one, inv_I, one_mul,
    Finset.sum_eq_single β (fun s _ hs ↦ by simp [poincareSeed, hs]) (by simp)]
  simp only [weilMatrix_neg_one, apply_ite (starRingEnd ℂ), map_neg, Complex.conj_I, map_zero,
    poincareSeed_apply, ↓reduceIte]
  have hiff : (β = -r) ↔ (r = β) :=
    ⟨fun h ↦ by rw [← neg_neg r, ← h, hβ], fun h ↦ by rw [h, hβ]⟩
  rw [if_congr hiff rfl rfl]
  by_cases hr : r = β
  · simp only [hr, ↓reduceIte, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · simp [hr]

private lemma poincareSummand_left_T_zpow {m : ℕ} {β : ZMod 4} (hβ : -β = β)
    (hmod : 8 ∣ (m + β.val ^ 2)) (k : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    poincareSummand m β (ModularGroup.T ^ k * γ) τ = poincareSummand m β γ τ := by
  have hT1 : ∀ g : SL(2, ℤ), poincareSummand m β (ModularGroup.T * g) τ =
      poincareSummand m β g τ := fun g ↦ by
    unfold poincareSummand
    rw [mul_smul, weilDualSlash_mul_left ModularGroup.T g τ (poincareSeed_even hβ _),
      weilDualSlash_T_seed hmod (g • τ)]
  have hnat : ∀ (n : ℕ) (g : SL(2, ℤ)),
      poincareSummand m β (ModularGroup.T ^ n * g) τ = poincareSummand m β g τ := by
    intro n; induction n with
    | zero => intro g; simp
    | succ n ih => intro g; rw [pow_succ', mul_assoc, hT1, ih]
  cases k with
  | ofNat n => simpa using hnat n γ
  | negSucc n =>
    have hinv := hnat (n + 1) (ModularGroup.T ^ (Int.negSucc n) * γ)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add,
      show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, one_mul] at hinv
    exact hinv.symm

/-- Two elements of `SL(2, ℤ)` with the same bottom row differ on the left by `T ^ k`. -/
theorem eq_T_zpow_mul_of_same_bottom_row {γ₁ γ₂ : SL(2, ℤ)}
    (hc : γ₁ 1 0 = γ₂ 1 0) (hd : γ₁ 1 1 = γ₂ 1 1) :
    ∃ k : ℤ, γ₁ = ModularGroup.T ^ k * γ₂ := by
  set δ : SL(2, ℤ) := γ₁ * γ₂⁻¹
  have hδ10 : δ 1 0 = 0 := by
    change (γ₁.1 * (γ₂⁻¹).1) 1 0 = 0; rw [Matrix.mul_apply, Fin.sum_univ_two]
    change γ₁ 1 0 * (γ₂⁻¹ : SL(2, ℤ)) 0 0 + γ₁ 1 1 * (γ₂⁻¹ : SL(2, ℤ)) 1 0 = 0
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hc, hd]; ring
  have hδ11 : δ 1 1 = 1 := by
    change (γ₁.1 * (γ₂⁻¹).1) 1 1 = 1; rw [Matrix.mul_apply, Fin.sum_univ_two]
    change γ₁ 1 0 * (γ₂⁻¹ : SL(2, ℤ)) 0 1 + γ₁ 1 1 * (γ₂⁻¹ : SL(2, ℤ)) 1 1 = 1
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hc, hd]
    have hdet := γ₂.det_coe; rw [Matrix.det_fin_two] at hdet; linarith
  have hδ00 : δ 0 0 = 1 := by
    have hdet := δ.det_coe; rw [Matrix.det_fin_two, hδ10, hδ11] at hdet; linarith
  set b : ℤ := δ 0 1
  refine ⟨b, ?_⟩
  have hδT : δ = ModularGroup.T ^ b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hδ00, hδ10, hδ11, b]
  calc γ₁ = δ * γ₂ := by simp [δ]
    _ = ModularGroup.T ^ b * γ₂ := by rw [hδT]

private def normBottomRow (c d : ℤ) : ℤ × ℤ :=
  if 0 < c ∨ (c = 0 ∧ 0 < d) then (c, d) else (-c, -d)

/-- Normalized coprime bottom row associated to `γ : SL(2, ℤ)`. -/
def toCoprimeBottomRow (γ : SL(2, ℤ)) : CoprimeBottomRow :=
  ⟨normBottomRow (γ 1 0) (γ 1 1), by
    have hdet := γ.det_coe; rw [Matrix.det_fin_two] at hdet
    have hgcd : Int.gcd (γ 1 0) (γ 1 1) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp ⟨-γ 0 1, γ 0 0, by linarith⟩
    dsimp only [normBottomRow]
    split_ifs with h
    · refine ⟨hgcd, ?_⟩
      rcases h with hc | ⟨hc0, hd⟩
      · exact Or.inl hc
      · rw [hc0] at hdet
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' (by linarith : γ 0 0 * γ 1 1 = 1) with
          ⟨_, hd1⟩ | ⟨_, hdm1⟩
        · exact Or.inr ⟨hc0, hd1⟩
        · omega
    · refine ⟨by simpa using hgcd, ?_⟩
      by_cases hc0 : γ 1 0 = 0
      · rw [hc0] at hdet
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' (by linarith : γ 0 0 * γ 1 1 = 1) with
          ⟨_, hd1⟩ | ⟨_, hdm1⟩
        · exact absurd (Or.inr ⟨hc0, by omega⟩) h
        · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl (by omega)⟩

private lemma toCoprimeBottomRow_val (γ : SL(2, ℤ)) :
    (toCoprimeBottomRow γ).1 = normBottomRow (γ 1 0) (γ 1 1) := rfl

/-- Sign dichotomy between the bottom row of `γ` and `toCoprimeBottomRow γ`. -/
theorem toCoprimeBottomRow_cases (γ : SL(2, ℤ)) :
    (γ 1 0 = (toCoprimeBottomRow γ).1.1 ∧ γ 1 1 = (toCoprimeBottomRow γ).1.2) ∨
      ((-γ) 1 0 = (toCoprimeBottomRow γ).1.1 ∧ (-γ) 1 1 = (toCoprimeBottomRow γ).1.2) := by
  rw [toCoprimeBottomRow_val]
  dsimp only [normBottomRow]
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private lemma toCoprimeBottomRow_neg (M : SL(2, ℤ)) :
    toCoprimeBottomRow (-M) = toCoprimeBottomRow M := by
  apply Subtype.ext
  rw [toCoprimeBottomRow_val, toCoprimeBottomRow_val]
  change normBottomRow (-M 1 0) (-M 1 1) = normBottomRow (M 1 0) (M 1 1)
  dsimp only [normBottomRow]
  have hdet := M.det_coe; rw [Matrix.det_fin_two] at hdet
  have hnz : ¬ (M 1 0 = 0 ∧ M 1 1 = 0) := fun ⟨h1, h2⟩ ↦ by rw [h1, h2] at hdet; norm_num at hdet
  split_ifs with h1 h2 h2 <;> [omega; simp; simp; omega]

private lemma toCoprimeBottomRow_T_zpow_mul (k : ℤ) (M : SL(2, ℤ)) :
    toCoprimeBottomRow (ModularGroup.T ^ k * M) = toCoprimeBottomRow M := by
  have h10 : (ModularGroup.T ^ k * M) 1 0 = M 1 0 := by
    change ((ModularGroup.T ^ k).1 * M.1) 1 0 = M 1 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [ModularGroup.coe_T_zpow]
  have h11 : (ModularGroup.T ^ k * M) 1 1 = M 1 1 := by
    change ((ModularGroup.T ^ k).1 * M.1) 1 1 = M 1 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [ModularGroup.coe_T_zpow]
  apply Subtype.ext
  rw [toCoprimeBottomRow_val, toCoprimeBottomRow_val, h10, h11]

private lemma toCoprimeBottomRow_lift (p : CoprimeBottomRow) :
    toCoprimeBottomRow (bottomRowLift p) = p := by
  obtain ⟨hc, hd⟩ := bottomRowLift_row p
  apply Subtype.ext
  rw [toCoprimeBottomRow_val, hc, hd]; dsimp only [normBottomRow]
  have hp : 0 < p.1.1 ∨ (p.1.1 = 0 ∧ 0 < p.1.2) := by
    rcases p.2.2 with h1 | ⟨h1, h2⟩ <;> [exact Or.inl h1; exact Or.inr ⟨h1, by omega⟩]
  simp [hp]

private lemma toCoprimeBottomRow_mul_inv (g : SL(2, ℤ)) (p : CoprimeBottomRow) :
    toCoprimeBottomRow (bottomRowLift (toCoprimeBottomRow (bottomRowLift p * g)) * g⁻¹) = p := by
  set q := toCoprimeBottomRow (bottomRowLift p * g)
  have h1 := bottomRowLift_row q
  have hsame : ∀ δ : SL(2, ℤ), δ 1 0 = q.1.1 → δ 1 1 = q.1.2 →
      toCoprimeBottomRow (bottomRowLift q * g⁻¹) = toCoprimeBottomRow (δ * g⁻¹) := by
    intro δ h0 h1'
    obtain ⟨k, hk⟩ := eq_T_zpow_mul_of_same_bottom_row (h1.1.trans h0.symm) (h1.2.trans h1'.symm)
    rw [hk, mul_assoc, toCoprimeBottomRow_T_zpow_mul]
  rcases toCoprimeBottomRow_cases (bottomRowLift p * g) with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rw [hsame _ hc hd, mul_inv_cancel_right, toCoprimeBottomRow_lift]
  · rw [hsame _ hc hd, neg_mul, mul_inv_cancel_right, toCoprimeBottomRow_neg,
      toCoprimeBottomRow_lift]

/-- Right multiplication permutation of `CoprimeBottomRow` induced by `g : SL(2, ℤ)`. -/
def coprimeBottomRowMulEquiv (g : SL(2, ℤ)) : CoprimeBottomRow ≃ CoprimeBottomRow where
  toFun p := toCoprimeBottomRow (bottomRowLift p * g)
  invFun p := toCoprimeBottomRow (bottomRowLift p * g⁻¹)
  left_inv := toCoprimeBottomRow_mul_inv g
  right_inv p := by simpa using toCoprimeBottomRow_mul_inv g⁻¹ p

/-- Inverse action formula for `coprimeBottomRowMulEquiv`. -/
@[simp] theorem coprimeBottomRowMulEquiv_symm_apply (g : SL(2, ℤ)) (p : CoprimeBottomRow) :
    (coprimeBottomRowMulEquiv g).symm p = toCoprimeBottomRow (bottomRowLift p * g⁻¹) := by
  rw [coprimeBottomRowMulEquiv]; rfl

private lemma poincareSummand_eq_lift {m : ℕ} {β : ZMod 4} (hβ : -β = β)
    (hmod : 8 ∣ (m + β.val ^ 2)) (γ : SL(2, ℤ)) (τ : ℍ) :
    poincareSummand m β γ τ = poincareSummand m β (bottomRowLift (toCoprimeBottomRow γ)) τ := by
  set q := toCoprimeBottomRow γ
  have hrow := bottomRowLift_row q
  rcases toCoprimeBottomRow_cases γ with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · obtain ⟨k, hk⟩ := eq_T_zpow_mul_of_same_bottom_row (hc.trans hrow.1.symm) (hd.trans hrow.2.symm)
    change poincareSummand m β γ τ = poincareSummand m β (bottomRowLift q) τ
    rw [hk, poincareSummand_left_T_zpow hβ hmod]
  · obtain ⟨k, hk⟩ := eq_T_zpow_mul_of_same_bottom_row (hc.trans hrow.1.symm) (hd.trans hrow.2.symm)
    have hneg : poincareSummand m β (-γ) τ = poincareSummand m β γ τ := by
      unfold poincareSummand
      rw [show (-γ : SL(2, ℤ)) = (-1 : SL(2, ℤ)) * γ by simp, mul_smul,
        weilDualSlash_mul_left (-1) γ τ (poincareSeed_even hβ _),
        weilDualSlash_neg_one_seed hβ (γ • τ)]
    change poincareSummand m β γ τ = poincareSummand m β (bottomRowLift q) τ
    rw [← hneg, hk, poincareSummand_left_T_zpow hβ hmod]

/-! ### 3. Local Uniform Convergence and $\mathrm{SL}_2(\mathbb{Z})$ Modularity -/

/-- Entrywise unitarity bound `‖weilMatrix γ r s‖ ≤ 1`. -/
theorem norm_weilMatrix_le_one (γ : SL(2, ℤ)) (r s : ZMod 4) : ‖weilMatrix γ r s‖ ≤ 1 := by
  have h1 := weilMatrix_unitary_col γ s s
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
  have hsum : ∑ t : ZMod 4, ‖weilMatrix γ t s‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hle : ‖weilMatrix γ r s‖ ^ 2 ≤ 1 :=
    hsum ▸ Finset.single_le_sum (fun t _ ↦ sq_nonneg ‖weilMatrix γ t s‖) (Finset.mem_univ r)
  nlinarith [norm_nonneg (weilMatrix γ r s)]

/-- Norm of the exponential seed factor `exp(-2 π i μ z)`. -/
theorem norm_exp_seed (μ : ℝ) (z : ℍ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) * (z : ℂ))‖ =
      Real.exp (2 * Real.pi * μ * z.im) := by
  rw [Complex.norm_exp]; congr 1
  have h : -2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) * (z : ℂ) =
      ((2 * Real.pi * μ * z.im : ℝ) : ℂ) + ((-2 * Real.pi * μ * z.re : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im (z : ℂ)]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; push_cast
    linear_combination (-2 * (Real.pi : ℂ) * (μ : ℂ) * (z.im : ℂ)) * Complex.I_sq
  rw [h]; simp [Complex.add_re, Complex.mul_re]

/-- Constant prefactor appearing in the vertical-strip majorant for `poincareSummand`. -/
@[expose] def poincareConst (m : ℕ) : ℝ :=
  2 * (Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * ((m : ℝ) / 8) + 1) ^ (5 / 2 : ℝ)

/-- Explicit unfolding of `poincareConst`. -/
theorem poincareConst_def (m : ℕ) :
    poincareConst m =
      2 * (Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * ((m : ℝ) / 8) + 1) ^ (5 / 2 : ℝ) := rfl

/-- Positivity of `poincareConst m`. -/
theorem poincareConst_pos (m : ℕ) : 0 < poincareConst m := by
  have hG : 0 < (Real.Gamma (5 / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
  dsimp [poincareConst]; positivity

/-- Decay bound `‖poincareSummand m β γ τ r‖ ≲ ‖denom γ τ‖^{-7/2}` when `γ 1 0 > 0`. -/
theorem norm_poincareSummand_le_of_pos_c (m : ℕ) (β r : ZMod 4) {γ : SL(2, ℤ)}
    (hc : 0 < γ 1 0) (τ : ℍ) :
    ‖poincareSummand m β γ τ r‖ ≤ poincareConst m * τ.im ^ (5 / 2 : ℝ) *
      Real.exp (2 * Real.pi * ((m : ℝ) / 8) / τ.im) * ‖denom γ τ‖ ^ (-7 / 2 : ℝ) := by
  set D : ℝ := ‖denom γ τ‖; set μ : ℝ := (m : ℝ) / 8; set Y : ℝ := (γ • τ).im
  have hD_pos : 0 < D := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ τ)
  have hc1 : (1 : ℝ) ≤ (γ 1 0 : ℝ) := by exact_mod_cast hc
  have hD_ge : τ.im ≤ D := by
    have him : (denom γ τ).im = (γ 1 0 : ℝ) * τ.im := by
      rw [ModularGroup.denom_apply]; simp [Complex.add_im, Complex.mul_im]
    calc τ.im ≤ (γ 1 0 : ℝ) * τ.im := le_mul_of_one_le_left τ.im_pos.le hc1
      _ = (denom γ τ).im := him.symm
      _ ≤ D := Complex.im_le_norm _
  have hY_eq : Y = τ.im / D ^ 2 := by
    simpa [Y, D, Complex.normSq_eq_norm_sq] using
      ModularGroup.im_smul_eq_div_normSq (g := γ) (z := τ)
  have hY_le_inv : Y ≤ (τ.im)⁻¹ := by
    rw [hY_eq, div_le_iff₀ (pow_pos hD_pos 2), inv_eq_one_div, div_mul_eq_mul_div,
      le_div_iff₀ τ.im_pos, one_mul, sq]
    exact mul_le_mul hD_ge hD_ge τ.im_pos.le hD_pos.le
  obtain ⟨hw0, _, hw_ub⟩ := whittakerSeed_bounds (by positivity : 0 ≤ μ) (γ • τ).im_pos
  have hexp_le : Real.exp (2 * Real.pi * μ * Y) ≤ Real.exp (2 * Real.pi * μ / τ.im) := by
    rw [div_eq_mul_inv]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hY_le_inv (by positivity))
  have hden_norm : ‖denom γ τ ^ (2 : ℤ) * (Complex.sqrt (denom γ τ))⁻¹‖ = D ^ (3 / 2 : ℝ) := by
    rw [Complex.norm_mul, norm_zpow, norm_inv, norm_sqrt_complex, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hD_pos.le, show D ^ (2 : ℤ) = D ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add hD_pos]; norm_num
  have hX_le : (4 * Real.pi * μ * Y) ^ (5 / 2 : ℝ) ≤
      (4 * Real.pi * μ + 1) ^ (5 / 2 : ℝ) * τ.im ^ (5 / 2 : ℝ) * D ^ (-5 : ℝ) := by
    rw [hY_eq, show 4 * Real.pi * μ * (τ.im / D ^ 2) = (4 * Real.pi * μ) * τ.im * (D ^ 2)⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr (pow_nonneg hD_pos.le 2)),
      Real.mul_rpow (by positivity) τ.im_pos.le, inv_rpow (pow_nonneg hD_pos.le 2),
      ← Real.rpow_natCast D 2, ← Real.rpow_mul hD_pos.le, ← Real.rpow_neg hD_pos.le,
      show -((2 : ℕ) * (5 / 2 : ℝ)) = -5 by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
      (Real.rpow_nonneg τ.im_pos.le _)) (Real.rpow_nonneg hD_pos.le _)
  have hG0 : 0 ≤ (Real.Gamma (5 / 2))⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos (by norm_num)).le
  have hseed_norm : ‖poincareSeed m β β (γ • τ)‖ ≤ 2 * (Real.Gamma (5 / 2))⁻¹ *
      (4 * Real.pi * μ + 1) ^ (5 / 2 : ℝ) * τ.im ^ (5 / 2 : ℝ) * D ^ (-5 : ℝ) *
      Real.exp (2 * Real.pi * μ / τ.im) := by
    rw [poincareSeed_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.norm_mul,
      Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hw0,
      show ((m : ℂ) / 8) = (μ : ℂ) by dsimp [μ]; push_cast; rfl, norm_exp_seed μ (γ • τ)]
    calc 2 * whittakerSeed μ Y * Real.exp (2 * Real.pi * μ * Y)
        ≤ 2 * ((Real.Gamma (5 / 2))⁻¹ * (4 * Real.pi * μ * Y) ^ (5 / 2 : ℝ)) *
            Real.exp (2 * Real.pi * μ / τ.im) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw_ub zero_le_two) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ ≤ 2 * ((Real.Gamma (5 / 2))⁻¹ * ((4 * Real.pi * μ + 1) ^ (5 / 2 : ℝ) *
            τ.im ^ (5 / 2 : ℝ) * D ^ (-5 : ℝ))) * Real.exp (2 * Real.pi * μ / τ.im) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hX_le hG0) zero_le_two) (Real.exp_pos _).le
      _ = _ := by ring
  rw [poincareSummand_eq, Complex.norm_mul, Complex.norm_mul, hden_norm, RCLike.norm_conj]
  calc D ^ (3 / 2 : ℝ) * ‖weilMatrix γ β r‖ * ‖poincareSeed m β β (γ • τ)‖
      ≤ D ^ (3 / 2 : ℝ) * 1 * (poincareConst m * τ.im ^ (5 / 2 : ℝ) * D ^ (-5 : ℝ) *
          Real.exp (2 * Real.pi * μ / τ.im)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_weilMatrix_le_one γ β r)
          (Real.rpow_nonneg hD_pos.le _)) hseed_norm (norm_nonneg _) (by positivity)
    _ = poincareConst m * τ.im ^ (5 / 2 : ℝ) * Real.exp (2 * Real.pi * μ / τ.im) *
          (D ^ (3 / 2 : ℝ) * D ^ (-5 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hD_pos, show (3 / 2 : ℝ) + -5 = -7 / 2 by norm_num]

private def rowToVec (p : CoprimeBottomRow) : Fin 2 → ℤ := ![p.1.1, p.1.2]
private lemma rowToVec_injective : Function.Injective rowToVec :=
  fun _ _ h ↦ Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
private lemma summable_coprime_norm_rpow :
    Summable fun p : CoprimeBottomRow ↦ ‖rowToVec p‖ ^ (-7 / 2 : ℝ) :=
  ((EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 7 / 2)).comp_injective
    rowToVec_injective).congr fun p ↦ by
      change ‖rowToVec p‖ ^ (-(7 / 2 : ℝ)) = ‖rowToVec p‖ ^ (-7 / 2 : ℝ); norm_num
private lemma denom_eq_rowToVec (p : CoprimeBottomRow) (τ : ℍ) :
    ‖denom (bottomRowLift p) τ‖ = ‖(rowToVec p 0 : ℂ) * (τ : ℂ) + (rowToVec p 1 : ℂ)‖ := by
  obtain ⟨hc, hd⟩ := bottomRowLift_row p; rw [ModularGroup.denom_apply]; simp [rowToVec, hc, hd]

/-- Base coprime bottom row `(0, 1)`. -/
@[expose] def p0Base : CoprimeBottomRow := ⟨(0, 1), by decide⟩

/-- Positivity of the lower-left entry `bottomRowLift p 1 0` whenever `p.1 ≠ (0, 1)`. -/
theorem pos_c_of_ne_base {p : CoprimeBottomRow} (hp : p.1 ≠ (0, 1)) :
    0 < bottomRowLift p 1 0 := by
  rw [(bottomRowLift_row p).1]; rcases p.2.2 with hc | ⟨hc0, hd1⟩
  · exact hc
  · exact absurd (Prod.ext hc0 hd1) hp

/-- Uniform summable majorant for `‖denom (bottomRowLift p) τ‖ ^ (-7 / 2)` on vertical strips. -/
theorem summable_denom_rpow_box {A B : ℝ} (hB : 0 < B) :
    ∃ u : CoprimeBottomRow → ℝ, Summable u ∧
      ∀ (p : CoprimeBottomRow) (τ : ℍ), |τ.re| ≤ A → B ≤ τ.im →
        ‖denom (bottomRowLift p) τ‖ ^ (-7 / 2 : ℝ) ≤ u p := by
  set r₀ : ℝ := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩
  have hr₀_pos : 0 < r₀ := EisensteinSeries.r_pos _
  let u : CoprimeBottomRow → ℝ := fun p ↦
    if p.1 = (0, 1) then 1 else r₀ ^ (-7 / 2 : ℝ) * ‖rowToVec p‖ ^ (-7 / 2 : ℝ)
  have hu : Summable u := by
    refine (summable_coprime_norm_rpow.mul_left (r₀ ^ (-7 / 2 : ℝ))).congr_cofinite ?_
    filter_upwards [(Set.finite_singleton p0Base).compl_mem_cofinite] with p hp
    have hp1 : p.1 ≠ (0, 1) := fun h ↦ hp (Subtype.ext h)
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hp1).symm
  refine ⟨u, hu, fun p τ hre him ↦ ?_⟩
  by_cases hp : p.1 = (0, 1)
  · have hlift : bottomRowLift p = 1 := by
      have : p = p0Base := Subtype.ext hp; rw [this]; exact bottomRowLift_base
    simp [u, hp, hlift]
  · simp only [u, hp, ↓reduceIte]; rw [denom_eq_rowToVec]
    simpa [r₀, show -(7 / 2 : ℝ) = -7 / 2 by norm_num] using
      EisensteinSeries.summand_bound_of_mem_verticalStrip (by norm_num : (0 : ℝ) ≤ 7 / 2)
        (rowToVec p) hB ((UpperHalfPlane.mem_verticalStrip_iff A B τ).mpr ⟨hre, him⟩)

private lemma norm_poincareSeed_le (m : ℕ) (β : ZMod 4) (z : ℍ) :
    ‖poincareSeed m β β z‖ ≤ 2 * Real.exp (2 * Real.pi * ((m : ℝ) / 8) * z.im) := by
  obtain ⟨hw0, hw1, _⟩ := whittakerSeed_bounds (by positivity : 0 ≤ (m : ℝ) / 8) z.im_pos
  rw [poincareSeed_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.norm_mul,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hw0,
    show ((m : ℂ) / 8) = (((m : ℝ) / 8 : ℝ) : ℂ) by push_cast; rfl, norm_exp_seed]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw1 zero_le_two) (Real.exp_pos _).le

/-- Uniform summable majorant for `poincareSummand` on compact-height vertical strips. -/
theorem summable_poincareSummand_box (m : ℕ) (β r : ZMod 4) {A B Y : ℝ}
    (hB : 0 < B) (hY : B ≤ Y) :
    ∃ u : CoprimeBottomRow → ℝ, Summable u ∧
      ∀ p : CoprimeBottomRow, ∀ τ : ℍ, |τ.re| ≤ A → B ≤ τ.im → τ.im ≤ Y →
        ‖poincareSummand m β (bottomRowLift p) τ r‖ ≤ u p := by
  have hY_pos : 0 < Y := hB.trans_le hY
  obtain ⟨u₀, hu₀, hle₀⟩ := summable_denom_rpow_box (A := A) hB
  set μ : ℝ := (m : ℝ) / 8
  set C : ℝ := poincareConst m * Y ^ (5 / 2 : ℝ) * Real.exp (2 * Real.pi * μ / B)
  have hC : 0 ≤ C := by have := poincareConst_pos m; positivity
  let u : CoprimeBottomRow → ℝ := fun p ↦
    if p.1 = (0, 1) then 2 * Real.exp (2 * Real.pi * μ * Y) else C * u₀ p
  have hu : Summable u := by
    refine (hu₀.mul_left C).congr_cofinite ?_
    filter_upwards [(Set.finite_singleton p0Base).compl_mem_cofinite] with p hp
    have hp1 : p.1 ≠ (0, 1) := fun h ↦ hp (Subtype.ext h)
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hp1).symm
  refine ⟨u, hu, fun p τ hre him_lo him_hi ↦ ?_⟩
  by_cases hp : p.1 = (0, 1)
  · have hlift : bottomRowLift p = 1 := by
      have : p = p0Base := Subtype.ext hp; rw [this]; exact bottomRowLift_base
    have hden1 : denom (1 : SL(2, ℤ)) τ = 1 := by rw [ModularGroup.denom_apply]; simp
    simp only [u, hp, ↓reduceIte, hlift, poincareSummand_eq, hden1, one_zpow, Complex.sqrt_one,
      inv_one, mul_one, one_mul, one_smul, Complex.norm_mul, RCLike.norm_conj]
    calc ‖weilMatrix 1 β r‖ * ‖poincareSeed m β β τ‖
        ≤ 1 * (2 * Real.exp (2 * Real.pi * μ * τ.im)) :=
          mul_le_mul (norm_weilMatrix_le_one 1 β r) (norm_poincareSeed_le m β τ)
            (norm_nonneg _) zero_le_one
      _ ≤ 2 * Real.exp (2 * Real.pi * μ * Y) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him_hi (by positivity))) zero_le_two
  · simp only [u, hp, ↓reduceIte]
    have h1 := norm_poincareSummand_le_of_pos_c m β r (pos_c_of_ne_base hp) τ
    have him5 : τ.im ^ (5 / 2 : ℝ) ≤ Y ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow τ.im_pos.le him_hi (by norm_num)
    have hexp : Real.exp (2 * Real.pi * μ / τ.im) ≤ Real.exp (2 * Real.pi * μ / B) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity) hB him_lo)
    have hpre : poincareConst m * τ.im ^ (5 / 2 : ℝ) * Real.exp (2 * Real.pi * μ / τ.im) ≤ C :=
      mul_le_mul (mul_le_mul_of_nonneg_left him5 (poincareConst_pos m).le) hexp
        (Real.exp_pos _).le (by have := poincareConst_pos m; positivity)
    exact h1.trans (mul_le_mul hpre (hle₀ p τ hre him_lo) (Real.rpow_nonneg (norm_nonneg _) _) hC)

/-- Pointwise summability of the Maass–Poincaré series on `ℍ`. -/
theorem summable_poincareSummand (m : ℕ) (β r : ZMod 4) (τ : ℍ) :
    Summable fun p : CoprimeBottomRow ↦ poincareSummand m β (bottomRowLift p) τ r := by
  obtain ⟨u, hu, hle⟩ := summable_poincareSummand_box m β r (A := |τ.re|) (B := τ.im) (Y := τ.im)
    τ.im_pos le_rfl
  exact hu.of_norm_bounded fun p ↦ hle p τ le_rfl le_rfl le_rfl

private lemma maassPoincareVec_transform_aux {m : ℕ} {β : ZMod 4} (hβ : -β = β)
    (hmod : 8 ∣ (m + β.val ^ 2)) (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    maassPoincareVec m β r (γ • τ) = denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * maassPoincareVec m β s τ := by
  simp_rw [maassPoincareVec_eq_tsum]
  have hsum : ∀ s : ZMod 4,
      Summable fun p : CoprimeBottomRow ↦ poincareSummand m β (bottomRowLift p) τ s :=
    fun s ↦ summable_poincareSummand m β s τ
  have hterm : ∀ p : CoprimeBottomRow,
      poincareSummand m β (bottomRowLift ((coprimeBottomRowMulEquiv γ).symm p)) (γ • τ) r =
        denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) *
          ∑ s : ZMod 4, weilMatrix γ r s * poincareSummand m β (bottomRowLift p) τ s := by
    intro p
    have heq := poincareSummand_eq_lift hβ hmod (bottomRowLift p * γ⁻¹) (γ • τ)
    have hmul : (bottomRowLift p * γ⁻¹) • (γ • τ) = bottomRowLift p • τ := by
      rw [← mul_smul, inv_mul_cancel_right]
    have hact := congrFun heq r
    rw [coprimeBottomRowMulEquiv_symm_apply]
    change poincareSummand m β (bottomRowLift p * γ⁻¹) (γ • τ) r =
      poincareSummand m β (bottomRowLift (toCoprimeBottomRow (bottomRowLift p * γ⁻¹)))
        (γ • τ) r at hact
    rw [← hact]
    unfold poincareSummand
    rw [hmul, weilDualSlash_mul_inv_right (bottomRowLift p) γ τ (poincareSeed_even hβ _) r,
      slDenom_eq]
  rw [← (coprimeBottomRowMulEquiv γ).symm.tsum_eq]
  simp_rw [hterm]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun s _ ↦ (hsum s).mul_left _]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ tsum_mul_left)

/-- Weight-$-3/2$ transformation of `maassPoincare0Vec` under $\mathrm{SL}_2(\mathbb{Z})$ for
$\rho_2$. -/
theorem maassPoincare0Vec_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    maassPoincare0Vec r (γ • τ) = denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * maassPoincare0Vec s τ :=
  maassPoincareVec_transform_aux (by decide) (by decide) γ r τ

/-- Weight-$-3/2$ transformation of `maassPoincare2Vec` under $\mathrm{SL}_2(\mathbb{Z})$ for
$\rho_2$. -/
theorem maassPoincare2Vec_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    maassPoincare2Vec r (γ • τ) = denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * maassPoincare2Vec s τ :=
  maassPoincareVec_transform_aux (by decide) (by decide) γ r τ

end

end Papers.arxiv_2607_19427
