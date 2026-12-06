module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2601_10736.TubeGeometry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Circle Cross-Section Homeomorphism and Time-Varying Central Tube Confinement

Formalization of the first-order momentum reduction from Section 2.1 (`Remark 2.5`,
`paper4.tex` lines 260--271) and the closed-tube topology and confinement analysis from Section 3
(`Definition 2.2`, `Figure 3(a)`, `paper4.tex` lines 214--219, 277--281, 415--418, and 437) of
Johannes Hagel, *Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion*
(`arXiv:2601.10736v1`).

## Main declarations

- `Papers.arxiv_2601_10736.Dynamics.firstOrder_reduction_of_approxInvariantHom`:
  reduction of a second-order trajectory on the invariant level set `approxInvariantHom = K` to
  the two first-order momentum branches `p = momentumBranchPos` or `p = momentumBranchNeg`.
- `Papers.arxiv_2601_10736.Dynamics.closed_tubeCrossSection_homeomorph_circle`:
  explicit homeomorphism `Circle ≃ₜ {zp ∈ tubeCrossSection ε y K t | zp.1 ∈ Set.Icc r₂ r₃}`
  between the canonical unit circle `Circle` and the central closed-tube oval whenever `0 < y t`
  and `0 < bridgeDiscriminant ε y K t`.
- `Papers.arxiv_2601_10736.Dynamics.gapCriticalZ`,
  `Papers.arxiv_2601_10736.Dynamics.gapCriticalZ_def`,
  `Papers.arxiv_2601_10736.Dynamics.gapCriticalZ_apply`,
  `Papers.arxiv_2601_10736.Dynamics.gapCriticalZ_mem_Ioo_and_disc_neg`,
  `Papers.arxiv_2601_10736.Dynamics.continuous_gapCriticalZ`,
  `Papers.arxiv_2601_10736.Dynamics.continuousOn_gapCriticalZ`,
  `Papers.arxiv_2601_10736.Dynamics.gapMaxZ`,
  `Papers.arxiv_2601_10736.Dynamics.gapMaxZ_def`,
  `Papers.arxiv_2601_10736.Dynamics.gapMaxZ_apply`,
  `Papers.arxiv_2601_10736.Dynamics.gapMaxZ_mem_Ioo_and_disc_pos`,
  `Papers.arxiv_2601_10736.Dynamics.continuous_gapMaxZ`,
  `Papers.arxiv_2601_10736.Dynamics.covariant_pos_of_bridgeDiscriminant_pos`:
  left local-minimum and right local-maximum critical points $z_{\mathrm{crit}}(t)$ and
  $z_{\mathrm{max}}(t)$ of the cubic momentum discriminant, positivity of the quadratic covariant
  in closed regimes, and their global and restricted continuity for $C^2$ positive profiles `y`.
- `Papers.arxiv_2601_10736.Dynamics.continuousOn_ordered_momentumDisc_roots`,
  `Papers.arxiv_2601_10736.Dynamics.closed_invariantTube_homeomorph_cylinder`,
  `Papers.arxiv_2601_10736.Dynamics.timeVarying_central_tube_confinement`:
  continuity of the three ordered cubic roots $r_1(t) < r_2(t) < r_3(t)$ on closed-regime sets,
  the time-varying cylinder homeomorphism `Circle × Set.Icc t₀ t₁ ≃ₜ ...` onto the central
  invariant tube component, and uniform time-varying confinement of any continuous curve in the
  invariant tube starting to the right of $z_{\mathrm{crit}}(t_0)$.

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`, Sections 2.1 and 3):
- First-order ODE reduction along an invariant level set (`Remark 2.5`, lines 260--271):
  `Papers.arxiv_2601_10736.Dynamics.firstOrder_reduction_of_approxInvariantHom`.
- Closed single-valued tube cross section and cylinder topology (`Definition 2.2`, lines 214--219;
  `Figure 3(a)`, lines 415--418):
  `Papers.arxiv_2601_10736.Dynamics.closed_tubeCrossSection_homeomorph_circle`,
  `Papers.arxiv_2601_10736.Dynamics.continuousOn_ordered_momentumDisc_roots`,
  `Papers.arxiv_2601_10736.Dynamics.closed_invariantTube_homeomorph_cylinder`.
- Algebraic confinement in the central tube before bridge opening (Section 3, lines 277--281 and
  437): `Papers.arxiv_2601_10736.Dynamics.gapCriticalZ`,
  `Papers.arxiv_2601_10736.Dynamics.gapCriticalZ_mem_Ioo_and_disc_neg`,
  `Papers.arxiv_2601_10736.Dynamics.continuous_gapCriticalZ`,
  `Papers.arxiv_2601_10736.Dynamics.continuousOn_gapCriticalZ`,
  `Papers.arxiv_2601_10736.Dynamics.covariant_pos_of_bridgeDiscriminant_pos`,
  `Papers.arxiv_2601_10736.Dynamics.gapMaxZ`,
  `Papers.arxiv_2601_10736.Dynamics.gapMaxZ_mem_Ioo_and_disc_pos`,
  `Papers.arxiv_2601_10736.Dynamics.continuous_gapMaxZ`,
  `Papers.arxiv_2601_10736.Dynamics.timeVarying_central_tube_confinement`.
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

/-! ### 1. First-Order Momentum Branch Reduction -/

/-- **First-Order ODE Reduction (`Remark 2.5`, `paper4.tex` lines 260--271)**: whenever `0 < y t`
and a trajectory `z : ℝ → ℝ` lies on the approximate invariant level set
`approxInvariantHom ε y (z t) (deriv z t) t = K`, its velocity `deriv z t` satisfies one of the two
first-order momentum branch relations `deriv z t = momentumBranchPos ε y K (z t) t` or
`deriv z t = momentumBranchNeg ε y K (z t) t`. -/
theorem firstOrder_reduction_of_approxInvariantHom {y z : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (hinv : approxInvariantHom ε y (z t) (deriv z t) t = K) :
    deriv z t = momentumBranchPos ε y K (z t) t ∨
      deriv z t = momentumBranchNeg ε y K (z t) t := by
  have hD : 0 ≤ momentumDisc ε y K (z t) t :=
    (exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg hy ε K (z t)).mp ⟨deriv z t, hinv⟩
  exact (approxInvariantHom_eq_iff_momentumBranch hy hD (deriv z t)).mp hinv

/-! ### 2. Homeomorphism Between the Central Tube Cross Section and the Circle -/

private noncomputable def euclUnitCircle : Set (ℝ × ℝ) :=
  {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 = 1}

private lemma circle_re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have hns : Complex.normSq (u : ℂ) = 1 := Circle.normSq_coe u
  rw [Complex.normSq_apply] at hns
  nlinarith

private noncomputable def circleToEuclCircle : Circle ≃ₜ euclUnitCircle where
  toFun u := ⟨((u : ℂ).re, (u : ℂ).im), circle_re_sq_add_im_sq u⟩
  invFun v :=
    ⟨⟨v.1.1, v.1.2⟩, by
      change (⟨v.1.1, v.1.2⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right]
      have hv : v.1.1 ^ 2 + v.1.2 ^ 2 = 1 := v.2
      have hsq : ‖(⟨v.1.1, v.1.2⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp only
        nlinarith
      nlinarith [norm_nonneg (⟨v.1.1, v.1.2⟩ : ℂ)]⟩
  left_inv u := by
    apply Circle.ext
    apply Complex.ext <;> rfl
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ circle_re_sq_add_im_sq
    exact (Complex.continuous_re.comp continuous_subtype_val).prodMk
      (Complex.continuous_im.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hfun : (fun v : euclUnitCircle ↦ (⟨v.1.1, v.1.2⟩ : ℂ)) =
        fun v ↦ (v.1.1 : ℂ) + (v.1.2 : ℂ) * Complex.I := by
      funext v
      apply Complex.ext <;> simp
    rw [hfun]
    have hv1 : Continuous (fun v : euclUnitCircle ↦ v.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hv2 : Continuous (fun v : euclUnitCircle ↦ v.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp hv1).add
      ((Complex.continuous_ofReal.comp hv2).mul continuous_const)

private lemma cubic_eq_factor_of_three_roots {P : Cubic ℝ}
    {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : P.toPoly.eval r₁ = 0) (hr₂ : P.toPoly.eval r₂ = 0) (hr₃ : P.toPoly.eval r₃ = 0) :
    ∀ z : ℝ, P.toPoly.eval z = P.a * (z - r₁) * (z - r₂) * (z - r₃) := by
  have hev : ∀ x : ℝ, P.toPoly.eval x = P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d := by
    intro x; simp [Cubic.toPoly]
  rw [hev] at hr₁ hr₂ hr₃
  let b' : ℝ := P.b + P.a * r₁
  let c' : ℝ := P.c + P.b * r₁ + P.a * r₁ ^ 2
  have hfac1 : ∀ x : ℝ, P.toPoly.eval x = (x - r₁) * (P.a * x ^ 2 + b' * x + c') := by
    intro x
    rw [hev x]
    dsimp only [b', c']
    linear_combination hr₁
  have hq2 : P.a * r₂ ^ 2 + b' * r₂ + c' = 0 := by
    have h := hfac1 r₂
    rw [hev r₂, hr₂] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by linarith)
  have hq3 : P.a * r₃ ^ 2 + b' * r₃ + c' = 0 := by
    have h := hfac1 r₃
    rw [hev r₃, hr₃] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by linarith)
  have hb' : P.a * (r₂ + r₃) + b' = 0 := by
    have hmul : (r₂ - r₃) * (P.a * (r₂ + r₃) + b') = 0 := by linear_combination hq2 - hq3
    exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
  intro z
  rw [hfac1 z]
  have hq_z : P.a * z ^ 2 + b' * z + c' = P.a * (z - r₂) * (z - r₃) := by
    linear_combination (z - r₂) * hb' + hq2
  rw [hq_z]
  ring

private noncomputable def euclCircleToCentralOval {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (heval : ∀ z : ℝ, momentumDisc ε y K z t =
      (momentumDiscCubic ε y K t).a * (z - r₁) * (z - r₂) * (z - r₃)) :
    euclUnitCircle ≃ₜ {zp ∈ tubeCrossSection ε y K t | zp.1 ∈ Set.Icc r₂ r₃} :=
  let m : ℝ := (r₂ + r₃) / 2
  let R : ℝ := (r₃ - r₂) / 2
  let A : ℝ := -(momentumDiscCubic ε y K t).a
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hA_pos : 0 < A := neg_pos.mpr (momentumDiscCubic_a_neg hy)
  have hA5 : invariantCoeffA5 y t ≠ 0 := by
    rw [invariantCoeffA5_apply]
    linarith
  { toFun := fun v ↦
      let z := m + R * v.1.1
      let σ := v.1.2 * R * Real.sqrt (A * (z - r₁))
      let p := (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) + σ) /
        (2 * invariantCoeffA5 y t)
      ⟨(z, p), by
        have hv : v.1.1 ^ 2 + v.1.2 ^ 2 = 1 := v.2
        have hv1_sq : v.1.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg v.1.2]
        have hv1_lo : -1 ≤ v.1.1 := by nlinarith
        have hv1_hi : v.1.1 ≤ 1 := by nlinarith
        have hz_Icc : z ∈ Set.Icc r₂ r₃ := by
          dsimp only [z, m, R]
          exact ⟨by nlinarith, by nlinarith⟩
        have hAz_nonneg : 0 ≤ A * (z - r₁) := by
          have : r₁ < z := h12.trans_le hz_Icc.1
          exact mul_nonneg hA_pos.le (sub_nonneg.mpr this.le)
        have hdisc : momentumDisc ε y K z t = σ ^ 2 := by
          have h1 : z - r₂ = R * (1 + v.1.1) := by dsimp [z, m, R]; ring
          have h2 : z - r₃ = -R * (1 - v.1.1) := by dsimp [z, m, R]; ring
          have h3 : (momentumDiscCubic ε y K t).a = -A := by dsimp [A]; ring
          rw [heval z, h1, h2, h3]
          dsimp only [σ]
          calc
            -A * (z - r₁) * (R * (1 + v.1.1)) * (-R * (1 - v.1.1))
                = A * (z - r₁) * R ^ 2 * (1 - v.1.1 ^ 2) := by ring
            _ = A * (z - r₁) * R ^ 2 * v.1.2 ^ 2 := by
                rw [show 1 - v.1.1 ^ 2 = v.1.2 ^ 2 by linarith]
            _ = v.1.2 ^ 2 * R ^ 2 * (Real.sqrt (A * (z - r₁))) ^ 2 := by
                rw [Real.sq_sqrt hAz_nonneg]; ring
            _ = (v.1.2 * R * Real.sqrt (A * (z - r₁))) ^ 2 := by ring
        have hquad := four_mul_invariantCoeffA5_mul_approxInvariantHom_sub ε y K z p t
        have hlin : 2 * invariantCoeffA5 y t * p +
            (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) = σ := by
          dsimp only [p]
          field_simp [hA5]
          ring
        rw [hlin, ← hdisc, sub_self] at hquad
        have h4A5 : 4 * invariantCoeffA5 y t ≠ 0 := mul_ne_zero (by norm_num) hA5
        have hinv : approxInvariantHom ε y z p t = K :=
          sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left h4A5)
        exact ⟨(mem_tubeCrossSection_iff ε y K t (z, p)).mpr hinv, hz_Icc⟩⟩
    invFun := fun zp ↦
      let z := zp.1.1
      let p := zp.1.2
      let σ := 2 * invariantCoeffA5 y t * p + (invariantCoeffA2 ε t + invariantCoeffA4 y t * z)
      ⟨((z - m) / R, σ / (R * Real.sqrt (A * (z - r₁)))), by
        have hAz_pos : 0 < A * (z - r₁) :=
          mul_pos hA_pos (sub_pos.mpr (h12.trans_le zp.2.2.1))
        have hinv : approxInvariantHom ε y z p t = K :=
          (mem_tubeCrossSection_iff ε y K t (z, p)).mp zp.2.1
        have hquad := four_mul_invariantCoeffA5_mul_approxInvariantHom_sub ε y K z p t
        rw [hinv, sub_self, mul_zero] at hquad
        have hσ_sq : σ ^ 2 = momentumDisc ε y K z t := by
          dsimp only [σ]; linarith
        have hdisc_fac : momentumDisc ε y K z t =
            A * (z - r₁) * (R ^ 2 - (z - m) ^ 2) := by
          have h3 : (momentumDiscCubic ε y K t).a = -A := by dsimp [A]; ring
          have hprod : (z - r₂) * (z - r₃) = (z - m) ^ 2 - R ^ 2 := by dsimp [m, R]; ring
          rw [heval z, h3, mul_assoc (-A * (z - r₁)), hprod]
          ring
        have hzr1_ne : z - r₁ ≠ 0 := (sub_pos.mpr (h12.trans_le zp.2.2.1)).ne'
        change ((z - m) / R) ^ 2 + (σ / (R * Real.sqrt (A * (z - r₁)))) ^ 2 = 1
        rw [div_pow, div_pow σ, mul_pow, Real.sq_sqrt hAz_pos.le, hσ_sq, hdisc_fac]
        field_simp [hR_pos.ne', hA_pos.ne', hzr1_ne]
        ring⟩
    left_inv := fun v ↦ by
      apply Subtype.ext
      dsimp only
      set z := m + R * v.1.1
      have hAz_pos : 0 < A * (z - r₁) := by
        have hv : v.1.1 ^ 2 + v.1.2 ^ 2 = 1 := v.2
        have hv1_lo : -1 ≤ v.1.1 := by nlinarith [sq_nonneg v.1.2]
        have hz_ge : r₂ ≤ z := by dsimp [z, m, R]; nlinarith
        exact mul_pos hA_pos (sub_pos.mpr (h12.trans_le hz_ge))
      have hden_ne : R * Real.sqrt (A * (z - r₁)) ≠ 0 :=
        mul_ne_zero hR_pos.ne' (Real.sqrt_pos.mpr hAz_pos).ne'
      ext
      · dsimp only [z]
        field_simp [hR_pos.ne']
        ring
      · dsimp only
        have hlin : 2 * invariantCoeffA5 y t *
            ((-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) +
                v.1.2 * R * Real.sqrt (A * (z - r₁))) / (2 * invariantCoeffA5 y t)) +
            (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) =
            v.1.2 * (R * Real.sqrt (A * (z - r₁))) := by
          field_simp [hA5]
          ring
        rw [hlin, mul_div_cancel_right₀ _ hden_ne]
    right_inv := fun zp ↦ by
      apply Subtype.ext
      dsimp only
      have hAz_pos : 0 < A * (zp.1.1 - r₁) :=
        mul_pos hA_pos (sub_pos.mpr (h12.trans_le zp.2.2.1))
      have hden_ne : R * Real.sqrt (A * (zp.1.1 - r₁)) ≠ 0 :=
        mul_ne_zero hR_pos.ne' (Real.sqrt_pos.mpr hAz_pos).ne'
      have hz_eq : m + R * ((zp.1.1 - m) / R) = zp.1.1 := by
        field_simp [hR_pos.ne']
        ring
      ext
      · exact hz_eq
      · dsimp only
        rw [hz_eq]
        set σ := 2 * invariantCoeffA5 y t * zp.1.2 +
          (invariantCoeffA2 ε t + invariantCoeffA4 y t * zp.1.1)
        have hmul : σ / (R * Real.sqrt (A * (zp.1.1 - r₁))) * R *
            Real.sqrt (A * (zp.1.1 - r₁)) = σ := by
          rw [mul_assoc, div_mul_cancel₀ _ hden_ne]
        rw [hmul]
        dsimp only [σ]
        field_simp [hA5]
        ring
    continuous_toFun := by
      have hv1 : Continuous (fun v : euclUnitCircle ↦ v.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have hv2 : Continuous (fun v : euclUnitCircle ↦ v.1.2) :=
        continuous_snd.comp continuous_subtype_val
      have hz : Continuous (fun v : euclUnitCircle ↦ m + R * v.1.1) :=
        continuous_const.add (continuous_const.mul hv1)
      have hσ : Continuous (fun v : euclUnitCircle ↦
          v.1.2 * R * Real.sqrt (A * (m + R * v.1.1 - r₁))) :=
        (hv2.mul continuous_const).mul
          (Real.continuous_sqrt.comp (continuous_const.mul (hz.sub continuous_const)))
      have hp : Continuous (fun v : euclUnitCircle ↦
          (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * (m + R * v.1.1)) +
              v.1.2 * R * Real.sqrt (A * (m + R * v.1.1 - r₁))) /
            (2 * invariantCoeffA5 y t)) :=
        (((continuous_const.add (continuous_const.mul hz)).neg.add hσ).div_const _)
      exact Continuous.subtype_mk (hz.prodMk hp) _
    continuous_invFun := by
      have hz : Continuous (fun zp : {zp ∈ tubeCrossSection ε y K t |
          zp.1 ∈ Set.Icc r₂ r₃} ↦ zp.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have hp : Continuous (fun zp : {zp ∈ tubeCrossSection ε y K t |
          zp.1 ∈ Set.Icc r₂ r₃} ↦ zp.1.2) :=
        continuous_snd.comp continuous_subtype_val
      have hσ : Continuous (fun zp : {zp ∈ tubeCrossSection ε y K t |
          zp.1 ∈ Set.Icc r₂ r₃} ↦
          2 * invariantCoeffA5 y t * zp.1.2 +
            (invariantCoeffA2 ε t + invariantCoeffA4 y t * zp.1.1)) :=
        (continuous_const.mul hp).add (continuous_const.add (continuous_const.mul hz))
      have hden : Continuous (fun zp : {zp ∈ tubeCrossSection ε y K t |
          zp.1 ∈ Set.Icc r₂ r₃} ↦
          R * Real.sqrt (A * (zp.1.1 - r₁))) :=
        continuous_const.mul
          (Real.continuous_sqrt.comp (continuous_const.mul (hz.sub continuous_const)))
      have hden_ne : ∀ zp : {zp ∈ tubeCrossSection ε y K t | zp.1 ∈ Set.Icc r₂ r₃},
          R * Real.sqrt (A * (zp.1.1 - r₁)) ≠ 0 := by
        intro zp
        have hAz_pos : 0 < A * (zp.1.1 - r₁) :=
          mul_pos hA_pos (sub_pos.mpr (h12.trans_le zp.2.2.1))
        exact mul_ne_zero hR_pos.ne' (Real.sqrt_pos.mpr hAz_pos).ne'
      exact Continuous.subtype_mk
        (((hz.sub continuous_const).div_const R).prodMk (hσ.div hden hden_ne)) _ }

private lemma euclCircleToCentralOval_coe {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (heval : ∀ z : ℝ, momentumDisc ε y K z t =
      (momentumDiscCubic ε y K t).a * (z - r₁) * (z - r₂) * (z - r₃))
    (v : euclUnitCircle) :
    (euclCircleToCentralOval hy h12 h23 heval v).1 =
      let m := (r₂ + r₃) / 2
      let R := (r₃ - r₂) / 2
      let A := -(momentumDiscCubic ε y K t).a
      let z := m + R * v.1.1
      let σ := v.1.2 * R * Real.sqrt (A * (z - r₁))
      (z, (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) + σ) /
        (2 * invariantCoeffA5 y t)) := rfl

/-- **Closed-Tube Circle Homeomorphism (`Definition 2.2` & `Figure 3(a)`, `paper4.tex` lines
214--219 and 415--418)**: whenever `0 < y t` and `0 < bridgeDiscriminant ε y K t`, the central
confinement component `{zp ∈ tubeCrossSection ε y K t | zp.1 ∈ Set.Icc r₂ r₃}` is homeomorphic
to the unit circle `Circle`. -/
theorem closed_tubeCrossSection_homeomorph_circle {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (hpos : 0 < bridgeDiscriminant ε y K t) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      momentumDisc ε y K r₁ t = 0 ∧
      momentumDisc ε y K r₂ t = 0 ∧
      momentumDisc ε y K r₃ t = 0 ∧
      Nonempty (Circle ≃ₜ {zp ∈ tubeCrossSection ε y K t | zp.1 ∈ Set.Icc r₂ r₃}) := by
  obtain ⟨r₁, r₂, r₃, h12, h23, hr₁, hr₂, hr₃, -, -, -, -, -⟩ :=
    closed_tubeCrossSection_compact_component hy hpos
  have heval : ∀ z : ℝ, momentumDisc ε y K z t =
      (momentumDiscCubic ε y K t).a * (z - r₁) * (z - r₂) * (z - r₃) := by
    intro z
    rw [← eval_toPoly_momentumDiscCubic]
    exact cubic_eq_factor_of_three_roots h12 h23
      (by rwa [eval_toPoly_momentumDiscCubic])
      (by rwa [eval_toPoly_momentumDiscCubic])
      (by rwa [eval_toPoly_momentumDiscCubic]) z
  exact ⟨r₁, r₂, r₃, h12, h23, hr₁, hr₂, hr₃,
    ⟨circleToEuclCircle.trans (euclCircleToCentralOval hy h12 h23 heval)⟩⟩

/-! ### 3. Gap Critical Point and Time-Varying Central Tube Confinement -/

/-- Left local-minimum critical point $z_{\mathrm{crit}}(t)$ of the cubic momentum discriminant
$z \mapsto \mathrm{Disc}(z, t)$ separating the unbounded left branch $(-\infty, r_1(t)]$ from the
central confinement interval $[r_2(t), r_3(t)]$ (`paper4.tex`, Section 3, `Figure 3(a)`). -/
@[expose] noncomputable def gapCriticalZ (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) : ℝ :=
  let P := momentumDiscCubic ε y K t
  (-2 * P.b + Real.sqrt (4 * (P.b ^ 2 - 3 * P.a * P.c))) / (6 * P.a)

/-- Explicit defining formula for `Dynamics.gapCriticalZ`. -/
theorem gapCriticalZ_def (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    gapCriticalZ ε y K t =
      let P := momentumDiscCubic ε y K t
      (-2 * P.b + Real.sqrt (4 * (P.b ^ 2 - 3 * P.a * P.c))) / (6 * P.a) := rfl

@[simp, grind =]
theorem gapCriticalZ_apply (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    gapCriticalZ ε y K t =
      (-2 * (momentumDiscCubic ε y K t).b +
          Real.sqrt (4 * ((momentumDiscCubic ε y K t).b ^ 2 -
            3 * (momentumDiscCubic ε y K t).a * (momentumDiscCubic ε y K t).c))) /
        (6 * (momentumDiscCubic ε y K t).a) := rfl

private lemma eval_derivative_momentumDiscCubic (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) :
    (momentumDiscCubic ε y K t).toPoly.derivative.eval z =
      3 * (momentumDiscCubic ε y K t).a * z ^ 2 +
        2 * (momentumDiscCubic ε y K t).b * z +
        (momentumDiscCubic ε y K t).c := by
  simp only [Cubic.toPoly, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_pow,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_zero, Polynomial.eval_one, Nat.cast_ofNat]
  ring

private lemma differentiable_momentumDisc_z (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    Differentiable ℝ (fun z ↦ momentumDisc ε y K z t) := by
  let P := momentumDiscCubic ε y K t
  have hfun : (fun z ↦ momentumDisc ε y K z t) =
      fun z ↦ P.a * z ^ 3 + P.b * z ^ 2 + P.c * z + P.d := by
    ext z
    rw [← eval_toPoly_momentumDiscCubic]
    simp [P, Cubic.toPoly]
  rw [hfun]
  intro z
  convert (((((hasDerivAt_id z).pow 3).const_mul P.a).add
    (((hasDerivAt_id z).pow 2).const_mul P.b)).add
    (((hasDerivAt_id z).const_mul P.c).add (hasDerivAt_const z P.d))).differentiableAt using 1
  ext x
  simp
  ring

/-- Right local-maximum critical point $z_{\mathrm{max}}(t)$ of the cubic momentum discriminant
$z \mapsto \mathrm{Disc}(z, t)$ lying strictly inside the central confinement interval
$(r_2(t), r_3(t))$ in closed barrier regimes (`paper4.tex`, Section 3, `Figure 3(a)`). -/
@[expose] noncomputable def gapMaxZ (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) : ℝ :=
  let P := momentumDiscCubic ε y K t
  (-2 * P.b - Real.sqrt (4 * (P.b ^ 2 - 3 * P.a * P.c))) / (6 * P.a)

/-- Explicit defining formula for `Dynamics.gapMaxZ`. -/
theorem gapMaxZ_def (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    gapMaxZ ε y K t =
      let P := momentumDiscCubic ε y K t
      (-2 * P.b - Real.sqrt (4 * (P.b ^ 2 - 3 * P.a * P.c))) / (6 * P.a) := rfl

@[simp, grind =]
theorem gapMaxZ_apply (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    gapMaxZ ε y K t =
      (-2 * (momentumDiscCubic ε y K t).b -
          Real.sqrt (4 * ((momentumDiscCubic ε y K t).b ^ 2 -
            3 * (momentumDiscCubic ε y K t).a * (momentumDiscCubic ε y K t).c))) /
        (6 * (momentumDiscCubic ε y K t).a) := rfl

/-- Whenever `0 < y t` and `0 < bridgeDiscriminant ε y K t`, the quadratic discriminant
covariant `b ^ 2 - 3 * a * c` appearing under `Real.sqrt` in `gapCriticalZ` and `gapMaxZ`
is strictly positive. -/
theorem covariant_pos_of_bridgeDiscriminant_pos {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (hpos : 0 < bridgeDiscriminant ε y K t) :
    0 < (momentumDiscCubic ε y K t).b ^ 2 -
      3 * (momentumDiscCubic ε y K t).a * (momentumDiscCubic ε y K t).c := by
  let P := momentumDiscCubic ε y K t
  have ha : P.a < 0 := momentumDiscCubic_a_neg hy
  have hd : 0 < P.discr := by rwa [← bridgeDiscriminant_apply]
  have hid : 27 * P.a ^ 2 * P.discr =
      4 * (P.b ^ 2 - 3 * P.a * P.c) ^ 3 -
        (27 * P.a ^ 2 * P.d + 2 * P.b ^ 3 - 9 * P.a * P.b * P.c) ^ 2 := by
    rw [Cubic.discr]
    ring
  have hlhs : 0 < 27 * P.a ^ 2 * P.discr :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_neg ha)) hd
  have hcube : 0 < (P.b ^ 2 - 3 * P.a * P.c) ^ 3 := by
    nlinarith [sq_nonneg (27 * P.a ^ 2 * P.d + 2 * P.b ^ 3 - 9 * P.a * P.b * P.c)]
  by_contra hle
  push Not at hle
  have hle3 : (P.b ^ 2 - 3 * P.a * P.c) ^ 3 ≤ 0 := by
    nlinarith [sq_nonneg (P.b ^ 2 - 3 * P.a * P.c)]
  linarith

private lemma momentumDisc_factor_of_three_roots {ε K t r₁ r₂ r₃ : ℝ} {y : ℝ → ℝ}
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : momentumDisc ε y K r₁ t = 0)
    (hr₂ : momentumDisc ε y K r₂ t = 0)
    (hr₃ : momentumDisc ε y K r₃ t = 0) :
    ∀ z : ℝ, momentumDisc ε y K z t =
      (momentumDiscCubic ε y K t).a * (z - r₁) * (z - r₂) * (z - r₃) := by
  intro z
  rw [← eval_toPoly_momentumDiscCubic]
  exact cubic_eq_factor_of_three_roots h12 h23
    (by rwa [eval_toPoly_momentumDiscCubic])
    (by rwa [eval_toPoly_momentumDiscCubic])
    (by rwa [eval_toPoly_momentumDiscCubic]) z

private lemma momentumDisc_signs_of_three_roots {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : momentumDisc ε y K r₁ t = 0)
    (hr₂ : momentumDisc ε y K r₂ t = 0)
    (hr₃ : momentumDisc ε y K r₃ t = 0) :
    (∀ z : ℝ, z < r₁ → 0 < momentumDisc ε y K z t) ∧
      (∀ z : ℝ, z ∈ Set.Ioo r₁ r₂ → momentumDisc ε y K z t < 0) ∧
      (∀ z : ℝ, z ∈ Set.Ioo r₂ r₃ → 0 < momentumDisc ε y K z t) ∧
      (∀ z : ℝ, r₃ < z → momentumDisc ε y K z t < 0) := by
  have ha : (momentumDiscCubic ε y K t).a < 0 := momentumDiscCubic_a_neg hy
  have hfac := momentumDisc_factor_of_three_roots h12 h23 hr₁ hr₂ hr₃
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hfac z]
    have h1 : z - r₁ < 0 := sub_neg.mpr hz
    have h2 : z - r₂ < 0 := sub_neg.mpr (hz.trans h12)
    have h3 : z - r₃ < 0 := sub_neg.mpr ((hz.trans h12).trans h23)
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha h1) h2) h3
  · rw [hfac z]
    have h1 : 0 < z - r₁ := sub_pos.mpr hz.1
    have h2 : z - r₂ < 0 := sub_neg.mpr hz.2
    have h3 : z - r₃ < 0 := sub_neg.mpr (hz.2.trans h23)
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha h1) h2) h3
  · rw [hfac z]
    have h1 : 0 < z - r₁ := sub_pos.mpr (h12.trans hz.1)
    have h2 : 0 < z - r₂ := sub_pos.mpr hz.1
    have h3 : z - r₃ < 0 := sub_neg.mpr hz.2
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha h1) h2) h3
  · rw [hfac z]
    have h1 : 0 < z - r₁ := sub_pos.mpr ((h12.trans h23).trans hz)
    have h2 : 0 < z - r₂ := sub_pos.mpr (h23.trans hz)
    have h3 : 0 < z - r₃ := sub_pos.mpr hz
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha h1) h2) h3

private lemma eq_roots_of_momentumDisc_eq_zero {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K r₁ r₂ r₃ z : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : momentumDisc ε y K r₁ t = 0)
    (hr₂ : momentumDisc ε y K r₂ t = 0)
    (hr₃ : momentumDisc ε y K r₃ t = 0)
    (hz : momentumDisc ε y K z t = 0) :
    z = r₁ ∨ z = r₂ ∨ z = r₃ := by
  have ha : (momentumDiscCubic ε y K t).a ≠ 0 := (momentumDiscCubic_a_neg hy).ne
  rw [momentumDisc_factor_of_three_roots h12 h23 hr₁ hr₂ hr₃ z] at hz
  rcases mul_eq_zero.mp hz with h12' | h3
  · rcases mul_eq_zero.mp h12' with h1' | h2
    · rcases mul_eq_zero.mp h1' with ha0 | h1
      · exact absurd ha0 ha
      · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private lemma critical_points_of_three_roots {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : momentumDisc ε y K r₁ t = 0)
    (hr₂ : momentumDisc ε y K r₂ t = 0)
    (hr₃ : momentumDisc ε y K r₃ t = 0) :
    (gapCriticalZ ε y K t ∈ Set.Ioo r₁ r₂ ∧
        momentumDisc ε y K (gapCriticalZ ε y K t) t < 0) ∧
      (gapMaxZ ε y K t ∈ Set.Ioo r₂ r₃ ∧
        0 < momentumDisc ε y K (gapMaxZ ε y K t) t) := by
  let P := momentumDiscCubic ε y K t
  have ha : P.a < 0 := momentumDiscCubic_a_neg hy
  have hf_diff : Differentiable ℝ (fun z ↦ momentumDisc ε y K z t) :=
    differentiable_momentumDisc_z ε y K t
  obtain ⟨w₁, hw₁_mem, hw₁_deriv⟩ :=
    exists_deriv_eq_zero h12 hf_diff.continuous.continuousOn (hr₁.trans hr₂.symm)
  obtain ⟨w₂, hw₂_mem, hw₂_deriv⟩ :=
    exists_deriv_eq_zero h23 hf_diff.continuous.continuousOn (hr₂.trans hr₃.symm)
  have hq1 : 3 * P.a * w₁ ^ 2 + 2 * P.b * w₁ + P.c = 0 := by
    have h := hw₁_deriv
    rw [deriv_momentumDisc_eq_eval_derivative, eval_derivative_momentumDiscCubic] at h
    exact h
  have hq2 : 3 * P.a * w₂ ^ 2 + 2 * P.b * w₂ + P.c = 0 := by
    have h := hw₂_deriv
    rw [deriv_momentumDisc_eq_eval_derivative, eval_derivative_momentumDiscCubic] at h
    exact h
  have hw₁₂ : w₁ < w₂ := hw₁_mem.2.trans hw₂_mem.1
  have hsum : 3 * P.a * (w₁ + w₂) = -2 * P.b := by
    have hmul : (w₁ - w₂) * (3 * P.a * (w₁ + w₂) + 2 * P.b) = 0 := by
      linear_combination hq1 - hq2
    have h0 := (mul_eq_zero.mp hmul).resolve_left (by linarith)
    linarith
  have hprod : 3 * P.a * (w₁ * w₂) = P.c := by
    have hmul : (w₂ - w₁) * (P.c - 3 * P.a * (w₁ * w₂)) = 0 := by
      linear_combination w₂ * hq1 - w₁ * hq2
    have h0 := (mul_eq_zero.mp hmul).resolve_left (by linarith)
    linarith
  have hdiff_sq : (3 * P.a * (w₁ - w₂)) ^ 2 = 4 * (P.b ^ 2 - 3 * P.a * P.c) := by
    linear_combination (3 * P.a * (w₁ + w₂) - 2 * P.b) * hsum - 12 * P.a * hprod
  have hdiff_pos : 0 < 3 * P.a * (w₁ - w₂) := by nlinarith
  have hsqrt : Real.sqrt (4 * (P.b ^ 2 - 3 * P.a * P.c)) = 3 * P.a * (w₁ - w₂) := by
    rw [← hdiff_sq, Real.sqrt_sq hdiff_pos.le]
  have hcrit_eq : gapCriticalZ ε y K t = w₁ := by
    rw [gapCriticalZ_apply]
    change (-2 * P.b + Real.sqrt (4 * (P.b ^ 2 - 3 * P.a * P.c))) / (6 * P.a) = w₁
    rw [hsqrt, ← hsum]
    field_simp [ha.ne]
    ring
  have hmax_eq : gapMaxZ ε y K t = w₂ := by
    rw [gapMaxZ_apply]
    change (-2 * P.b - Real.sqrt (4 * (P.b ^ 2 - 3 * P.a * P.c))) / (6 * P.a) = w₂
    rw [hsqrt, ← hsum]
    field_simp [ha.ne]
    ring
  obtain ⟨-, hneg12, hpos23, -⟩ :=
    momentumDisc_signs_of_three_roots hy h12 h23 hr₁ hr₂ hr₃
  rw [hcrit_eq, hmax_eq]
  exact ⟨⟨hw₁_mem, hneg12 w₁ hw₁_mem⟩, ⟨hw₂_mem, hpos23 w₂ hw₂_mem⟩⟩

/-- Whenever `0 < y t` and `r₁ < r₂ < r₃` are the three ordered real roots of
`z ↦ momentumDisc ε y K z t`, the critical point `gapCriticalZ ε y K t` lies strictly inside the
forbidden gap `(r₁, r₂)` and satisfies `momentumDisc ε y K (gapCriticalZ ε y K t) t < 0`. -/
theorem gapCriticalZ_mem_Ioo_and_disc_neg {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : momentumDisc ε y K r₁ t = 0)
    (hr₂ : momentumDisc ε y K r₂ t = 0)
    (hr₃ : momentumDisc ε y K r₃ t = 0) :
    gapCriticalZ ε y K t ∈ Set.Ioo r₁ r₂ ∧
      momentumDisc ε y K (gapCriticalZ ε y K t) t < 0 :=
  (critical_points_of_three_roots hy h12 h23 hr₁ hr₂ hr₃).1

/-- Whenever `0 < y t` and `r₁ < r₂ < r₃` are the three ordered real roots of
`z ↦ momentumDisc ε y K z t`, the critical point `gapMaxZ ε y K t` lies strictly inside the
central interval `(r₂, r₃)` and satisfies `0 < momentumDisc ε y K (gapMaxZ ε y K t) t`. -/
theorem gapMaxZ_mem_Ioo_and_disc_pos {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : momentumDisc ε y K r₁ t = 0)
    (hr₂ : momentumDisc ε y K r₂ t = 0)
    (hr₃ : momentumDisc ε y K r₃ t = 0) :
    gapMaxZ ε y K t ∈ Set.Ioo r₂ r₃ ∧
      0 < momentumDisc ε y K (gapMaxZ ε y K t) t :=
  (critical_points_of_three_roots hy h12 h23 hr₁ hr₂ hr₃).2

private lemma continuous_momentumDiscCubic_coeffs {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) (ε K : ℝ) :
    Continuous (fun t ↦ (momentumDiscCubic ε y K t).a) ∧
      Continuous (fun t ↦ (momentumDiscCubic ε y K t).b) ∧
      Continuous (fun t ↦ (momentumDiscCubic ε y K t).c) ∧
      Continuous (fun t ↦ (momentumDiscCubic ε y K t).d) := by
  have hy0 : Continuous y := hy.continuous
  have hy1 : Continuous (deriv y) := (hy.differentiable_deriv_two).continuous
  have hy2 : Continuous (deriv^[2] y) := by
    change Continuous (deriv (deriv y))
    have hdy : ContDiff ℝ 1 (deriv y) := hy.deriv'
    exact hdy.continuous_deriv (by decide)
  have hA1 : Continuous (invariantCoeffA1 ε) := by
    rw [invariantCoeffA1_def]; exact continuous_const.mul Real.continuous_sin
  have hA2 : Continuous (invariantCoeffA2 ε) := by
    rw [invariantCoeffA2_def]; exact continuous_const.mul Real.continuous_cos
  have hA3 : Continuous (invariantCoeffA3 y) := by
    rw [invariantCoeffA3_def]; exact hy0.add (continuous_const.mul hy2)
  have hA4 : Continuous (invariantCoeffA4 y) := by
    rw [invariantCoeffA4_def]; exact hy1.neg
  have hA5 : Continuous (invariantCoeffA5 y) := by
    rw [invariantCoeffA5_def]; exact hy0
  have hA6 : Continuous (invariantCoeffA6 y) := by
    rw [invariantCoeffA6_def]
    exact (continuous_const.mul hy0).mul (hy0.rpow_const fun t ↦ Or.inl (hpos t).ne')
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [momentumDiscCubic_a]
    exact (continuous_const.mul hA5).mul hA6
  · simp_rw [momentumDiscCubic_b]
    exact (hA4.pow 2).sub ((continuous_const.mul hA5).mul hA3)
  · simp_rw [momentumDiscCubic_c]
    exact ((continuous_const.mul hA2).mul hA4).sub ((continuous_const.mul hA5).mul hA1)
  · simp_rw [momentumDiscCubic_d]
    exact (hA2.pow 2).add ((continuous_const.mul hA5).mul continuous_const)

private lemma continuous_momentumDisc_t {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) (ε K z : ℝ) :
    Continuous (fun t ↦ momentumDisc ε y K z t) := by
  obtain ⟨ha_cont, hb_cont, hc_cont, hd_cont⟩ := continuous_momentumDiscCubic_coeffs hy hpos ε K
  have hfun : (fun t ↦ momentumDisc ε y K z t) = fun t ↦
      (momentumDiscCubic ε y K t).a * z ^ 3 + (momentumDiscCubic ε y K t).b * z ^ 2 +
        (momentumDiscCubic ε y K t).c * z + (momentumDiscCubic ε y K t).d := by
    ext t
    rw [← eval_toPoly_momentumDiscCubic]
    simp [Cubic.toPoly]
  rw [hfun]
  exact (((ha_cont.mul continuous_const).add (hb_cont.mul continuous_const)).add
    (hc_cont.mul continuous_const)).add hd_cont

/-- When `y` is $C^2$ and strictly positive on `ℝ`, `gapCriticalZ ε y K` is continuous on `ℝ`. -/
theorem continuous_gapCriticalZ {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) (ε K : ℝ) :
    Continuous (gapCriticalZ ε y K) := by
  obtain ⟨ha_cont, hb_cont, hc_cont, -⟩ := continuous_momentumDiscCubic_coeffs hy hpos ε K
  have hfun : gapCriticalZ ε y K = fun t ↦
      (-2 * (momentumDiscCubic ε y K t).b +
          Real.sqrt (4 * ((momentumDiscCubic ε y K t).b ^ 2 -
            3 * (momentumDiscCubic ε y K t).a * (momentumDiscCubic ε y K t).c))) /
        (6 * (momentumDiscCubic ε y K t).a) :=
    funext (gapCriticalZ_apply ε y K)
  rw [hfun]
  refine Continuous.div ?_ (continuous_const.mul ha_cont) fun t ↦ ?_
  · exact (continuous_const.mul hb_cont).add
      (Real.continuous_sqrt.comp (continuous_const.mul
        ((hb_cont.pow 2).sub ((continuous_const.mul ha_cont).mul hc_cont))))
  · exact mul_ne_zero (by norm_num) (momentumDiscCubic_a_neg (hpos t)).ne

/-- When `y` is $C^2$ and strictly positive on `ℝ`, `gapCriticalZ ε y K` is continuous on any
subset `s : Set ℝ`. -/
theorem continuousOn_gapCriticalZ {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) (ε K : ℝ) (s : Set ℝ) :
    ContinuousOn (gapCriticalZ ε y K) s :=
  (continuous_gapCriticalZ hy hpos ε K).continuousOn

/-- When `y` is $C^2$ and strictly positive on `ℝ`, `gapMaxZ ε y K` is continuous on `ℝ`. -/
theorem continuous_gapMaxZ {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) (ε K : ℝ) :
    Continuous (gapMaxZ ε y K) := by
  obtain ⟨ha_cont, hb_cont, hc_cont, -⟩ := continuous_momentumDiscCubic_coeffs hy hpos ε K
  have hfun : gapMaxZ ε y K = fun t ↦
      (-2 * (momentumDiscCubic ε y K t).b -
          Real.sqrt (4 * ((momentumDiscCubic ε y K t).b ^ 2 -
            3 * (momentumDiscCubic ε y K t).a * (momentumDiscCubic ε y K t).c))) /
        (6 * (momentumDiscCubic ε y K t).a) :=
    funext (gapMaxZ_apply ε y K)
  rw [hfun]
  refine Continuous.div ?_ (continuous_const.mul ha_cont) fun t ↦ ?_
  · exact (continuous_const.mul hb_cont).sub
      (Real.continuous_sqrt.comp (continuous_const.mul
        ((hb_cont.pow 2).sub ((continuous_const.mul ha_cont).mul hc_cont))))
  · exact mul_ne_zero (by norm_num) (momentumDiscCubic_a_neg (hpos t)).ne

private noncomputable def closedDiscRoots (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) : ℝ × ℝ × ℝ :=
  if h : 0 < y t ∧ 0 < bridgeDiscriminant ε y K t then
    let hex := closed_tubeCrossSection_compact_component h.1 h.2
    (hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose)
  else (0, 0, 0)

private lemma closedDiscRoots_spec {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (hpos : 0 < bridgeDiscriminant ε y K t) :
    let r := closedDiscRoots ε y K t
    r.1 < r.2.1 ∧ r.2.1 < r.2.2 ∧
      momentumDisc ε y K r.1 t = 0 ∧
      momentumDisc ε y K r.2.1 t = 0 ∧
      momentumDisc ε y K r.2.2 t = 0 := by
  have h : 0 < y t ∧ 0 < bridgeDiscriminant ε y K t := ⟨hy, hpos⟩
  simp only [closedDiscRoots, h]
  obtain ⟨h12, h23, hr₁, hr₂, hr₃, -⟩ :=
    (closed_tubeCrossSection_compact_component hy hpos).choose_spec.choose_spec.choose_spec
  exact ⟨h12, h23, hr₁, hr₂, hr₃⟩

private lemma continuousWithinAt_closedDiscRoot1 {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) (ε K : ℝ) {s : Set ℝ}
    (hclosed : ∀ t ∈ s, 0 < bridgeDiscriminant ε y K t) {t : ℝ} (ht : t ∈ s) :
    ContinuousWithinAt (fun u ↦ (closedDiscRoots ε y K u).1) s t := by
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  obtain ⟨h12, h23, hr1, hr2, hr3⟩ := closedDiscRoots_spec (hpos t) (hclosed t ht)
  set r1t := (closedDiscRoots ε y K t).1
  set r2t := (closedDiscRoots ε y K t).2.1
  set r3t := (closedDiscRoots ε y K t).2.2
  have hcrit := (gapCriticalZ_mem_Ioo_and_disc_neg (hpos t) h12 h23 hr1 hr2 hr3).1
  set ρ : ℝ := min (η / 2) ((gapCriticalZ ε y K t - r1t) / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hη) (half_pos (sub_pos.mpr hcrit.1))
  have hρ_lt_η : ρ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  set a : ℝ := r1t - ρ
  set b : ℝ := r1t + ρ
  have hab : a ≤ b := by linarith
  have hb_lt_crit : b < gapCriticalZ ε y K t := by
    have : ρ ≤ (gapCriticalZ ε y K t - r1t) / 2 := min_le_right _ _
    dsimp only [b]; linarith
  have hb_mem : b ∈ Set.Ioo r1t r2t := ⟨by dsimp only [b]; linarith, hb_lt_crit.trans hcrit.2⟩
  obtain ⟨hpos_lt, hneg_12, -, -⟩ :=
    momentumDisc_signs_of_three_roots (hpos t) h12 h23 hr1 hr2 hr3
  have ha_pos : 0 < momentumDisc ε y K a t := hpos_lt a (by dsimp only [a]; linarith)
  have hb_neg : momentumDisc ε y K b t < 0 := hneg_12 b hb_mem
  have hf1 : ∀ᶠ u in nhds t, 0 < momentumDisc ε y K a u :=
    (continuous_momentumDisc_t hy hpos ε K a).continuousAt.eventually (lt_mem_nhds ha_pos)
  have hf2 : ∀ᶠ u in nhds t, momentumDisc ε y K b u < 0 :=
    (continuous_momentumDisc_t hy hpos ε K b).continuousAt.eventually (gt_mem_nhds hb_neg)
  have hf3 : ∀ᶠ u in nhds t, b < gapCriticalZ ε y K u :=
    (continuous_gapCriticalZ hy hpos ε K).continuousAt.eventually (lt_mem_nhds hb_lt_crit)
  obtain ⟨δ, hδ, hu⟩ := Metric.eventually_nhds_iff.mp (hf1.and (hf2.and hf3))
  refine ⟨δ, hδ, fun {u} hu_mem hu_dist ↦ ?_⟩
  obtain ⟨hau, hbu, hcrit_u⟩ := hu hu_dist
  obtain ⟨u12, u23, ur1, ur2, ur3⟩ := closedDiscRoots_spec (hpos u) (hclosed u hu_mem)
  have hcrit_u_mem := (gapCriticalZ_mem_Ioo_and_disc_neg (hpos u) u12 u23 ur1 ur2 ur3).1
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' hab
    (differentiable_momentumDisc_z ε y K u).continuous.continuousOn ⟨hbu.le, hau.le⟩
  have hr_lt_2 : r < (closedDiscRoots ε y K u).2.1 :=
    hr_mem.2.trans_lt (hcrit_u.trans hcrit_u_mem.2)
  have hr_eq : r = (closedDiscRoots ε y K u).1 := by
    rcases eq_roots_of_momentumDisc_eq_zero (hpos u) u12 u23 ur1 ur2 ur3 hr_zero with
      h | h | h
    · exact h
    · linarith
    · linarith
  rw [← hr_eq, Real.dist_eq]
  have hdiff : |r - r1t| ≤ ρ := abs_sub_le_iff.mpr ⟨by linarith [hr_mem.2], by linarith [hr_mem.1]⟩
  exact hdiff.trans_lt hρ_lt_η

private lemma continuousWithinAt_closedDiscRoot2 {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) (ε K : ℝ) {s : Set ℝ}
    (hclosed : ∀ t ∈ s, 0 < bridgeDiscriminant ε y K t) {t : ℝ} (ht : t ∈ s) :
    ContinuousWithinAt (fun u ↦ (closedDiscRoots ε y K u).2.1) s t := by
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  obtain ⟨h12, h23, hr1, hr2, hr3⟩ := closedDiscRoots_spec (hpos t) (hclosed t ht)
  set r1t := (closedDiscRoots ε y K t).1
  set r2t := (closedDiscRoots ε y K t).2.1
  set r3t := (closedDiscRoots ε y K t).2.2
  have hcrit := (gapCriticalZ_mem_Ioo_and_disc_neg (hpos t) h12 h23 hr1 hr2 hr3).1
  have hmax := (gapMaxZ_mem_Ioo_and_disc_pos (hpos t) h12 h23 hr1 hr2 hr3).1
  set ρ : ℝ :=
    min (η / 2) (min ((r2t - gapCriticalZ ε y K t) / 2) ((gapMaxZ ε y K t - r2t) / 2))
  have hρ_pos : 0 < ρ :=
    lt_min (half_pos hη) (lt_min (half_pos (sub_pos.mpr hcrit.2)) (half_pos (sub_pos.mpr hmax.1)))
  have hρ_lt_η : ρ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  set a : ℝ := r2t - ρ
  set b : ℝ := r2t + ρ
  have hab : a ≤ b := by linarith
  have hcrit_lt_a : gapCriticalZ ε y K t < a := by
    have : ρ ≤ (r2t - gapCriticalZ ε y K t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [a]; linarith
  have hb_lt_max : b < gapMaxZ ε y K t := by
    have : ρ ≤ (gapMaxZ ε y K t - r2t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [b]; linarith
  have ha_mem : a ∈ Set.Ioo r1t r2t := ⟨hcrit.1.trans hcrit_lt_a, by dsimp only [a]; linarith⟩
  have hb_mem : b ∈ Set.Ioo r2t r3t := ⟨by dsimp only [b]; linarith, hb_lt_max.trans hmax.2⟩
  obtain ⟨-, hneg_12, hpos_23, -⟩ :=
    momentumDisc_signs_of_three_roots (hpos t) h12 h23 hr1 hr2 hr3
  have ha_neg : momentumDisc ε y K a t < 0 := hneg_12 a ha_mem
  have hb_pos : 0 < momentumDisc ε y K b t := hpos_23 b hb_mem
  have hf1 : ∀ᶠ u in nhds t, momentumDisc ε y K a u < 0 :=
    (continuous_momentumDisc_t hy hpos ε K a).continuousAt.eventually (gt_mem_nhds ha_neg)
  have hf2 : ∀ᶠ u in nhds t, 0 < momentumDisc ε y K b u :=
    (continuous_momentumDisc_t hy hpos ε K b).continuousAt.eventually (lt_mem_nhds hb_pos)
  have hf3 : ∀ᶠ u in nhds t, gapCriticalZ ε y K u < a :=
    (continuous_gapCriticalZ hy hpos ε K).continuousAt.eventually (gt_mem_nhds hcrit_lt_a)
  have hf4 : ∀ᶠ u in nhds t, b < gapMaxZ ε y K u :=
    (continuous_gapMaxZ hy hpos ε K).continuousAt.eventually (lt_mem_nhds hb_lt_max)
  obtain ⟨δ, hδ, hu⟩ := Metric.eventually_nhds_iff.mp (hf1.and (hf2.and (hf3.and hf4)))
  refine ⟨δ, hδ, fun {u} hu_mem hu_dist ↦ ?_⟩
  obtain ⟨hau, hbu, hcrit_u, hmax_u⟩ := hu hu_dist
  obtain ⟨u12, u23, ur1, ur2, ur3⟩ := closedDiscRoots_spec (hpos u) (hclosed u hu_mem)
  have hcrit_u_mem := (gapCriticalZ_mem_Ioo_and_disc_neg (hpos u) u12 u23 ur1 ur2 ur3).1
  have hmax_u_mem := (gapMaxZ_mem_Ioo_and_disc_pos (hpos u) u12 u23 ur1 ur2 ur3).1
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc hab
    (differentiable_momentumDisc_z ε y K u).continuous.continuousOn ⟨hau.le, hbu.le⟩
  have hr_gt_1 : (closedDiscRoots ε y K u).1 < r :=
    hcrit_u_mem.1.trans (hcrit_u.trans_le hr_mem.1)
  have hr_lt_3 : r < (closedDiscRoots ε y K u).2.2 :=
    hr_mem.2.trans_lt (hmax_u.trans hmax_u_mem.2)
  have hr_eq : r = (closedDiscRoots ε y K u).2.1 := by
    rcases eq_roots_of_momentumDisc_eq_zero (hpos u) u12 u23 ur1 ur2 ur3 hr_zero with
      h | h | h
    · linarith
    · exact h
    · linarith
  rw [← hr_eq, Real.dist_eq]
  have hdiff : |r - r2t| ≤ ρ := abs_sub_le_iff.mpr ⟨by linarith [hr_mem.2], by linarith [hr_mem.1]⟩
  exact hdiff.trans_lt hρ_lt_η

private lemma continuousWithinAt_closedDiscRoot3 {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) (ε K : ℝ) {s : Set ℝ}
    (hclosed : ∀ t ∈ s, 0 < bridgeDiscriminant ε y K t) {t : ℝ} (ht : t ∈ s) :
    ContinuousWithinAt (fun u ↦ (closedDiscRoots ε y K u).2.2) s t := by
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  obtain ⟨h12, h23, hr1, hr2, hr3⟩ := closedDiscRoots_spec (hpos t) (hclosed t ht)
  set r2t := (closedDiscRoots ε y K t).2.1
  set r3t := (closedDiscRoots ε y K t).2.2
  have hmax := (gapMaxZ_mem_Ioo_and_disc_pos (hpos t) h12 h23 hr1 hr2 hr3).1
  set ρ : ℝ := min (η / 2) ((r3t - gapMaxZ ε y K t) / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hη) (half_pos (sub_pos.mpr hmax.2))
  have hρ_lt_η : ρ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  set a : ℝ := r3t - ρ
  set b : ℝ := r3t + ρ
  have hab : a ≤ b := by linarith
  have hmax_lt_a : gapMaxZ ε y K t < a := by
    have : ρ ≤ (r3t - gapMaxZ ε y K t) / 2 := min_le_right _ _
    dsimp only [a]; linarith
  have ha_mem : a ∈ Set.Ioo r2t r3t := ⟨hmax.1.trans hmax_lt_a, by dsimp only [a]; linarith⟩
  obtain ⟨-, -, hpos_23, hneg_gt⟩ :=
    momentumDisc_signs_of_three_roots (hpos t) h12 h23 hr1 hr2 hr3
  have ha_pos : 0 < momentumDisc ε y K a t := hpos_23 a ha_mem
  have hb_neg : momentumDisc ε y K b t < 0 := hneg_gt b (by dsimp only [b]; linarith)
  have hf1 : ∀ᶠ u in nhds t, 0 < momentumDisc ε y K a u :=
    (continuous_momentumDisc_t hy hpos ε K a).continuousAt.eventually (lt_mem_nhds ha_pos)
  have hf2 : ∀ᶠ u in nhds t, momentumDisc ε y K b u < 0 :=
    (continuous_momentumDisc_t hy hpos ε K b).continuousAt.eventually (gt_mem_nhds hb_neg)
  have hf3 : ∀ᶠ u in nhds t, gapMaxZ ε y K u < a :=
    (continuous_gapMaxZ hy hpos ε K).continuousAt.eventually (gt_mem_nhds hmax_lt_a)
  obtain ⟨δ, hδ, hu⟩ := Metric.eventually_nhds_iff.mp (hf1.and (hf2.and hf3))
  refine ⟨δ, hδ, fun {u} hu_mem hu_dist ↦ ?_⟩
  obtain ⟨hau, hbu, hmax_u⟩ := hu hu_dist
  obtain ⟨u12, u23, ur1, ur2, ur3⟩ := closedDiscRoots_spec (hpos u) (hclosed u hu_mem)
  have hmax_u_mem := (gapMaxZ_mem_Ioo_and_disc_pos (hpos u) u12 u23 ur1 ur2 ur3).1
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' hab
    (differentiable_momentumDisc_z ε y K u).continuous.continuousOn ⟨hbu.le, hau.le⟩
  have hr_gt_2 : (closedDiscRoots ε y K u).2.1 < r :=
    hmax_u_mem.1.trans (hmax_u.trans_le hr_mem.1)
  have hr_eq : r = (closedDiscRoots ε y K u).2.2 := by
    rcases eq_roots_of_momentumDisc_eq_zero (hpos u) u12 u23 ur1 ur2 ur3 hr_zero with
      h | h | h
    · linarith
    · linarith
    · exact h
  rw [← hr_eq, Real.dist_eq]
  have hdiff : |r - r3t| ≤ ρ := abs_sub_le_iff.mpr ⟨by linarith [hr_mem.2], by linarith [hr_mem.1]⟩
  exact hdiff.trans_lt hρ_lt_η

/-- **Continuity of Ordered Cubic Roots in Closed Regimes**: when `y` is $C^2$ and strictly
positive on `ℝ`, and `0 < bridgeDiscriminant ε y K t` on `s : Set ℝ` (in particular, on any
closed interval `J = Set.Icc t₀ t₁`), the three strictly ordered real roots
`r₁(t) < r₂(t) < r₃(t)` of `z ↦ momentumDisc ε y K z t` vary continuously on `s`. -/
theorem continuousOn_ordered_momentumDisc_roots {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) (ε K : ℝ) (s : Set ℝ)
    (hclosed : ∀ t ∈ s, 0 < bridgeDiscriminant ε y K t) :
    ∃ r₁ r₂ r₃ : ℝ → ℝ,
      (∀ t ∈ s, r₁ t < r₂ t ∧ r₂ t < r₃ t ∧
        momentumDisc ε y K (r₁ t) t = 0 ∧
        momentumDisc ε y K (r₂ t) t = 0 ∧
        momentumDisc ε y K (r₃ t) t = 0) ∧
      ContinuousOn r₁ s ∧ ContinuousOn r₂ s ∧ ContinuousOn r₃ s :=
  ⟨fun t ↦ (closedDiscRoots ε y K t).1,
   fun t ↦ (closedDiscRoots ε y K t).2.1,
   fun t ↦ (closedDiscRoots ε y K t).2.2,
   fun t ht ↦ closedDiscRoots_spec (hpos t) (hclosed t ht),
   fun _ ht ↦ continuousWithinAt_closedDiscRoot1 hy hpos ε K hclosed ht,
   fun _ ht ↦ continuousWithinAt_closedDiscRoot2 hy hpos ε K hclosed ht,
   fun _ ht ↦ continuousWithinAt_closedDiscRoot3 hy hpos ε K hclosed ht⟩

private lemma centralTube_fst_mem_Icc {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K r₁ r₂ r₃ z p : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : momentumDisc ε y K r₁ t = 0)
    (hr₂ : momentumDisc ε y K r₂ t = 0)
    (hr₃ : momentumDisc ε y K r₃ t = 0)
    (hinv : (z, p, t) ∈ invariantTube (fun x ↦ approxInvariantHom ε y x.1 x.2.1 x.2.2) K)
    (hcrit : gapCriticalZ ε y K t < z) :
    z ∈ Set.Icc r₂ r₃ := by
  have hinv' : approxInvariantHom ε y z p t = K := (mem_invariantTube_iff _ _ _).mp hinv
  have hD_nonneg : 0 ≤ momentumDisc ε y K z t :=
    (exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg hy ε K z).mp ⟨p, hinv'⟩
  have hcrit_mem := (gapCriticalZ_mem_Ioo_and_disc_neg hy h12 h23 hr₁ hr₂ hr₃).1
  obtain ⟨-, hneg12, -, hneg_gt⟩ :=
    momentumDisc_signs_of_three_roots hy h12 h23 hr₁ hr₂ hr₃
  refine ⟨?_, ?_⟩
  · by_contra hz2
    push Not at hz2
    have hD_neg : momentumDisc ε y K z t < 0 := hneg12 z ⟨hcrit_mem.1.trans hcrit, hz2⟩
    linarith
  · by_contra hz3
    push Not at hz3
    have hD_neg : momentumDisc ε y K z t < 0 := hneg_gt z hz3
    linarith

private noncomputable def euclCylinderToCentralTube {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) {ε K t₀ t₁ : ℝ} {r₁ r₂ r₃ : ℝ → ℝ}
    (hroots : ∀ t ∈ Set.Icc t₀ t₁, r₁ t < r₂ t ∧ r₂ t < r₃ t ∧
      momentumDisc ε y K (r₁ t) t = 0 ∧
      momentumDisc ε y K (r₂ t) t = 0 ∧
      momentumDisc ε y K (r₃ t) t = 0)
    (hr₁_cont : ContinuousOn r₁ (Set.Icc t₀ t₁))
    (hr₂_cont : ContinuousOn r₂ (Set.Icc t₀ t₁))
    (hr₃_cont : ContinuousOn r₃ (Set.Icc t₀ t₁)) :
    euclUnitCircle × Set.Icc t₀ t₁ ≃ₜ
      {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.Icc t₀ t₁ ∧
        q ∈ invariantTube (fun x ↦ approxInvariantHom ε y x.1 x.2.1 x.2.2) K ∧
        gapCriticalZ ε y K q.2.2 < q.1} :=
  let φ (t : Set.Icc t₀ t₁) :
      euclUnitCircle ≃ₜ {zp ∈ tubeCrossSection ε y K t.1 | zp.1 ∈ Set.Icc (r₂ t.1) (r₃ t.1)} :=
    let hr := hroots t.1 t.2
    euclCircleToCentralOval (hpos t.1) hr.1 hr.2.1
      (momentumDisc_factor_of_three_roots hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  { toFun := fun vt ↦
      let zp := φ vt.2 vt.1
      ⟨(zp.1.1, zp.1.2, vt.2.1), by
        have hr := hroots vt.2.1 vt.2.2
        have hcrit_mem :=
          (gapCriticalZ_mem_Ioo_and_disc_neg (hpos vt.2.1) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1
            hr.2.2.2.2).1
        refine ⟨vt.2.2, ?_, hcrit_mem.2.trans_le zp.2.2.1⟩
        exact (mem_tubeCrossSection_iff_mem_invariantTube ε y K vt.2.1 zp.1.1 zp.1.2).mp zp.2.1⟩
    invFun := fun q ↦
      let t : Set.Icc t₀ t₁ := ⟨q.1.2.2, q.2.1⟩
      let hr := hroots t.1 t.2
      have hz_Icc : q.1.1 ∈ Set.Icc (r₂ t.1) (r₃ t.1) :=
        centralTube_fst_mem_Icc (hpos t.1) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
          q.2.2.1 q.2.2.2
      have hcross : (q.1.1, q.1.2.1) ∈ tubeCrossSection ε y K t.1 :=
        (mem_tubeCrossSection_iff_mem_invariantTube ε y K t.1 q.1.1 q.1.2.1).mpr q.2.2.1
      ((φ t).symm ⟨(q.1.1, q.1.2.1), hcross, hz_Icc⟩, t)
    left_inv := fun ⟨v, t⟩ ↦ by
      apply Prod.ext
      · exact (φ t).left_inv v
      · rfl
    right_inv := by
      rintro ⟨⟨z, p, t⟩, ht, hinv, hcrit⟩
      apply Subtype.ext
      dsimp only
      have hhr := hroots t ht
      have hz_Icc :=
        centralTube_fst_mem_Icc (hpos t) hhr.1 hhr.2.1 hhr.2.2.1 hhr.2.2.2.1 hhr.2.2.2.2
          hinv hcrit
      have hcross : (z, p) ∈ tubeCrossSection ε y K t :=
        (mem_tubeCrossSection_iff_mem_invariantTube ε y K t z p).mpr hinv
      have hval : ((φ ⟨t, ht⟩) ((φ ⟨t, ht⟩).symm ⟨(z, p), hcross, hz_Icc⟩)).1 = (z, p) :=
        congrArg Subtype.val ((φ ⟨t, ht⟩).apply_symm_apply ⟨(z, p), hcross, hz_Icc⟩)
      rw [hval]
    continuous_toFun := by
      have hfun : (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          ((φ vt.2 vt.1).1.1, (φ vt.2 vt.1).1.2, vt.2.1)) =
          fun vt ↦
            let t := vt.2.1
            let m := (r₂ t + r₃ t) / 2
            let R := (r₃ t - r₂ t) / 2
            let A := -(momentumDiscCubic ε y K t).a
            let z := m + R * vt.1.1.1
            let σ := vt.1.1.2 * R * Real.sqrt (A * (z - r₁ t))
            (z, (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) + σ) /
              (2 * invariantCoeffA5 y t), t) := by
        ext vt
        · dsimp only [φ]
          rw [euclCircleToCentralOval_coe]
        · dsimp only [φ]
          rw [euclCircleToCentralOval_coe]
        · rfl
      refine Continuous.subtype_mk ?_ _
      rw [hfun]
      obtain ⟨ha_cont, -, -, -⟩ := continuous_momentumDiscCubic_coeffs hy hpos ε K
      have hv1 : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦ vt.1.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
      have hv2 : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦ vt.1.1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
      have ht : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦ vt.2.1) :=
        continuous_subtype_val.comp continuous_snd
      have hr1_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦ r₁ vt.2.1) :=
        hr₁_cont.domRestrict.comp continuous_snd
      have hr2_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦ r₂ vt.2.1) :=
        hr₂_cont.domRestrict.comp continuous_snd
      have hr3_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦ r₃ vt.2.1) :=
        hr₃_cont.domRestrict.comp continuous_snd
      have hm_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          (r₂ vt.2.1 + r₃ vt.2.1) / 2) := (hr2_c.add hr3_c).div_const 2
      have hR_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          (r₃ vt.2.1 - r₂ vt.2.1) / 2) := (hr3_c.sub hr2_c).div_const 2
      have hA_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          -(momentumDiscCubic ε y K vt.2.1).a) := (ha_cont.comp ht).neg
      have hz_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          (r₂ vt.2.1 + r₃ vt.2.1) / 2 + (r₃ vt.2.1 - r₂ vt.2.1) / 2 * vt.1.1.1) :=
        hm_c.add (hR_c.mul hv1)
      have hσ_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          vt.1.1.2 * ((r₃ vt.2.1 - r₂ vt.2.1) / 2) *
            Real.sqrt (-(momentumDiscCubic ε y K vt.2.1).a *
              ((r₂ vt.2.1 + r₃ vt.2.1) / 2 + (r₃ vt.2.1 - r₂ vt.2.1) / 2 * vt.1.1.1 -
                r₁ vt.2.1))) :=
        (hv2.mul hR_c).mul (Real.continuous_sqrt.comp (hA_c.mul (hz_c.sub hr1_c)))
      have hA2_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          invariantCoeffA2 ε vt.2.1) := by
        simp_rw [invariantCoeffA2_apply]; exact continuous_const.mul (Real.continuous_cos.comp ht)
      have hA4_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          invariantCoeffA4 y vt.2.1) := by
        simp_rw [invariantCoeffA4_apply]
        exact (hy.differentiable_deriv_two.continuous.neg).comp ht
      have hA5_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          invariantCoeffA5 y vt.2.1) := by
        simp_rw [invariantCoeffA5_apply]; exact hy.continuous.comp ht
      have hp_c : Continuous (fun vt : euclUnitCircle × Set.Icc t₀ t₁ ↦
          (-(invariantCoeffA2 ε vt.2.1 + invariantCoeffA4 y vt.2.1 *
              ((r₂ vt.2.1 + r₃ vt.2.1) / 2 + (r₃ vt.2.1 - r₂ vt.2.1) / 2 * vt.1.1.1)) +
            vt.1.1.2 * ((r₃ vt.2.1 - r₂ vt.2.1) / 2) *
              Real.sqrt (-(momentumDiscCubic ε y K vt.2.1).a *
                ((r₂ vt.2.1 + r₃ vt.2.1) / 2 + (r₃ vt.2.1 - r₂ vt.2.1) / 2 * vt.1.1.1 -
                  r₁ vt.2.1))) /
          (2 * invariantCoeffA5 y vt.2.1)) :=
        ((hA2_c.add (hA4_c.mul hz_c)).neg.add hσ_c).div (continuous_const.mul hA5_c) fun vt ↦ by
          rw [invariantCoeffA5_apply]
          exact mul_ne_zero two_ne_zero (hpos vt.2.1).ne'
      exact hz_c.prodMk (hp_c.prodMk ht)
    continuous_invFun := by
      let Target := {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.Icc t₀ t₁ ∧
        q ∈ invariantTube (fun x ↦ approxInvariantHom ε y x.1 x.2.1 x.2.2) K ∧
        gapCriticalZ ε y K q.2.2 < q.1}
      obtain ⟨ha_cont, -, -, -⟩ := continuous_momentumDiscCubic_coeffs hy hpos ε K
      have qz : Continuous (fun q : Target ↦ q.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have qp : Continuous (fun q : Target ↦ q.1.2.1) :=
        continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
      have qt_sub : Continuous (fun q : Target ↦ (⟨q.1.2.2, q.2.1⟩ : Set.Icc t₀ t₁)) :=
        Continuous.subtype_mk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) _
      have qt : Continuous (fun q : Target ↦ q.1.2.2) :=
        continuous_subtype_val.comp qt_sub
      have hr1_c : Continuous (fun q : Target ↦ r₁ q.1.2.2) := hr₁_cont.domRestrict.comp qt_sub
      have hr2_c : Continuous (fun q : Target ↦ r₂ q.1.2.2) := hr₂_cont.domRestrict.comp qt_sub
      have hr3_c : Continuous (fun q : Target ↦ r₃ q.1.2.2) := hr₃_cont.domRestrict.comp qt_sub
      have hm_c : Continuous (fun q : Target ↦ (r₂ q.1.2.2 + r₃ q.1.2.2) / 2) :=
        (hr2_c.add hr3_c).div_const 2
      have hR_c : Continuous (fun q : Target ↦ (r₃ q.1.2.2 - r₂ q.1.2.2) / 2) :=
        (hr3_c.sub hr2_c).div_const 2
      have hA_c : Continuous (fun q : Target ↦ -(momentumDiscCubic ε y K q.1.2.2).a) :=
        (ha_cont.comp qt).neg
      have hA2_c : Continuous (fun q : Target ↦ invariantCoeffA2 ε q.1.2.2) := by
        simp_rw [invariantCoeffA2_apply]; exact continuous_const.mul (Real.continuous_cos.comp qt)
      have hA4_c : Continuous (fun q : Target ↦ invariantCoeffA4 y q.1.2.2) := by
        simp_rw [invariantCoeffA4_apply]
        exact (hy.differentiable_deriv_two.continuous.neg).comp qt
      have hA5_c : Continuous (fun q : Target ↦ invariantCoeffA5 y q.1.2.2) := by
        simp_rw [invariantCoeffA5_apply]; exact hy.continuous.comp qt
      have hσ_c : Continuous (fun q : Target ↦
          2 * invariantCoeffA5 y q.1.2.2 * q.1.2.1 +
            (invariantCoeffA2 ε q.1.2.2 + invariantCoeffA4 y q.1.2.2 * q.1.1)) :=
        ((continuous_const.mul hA5_c).mul qp).add (hA2_c.add (hA4_c.mul qz))
      have hden_c : Continuous (fun q : Target ↦
          ((r₃ q.1.2.2 - r₂ q.1.2.2) / 2) *
            Real.sqrt (-(momentumDiscCubic ε y K q.1.2.2).a * (q.1.1 - r₁ q.1.2.2))) :=
        hR_c.mul (Real.continuous_sqrt.comp (hA_c.mul (qz.sub hr1_c)))
      have hR_ne : ∀ q : Target, (r₃ q.1.2.2 - r₂ q.1.2.2) / 2 ≠ 0 := by
        intro q
        have h23 := (hroots q.1.2.2 q.2.1).2.1
        linarith
      have hden_ne : ∀ q : Target,
          ((r₃ q.1.2.2 - r₂ q.1.2.2) / 2) *
            Real.sqrt (-(momentumDiscCubic ε y K q.1.2.2).a * (q.1.1 - r₁ q.1.2.2)) ≠ 0 := by
        intro q
        have hr := hroots q.1.2.2 q.2.1
        have hz_Icc := centralTube_fst_mem_Icc (hpos q.1.2.2) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1
          hr.2.2.2.2 q.2.2.1 q.2.2.2
        have hA_pos : 0 < -(momentumDiscCubic ε y K q.1.2.2).a :=
          neg_pos.mpr (momentumDiscCubic_a_neg (hpos q.1.2.2))
        have hAz_pos : 0 < -(momentumDiscCubic ε y K q.1.2.2).a * (q.1.1 - r₁ q.1.2.2) :=
          mul_pos hA_pos (sub_pos.mpr (hr.1.trans_le hz_Icc.1))
        exact mul_ne_zero (hR_ne q) (Real.sqrt_pos.mpr hAz_pos).ne'
      refine Continuous.prodMk ?_ qt_sub
      refine Continuous.subtype_mk ?_ _
      dsimp only
      exact ((qz.sub hm_c).div hR_c hR_ne).prodMk (hσ_c.div hden_c hden_ne) }

/-- **Time-Varying Central Tube Cylinder Homeomorphism (`Definition 2.2` & `Figure 3(a)`,
`paper4.tex` lines 214--219 and 415--418)**: whenever `y` is $C^2$ and strictly positive,
and `0 < bridgeDiscriminant ε y K t` uniformly for `t ∈ Set.Icc t₀ t₁`, the central component
`{q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.Icc t₀ t₁ ∧ q ∈ invariantTube (fun x ↦ approxInvariantHom ε y
x.1 x.2.1 x.2.2) K ∧ gapCriticalZ ε y K q.2.2 < q.1}` of the invariant tube over `[t₀, t₁]` is
homeomorphic to the cylinder `Circle × Set.Icc t₀ t₁`. -/
theorem closed_invariantTube_homeomorph_cylinder {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) {ε K t₀ t₁ : ℝ}
    (hclosed : ∀ t ∈ Set.Icc t₀ t₁, 0 < bridgeDiscriminant ε y K t) :
    Nonempty (Circle × Set.Icc t₀ t₁ ≃ₜ
      {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.Icc t₀ t₁ ∧
        q ∈ invariantTube (fun x ↦ approxInvariantHom ε y x.1 x.2.1 x.2.2) K ∧
        gapCriticalZ ε y K q.2.2 < q.1}) := by
  obtain ⟨r₁, r₂, r₃, hroots, hr₁_cont, hr₂_cont, hr₃_cont⟩ :=
    continuousOn_ordered_momentumDisc_roots hy hpos ε K (Set.Icc t₀ t₁) hclosed
  exact ⟨(circleToEuclCircle.prodCongr (Homeomorph.refl (Set.Icc t₀ t₁))).trans
    (euclCylinderToCentralTube hy hpos hroots hr₁_cont hr₂_cont hr₃_cont)⟩

private lemma cubic_root_upper_bound {P : Cubic ℝ} (ha : P.a < 0) {z : ℝ}
    (hz : 0 ≤ P.toPoly.eval z) :
    z ≤ 1 + (|P.b| + |P.c| + |P.d|) / (-P.a) := by
  have hev : P.a * z ^ 3 + P.b * z ^ 2 + P.c * z + P.d = P.toPoly.eval z := by
    simp [Cubic.toPoly]
  rw [← hev] at hz
  by_contra hgt
  push Not at hgt
  have hna : 0 < -P.a := neg_pos.mpr ha
  have hnum_nonneg : 0 ≤ |P.b| + |P.c| + |P.d| := by positivity
  have hdiv_nonneg : 0 ≤ (|P.b| + |P.c| + |P.d|) / (-P.a) := div_nonneg hnum_nonneg hna.le
  have hz_gt_one : 1 < z := by linarith
  have hz_pos : 0 < z := by linarith
  have hz_sq_pos : 0 < z ^ 2 := sq_pos_of_pos hz_pos
  have hz_le_sq : z ≤ z ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ z ^ 2 := by nlinarith
  have hbound_num : |P.b| + |P.c| + |P.d| < (-P.a) * z := by
    have h1 : (|P.b| + |P.c| + |P.d|) / (-P.a) < z - 1 := by linarith
    have h2 : |P.b| + |P.c| + |P.d| < (z - 1) * (-P.a) := (div_lt_iff₀ hna).mp h1
    nlinarith
  have hb_le : P.b * z ^ 2 ≤ |P.b| * z ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self P.b) hz_sq_pos.le
  have hc_le : P.c * z ≤ |P.c| * z ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self P.c) hz_pos.le).trans
      (mul_le_mul_of_nonneg_left hz_le_sq (abs_nonneg P.c))
  have hd_le : P.d ≤ |P.d| * z ^ 2 :=
    (le_abs_self P.d).trans (by nlinarith [abs_nonneg P.d])
  have hlead : (|P.b| + |P.c| + |P.d|) * z ^ 2 < (-P.a) * z ^ 3 := by
    calc
      (|P.b| + |P.c| + |P.d|) * z ^ 2 < ((-P.a) * z) * z ^ 2 :=
        mul_lt_mul_of_pos_right hbound_num hz_sq_pos
      _ = (-P.a) * z ^ 3 := by ring
  linarith

/-- **Time-Varying Central Tube Confinement (`Section 3`, `Figure 3(a)`, `paper4.tex` lines
277--281 and 437)**: along any compact time interval `[t₀, t₁]` on which `y` is $C^2$ and strictly
positive and `0 < bridgeDiscriminant ε y K t` holds uniformly, there is a uniform bound `M` such
that every continuous phase-space curve `γ : ℝ → ℝ × ℝ` lying on `tubeCrossSection ε y K t` and
starting to the right of the gap critical point (`gapCriticalZ ε y K t₀ < (γ t₀).1`) remains
confined to the central tube branch (`gapCriticalZ ε y K t < (γ t).1` and `|(γ t).1| ≤ M`) for
all `t ∈ [t₀, t₁]`. -/
theorem timeVarying_central_tube_confinement {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hpos : ∀ t, 0 < y t) {ε K t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hclosed : ∀ t ∈ Set.Icc t₀ t₁, 0 < bridgeDiscriminant ε y K t) :
    ∃ M : ℝ, ∀ {γ : ℝ → ℝ × ℝ}, ContinuousOn γ (Set.Icc t₀ t₁) →
      (∀ t ∈ Set.Icc t₀ t₁, γ t ∈ tubeCrossSection ε y K t) →
      gapCriticalZ ε y K t₀ < (γ t₀).1 →
      ∀ t ∈ Set.Icc t₀ t₁,
        gapCriticalZ ε y K t < (γ t).1 ∧ |(γ t).1| ≤ M := by
  obtain ⟨ha_cont, hb_cont, hc_cont, hd_cont⟩ := continuous_momentumDiscCubic_coeffs hy hpos ε K
  have hcrit_cont : Continuous (gapCriticalZ ε y K) := continuous_gapCriticalZ hy hpos ε K
  let B : ℝ → ℝ := fun t ↦
    max (|gapCriticalZ ε y K t|)
      (1 + (|(momentumDiscCubic ε y K t).b| + |(momentumDiscCubic ε y K t).c| +
          |(momentumDiscCubic ε y K t).d|) / (-(momentumDiscCubic ε y K t).a))
  have hB_cont : Continuous B := by
    refine Continuous.max hcrit_cont.abs (continuous_const.add (Continuous.div ?_ ha_cont.neg ?_))
    · exact (hb_cont.abs.add hc_cont.abs).add hd_cont.abs
    · intro t
      exact (neg_pos.mpr (momentumDiscCubic_a_neg (hpos t))).ne'
  obtain ⟨tmax, -, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, le_rfl, ht₀₁⟩ hB_cont.continuousOn
  refine ⟨B tmax, fun {γ} hγ_cont hγ_tube hγ₀ t ht ↦ ?_⟩
  let δ : ℝ → ℝ := fun s ↦ (γ s).1 - gapCriticalZ ε y K s
  have hδ_cont : ContinuousOn δ (Set.Icc t₀ t₁) :=
    (continuous_fst.comp_continuousOn hγ_cont).sub hcrit_cont.continuousOn
  have hδ_ne : ∀ s ∈ Set.Icc t₀ t₁, δ s ≠ 0 := by
    intro s hs h0
    have hzs : (γ s).1 = gapCriticalZ ε y K s := sub_eq_zero.mp h0
    have hD_nonneg : 0 ≤ momentumDisc ε y K (γ s).1 s :=
      (exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg (hpos s) ε K (γ s).1).mp
        ⟨(γ s).2, (mem_tubeCrossSection_iff ε y K s (γ s)).mp (hγ_tube s hs)⟩
    obtain ⟨r₁, r₂, r₃, h12, h23, hr₁, hr₂, hr₃, -, -, -, -, -⟩ :=
      closed_tubeCrossSection_compact_component (hpos s) (hclosed s hs)
    have hD_neg : momentumDisc ε y K (gapCriticalZ ε y K s) s < 0 :=
      (gapCriticalZ_mem_Ioo_and_disc_neg (hpos s) h12 h23 hr₁ hr₂ hr₃).2
    rw [hzs] at hD_nonneg
    linarith
  have hgt : gapCriticalZ ε y K t < (γ t).1 := by
    by_contra hle
    push Not at hle
    have hδt_le : δ t ≤ 0 := sub_nonpos.mpr hle
    have hδt_lt : δ t < 0 := lt_of_le_of_ne hδt_le (hδ_ne t ht)
    have hδ₀_pos : 0 < δ t₀ := sub_pos.mpr hγ₀
    have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc_right ht.2
    have hmem0 : (0 : ℝ) ∈ δ '' Set.Icc t₀ t :=
      intermediate_value_Icc' ht.1 (hδ_cont.mono hsub) ⟨hδt_lt.le, hδ₀_pos.le⟩
    rcases hmem0 with ⟨s, hs_sub, hs0⟩
    exact hδ_ne s (hsub hs_sub) hs0
  have hD_nonneg : 0 ≤ momentumDisc ε y K (γ t).1 t :=
    (exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg (hpos t) ε K (γ t).1).mp
      ⟨(γ t).2, (mem_tubeCrossSection_iff ε y K t (γ t)).mp (hγ_tube t ht)⟩
  have hz_hi : (γ t).1 ≤
      1 + (|(momentumDiscCubic ε y K t).b| + |(momentumDiscCubic ε y K t).c| +
        |(momentumDiscCubic ε y K t).d|) / (-(momentumDiscCubic ε y K t).a) :=
    cubic_root_upper_bound (momentumDiscCubic_a_neg (hpos t))
      (by simpa [eval_toPoly_momentumDiscCubic] using hD_nonneg)
  have hBt : B t ≤ B tmax := hmax ht
  have hcrit_abs : |gapCriticalZ ε y K t| ≤ B tmax := (le_max_left _ _).trans hBt
  have hhi_le : (γ t).1 ≤ B tmax := hz_hi.trans ((le_max_right _ _).trans hBt)
  have hlo_le : -B tmax ≤ (γ t).1 := by linarith [(abs_le.mp hcrit_abs).1]
  exact ⟨hgt, abs_le.mpr ⟨hlo_le, hhi_le⟩⟩

end Papers.arxiv_2601_10736.Dynamics

end
