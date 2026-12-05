module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Lorena Bociu, Birgit Jacob
   and Kirsten Morris, "On Solvability of Irregular Infinite-Dimensional Differential-Algebraic
   Equations", arXiv:2611.12721 (v1), https://arxiv.org/abs/2611.12721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2611_12721.Defs

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Sesquilinear Forms and Variational Structure for Irregular DAEs

This module formalizes the complex Lax--Milgram theorem, the variational structure of
Proposition 2, and the Hilbert-space contraction semigroup
corollary from Section 2.1 of
`arXiv:2611.12721v1`.

## Main declarations

* `Papers.arxiv_2611_12721.complex_lax_milgram`: complex Lax--Milgram theorem for bounded,
  coercive sesquilinear forms on complex Hilbert spaces.
* `Papers.arxiv_2611_12721.sesquilinear_cauchy_schwarz`: Cauchy--Schwarz inequality for
  symmetric nonnegative sesquilinear forms inducing a seminorm.
* `Papers.arxiv_2611_12721.formOperator`: bounded operator `E : X_m →L[ℂ] (X_m →L⋆[ℂ] ℂ)`
  associated with a symmetric nonnegative sesquilinear form `m`.
* `Papers.arxiv_2611_12721.variationalDomain`, `Papers.arxiv_2611_12721.variationalA`:
  the constrained domain `D = { x ∈ X : A x ∈ X_m' }` and restricted operator `A : D → X_m'`.
* `Papers.arxiv_2611_12721.variational_dissipative`,
  `Papers.arxiv_2611_12721.variational_lambda_sub_surjective`,
  `Papers.arxiv_2611_12721.variational_sub_surjective`,
  `Papers.arxiv_2611_12721.variational_ker_inter`,
  `Papers.arxiv_2611_12721.variational_ker_inter_domain`: Proposition 2.
* `Papers.arxiv_2611_12721.rieszFormOperator`,
  `Papers.arxiv_2611_12721.rieszNegFormOperator`,
  `Papers.arxiv_2611_12721.cor_sesquilinear_hypotheses`,
  `Papers.arxiv_2611_12721.cor_sesquilinear`: Corollary 2.

## Source correspondence

* `Manuscript.tex` (`arXiv:2611.12721v1`):
  Section 2.1, `\label{cor-sesquilinear}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2611_12721

/-! ### Complex Lax--Milgram theorem -/

section ComplexLaxMilgram

/-- **Complex Lax--Milgram Theorem**: for a bounded and coercive sesquilinear form
`b : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` on a complex Hilbert space `V` and any continuous conjugate-linear
functional `w : V →L⋆[ℂ] ℂ`, there exists a unique `x : V` such that `∀ y : V, b x y = w y`. -/
theorem complex_lax_milgram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (b : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hbdd : ∃ C : ℝ, 0 < C ∧ ∀ x y : V, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : V, c * ‖x‖ ^ 2 ≤ (b x x).re)
    (w : V →L⋆[ℂ] ℂ) :
    ∃! x : V, ∀ y : V, b x y = w y := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  obtain ⟨C, hCpos, hCbdd⟩ := hbdd
  obtain ⟨c, hcpos, hccoerc⟩ := hcoerc
  let B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (b x y).re
          map_add' := fun y₁ y₂ ↦ by simp
          map_smul' := fun r y ↦ by
            have hsmul : (r : ℝ) • y = (r : ℂ) • y := rfl
            rw [hsmul, map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
            rfl }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp
      map_smul' := fun r x ↦ by
        ext y
        have hsmul : (r : ℝ) • x = (r : ℂ) • x := rfl
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] }
  let B : V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ B₀ C fun x y ↦ by
      have hre : ‖B₀ x y‖ ≤ ‖b x y‖ := by
        simpa [B₀, Real.norm_eq_abs] using Complex.abs_re_le_norm (b x y)
      exact hre.trans (hCbdd x y)
  have hBcoerc : IsCoercive B := by
    refine ⟨c, hcpos, fun x ↦ ?_⟩
    change c * ‖x‖ * ‖x‖ ≤ (b x x).re
    rw [mul_assoc, ← sq]
    exact hccoerc x
  let f₀ : V →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ (w y).re
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun r y ↦ by
        have hsmul : (r : ℝ) • y = (r : ℂ) • y := rfl
        rw [hsmul, map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
        rfl }
  let f : StrongDual ℝ V :=
    LinearMap.mkContinuous f₀ ‖w‖ fun y ↦ by
      have hre : ‖f₀ y‖ ≤ ‖w y‖ := by
        simpa [f₀, Real.norm_eq_abs] using Complex.abs_re_le_norm (w y)
      exact hre.trans (w.le_opNorm y)
  obtain ⟨x, hx, hxuniq⟩ := hBcoerc.existsUnique_forall_eq f
  refine ⟨x, fun y ↦ ?_, fun x' hx' ↦ hxuniq x' fun y ↦ congrArg Complex.re (hx' y)⟩
  have hre : (b x y).re = (w y).re := hx y
  have him_raw : (b x (Complex.I • y)).re = (w (Complex.I • y)).re := hx (Complex.I • y)
  have him : (b x y).im = (w y).im := by
    have hbI : b x (Complex.I • y) = (-Complex.I) * b x y := by
      rw [map_smulₛₗ, Complex.conj_I, smul_eq_mul]
    have hwI : w (Complex.I • y) = (-Complex.I) * w y := by
      rw [map_smulₛₗ, Complex.conj_I, smul_eq_mul]
    rw [hbI, hwI] at him_raw
    simpa [Complex.mul_re] using him_raw
  exact Complex.ext hre him

end ComplexLaxMilgram

/-! ### Cauchy--Schwarz and bounded operators for sesquilinear forms -/

section SesquilinearOps

/-- **Cauchy--Schwarz inequality** for a symmetric nonnegative sesquilinear form `m` that induces
the seminorm on `X_m` (`‖u‖ ^ 2 = (m u u).re`). -/
theorem sesquilinear_cauchy_schwarz {X_m : Type*} [SeminormedAddCommGroup X_m]
    [NormedSpace ℂ X_m] (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ)
    (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (u v : X_m) :
    ‖m u v‖ ≤ ‖u‖ * ‖v‖ := by
  by_cases huv : m u v = 0
  · rw [huv, norm_zero]
    positivity
  have h_lin : ∀ (a : ℂ) (x y : X_m), m (a • x) y = a * m x y := fun a x y ↦ by simp
  have h_conj : ∀ (a : ℂ) (x y : X_m), m x (a • y) = star a * m x y := fun a x y ↦ by simp
  have h_addL : ∀ x₁ x₂ y : X_m, m (x₁ + x₂) y = m x₁ y + m x₂ y := fun x₁ x₂ y ↦ by simp
  have h_addR : ∀ x y₁ y₂ : X_m, m x (y₁ + y₂) = m x y₁ + m x y₂ := fun x y₁ y₂ ↦ by simp
  let ω : ℂ := star (m u v) / (‖m u v‖ : ℂ)
  have hnorm_pos : (0 : ℝ) < ‖m u v‖ := norm_pos_iff.mpr huv
  have hωnorm : ‖ω‖ = 1 := by
    simp only [ω, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
    exact div_self hnorm_pos.ne'
  have hωmul : ω * m u v = (‖m u v‖ : ℂ) := by
    have hmul : star (m u v) * m u v = ((‖m u v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    calc
      ω * m u v = (star (m u v) * m u v) / (‖m u v‖ : ℂ) := by
        dsimp only [ω]; rw [div_mul_eq_mul_div]
      _ = ((‖m u v‖ ^ 2 : ℝ) : ℂ) / (‖m u v‖ : ℂ) := by rw [hmul]
      _ = (‖m u v‖ : ℂ) := by
        rw [sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
  have hquad : ∀ t : ℝ, 0 ≤ ‖u‖ ^ 2 + 2 * ‖m u v‖ * t + ‖v‖ ^ 2 * t ^ 2 := by
    intro t
    let z : X_m := ω • u + (t : ℂ) • v
    have hz_nonneg : 0 ≤ (m z z).re := by
      rw [← hm_norm z]
      exact sq_nonneg ‖z‖
    have hωconj : ω * star ω = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hωnorm]
      norm_num
    have h1 : m (ω • u) (ω • u) = m u u := by
      rw [h_lin, h_conj]
      calc
        ω * (star ω * m u u) = (ω * star ω) * m u u := by ring
        _ = m u u := by rw [hωconj, one_mul]
    have h2 : m (ω • u) ((t : ℂ) • v) = ((t * ‖m u v‖ : ℝ) : ℂ) := by
      rw [h_lin, h_conj, Complex.star_def, Complex.conj_ofReal]
      calc
        ω * ((t : ℂ) * m u v) = (t : ℂ) * (ω * m u v) := by ring
        _ = (t : ℂ) * (‖m u v‖ : ℂ) := by rw [hωmul]
        _ = ((t * ‖m u v‖ : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
    have h3 : m ((t : ℂ) • v) (ω • u) = ((t * ‖m u v‖ : ℝ) : ℂ) := by
      rw [← hm_symm, h2, Complex.star_def, Complex.conj_ofReal]
    have h4 : m ((t : ℂ) • v) ((t : ℂ) • v) = ((t ^ 2 : ℝ) : ℂ) * m v v := by
      rw [h_lin, h_conj, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, ← sq]
    have hexpand :
        m z z = m u u + ((t * ‖m u v‖ : ℝ) : ℂ) + ((t * ‖m u v‖ : ℝ) : ℂ) +
          ((t ^ 2 : ℝ) : ℂ) * m v v := by
      dsimp only [z]
      rw [h_addR, h_addL, h_addL, h1, h2, h3, h4]
      ring
    have hre :
        (m z z).re = ‖u‖ ^ 2 + 2 * ‖m u v‖ * t + ‖v‖ ^ 2 * t ^ 2 := by
      rw [hexpand]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, ← hm_norm u,
        ← hm_norm v]
      ring
    linarith [hz_nonneg, hre]
  by_cases hv : ‖v‖ = 0
  · exfalso
    have hspec := hquad (-(‖u‖ ^ 2 + 1) / (2 * ‖m u v‖))
    rw [hv, zero_pow two_ne_zero, zero_mul, add_zero] at hspec
    have h2pos : (0 : ℝ) < 2 * ‖m u v‖ := by positivity
    have hcancel : 2 * ‖m u v‖ * (-(‖u‖ ^ 2 + 1) / (2 * ‖m u v‖)) = -(‖u‖ ^ 2 + 1) := by
      field_simp [h2pos.ne']
    linarith [hspec, hcancel]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    have hspec := hquad (-‖m u v‖ / ‖v‖ ^ 2)
    have hvsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    have hcalc :
        ‖u‖ ^ 2 + 2 * ‖m u v‖ * (-‖m u v‖ / ‖v‖ ^ 2) + ‖v‖ ^ 2 * (-‖m u v‖ / ‖v‖ ^ 2) ^ 2 =
          ‖u‖ ^ 2 - ‖m u v‖ ^ 2 / ‖v‖ ^ 2 := by
      field_simp [hvsq_pos.ne']
      ring
    have hle : ‖m u v‖ ^ 2 / ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith [hspec, hcalc]
    have hsq : ‖m u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      rw [div_le_iff₀ hvsq_pos] at hle
      calc
        ‖m u v‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := hle
        _ = (‖u‖ * ‖v‖) ^ 2 := by ring
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
    exact Real.sqrt_le_sqrt hsq

/-- Continuous conjugate-linear functional `v ↦ b u v` associated with a bounded sesquilinear
form `b : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ`. -/
def sesquilinearRightCLM {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (b : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ) {C : ℝ}
    (hbdd : ∀ u v : X, ‖b u v‖ ≤ C * ‖u‖ * ‖v‖) (u : X) : X →L⋆[ℂ] ℂ :=
  (b u).mkContinuous (C * ‖u‖) fun v ↦ by
    simpa [mul_assoc] using hbdd u v

@[simp]
theorem sesquilinearRightCLM_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (b : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ) {C : ℝ}
    (hbdd : ∀ u v : X, ‖b u v‖ ≤ C * ‖u‖ * ‖v‖) (u v : X) :
    sesquilinearRightCLM b hbdd u v = b u v := by
  rfl

/-- Bounded linear operator `X →L[ℂ] (X →L⋆[ℂ] ℂ)` associated with a bounded sesquilinear form
`b : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ`. -/
def sesquilinearOp {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (b : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u v : X, ‖b u v‖ ≤ C * ‖u‖ * ‖v‖) : X →L[ℂ] (X →L⋆[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := sesquilinearRightCLM b hbdd
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp
      map_smul' := fun c u ↦ by
        ext v
        simp }
    C
    fun u ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg u)) fun v ↦ ?_
      simpa [mul_assoc] using hbdd u v

@[simp]
theorem sesquilinearOp_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (b : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u v : X, ‖b u v‖ ≤ C * ‖u‖ * ‖v‖) (u v : X) :
    sesquilinearOp b hC hbdd u v = b u v := by
  rfl

/-- The bounded operator `E ∈ L(X_m, X_m')` associated with a symmetric nonnegative
sesquilinear form `m` on `X_m`. -/
def formOperator {X_m : Type*} [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) : X_m →L[ℂ] (X_m →L⋆[ℂ] ℂ) :=
  sesquilinearOp m zero_le_one fun u v ↦ by
    simpa [one_mul] using sesquilinear_cauchy_schwarz m hm_symm hm_norm u v

@[simp]
theorem formOperator_apply {X_m : Type*} [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (u v : X_m) :
    formOperator m hm_symm hm_norm u v = m u v := by
  rfl

end SesquilinearOps

/-! ### Variational Structure (Proposition 2) -/

section Proposition2

/-- The constrained domain `D := { x ∈ X : A x ∈ X_m' }`,
where `(-A x) y = ℓ x y` and `X_m'` embeds into `X'` via pullback along `ι : X →L[ℂ] X_m`. -/
def variationalDomain {X X_m : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m] (ι : X →L[ℂ] X_m)
    (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ) : Submodule ℂ X where
  carrier := { x : X | ∃ w : X_m →L⋆[ℂ] ℂ, ∀ y : X, -(ℓ x y) = w (ι y) }
  zero_mem' := ⟨0, fun y ↦ by simp⟩
  add_mem' := by
    rintro x₁ x₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    refine ⟨w₁ + w₂, fun y ↦ ?_⟩
    simp only [map_add, LinearMap.add_apply, add_apply, neg_add]
    rw [hw₁ y, hw₂ y]
  smul_mem' := by
    rintro c x ⟨w, hw⟩
    refine ⟨c • w, fun y ↦ ?_⟩
    simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul, ← mul_neg, hw y]

theorem mem_variationalDomain_iff {X X_m : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m] (ι : X →L[ℂ] X_m)
    (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ) (x : X) :
    x ∈ variationalDomain ι ℓ ↔ ∃ w : X_m →L⋆[ℂ] ℂ, ∀ y : X, -(ℓ x y) = w (ι y) :=
  Iff.rfl

private theorem denseRange_ext_antiFunctional {X X_m : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m] {ι : X →L[ℂ] X_m}
    (hι_dense : Dense (Set.range ι)) {w₁ w₂ : X_m →L⋆[ℂ] ℂ}
    (h : ∀ y : X, w₁ (ι y) = w₂ (ι y)) : w₁ = w₂ := by
  ext z
  have hclosed : IsClosed { u : X_m | w₁ u = w₂ u } :=
    isClosed_eq w₁.continuous w₂.continuous
  have hrange : Set.range ι ⊆ { u : X_m | w₁ u = w₂ u } := by
    rintro _ ⟨y, rfl⟩
    exact h y
  have hclos : closure (Set.range ι) ⊆ { u : X_m | w₁ u = w₂ u } :=
    closure_minimal hrange hclosed
  rw [hι_dense.closure_eq] at hclos
  exact hclos (Set.mem_univ z)

/-- The operator `A : D → X_m'` induced by `-ℓ` on the constrained domain `D` when
`ι : X →L[ℂ] X_m` has dense range. -/
noncomputable def variationalA {X X_m : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m] (ι : X →L[ℂ] X_m)
    (hι_dense : Dense (Set.range ι)) (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ) :
    variationalDomain ι ℓ →ₗ[ℂ] (X_m →L⋆[ℂ] ℂ) where
  toFun x := Classical.choose x.2
  map_add' x₁ x₂ := by
    refine denseRange_ext_antiFunctional hι_dense fun y ↦ ?_
    have h₁ := Classical.choose_spec x₁.2 y
    have h₂ := Classical.choose_spec x₂.2 y
    have h₁₂ := Classical.choose_spec (x₁ + x₂).2 y
    change (Classical.choose (x₁ + x₂).2) (ι y) =
      (Classical.choose x₁.2 + Classical.choose x₂.2) (ι y)
    rw [add_apply, ← h₁, ← h₂, ← h₁₂]
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
    ring
  map_smul' c x := by
    refine denseRange_ext_antiFunctional hι_dense fun y ↦ ?_
    have hx := Classical.choose_spec x.2 y
    have hcx := Classical.choose_spec (c • x).2 y
    change (Classical.choose (c • x).2) (ι y) = (c • Classical.choose x.2) (ι y)
    rw [smul_apply, smul_eq_mul, ← hx, ← hcx]
    simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem variationalA_apply_coe {X X_m : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m] (ι : X →L[ℂ] X_m)
    (hι_dense : Dense (Set.range ι)) (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (x : variationalDomain ι ℓ) (y : X) :
    variationalA ι hι_dense ℓ x (ι y) = -(ℓ x y) :=
  (Classical.choose_spec x.2 y).symm

/-- **Proposition 2 (1)**: `A : D → X_m'` is dissipative,
i.e. `Re ⟨A x, ι x⟩_{X_m', X_m} ≤ 0` for all `x ∈ D`. -/
theorem variational_dissipative {X X_m : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m] (ι : X →L[ℂ] X_m)
    (hι_dense : Dense (Set.range ι)) (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (hℓ_coerc : ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ^ 2 ≤ (ℓ x x).re)
    (x : variationalDomain ι ℓ) :
    (variationalA ι hι_dense ℓ x (ι x)).re ≤ 0 := by
  obtain ⟨c, hcpos, hcoerc⟩ := hℓ_coerc
  rw [variationalA_apply_coe, Complex.neg_re]
  have hnonneg : 0 ≤ (ℓ x x).re := le_trans (mul_nonneg hcpos.le (sq_nonneg _)) (hcoerc x)
  linarith

/-- **Proposition 2 (2)**, general parameter `s > 0`:
`s E - A : D → X_m'` is surjective for every real `s > 0`. -/
theorem variational_lambda_sub_surjective {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re)
    (ι : X →L[ℂ] X_m) (hι_dense : Dense (Set.range ι))
    (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (hℓ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ‖ℓ x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hℓ_coerc : ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ^ 2 ≤ (ℓ x x).re)
    {s : ℝ} (hs : 0 < s) (w : X_m →L⋆[ℂ] ℂ) :
    ∃ x : variationalDomain ι ℓ,
      (s : ℂ) • formOperator m hm_symm hm_norm (ι x) - variationalA ι hι_dense ℓ x = w := by
  obtain ⟨C, hCpos, hCbdd⟩ := hℓ_bdd
  obtain ⟨c, hcpos, hccoerc⟩ := hℓ_coerc
  let b : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (s : ℂ) * m (ι x) (ι y) + ℓ x y
          map_add' := fun y₁ y₂ ↦ by simp; ring
          map_smul' := fun a y ↦ by
            simp only [map_smul, map_smulₛₗ, smul_eq_mul]
            ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
        ring
      map_smul' := fun a x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply]
        ring }
  have hbbdd : ∃ C' : ℝ, 0 < C' ∧ ∀ x y : X, ‖b x y‖ ≤ C' * ‖x‖ * ‖y‖ := by
    refine ⟨s * ‖ι‖ ^ 2 + C, by positivity, fun x y ↦ ?_⟩
    have hm_bound : ‖m (ι x) (ι y)‖ ≤ ‖ι‖ ^ 2 * ‖x‖ * ‖y‖ := by
      have hcs := sesquilinear_cauchy_schwarz m hm_symm hm_norm (ι x) (ι y)
      calc
        ‖m (ι x) (ι y)‖ ≤ ‖ι x‖ * ‖ι y‖ := hcs
        _ ≤ (‖ι‖ * ‖x‖) * (‖ι‖ * ‖y‖) :=
          mul_le_mul (ι.le_opNorm x) (ι.le_opNorm y) (norm_nonneg _)
            (mul_nonneg (norm_nonneg ι) (norm_nonneg x))
        _ = ‖ι‖ ^ 2 * ‖x‖ * ‖y‖ := by ring
    have h1 : ‖(s : ℂ) * m (ι x) (ι y)‖ ≤ s * ‖ι‖ ^ 2 * ‖x‖ * ‖y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      calc
        s * ‖m (ι x) (ι y)‖ ≤ s * (‖ι‖ ^ 2 * ‖x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hm_bound hs.le
        _ = s * ‖ι‖ ^ 2 * ‖x‖ * ‖y‖ := by ring
    calc
      ‖b x y‖ = ‖(s : ℂ) * m (ι x) (ι y) + ℓ x y‖ := rfl
      _ ≤ ‖(s : ℂ) * m (ι x) (ι y)‖ + ‖ℓ x y‖ := norm_add_le _ _
      _ ≤ s * ‖ι‖ ^ 2 * ‖x‖ * ‖y‖ + C * ‖x‖ * ‖y‖ := add_le_add h1 (hCbdd x y)
      _ = (s * ‖ι‖ ^ 2 + C) * ‖x‖ * ‖y‖ := by ring
  have hbcoerc : ∃ c' : ℝ, 0 < c' ∧ ∀ x : X, c' * ‖x‖ ^ 2 ≤ (b x x).re := by
    refine ⟨c, hcpos, fun x ↦ ?_⟩
    have hmre : 0 ≤ (m (ι x) (ι x)).re := by
      rw [← hm_norm (ι x)]
      exact sq_nonneg _
    have hbre : (b x x).re = s * (m (ι x) (ι x)).re + (ℓ x x).re := by
      change ((s : ℂ) * m (ι x) (ι x) + ℓ x x).re = _
      rw [Complex.add_re, Complex.re_ofReal_mul]
    rw [hbre]
    linarith [hccoerc x, mul_nonneg hs.le hmre]
  let wX : X →L⋆[ℂ] ℂ := w.comp ι
  obtain ⟨x, hx, _⟩ := complex_lax_milgram b hbbdd hbcoerc wX
  have hxD : x ∈ variationalDomain ι ℓ := by
    refine ⟨(s : ℂ) • formOperator m hm_symm hm_norm (ι x) - w, fun y ↦ ?_⟩
    have hy := hx y
    change (s : ℂ) * m (ι x) (ι y) + ℓ x y = w (ι y) at hy
    simp only [sub_apply, smul_apply, formOperator_apply, smul_eq_mul]
    linear_combination -hy
  refine ⟨⟨x, hxD⟩, denseRange_ext_antiFunctional hι_dense fun y ↦ ?_⟩
  have hy := hx y
  change (s : ℂ) * m (ι x) (ι y) + ℓ x y = w (ι y) at hy
  simp only [sub_apply, smul_apply, formOperator_apply, smul_eq_mul, variationalA_apply_coe]
  linear_combination hy

/-- **Proposition 2 (2)**: `E - A : D → X_m'` is
surjective. -/
theorem variational_sub_surjective {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re)
    (ι : X →L[ℂ] X_m) (hι_dense : Dense (Set.range ι))
    (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (hℓ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ‖ℓ x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hℓ_coerc : ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ^ 2 ≤ (ℓ x x).re)
    (w : X_m →L⋆[ℂ] ℂ) :
    ∃ x : variationalDomain ι ℓ,
      formOperator m hm_symm hm_norm (ι x) - variationalA ι hι_dense ℓ x = w := by
  obtain ⟨x, hx⟩ :=
    variational_lambda_sub_surjective m hm_symm hm_norm ι hι_dense ℓ hℓ_bdd hℓ_coerc one_pos w
  refine ⟨x, ?_⟩
  simpa only [Complex.ofReal_one, one_smul] using hx

/-- **Proposition 2 (3a)**: `-A : X → X'` is injective,
so `ker (E ∘ ι) ∩ ker A = {0}`. -/
theorem variational_ker_inter {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (ι : X →L[ℂ] X_m)
    (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (hℓ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ‖ℓ x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hℓ_coerc : ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ^ 2 ≤ (ℓ x x).re) :
    let _C := Classical.choose hℓ_bdd
    let hC := Classical.choose_spec hℓ_bdd
    LinearMap.ker (((formOperator m hm_symm hm_norm).comp ι : X →L[ℂ] (X_m →L⋆[ℂ] ℂ)) :
      X →ₗ[ℂ] (X_m →L⋆[ℂ] ℂ)) ⊓
      LinearMap.ker ((-sesquilinearOp ℓ hC.1.le hC.2 : X →L[ℂ] (X →L⋆[ℂ] ℂ)) :
        X →ₗ[ℂ] (X →L⋆[ℂ] ℂ)) = ⊥ := by
  intro _C hC
  rw [Submodule.eq_bot_iff]
  intro x ⟨_, hxA⟩
  have hxA' : (-sesquilinearOp ℓ hC.1.le hC.2) x = 0 := hxA
  rw [neg_apply] at hxA'
  have hx0 : ∀ y : X, ℓ x y = 0 := by
    intro y
    have hy := congrArg (fun f : X →L⋆[ℂ] ℂ ↦ f y) (neg_eq_zero.mp hxA')
    simpa [sesquilinearOp_apply] using hy
  obtain ⟨_, _, h0⟩ := complex_lax_milgram ℓ hℓ_bdd hℓ_coerc 0
  exact h0 x hx0 |>.trans (h0 0 fun y ↦ by simp).symm

/-- **Proposition 2 (3b)**: `ker (E ∘ ι) ∩ D = {0}`. -/
theorem variational_ker_inter_domain {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (ι : X →L[ℂ] X_m)
    (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (hℓ_coerc : ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ^ 2 ≤ (ℓ x x).re) :
    LinearMap.ker (((formOperator m hm_symm hm_norm).comp ι : X →L[ℂ] (X_m →L⋆[ℂ] ℂ)) :
      X →ₗ[ℂ] (X_m →L⋆[ℂ] ℂ)) ⊓ variationalDomain ι ℓ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x ⟨hxE, hxD⟩
  have hxE' : formOperator m hm_symm hm_norm (ι x) = 0 := hxE
  have hmxx : m (ι x) (ι x) = 0 := by
    simpa [formOperator_apply] using congrArg (fun f : X_m →L⋆[ℂ] ℂ ↦ f (ι x)) hxE'
  have hnorm_m : ‖ι x‖ = 0 := by
    have hsq : ‖ι x‖ ^ 2 = 0 := by rw [hm_norm (ι x), hmxx, Complex.zero_re]
    exact sq_eq_zero_iff.mp hsq
  obtain ⟨w, hw⟩ := hxD
  have hwx : w (ι x) = 0 := by
    have hle : ‖w (ι x)‖ ≤ ‖w‖ * ‖ι x‖ := w.le_opNorm (ι x)
    rw [hnorm_m, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hℓxx : ℓ x x = 0 := by
    have hneg : -(ℓ x x) = 0 := (hw x).trans hwx
    exact neg_eq_zero.mp hneg
  obtain ⟨c, hcpos, hcoerc⟩ := hℓ_coerc
  have hxsq : c * ‖x‖ ^ 2 ≤ 0 := by
    calc
      c * ‖x‖ ^ 2 ≤ (ℓ x x).re := hcoerc x
      _ = 0 := by rw [hℓxx, Complex.zero_re]
  have hx0 : ‖x‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx0 (sq_nonneg _)))

end Proposition2

/-! ### Riesz-represented operators and Corollary 2 -/

section Corollary2

/-- Continuous conjugate-linear-in-first-arg, linear-in-second-arg bounded form
`x ↦ (y ↦ star (b x y))` associated with a bounded sesquilinear form `b`. -/
private def conjSesquilinear {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (b : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ x y : X, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖) : X →L⋆[ℂ] X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        LinearMap.mkContinuous
          { toFun := fun y ↦ star (b x y)
            map_add' := fun y₁ y₂ ↦ by simp
            map_smul' := fun c y ↦ by
              rw [map_smulₛₗ, smul_eq_mul, star_mul', ← Complex.star_def, star_star,
                RingHom.id_apply, smul_eq_mul] }
          (C * ‖x‖)
          fun y ↦ by
            simpa [mul_assoc] using hbdd x y
      map_add' := fun x₁ x₂ ↦ by
        ext y
        change star (b (x₁ + x₂) y) = star (b x₁ y) + star (b x₂ y)
        rw [map_add, LinearMap.add_apply, star_add]
      map_smul' := fun c x ↦ by
        ext y
        change star (b (c • x) y) = (starRingEnd ℂ c) * star (b x y)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, star_mul', Complex.star_def, mul_comm] }
    C
    fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg x)) fun y ↦ ?_
      simpa [mul_assoc] using hbdd x y

/-- The Riesz-represented bounded operator `E_X ∈ L(X)` associated with `m(ι ·, ι ·)`,
satisfying `⟪y, E_X x⟫_ℂ = m (ι x) (ι y)`. -/
def rieszFormOperator {X X_m : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (ι : X →L[ℂ] X_m) : X →L[ℂ] X :=
  let mX : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ :=
    { toFun := fun x ↦ (m (ι x)).comp ι.toLinearMap
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun c x ↦ by ext y; simp }
  InnerProductSpace.continuousLinearMapOfBilin <|
    conjSesquilinear mX (sq_nonneg ‖ι‖) fun x y ↦ by
      have hcs := sesquilinear_cauchy_schwarz m hm_symm hm_norm (ι x) (ι y)
      calc
        ‖m (ι x) (ι y)‖ ≤ ‖ι x‖ * ‖ι y‖ := hcs
        _ ≤ (‖ι‖ * ‖x‖) * (‖ι‖ * ‖y‖) :=
          mul_le_mul (ι.le_opNorm x) (ι.le_opNorm y) (norm_nonneg _)
            (mul_nonneg (norm_nonneg ι) (norm_nonneg x))
        _ = ‖ι‖ ^ 2 * ‖x‖ * ‖y‖ := by ring

@[simp]
theorem inner_rieszFormOperator_right {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (ι : X →L[ℂ] X_m) (x y : X) :
    ⟪y, rieszFormOperator m hm_symm hm_norm ι x⟫_ℂ = m (ι x) (ι y) := by
  have h := InnerProductSpace.continuousLinearMapOfBilin_apply
    (conjSesquilinear
      { toFun := fun x ↦ (m (ι x)).comp ι.toLinearMap
        map_add' := fun x₁ x₂ ↦ by ext z; simp
        map_smul' := fun c x ↦ by ext z; simp }
      (sq_nonneg ‖ι‖)
      fun u v ↦ by
        have hcs := sesquilinear_cauchy_schwarz m hm_symm hm_norm (ι u) (ι v)
        calc
          ‖m (ι u) (ι v)‖ ≤ ‖ι u‖ * ‖ι v‖ := hcs
          _ ≤ (‖ι‖ * ‖u‖) * (‖ι‖ * ‖v‖) :=
            mul_le_mul (ι.le_opNorm u) (ι.le_opNorm v) (norm_nonneg _)
              (mul_nonneg (norm_nonneg ι) (norm_nonneg u))
          _ = ‖ι‖ ^ 2 * ‖u‖ * ‖v‖ := by ring)
    x y
  change ⟪rieszFormOperator m hm_symm hm_norm ι x, y⟫_ℂ = star (m (ι x) (ι y)) at h
  rw [← inner_conj_symm, h]
  simp

/-- The Riesz-represented bounded operator `A_X ∈ L(X)` associated with `-ℓ`, satisfying `⟪y,
A_X x⟫_ℂ = -ℓ x y`. -/
def rieszNegFormOperator {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (hℓ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ‖ℓ x y‖ ≤ C * ‖x‖ * ‖y‖) : X →L[ℂ] X :=
  let _C := Classical.choose hℓ_bdd
  let hC := Classical.choose_spec hℓ_bdd
  (-InnerProductSpace.continuousLinearMapOfBilin (conjSesquilinear ℓ hC.1.le hC.2))

@[simp]
theorem inner_rieszNegFormOperator_right {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (hℓ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ‖ℓ x y‖ ≤ C * ‖x‖ * ‖y‖) (x y : X) :
    ⟪y, rieszNegFormOperator ℓ hℓ_bdd x⟫_ℂ = -(ℓ x y) := by
  let _C := Classical.choose hℓ_bdd
  let hC := Classical.choose_spec hℓ_bdd
  have h := InnerProductSpace.continuousLinearMapOfBilin_apply
    (conjSesquilinear ℓ hC.1.le hC.2) x y
  change ⟪InnerProductSpace.continuousLinearMapOfBilin (conjSesquilinear ℓ hC.1.le hC.2) x, y⟫_ℂ =
    star (ℓ x y) at h
  rw [rieszNegFormOperator, neg_apply, inner_neg_right, ← inner_conj_symm, h]
  simp

theorem rieszFormOperator_isPositive {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (ι : X →L[ℂ] X_m) :
    (rieszFormOperator m hm_symm hm_norm ι).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪rieszFormOperator m hm_symm hm_norm ι x, y⟫_ℂ =
      ⟪x, rieszFormOperator m hm_symm hm_norm ι y⟫_ℂ
    rw [← inner_conj_symm, inner_rieszFormOperator_right, inner_rieszFormOperator_right,
      ← Complex.star_def, hm_symm]
  · change (0 : ℂ) ≤ ⟪rieszFormOperator m hm_symm hm_norm ι x, x⟫_ℂ
    rw [← inner_conj_symm, inner_rieszFormOperator_right]
    have hm_real : star (m (ι x) (ι x)) = m (ι x) (ι x) := hm_symm (ι x) (ι x)
    have hm_im : (m (ι x) (ι x)).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hm_real)
    have hm_re : 0 ≤ (m (ι x) (ι x)).re := by
      rw [← hm_norm (ι x)]
      exact sq_nonneg _
    have hm_nonneg : (0 : ℂ) ≤ m (ι x) (ι x) := Complex.nonneg_iff.mpr ⟨hm_re, hm_im.symm⟩
    rw [Complex.star_def] at hm_real
    rw [hm_real]
    exact hm_nonneg

theorem algSubspace_rieszFormOperator_eq_ker {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (ι : X →L[ℂ] X_m)
    (hι_dense : Dense (Set.range ι)) :
    algSubspace (rieszFormOperator m hm_symm hm_norm ι) =
      LinearMap.ker (((formOperator m hm_symm hm_norm).comp ι : X →L[ℂ] (X_m →L⋆[ℂ] ℂ)) :
        X →ₗ[ℂ] (X_m →L⋆[ℂ] ℂ)) := by
  ext x
  rw [mem_algSubspace_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  constructor
  · intro hx
    refine denseRange_ext_antiFunctional hι_dense fun y ↦ ?_
    rw [formOperator_apply, ← inner_rieszFormOperator_right m hm_symm hm_norm ι x y, hx,
      inner_zero_right, zero_apply]
  · intro hx
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [inner_rieszFormOperator_right, inner_zero_right]
    simpa [formOperator_apply] using congrArg (fun f : X_m →L⋆[ℂ] ℂ ↦ f (ι y)) hx

theorem constrainedDom_riesz_eq_variationalDomain {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (ι : X →L[ℂ] X_m)
    (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ) (hℓ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ‖ℓ x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hEclosed : IsClosed (LinearMap.range ((rieszFormOperator m hm_symm hm_norm ι : X →L[ℂ] X) :
      X →ₗ[ℂ] X) : Set X)) :
    constrainedDom (rieszFormOperator m hm_symm hm_norm ι) (ContinuousLinearEquiv.refl ℂ X)
        (((rieszNegFormOperator ℓ hℓ_bdd : X →L[ℂ] X) : X →ₗ[ℂ] X).toPMap ⊤) =
      variationalDomain ι ℓ := by
  let E_X := rieszFormOperator m hm_symm hm_norm ι
  let A_X := rieszNegFormOperator ℓ hℓ_bdd
  let Q := ContinuousLinearEquiv.refl ℂ X
  let A_pmap : X →ₗ.[ℂ] X := (A_X : X →ₗ[ℂ] X).toPMap ⊤
  have hQadj : (Q : X →L[ℂ] X).adjoint = ContinuousLinearMap.id ℂ X := by
    change (ContinuousLinearMap.id ℂ X).adjoint = ContinuousLinearMap.id ℂ X
    exact ContinuousLinearMap.adjoint_id
  have hEQ : ((Q : X →L[ℂ] X).adjoint ∘L E_X).IsPositive := by
    simpa [hQadj] using rieszFormOperator_isPositive m hm_symm hm_norm ι
  have hdyn_range : dynSubspace E_X Q = LinearMap.range (E_X : X →ₗ[ℂ] X) := by
    rw [dynSubspace_def, hQadj]
    ext z
    simp
  ext x
  rw [mem_constrainedDom_iff, mem_variationalDomain_iff]
  constructor
  · rintro ⟨hx, hAx⟩
    rw [hdyn_range] at hAx
    have hAx_eq : (Q : X →L[ℂ] X).adjoint (A_pmap ⟨Q x, hx⟩) = A_X x := by
      rw [hQadj, ContinuousLinearMap.id_apply]
      dsimp only [A_pmap]
      simp [Q]
    rw [hAx_eq] at hAx
    obtain ⟨u, hu⟩ := hAx
    rw [ContinuousLinearMap.coe_coe] at hu
    refine ⟨formOperator m hm_symm hm_norm (ι u), fun y ↦ ?_⟩
    rw [formOperator_apply, ← inner_rieszFormOperator_right m hm_symm hm_norm ι u y, hu,
      inner_rieszNegFormOperator_right]
  · rintro ⟨w, hw⟩
    have hxdom : Q x ∈ A_pmap.domain := by simp [A_pmap]
    refine ⟨hxdom, ?_⟩
    rw [dynSubspace_eq_algSubspace_orthogonal E_X Q hEclosed hEQ]
    have hAx_eq : (Q : X →L[ℂ] X).adjoint (A_pmap ⟨Q x, hxdom⟩) = A_X x := by
      rw [hQadj, ContinuousLinearMap.id_apply]
      dsimp only [A_pmap]
      simp [Q]
    rw [hAx_eq]
    intro y hy
    rw [mem_algSubspace_iff] at hy
    have hnorm0 : ‖ι y‖ = 0 := by
      have hsq : ‖ι y‖ ^ 2 = 0 := by
        rw [hm_norm (ι y), ← inner_rieszFormOperator_right m hm_symm hm_norm ι y y, hy,
          inner_zero_right, Complex.zero_re]
      exact sq_eq_zero_iff.mp hsq
    have hwy : w (ι y) = 0 := by
      have hle : ‖w (ι y)‖ ≤ ‖w‖ * ‖ι y‖ := w.le_opNorm (ι y)
      rw [hnorm0, mul_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [← hw y] at hwy
    rw [inner_rieszNegFormOperator_right]
    exact hwy

/-- Verification of all structural, dissipativity, kernel, and range hypotheses of Theorem 1
for `(E_X, Q = I, A_X)` under the assumptions of Corollary 2. -/
theorem cor_sesquilinear_hypotheses {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (ι : X →L[ℂ] X_m)
    (hι_dense : Dense (Set.range ι)) (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (hℓ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ‖ℓ x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hℓ_coerc : ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ^ 2 ≤ (ℓ x x).re)
    (hEclosed : IsClosed (LinearMap.range ((rieszFormOperator m hm_symm hm_norm ι : X →L[ℂ] X) :
      X →ₗ[ℂ] X) : Set X)) :
    let E_X := rieszFormOperator m hm_symm hm_norm ι
    let A_X := rieszNegFormOperator ℓ hℓ_bdd
    let Q := ContinuousLinearEquiv.refl ℂ X
    let A_pmap : X →ₗ.[ℂ] X := (A_X : X →ₗ[ℂ] X).toPMap ⊤
    ∃ (_hEQ : ((Q : X →L[ℂ] X).adjoint ∘L E_X).IsPositive),
      (∀ x : constrainedDom E_X Q A_pmap,
        (⟪(Q : X →L[ℂ] X).adjoint (A_pmap ⟨Q (x : X),
          ((mem_constrainedDom_iff E_X Q A_pmap (x : X)).mp x.2).1⟩), (x : X)⟫_ℂ).re ≤ 0) ∧
        algSubspace E_X ⊓ constrainedDom E_X Q A_pmap = ⊥ ∧
        LinearMap.range (E_X : X →ₗ[ℂ] X) ≤
          LinearMap.range ((E_X - A_X : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
  intro E_X A_X Q A_pmap
  have hQadj : (Q : X →L[ℂ] X).adjoint = ContinuousLinearMap.id ℂ X := by
    change (ContinuousLinearMap.id ℂ X).adjoint = ContinuousLinearMap.id ℂ X
    exact ContinuousLinearMap.adjoint_id
  have hEQ : ((Q : X →L[ℂ] X).adjoint ∘L E_X).IsPositive := by
    simpa [hQadj] using rieszFormOperator_isPositive m hm_symm hm_norm ι
  refine ⟨hEQ, ?_, ?_, ?_⟩
  · intro x
    have hx := (mem_constrainedDom_iff E_X Q A_pmap (x : X)).mp x.2
    have hval :
        (Q : X →L[ℂ] X).adjoint (A_pmap ⟨Q (x : X), hx.1⟩) = A_X (x : X) := by
      rw [hQadj, ContinuousLinearMap.id_apply]
      dsimp only [A_pmap]
      simp [Q]
    rw [hval, ← RCLike.re_to_complex, inner_re_symm, RCLike.re_to_complex,
      inner_rieszNegFormOperator_right, Complex.neg_re]
    obtain ⟨c, hcpos, hcoerc⟩ := hℓ_coerc
    have hnonneg : 0 ≤ (ℓ (x : X) (x : X)).re :=
      le_trans (mul_nonneg hcpos.le (sq_nonneg _)) (hcoerc (x : X))
    linarith
  · rw [algSubspace_rieszFormOperator_eq_ker m hm_symm hm_norm ι hι_dense,
      constrainedDom_riesz_eq_variationalDomain m hm_symm hm_norm ι ℓ hℓ_bdd hEclosed]
    exact variational_ker_inter_domain m hm_symm hm_norm ι ℓ hℓ_coerc
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := variational_sub_surjective m hm_symm hm_norm ι hι_dense ℓ hℓ_bdd hℓ_coerc
      (formOperator m hm_symm hm_norm (ι y))
    refine ⟨x.1, ?_⟩
    refine ext_inner_left ℂ fun v ↦ ?_
    have hv := congrArg (fun f : X_m →L⋆[ℂ] ℂ ↦ f (ι v)) hx
    simp only [sub_apply, formOperator_apply, variationalA_apply_coe, sub_neg_eq_add] at hv
    dsimp only [E_X, A_X]
    simp_rw [ContinuousLinearMap.coe_coe]
    rw [sub_apply, inner_sub_right, inner_rieszFormOperator_right, inner_rieszFormOperator_right,
      inner_rieszNegFormOperator_right, sub_neg_eq_add]
    exact hv

private theorem reducedOp_generatesContractionSemigroup_of_hypotheses {X Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (E : X →L[ℂ] Z) (Q : X ≃L[ℂ] Z) (A : Z →ₗ.[ℂ] Z)
    (hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] Z) : Set Z))
    (hEQ : ((Q : X →L[ℂ] Z).adjoint ∘L E).IsPositive)
    (hdiss : ∀ x : constrainedDom E Q A,
      (⟪(Q : X →L[ℂ] Z).adjoint (A ⟨Q (x : X),
        ((mem_constrainedDom_iff E Q A (x : X)).mp x.2).1⟩), (x : X)⟫_ℂ).re ≤ 0)
    (hker : algSubspace E ⊓ constrainedDom E Q A = ⊥)
    (hrange : LinearMap.range (E : X →ₗ[ℂ] Z) ≤
      { z : Z | ∃ x : X, ∃ hx : Q x ∈ A.domain, E x - A ⟨Q x, hx⟩ = z }) :
    GeneratesContractionSemigroup (reducedOp E Q A hEclosed hEQ hker) := by
  have _ : CompleteSpace (dynSubspace E Q) := (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  rw [hilbert_lumer_phillips]
  refine ⟨fun x₁ ↦ ?_, fun y₁ ↦ ?_⟩
  · obtain ⟨x₂, hx₂, hx⟩ :=
      (mem_reducedDom_iff E Q A hEclosed hEQ x₁.1).mp (by simpa [reducedOp_domain] using x₁.2)
    have hx_mem := (mem_constrainedDom_iff E Q A _).mp hx
    have hAr := reducedOp_apply_eq E Q A hEclosed hEQ hker x₁ hx₂ hx
    have hsymm :
        ⟪(reducedOp E Q A hEclosed hEQ hker x₁).val, tildeE E Q x₁.1.val⟫_ℂ =
          ⟪tildeE E Q (reducedOp E Q A hEclosed hEQ hker x₁).val, x₁.1.val⟫_ℂ :=
      ((tildeE_isPositive E Q hEQ).isSymmetric _ _).symm
    have horth :
        ⟪(Q : X →L[ℂ] Z).adjoint (A ⟨Q ((x₁.1.val : X) + x₂), hx_mem.1⟩), x₂⟫_ℂ = 0 := by
      have hmem : (Q : X →L[ℂ] Z).adjoint (A ⟨Q ((x₁.1.val : X) + x₂), hx_mem.1⟩) ∈
          (algSubspace E)ᗮ := by
        rw [← dynSubspace_eq_algSubspace_orthogonal E Q hEclosed hEQ]
        exact hx_mem.2
      exact inner_eq_zero_symm.mp (hmem x₂ hx₂)
    rw [EnergySpace.inner_eq, hsymm, hAr, Submodule.coe_inner, Submodule.coe_mk]
    have hadd :
        ⟪(Q : X →L[ℂ] Z).adjoint (A ⟨Q ((x₁.1.val : X) + x₂), hx_mem.1⟩),
            (x₁.1.val : X)⟫_ℂ =
          ⟪(Q : X →L[ℂ] Z).adjoint (A ⟨Q ((x₁.1.val : X) + x₂), hx_mem.1⟩),
            (x₁.1.val : X) + x₂⟫_ℂ := by
      rw [inner_add_right, horth, add_zero]
    rw [hadd]
    exact hdiss ⟨(x₁.1.val : X) + x₂, hx⟩
  · obtain ⟨x, hxdom, hx_eq⟩ := hrange ⟨y₁.val.1, rfl⟩
    have hsup := dynSubspace_sup_algSubspace E Q hEclosed hEQ
    have hx_mem : x ∈ dynSubspace E Q ⊔ algSubspace E := hsup.symm ▸ Submodule.mem_top
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx_mem
    have hx₂0 : E x₂ = 0 := (mem_algSubspace_iff E x₂).mp hx₂
    have hAx_eq :
        (Q : X →L[ℂ] Z).adjoint (A ⟨Q (x₁ + x₂), hxdom⟩) =
          (Q : X →L[ℂ] Z).adjoint (E x₁ - E (y₁.val : X)) := by
      have hdiff : A ⟨Q (x₁ + x₂), hxdom⟩ = E x₁ - E (y₁.val : X) := by
        have h1 : E (x₁ + x₂) - A ⟨Q (x₁ + x₂), hxdom⟩ = E (y₁.val : X) := hx_eq
        rw [map_add, hx₂0, add_zero] at h1
        have h2 := sub_eq_iff_eq_add.mp h1
        exact eq_sub_of_add_eq' h2.symm
      rw [hdiff]
    have hxD : x₁ + x₂ ∈ constrainedDom E Q A := by
      rw [mem_constrainedDom_iff]
      refine ⟨hxdom, ?_⟩
      rw [hAx_eq, ← map_sub]
      change (Q : X →L[ℂ] Z).adjoint (E (x₁ - (y₁.val : X))) ∈ dynSubspace E Q
      exact (SetLike.ext_iff.mp (dynSubspace_def E Q) _).mpr ⟨x₁ - (y₁.val : X), rfl⟩
    let x₁_dyn : DynSpace E Q hEclosed hEQ := ⟨⟨x₁, hx₁⟩⟩
    have hx₁_red : x₁_dyn ∈ (reducedOp E Q A hEclosed hEQ hker).domain := by
      rw [reducedOp_domain, mem_reducedDom_iff]
      exact ⟨x₂, hx₂, hxD⟩
    refine ⟨⟨x₁_dyn, hx₁_red⟩, ?_⟩
    apply EnergySpace.ext
    apply (tildeE_bijective E Q hEclosed hEQ).1
    have hAr := reducedOp_apply_eq E Q A hEclosed hEQ hker ⟨x₁_dyn, hx₁_red⟩ hx₂ hxD
    have hsub : tildeE E Q (x₁_dyn - reducedOp E Q A hEclosed hEQ hker ⟨x₁_dyn, hx₁_red⟩).val =
        tildeE E Q y₁.val := by
      rw [EnergySpace.val_sub, map_sub, hAr]
      apply Subtype.ext
      rw [Submodule.coe_sub, coe_tildeE_apply, coe_tildeE_apply]
      dsimp only [Submodule.coe_mk]
      have hdomEq :
          (⟨Q ((x₁_dyn.val : X) + x₂),
            ((mem_constrainedDom_iff E Q A _).mp hxD).1⟩ : A.domain) =
            ⟨Q (x₁ + x₂), hxdom⟩ := by
        rfl
      rw [hdomEq, hAx_eq, map_sub]
      dsimp only [x₁_dyn]
      change (Q : X →L[ℂ] Z).adjoint (E x₁) -
          ((Q : X →L[ℂ] Z).adjoint (E x₁) - (Q : X →L[ℂ] Z).adjoint (E (y₁.val : X))) =
        (Q : X →L[ℂ] Z).adjoint (E (y₁.val : X))
      abel
    exact hsub

/-- **Corollary 2**: under the hypotheses of Proposition 2 and
closedness of `ran E_X`, the reduced operator `A_r` for `(E_X, Q = I, A_X)` generates a
strongly continuous contraction semigroup on `X₁ = ran E_X` equipped with
`⟨x, y⟩_{X₁} = ⟨x, E_X y⟩`. -/
theorem cor_sesquilinear {X X_m : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [SeminormedAddCommGroup X_m] [NormedSpace ℂ X_m]
    (m : X_m →ₗ[ℂ] X_m →ₗ⋆[ℂ] ℂ) (hm_symm : ∀ u v : X_m, star (m u v) = m v u)
    (hm_norm : ∀ u : X_m, ‖u‖ ^ 2 = (m u u).re) (ι : X →L[ℂ] X_m)
    (hι_dense : Dense (Set.range ι)) (ℓ : X →ₗ[ℂ] X →ₗ⋆[ℂ] ℂ)
    (hℓ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ‖ℓ x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hℓ_coerc : ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ^ 2 ≤ (ℓ x x).re)
    (hEclosed : IsClosed (LinearMap.range ((rieszFormOperator m hm_symm hm_norm ι : X →L[ℂ] X) :
      X →ₗ[ℂ] X) : Set X)) :
    let E_X := rieszFormOperator m hm_symm hm_norm ι
    let A_X := rieszNegFormOperator ℓ hℓ_bdd
    let Q := ContinuousLinearEquiv.refl ℂ X
    let A_pmap : X →ₗ.[ℂ] X := (A_X : X →ₗ[ℂ] X).toPMap ⊤
    let h := cor_sesquilinear_hypotheses m hm_symm hm_norm ι hι_dense ℓ hℓ_bdd hℓ_coerc hEclosed
    GeneratesContractionSemigroup (reducedOp E_X Q A_pmap hEclosed h.1 h.2.2.1) := by
  intro E_X A_X Q A_pmap h
  refine reducedOp_generatesContractionSemigroup_of_hypotheses E_X Q A_pmap hEclosed h.1
    h.2.1 h.2.2.1 ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := h.2.2.2 ⟨y, rfl⟩
  refine ⟨x, ?_, ?_⟩
  · simp [A_pmap]
  · change E_X x - A_X x = E_X y
    exact hx

end Corollary2

end Papers.arxiv_2611_12721

end
