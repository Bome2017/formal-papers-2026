module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27192.GreatCircleFourier

import PaperLib.Geometry.Convex.PolarSection
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Fourier Characterization of Rotationally Symmetric Planar Projections

This module formalizes the single-plane and all-plane circle Fourier characterizations of $q$-fold
rotational symmetry up to translation for continuous functions on the unit sphere and orthogonal
projections of convex bodies ($q \ge 3$) under standard Lean axioms.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2609_27192`:

- `Papers.arxiv_2609_27192.allowedCircleModes`:
  $\{m \in \mathbb{Z} \mid m \in \{0, \pm 1\} \text{ or } q \mid m\}$.
- `Papers.arxiv_2609_27192.finrank_span_pair_of_orthonormal`: two orthonormal unit vectors span a
  `2`-dimensional real subspace.
- `Papers.arxiv_2609_27192.circleFourierCoeff_eq_zero_of_planeRotation_add_inner_eq`,
  `Papers.arxiv_2609_27192.planeRotation_add_inner_eq_iff_circleFourierCoeff`,
  `Papers.arxiv_2609_27192.exists_planeRotation_add_inner_eq_iff_circleFourierCoeff`: single-plane
  and global Fourier characterizations of $q$-fold planar rotational symmetry up to linear terms
  for continuous functions on `Metric.sphere (0 : E) 1` ($q \ge 3$).
- `circleFourierCoeff_innerSupportFun_eq_zero_of_planeRotation_vadd_orthogonalProj_eq`,
  `Papers.arxiv_2609_27192.planeRotation_vadd_orthogonalProj_eq_iff`,
  `Papers.arxiv_2609_27192.exists_planeRotation_vadd_orthogonalProj_eq_iff`: single-plane and
  global Fourier characterizations of $q$-fold rotational symmetry up to translation for planar
  projections `orthogonalProj P K` ($q \ge 3$).

## Source correspondence

Formalizes `RotTransSC2_revised.tex` (`arXiv:2609.27192v1`),
Section 4.1 (`\label{modes}`, `\label{eq:1}`, `\label{eq:11}`, lines 303, 344–394).
-/

public section

open scoped Matrix RealInnerProductSpace InnerProductSpace Pointwise Topology ComplexConjugate
open MeasureTheory Metric Set

namespace Papers.arxiv_2609_27192

open LinearIsometryEquiv ConvexBody

/-! ### Allowed Circle Modes and Rotational Symmetry Equivalence -/

section RotationalSymmetryModes

/-- The set of allowed circle Fourier modes for rotational symmetry of order $q$:
$0$, $\pm 1$, and all integer multiples of $q$. -/
def allowedCircleModes (q : ℕ) : Set ℤ :=
  {m : ℤ | m = 0 ∨ m = 1 ∨ m = -1 ∨ (q : ℤ) ∣ m}

/-- Definitional unfolding of `allowedCircleModes`. -/
theorem allowedCircleModes_def (q : ℕ) :
    allowedCircleModes q = {m : ℤ | m = 0 ∨ m = 1 ∨ m = -1 ∨ (q : ℤ) ∣ m} := (rfl)

/-- Membership criterion for `allowedCircleModes`. -/
@[simp, grind =]
theorem mem_allowedCircleModes_iff {q : ℕ} {m : ℤ} :
    m ∈ allowedCircleModes q ↔ m = 0 ∨ m = 1 ∨ m = -1 ∨ (q : ℤ) ∣ m := Iff.rfl

private lemma one_sub_exp_two_pi_div_ne_zero {q : ℕ} (hq : 0 < q) {m : ℤ}
    (hm : ¬ ((q : ℤ) ∣ m)) :
    1 - Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi / q : ℝ) : ℂ)) ≠ 0 := by
  intro hzero
  have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi / q : ℝ) : ℂ)) = 1 :=
    (sub_eq_zero.mp hzero).symm
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hk_mul : (m : ℂ) / (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc (m : ℂ) / (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        = Complex.I * (m : ℂ) * ((2 * Real.pi / q : ℝ) : ℂ) := by push_cast; ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
  have hdiv : (m : ℂ) / (q : ℂ) = (k : ℂ) := mul_right_cancel₀ hpi hk_mul
  have hmq : (m : ℂ) = (k : ℂ) * (q : ℂ) := (div_eq_iff hq').mp hdiv
  have hmq_int : m = k * (q : ℤ) := by exact_mod_cast hmq
  exact hm ⟨k, by rw [hmq_int, mul_comm]⟩

private lemma exists_cos_eq_sin_eq_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, x = Real.cos θ ∧ y = Real.sin θ := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    have htrig := Real.cos_sq_add_sin_sq (Real.arccos x)
    rw [Real.cos_arccos hx1 hx2] at htrig
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hs | hs
  · refine ⟨Real.arccos x, (Real.cos_arccos hx1 hx2).symm, hs.symm⟩
  · refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · rw [Real.sin_neg, hs, neg_neg]

private lemma exists_orthonormalBasis_plane_of_pair {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] (hdim : Module.finrank ℝ P = 2) {u₁ u₂ : P}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ P, b 0 = u₁ ∧ b 1 = u₂ := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_eq_succ hdim
  have hu₂₁ : ⟪u₂, u₁⟫_ℝ = 0 := by rwa [real_inner_comm]
  let v : Fin 2 → P := ![u₁, u₂]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v, hu₁, hu₂, hu₁₂, hu₂₁]
  have hv_li : LinearIndependent ℝ v := hv_orth.linearIndependent
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ P := by simpa using hdim.symm
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hsp := (basisOfLinearIndependentOfCardEqFinrank hv_li hcard).span_eq
    simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hsp.ge
  refine ⟨OrthonormalBasis.mk hv_orth hv_span, by simp [v], by simp [v]⟩

private lemma exists_orthonormal_pair_of_finrank_eq_two {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] (hdim : Module.finrank ℝ P = 2) :
    ∃ u₁ u₂ : P, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_eq_succ hdim
  let b : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hdim)
  exact ⟨b 0, b 1, b.orthonormal.norm_eq_one 0, b.orthonormal.norm_eq_one 1,
    b.orthonormal.inner_eq_zero (by decide)⟩

private lemma planeRotation_matrix_on_basis {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] (hdim : Module.finrank ℝ P = 2) {b : OrthonormalBasis (Fin 2) ℝ P}
    (α : ℝ) :
    ∃ φ : P ≃ₗᵢ[ℝ] P,
      φ (b 0) = Real.cos α • b 0 + Real.sin α • b 1 ∧
        φ (b 1) = (-Real.sin α) • b 0 + Real.cos α • b 1 := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_eq_succ hdim
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Real.cos α, -Real.sin α], ![Real.sin α, Real.cos α]]
  let T : P →ₗ[ℝ] P := Matrix.toLin b.toBasis b.toBasis M
  have hT0 : T (b 0) = Real.cos α • b 0 + Real.sin α • b 1 := by
    have h0 := Matrix.toLin_self b.toBasis b.toBasis M 0
    change T (b 0) = _ at h0
    rw [h0, Fin.sum_univ_two]
    simp [M]
  have hT1 : T (b 1) = (-Real.sin α) • b 0 + Real.cos α • b 1 := by
    have h1 := Matrix.toLin_self b.toBasis b.toBasis M 1
    change T (b 1) = _ at h1
    rw [h1, Fin.sum_univ_two]
    simp [M]
  have hT_inner : ∀ x y : P, ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have hinner_b : ∀ i j : Fin 2, ⟪T (b i), T (b j)⟫_ℝ = ⟪b i, b j⟫_ℝ := by
      intro i j
      have h00 : ⟪b 0, b 0⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
      have h11 : ⟪b 1, b 1⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
      have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
      have h10 : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
      fin_cases i <;> fin_cases j
      · change ⟪T (b 0), T (b 0)⟫_ℝ = ⟪b 0, b 0⟫_ℝ
        rw [hT0, inner_add_left, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
        linear_combination Real.cos_sq_add_sin_sq α
      · change ⟪T (b 0), T (b 1)⟫_ℝ = ⟪b 0, b 1⟫_ℝ
        rw [hT0, hT1, inner_add_left, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
        ring
      · change ⟪T (b 1), T (b 0)⟫_ℝ = ⟪b 1, b 0⟫_ℝ
        rw [hT0, hT1, inner_add_left, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
        ring
      · change ⟪T (b 1), T (b 1)⟫_ℝ = ⟪b 1, b 1⟫_ℝ
        rw [hT1, inner_add_left, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
        linear_combination Real.sin_sq_add_cos_sq α
    rw [← b.toBasis.sum_repr x, ← b.toBasis.sum_repr y]
    simp only [map_sum, LinearMap.map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, OrthonormalBasis.coe_toBasis]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinner_b j i]
  let f : P →ₗᵢ[ℝ] P := LinearMap.isometryOfInner T hT_inner
  let φ : P ≃ₗᵢ[ℝ] P :=
    LinearIsometryEquiv.ofSurjective f (LinearMap.surjective_of_injective f.isometry.injective)
  refine ⟨φ, ?_, ?_⟩
  · change T (b 0) = _; exact hT0
  · change T (b 1) = _; exact hT1

private lemma planeRotation_on_greatCircle {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] {b : OrthonormalBasis (Fin 2) ℝ P} {φ : P ≃ₗᵢ[ℝ] P} {α : ℝ}
    (h0 : φ (b 0) = Real.cos α • b 0 + Real.sin α • b 1)
    (h1 : φ (b 1) = (-Real.sin α) • b 0 + Real.cos α • b 1) (θ : ℝ) :
    φ (greatCircleVec (b 0) (b 1) θ) = greatCircleVec (b 0) (b 1) (θ + α) := by
  rw [greatCircleVec_def, _root_.map_add, _root_.map_smul, _root_.map_smul, h0, h1,
    greatCircleVec_def, Real.cos_add, Real.sin_add]
  module

private lemma basis_greatCircle_surj {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] (b : OrthonormalBasis (Fin 2) ℝ P)
    (u : Metric.sphere (0 : P) 1) :
    ∃ θ : ℝ, (u : P) = greatCircleVec (b 0) (b 1) θ := by
  let x : ℝ := ⟪b 0, (u : P)⟫_ℝ
  let y : ℝ := ⟪b 1, (u : P)⟫_ℝ
  have hu_repr : (u : P) = x • b 0 + y • b 1 := by
    have h := (b.sum_repr' (u : P)).symm
    rw [Fin.sum_univ_two] at h
    exact h
  have h00 : ⟪b 0, b 0⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
  have h11 : ⟪b 1, b 1⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
  have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have h10 : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hu_sq : x ^ 2 + y ^ 2 = 1 := by
    have hnorm : ‖(u : P)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have h1 : ‖(u : P)‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [← real_inner_self_eq_norm_sq, hu_repr] at h1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10] at h1
    linarith
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_eq_sin_eq_of_sq_add_sq_eq_one hu_sq
  refine ⟨θ, ?_⟩
  rw [hu_repr, greatCircleVec_def, hcos, hsin]

private lemma planeRotation_equiv_greatCircle {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] {φ : P ≃ₗᵢ[ℝ] P} {α : ℝ}
    (hφ : IsPlaneRotationByAngle φ α) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ P,
      φ (b 0) = Real.cos α • b 0 + Real.sin α • b 1 ∧
      φ (b 1) = (-Real.sin α) • b 0 + Real.cos α • b 1 ∧
      ∀ u : Metric.sphere (0 : P) 1, ∃ θ : ℝ, (u : P) = greatCircleVec (b 0) (b 1) θ := by
  obtain ⟨b, h0, h1⟩ := isPlaneRotationByAngle_iff.mp hφ
  exact ⟨b, h0, h1, basis_greatCircle_surj b⟩

private lemma circleFourierCoeff_conj_real (g : ℝ → ℝ) (m : ℤ) :
    starRingEnd ℂ (circleFourierCoeff (fun θ ↦ (g θ : ℂ)) m) =
      circleFourierCoeff (fun θ ↦ (g θ : ℂ)) (-m) := by
  rw [circleFourierCoeff_def, circleFourierCoeff_def, map_mul]
  have hpi_conj : starRingEnd ℂ ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by
    rw [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  rw [hpi_conj]
  congr 1
  have hconj : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (g θ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ ((g θ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_conj]
  rw [hconj]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  have hm_conj : (starRingEnd ℂ) (m : ℂ) = (m : ℂ) := map_intCast (starRingEnd ℂ) m
  rw [hm_conj]
  push_cast
  ring

private lemma fourier_first_harmonic_of_modes_aux {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) {q : ℕ} (hq : 3 ≤ q) (α : ℝ)
    (hα : α = 2 * Real.pi / q)
    (hmodes : ∀ m : ℤ, m ∉ allowedCircleModes q → circleFourierCoeff (fun θ ↦ (g θ : ℂ)) m = 0) :
    ∃ b c : ℝ, ∀ θ : ℝ, g (θ + α) + (b * Real.cos θ + c * Real.sin θ) = g θ := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by omega) hq
  let d : ℝ → ℝ := fun θ ↦ g θ - g (θ + α)
  have hd_cont : Continuous d := hg_cont.sub (hg_cont.comp (continuous_id.add continuous_const))
  have hd_per : Function.Periodic d (2 * Real.pi) := fun θ ↦ by
    simp only [d]
    have heq : θ + 2 * Real.pi + α = (θ + α) + 2 * Real.pi := by ring
    rw [hg_per θ, heq, hg_per (θ + α)]
  have hd_coeff (m : ℤ) :
      circleFourierCoeff (fun θ ↦ (d θ : ℂ)) m =
        (1 - Complex.exp (Complex.I * (m : ℂ) * (α : ℂ))) *
          circleFourierCoeff (fun θ ↦ (g θ : ℂ)) m := by
    let g_shift : ℝ → ℂ := fun θ ↦ (g (θ + α) : ℂ)
    let neg_g_shift : ℝ → ℂ := fun θ ↦ (-1 : ℂ) * g_shift θ
    have hd_fn : (fun θ : ℝ ↦ (d θ : ℂ)) =
        fun θ : ℝ ↦ (g θ : ℂ) + neg_g_shift θ := by
      funext θ; simp [d, g_shift, neg_g_shift]; ring
    have hgC_cont : Continuous (fun θ : ℝ ↦ (g θ : ℂ)) := Complex.continuous_ofReal.comp hg_cont
    have hg_shift_cont : Continuous g_shift :=
      Complex.continuous_ofReal.comp (hg_cont.comp (continuous_id.add continuous_const))
    have hneg_shift_cont : Continuous neg_g_shift := continuous_const.mul hg_shift_cont
    have hgC_per : Function.Periodic (fun θ : ℝ ↦ (g θ : ℂ)) (2 * Real.pi) := fun θ ↦ by
      simp [hg_per θ]
    have hadd := circleFourierCoeff_add hgC_cont hneg_shift_cont m
    rw [hd_fn, hadd]
    dsimp only [neg_g_shift]
    rw [circleFourierCoeff_const_mul]
    have hs : circleFourierCoeff g_shift m =
        Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * circleFourierCoeff (fun θ ↦ (g θ : ℂ)) m :=
      circleFourierCoeff_shift hgC_per α m
    rw [hs]
    ring
  have hd_vanish (m : ℤ) (hm1 : m ≠ 1) (hmneg1 : m ≠ -1) :
      circleFourierCoeff (fun θ ↦ (d θ : ℂ)) m = 0 := by
    rw [hd_coeff m]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hdiv : (q : ℤ) ∣ m
      · obtain ⟨k, rfl⟩ := hdiv
        have hexp : Complex.exp (Complex.I * (((q : ℤ) * k : ℤ) : ℂ) * (α : ℂ)) = 1 := by
          have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
          rw [hα, show Complex.I * (((q : ℤ) * k : ℤ) : ℂ) * ((2 * Real.pi / q : ℝ) : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hq0]]
          exact Complex.exp_int_mul_two_pi_mul_I k
        rw [hexp, sub_self, zero_mul]
      · have hnot : m ∉ allowedCircleModes q := by
          simp [allowedCircleModes_def, hm0, hm1, hmneg1, hdiv]
        rw [hmodes m hnot, mul_zero]
  let c₁ : ℂ := circleFourierCoeff (fun θ ↦ (d θ : ℂ)) 1
  let cneg1 : ℂ := circleFourierCoeff (fun θ ↦ (d θ : ℂ)) (-1)
  have hc_conj_d : starRingEnd ℂ c₁ = cneg1 := circleFourierCoeff_conj_real d 1
  let b : ℝ := 2 * c₁.re
  let c : ℝ := -2 * c₁.im
  have hb_real : (b : ℂ) = c₁ + cneg1 := by
    rw [← hc_conj_d]
    apply Complex.ext <;> simp [b, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  have hc_real : (c : ℂ) = Complex.I * (c₁ - cneg1) := by
    rw [← hc_conj_d]
    apply Complex.ext <;> simp [c, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  let err : ℝ → ℂ := fun θ ↦ (d θ : ℂ) - ((b * Real.cos θ + c * Real.sin θ : ℝ) : ℂ)
  have herr_cont : Continuous err :=
    (Complex.continuous_ofReal.comp hd_cont).sub (Complex.continuous_ofReal.comp (by fun_prop))
  have herr_per : Function.Periodic err (2 * Real.pi) := fun θ ↦ by
    simp only [err, hd_per θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have herr_coeff (m : ℤ) : circleFourierCoeff err m = 0 := by
    let g₁ : ℝ → ℂ := fun θ ↦ (d θ : ℂ)
    let g₂ : ℝ → ℂ := fun θ ↦ (-1 : ℂ) * ((b * Real.cos θ + c * Real.sin θ : ℝ) : ℂ)
    have herr_fn : err = fun θ : ℝ ↦ g₁ θ + g₂ θ := by
      funext θ; simp [err, g₁, g₂, sub_eq_add_neg]
    have hg₁_cont : Continuous g₁ := Complex.continuous_ofReal.comp hd_cont
    have hg₂_cont : Continuous g₂ :=
      continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))
    rw [herr_fn, circleFourierCoeff_add hg₁_cont hg₂_cont m]
    dsimp only [g₁, g₂]
    rw [circleFourierCoeff_const_mul]
    by_cases hm1 : m = 1
    · subst hm1
      have hharm : (fun θ : ℝ ↦ ((b * Real.cos θ + c * Real.sin θ : ℝ) : ℂ)) =
          fun θ : ℝ ↦ (b : ℂ) * (Real.cos ((1 : ℕ) * θ) : ℂ) +
            (c : ℂ) * (Real.sin ((1 : ℕ) * θ) : ℂ) := by
        funext θ; simp
      rw [hharm, circleFourierCoeff_add (by fun_prop) (by fun_prop), circleFourierCoeff_const_mul,
        circleFourierCoeff_const_mul, circleFourierCoeff_cos 1 1, circleFourierCoeff_sin 1 1]
      have hcos_it : ((if (1 : ℤ) = ↑(1 : ℕ) ∨ (1 : ℤ) = -↑(1 : ℕ) then
          if (1 : ℕ) = 0 then (1 : ℂ) else 1 / 2 else 0)) = (1 / 2 : ℂ) := by
        simp
      have hsin_it : (if (1 : ℤ) = ↑(1 : ℕ) then if (1 : ℕ) = 0 then (0 : ℂ) else -Complex.I / 2
          else if (1 : ℤ) = -↑(1 : ℕ) then if (1 : ℕ) = 0 then 0 else Complex.I / 2 else 0) =
          (-Complex.I / 2 : ℂ) := by
        norm_num
      rw [hcos_it, hsin_it, hb_real, hc_real]
      have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
      calc c₁ + (-1 : ℂ) * ((c₁ + cneg1) * (1 / 2) +
            Complex.I * (c₁ - cneg1) * (-Complex.I / 2))
          = ((c₁ - cneg1) / 2) * (Complex.I ^ 2 + 1) := by ring
        _ = 0 := by rw [hIsq]; ring
    · by_cases hmneg1 : m = -1
      · subst hmneg1
        have hharm : (fun θ : ℝ ↦ ((b * Real.cos θ + c * Real.sin θ : ℝ) : ℂ)) =
            fun θ : ℝ ↦ (b : ℂ) * (Real.cos ((1 : ℕ) * θ) : ℂ) +
              (c : ℂ) * (Real.sin ((1 : ℕ) * θ) : ℂ) := by
          funext θ; simp
        rw [hharm, circleFourierCoeff_add (by fun_prop) (by fun_prop), circleFourierCoeff_const_mul,
          circleFourierCoeff_const_mul, circleFourierCoeff_cos 1 (-1),
          circleFourierCoeff_sin 1 (-1)]
        have hcos_it : ((if (-1 : ℤ) = ↑(1 : ℕ) ∨ (-1 : ℤ) = -↑(1 : ℕ) then
            if (1 : ℕ) = 0 then (1 : ℂ) else 1 / 2 else 0)) = (1 / 2 : ℂ) := by
          simp
        have hsin_it : (if (-1 : ℤ) = ↑(1 : ℕ) then if (1 : ℕ) = 0 then (0 : ℂ) else -Complex.I / 2
            else if (-1 : ℤ) = -↑(1 : ℕ) then if (1 : ℕ) = 0 then 0 else Complex.I / 2 else 0) =
            (Complex.I / 2 : ℂ) := by
          norm_num
        rw [hcos_it, hsin_it, hb_real, hc_real]
        have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
        calc cneg1 + (-1 : ℂ) * ((c₁ + cneg1) * (1 / 2) +
              Complex.I * (c₁ - cneg1) * (Complex.I / 2))
            = -(((c₁ - cneg1) / 2) * (Complex.I ^ 2 + 1)) := by ring
          _ = 0 := by rw [hIsq]; ring
      · rw [hd_vanish m hm1 hmneg1, circleFourierCoeff_first_harmonic b c hm1 hmneg1]
        ring
  have herr_zero := eq_zero_of_forall_circleFourierCoeff_eq_zero herr_cont herr_per herr_coeff
  refine ⟨b, c, fun θ ↦ ?_⟩
  have hθ := congrArg Complex.re (herr_zero θ)
  simp only [err, Complex.sub_re, Complex.ofReal_re, Complex.zero_re, sub_eq_zero, d] at hθ
  linarith

/-- Two orthonormal unit vectors `e₁, e₂` in `E` span a `2`-dimensional real subspace. -/
theorem finrank_span_pair_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    Module.finrank ℝ (Submodule.span ℝ ({e₁, e₂} : Set E)) = 2 := by
  have h₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rwa [real_inner_comm]
  let P : Submodule ℝ E := Submodule.span ℝ ({e₁, e₂} : Set E)
  have he₁P : e₁ ∈ P := Submodule.subset_span (by simp)
  have he₂P : e₂ ∈ P := Submodule.subset_span (by simp)
  let v : Fin 2 → P := ![⟨e₁, he₁P⟩, ⟨e₂, he₂P⟩]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, Submodule.coe_inner, h₁, h₂, h₁₂, h₂₁]
  have hv_li : LinearIndependent ℝ v := hv_orth.linearIndependent
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : E) ∈ P := x.2
    refine Submodule.span_induction (p := fun y hy ↦ ⟨y, hy⟩ ∈ Submodule.span ℝ (Set.range v))
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with rfl | rfl
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.zero_mem _
    · intro y z _ _ hy' hz'; exact Submodule.add_mem _ hy' hz'
    · intro c y _ hy'; exact Submodule.smul_mem _ c hy'
  have hb : Module.Basis (Fin 2) ℝ P := Module.Basis.mk hv_li hsp.ge
  simpa using Module.finrank_eq_card_basis hb

/-- Single-plane Fourier mode vanishing for rotational symmetry up to linear terms: for a
continuous function $f \colon S(E) \to \mathbb{R}$, a subspace $P \le E$ containing an orthonormal
pair $(e_1, e_2)$, and $q \ge 3$, if $P$ admits a plane rotation $\varphi$ of angle $2\pi / q$ and
$a \in P$ satisfying $f(u) = f(\varphi u) + \langle a, u \rangle$ on $S(P)$, then every circle
Fourier coefficient of $f \circ \gamma_{e_1,e_2}$ outside `allowedCircleModes q` vanishes. -/
theorem circleFourierCoeff_eq_zero_of_planeRotation_add_inner_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) {P : Submodule ℝ E} {e₁ e₂ : E} (he₁P : e₁ ∈ P) (he₂P : e₂ ∈ P)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {q : ℕ} (hq : 3 ≤ q)
    {φ : P ≃ₗᵢ[ℝ] P} (hφ_rot : IsPlaneRotationByAngle φ (2 * Real.pi / q)) {a : P}
    (ha : ∀ u : Metric.sphere (0 : P) 1,
      f ⟨((u : P) : E), mem_sphere_zero_iff_norm.mpr (by
        change ‖(u : P)‖ = 1; exact mem_sphere_zero_iff_norm.mp u.2)⟩ =
      f ⟨((φ u : P) : E), mem_sphere_zero_iff_norm.mpr (by
        change ‖φ (u : P)‖ = 1
        rw [φ.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ + ⟪a, (u : P)⟫_ℝ)
    {m : ℤ} (hm : m ∉ allowedCircleModes q) :
    circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0 := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by omega) hq
  let α : ℝ := 2 * Real.pi / q
  obtain ⟨b, h0, h1, hu_gc⟩ := planeRotation_equiv_greatCircle hφ_rot
  let g : ℝ → ℝ := fun θ ↦ f ⟨(greatCircleVec (b 0) (b 1) θ : P),
    mem_sphere_zero_iff_norm.mpr (by
      change ‖greatCircleVec (b 0) (b 1) θ‖ = 1
      exact norm_greatCircleVec (b.orthonormal.norm_eq_one 0) (b.orthonormal.norm_eq_one 1)
        (b.orthonormal.inner_eq_zero (by decide)) θ)⟩
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, greatCircleVec_periodic (b 0) (b 1) θ]
  have hg_cont : Continuous g := hf.comp (Continuous.subtype_mk
    (continuous_subtype_val.comp (continuous_greatCircleVec (b 0) (b 1))) _)
  have hrot_eq (θ : ℝ) :
      g (θ + α) + (⟪a, b 0⟫_ℝ * Real.cos θ + ⟪a, b 1⟫_ℝ * Real.sin θ) = g θ := by
    let u : Metric.sphere (0 : P) 1 :=
      greatCirclePoint (b.orthonormal.norm_eq_one 0) (b.orthonormal.norm_eq_one 1)
        (b.orthonormal.inner_eq_zero (by decide)) θ
    have hu_eq := ha u
    have hu_val : (u : P) = greatCircleVec (b 0) (b 1) θ := coe_greatCirclePoint
      (b.orthonormal.norm_eq_one 0) (b.orthonormal.norm_eq_one 1)
      (b.orthonormal.inner_eq_zero (by decide)) θ
    have hφu : (φ u : P) = greatCircleVec (b 0) (b 1) (θ + α) := by
      rw [hu_val]
      exact planeRotation_on_greatCircle h0 h1 θ
    have hinner_u : ⟪a, (u : P)⟫_ℝ = ⟪a, b 0⟫_ℝ * Real.cos θ + ⟪a, b 1⟫_ℝ * Real.sin θ := by
      rw [hu_val, greatCircleVec_def, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      ring
    have h_lhs : f ⟨((φ u : P) : E), mem_sphere_zero_iff_norm.mpr (by
        change ‖φ (u : P)‖ = 1
        rw [φ.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ = g (θ + α) := by
      dsimp only [g]
      exact congrArg f (Subtype.ext (congrArg (Subtype.val : P → E) hφu))
    have h_rhs : f ⟨((u : P) : E), mem_sphere_zero_iff_norm.mpr (by
        change ‖(u : P)‖ = 1; exact mem_sphere_zero_iff_norm.mp u.2)⟩ = g θ := by
      dsimp only [g]
      exact congrArg f (Subtype.ext (congrArg (Subtype.val : P → E) hu_val))
    rw [h_lhs, h_rhs, hinner_u] at hu_eq
    exact hu_eq.symm
  have hg_coeff_zero (k : ℤ) (hk : k ∉ allowedCircleModes q) :
      circleFourierCoeff (fun θ ↦ (g θ : ℂ)) k = 0 := by
    have hk_cond : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 ∧ ¬ ((q : ℤ) ∣ k) := by
      simpa [allowedCircleModes_def] using hk
    let g_shift : ℝ → ℂ := fun θ ↦ (g (θ + α) : ℂ)
    let g_harm : ℝ → ℂ :=
      fun θ ↦ ((⟪a, b 0⟫_ℝ * Real.cos θ + ⟪a, b 1⟫_ℝ * Real.sin θ : ℝ) : ℂ)
    have hdiff_coeff :
        circleFourierCoeff g_shift k + circleFourierCoeff g_harm k =
          circleFourierCoeff (fun θ ↦ (g θ : ℂ)) k := by
      have hsum : (fun θ ↦ (g θ : ℂ)) = fun θ ↦ g_shift θ + g_harm θ := by
        funext θ
        dsimp only [g_shift, g_harm]
        exact_mod_cast (hrot_eq θ).symm
      conv_rhs => rw [hsum]
      have hg_shift_cont : Continuous g_shift :=
        Complex.continuous_ofReal.comp (hg_cont.comp (continuous_id.add continuous_const))
      have hg_harm_cont : Continuous g_harm := Complex.continuous_ofReal.comp (by fun_prop)
      exact (circleFourierCoeff_add hg_shift_cont hg_harm_cont k).symm
    have hg_shift_eq : circleFourierCoeff g_shift k =
        Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) *
          circleFourierCoeff (fun θ ↦ (g θ : ℂ)) k := by
      have hs := circleFourierCoeff_shift (g := fun θ : ℝ ↦ (g θ : ℂ))
        (fun θ ↦ by simp only; rw [hg_per θ]) α k
      simpa [g_shift] using hs
    have hg_harm_zero : circleFourierCoeff g_harm k = 0 :=
      circleFourierCoeff_first_harmonic ⟪a, b 0⟫_ℝ ⟪a, b 1⟫_ℝ hk_cond.2.1 hk_cond.2.2.1
    rw [hg_shift_eq, hg_harm_zero, add_zero] at hdiff_coeff
    have hmul_zero : (1 - Complex.exp (Complex.I * (k : ℂ) * (α : ℂ))) *
        circleFourierCoeff (fun θ ↦ (g θ : ℂ)) k = 0 := by
      linear_combination -hdiff_coeff
    exact (mul_eq_zero.mp hmul_zero).resolve_left
      (one_sub_exp_two_pi_div_ne_zero hq_pos hk_cond.2.2.2)
  have he₁_sph : (⟨e₁, he₁P⟩ : P) ∈ Metric.sphere (0 : P) 1 :=
    mem_sphere_zero_iff_norm.mpr (by simpa using h₁)
  obtain ⟨θ₁, hθ₁⟩ := hu_gc ⟨⟨e₁, he₁P⟩, he₁_sph⟩
  have hw₁ : (⟨e₁, he₁P⟩ : P) = greatCircleVec (b 0) (b 1) θ₁ := hθ₁
  let c₀ : ℝ := ⟪b 0, (⟨e₂, he₂P⟩ : P)⟫_ℝ
  let c₁ : ℝ := ⟪b 1, (⟨e₂, he₂P⟩ : P)⟫_ℝ
  have he₂_repr : (⟨e₂, he₂P⟩ : P) = c₀ • b 0 + c₁ • b 1 := by
    have h := (b.sum_repr' (⟨e₂, he₂P⟩ : P)).symm
    rw [Fin.sum_univ_two] at h
    exact h
  have h00 : ⟪b 0, b 0⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
  have h11 : ⟪b 1, b 1⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
  have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have h10 : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hperp : Real.cos θ₁ * c₀ + Real.sin θ₁ * c₁ = 0 := by
    have h12 : ⟪(⟨e₁, he₁P⟩ : P), (⟨e₂, he₂P⟩ : P)⟫_ℝ = 0 := by
      simpa [Submodule.coe_inner] using h₁₂
    rw [hw₁, he₂_repr, greatCircleVec_def, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right] at h12
    simp only [real_inner_smul_left, real_inner_smul_right, h00, h01, h10, h11] at h12
    linarith
  have hc_sq : c₀ ^ 2 + c₁ ^ 2 = 1 := by
    have hnorm : ‖(⟨e₂, he₂P⟩ : P)‖ ^ 2 = 1 := by
      rw [show ‖(⟨e₂, he₂P⟩ : P)‖ = 1 by simpa using h₂, one_pow]
    rw [← real_inner_self_eq_norm_sq, he₂_repr, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right] at hnorm
    simp only [real_inner_smul_left, real_inner_smul_right, h00, h01, h10, h11] at hnorm
    linarith
  have hc_sign : (c₀ = -Real.sin θ₁ ∧ c₁ = Real.cos θ₁) ∨
      (c₀ = Real.sin θ₁ ∧ c₁ = -Real.cos θ₁) := by
    have htrig := Real.cos_sq_add_sin_sq θ₁
    have hdet1 : (Real.cos θ₁ * c₁ - Real.sin θ₁ * c₀) ^ 2 = 1 := by
      nlinarith [htrig, hc_sq, hperp]
    have hsq_c0 : c₀ - (-Real.sin θ₁) * (Real.cos θ₁ * c₁ - Real.sin θ₁ * c₀) = 0 := by
      nlinarith [htrig, hperp]
    have hsq_c1 : c₁ - Real.cos θ₁ * (Real.cos θ₁ * c₁ - Real.sin θ₁ * c₀) = 0 := by
      nlinarith [htrig, hperp]
    rcases sq_eq_one_iff.mp hdet1 with hpos | hneg
    · left
      rw [hpos, mul_one, sub_eq_zero] at hsq_c0 hsq_c1
      exact ⟨hsq_c0, hsq_c1⟩
    · right
      rw [hneg, sub_eq_zero] at hsq_c0 hsq_c1
      exact ⟨by linarith, by linarith⟩
  rcases hc_sign with ⟨hc₀, hc₁⟩ | ⟨hc₀, hc₁⟩
  · have hfg : (fun θ : ℝ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) =
        fun θ : ℝ ↦ (g (θ + θ₁) : ℂ) := by
      funext θ
      congr 2
      apply Subtype.ext
      have hcoe1 : (⟨e₁, he₁P⟩ : P) = Real.cos θ₁ • b 0 + Real.sin θ₁ • b 1 := by
        simpa [greatCircleVec_def] using hw₁
      have hcoe2 : (⟨e₂, he₂P⟩ : P) = (-Real.sin θ₁) • b 0 + Real.cos θ₁ • b 1 := by
        rw [he₂_repr, hc₀, hc₁]
      have hp_eq : greatCircleVec (⟨e₁, he₁P⟩ : P) (⟨e₂, he₂P⟩ : P) θ =
          greatCircleVec (b 0) (b 1) (θ + θ₁) := by
        rw [greatCircleVec_def, hcoe1, hcoe2, greatCircleVec_def, Real.cos_add, Real.sin_add]
        module
      simpa [greatCirclePoint_def, greatCircleVec_def] using congrArg Subtype.val hp_eq
    let g_c : ℝ → ℂ := fun θ ↦ (g θ : ℂ)
    have hshift_eq : circleFourierCoeff (fun θ ↦ g_c (θ + θ₁)) m =
        Complex.exp (Complex.I * (m : ℂ) * (θ₁ : ℂ)) * circleFourierCoeff g_c m :=
      circleFourierCoeff_shift (fun θ ↦ by simp [g_c, hg_per θ]) θ₁ m
    rw [hfg]
    change circleFourierCoeff (fun θ ↦ g_c (θ + θ₁)) m = 0
    rw [hshift_eq, hg_coeff_zero m hm, mul_zero]
  · have hfg : (fun θ : ℝ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) =
        fun θ : ℝ ↦ (g (θ₁ - θ) : ℂ) := by
      funext θ
      congr 2
      apply Subtype.ext
      have hcoe1 : (⟨e₁, he₁P⟩ : P) = Real.cos θ₁ • b 0 + Real.sin θ₁ • b 1 := by
        simpa [greatCircleVec_def] using hw₁
      have hcoe2 : (⟨e₂, he₂P⟩ : P) = Real.sin θ₁ • b 0 + (-Real.cos θ₁) • b 1 := by
        rw [he₂_repr, hc₀, hc₁]
      have hp_eq : greatCircleVec (⟨e₁, he₁P⟩ : P) (⟨e₂, he₂P⟩ : P) θ =
          greatCircleVec (b 0) (b 1) (θ₁ - θ) := by
        rw [greatCircleVec_def, hcoe1, hcoe2, greatCircleVec_def, Real.cos_sub, Real.sin_sub]
        module
      simpa [greatCirclePoint_def, greatCircleVec_def] using congrArg Subtype.val hp_eq
    have hm_neg : -m ∉ allowedCircleModes q := by
      simp only [mem_allowedCircleModes_iff] at hm ⊢
      intro hmem
      apply hm
      rcases hmem with h0 | h1 | hn1 | hdiv
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr (dvd_neg.mp hdiv)))
    let g_sh : ℝ → ℂ := fun t ↦ (g (t + θ₁) : ℂ)
    have hfg_neg : (fun θ : ℝ ↦ (g (θ₁ - θ) : ℂ)) = fun θ : ℝ ↦ g_sh (-θ) := by
      funext θ; simp [g_sh, sub_eq_add_neg, add_comm]
    have hneg_eq : circleFourierCoeff (fun θ ↦ g_sh (-θ)) m = circleFourierCoeff g_sh (-m) :=
      circleFourierCoeff_neg_arg (fun t ↦ by
        simp only [g_sh]
        rw [show t + 2 * Real.pi + θ₁ = (t + θ₁) + 2 * Real.pi by ring, hg_per]) m
    have hsh_eq : circleFourierCoeff g_sh (-m) =
        Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (θ₁ : ℂ)) *
          circleFourierCoeff (fun θ ↦ (g θ : ℂ)) (-m) := by
      have hs := circleFourierCoeff_shift (g := fun θ : ℝ ↦ (g θ : ℂ))
        (fun θ ↦ by simp only; rw [hg_per θ]) θ₁ (-m)
      simpa [g_sh] using hs
    rw [hfg, hfg_neg, hneg_eq, hsh_eq, hg_coeff_zero (-m) hm_neg, mul_zero]

/-- Single-plane Fourier characterization of $q$-fold rotational symmetry up to linear terms: for a
continuous function $f \colon S(E) \to \mathbb{R}$, a `2`-dimensional subspace $P \le E$, and
$q \ge 3$, $P$ admits a plane rotation $\varphi$ of angle $2\pi / q$ and a vector $a \in P$
satisfying $f(u) = f(\varphi u) + \langle a, u \rangle$ for all $u \in S(P)$ if and only if for
every orthonormal pair $(e_1, e_2)$ in $P$ and every $m \notin \mathrm{allowedCircleModes}\,q$,
$\widehat{f \circ \gamma_{e_1,e_2}}(m) = 0$. -/
theorem planeRotation_add_inner_eq_iff_circleFourierCoeff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) {P : Submodule ℝ E} (hP_dim : Module.finrank ℝ P = 2) {q : ℕ}
    (hq : 3 ≤ q) :
    (∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
      ∃ a : P, ∀ u : Metric.sphere (0 : P) 1,
        f ⟨((u : P) : E), mem_sphere_zero_iff_norm.mpr (by
          change ‖(u : P)‖ = 1; exact mem_sphere_zero_iff_norm.mp u.2)⟩ =
        f ⟨((φ u : P) : E), mem_sphere_zero_iff_norm.mpr (by
          change ‖φ (u : P)‖ = 1
          rw [φ.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ + ⟪a, (u : P)⟫_ℝ) ↔
    (∀ (e₁ e₂ : E), e₁ ∈ P → e₂ ∈ P → ∀ (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
      (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {m : ℤ}, m ∉ allowedCircleModes q →
        circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0) := by
  let α : ℝ := 2 * Real.pi / q
  constructor
  · rintro ⟨φ, hφ_rot, a, ha⟩ e₁ e₂ he₁ he₂ h₁ h₂ h₁₂ m hm
    exact circleFourierCoeff_eq_zero_of_planeRotation_add_inner_eq
      hf he₁ he₂ h₁ h₂ h₁₂ hq hφ_rot ha hm
  · intro hmodes
    obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂⟩ := exists_orthonormal_pair_of_finrank_eq_two hP_dim
    obtain ⟨b, hb0, hb1⟩ := exists_orthonormalBasis_plane_of_pair hP_dim hu₁ hu₂ hu₁₂
    obtain ⟨φ, hφ0, hφ1⟩ := planeRotation_matrix_on_basis hP_dim (b := b) α
    have hφ_rot : IsPlaneRotationByAngle φ α := isPlaneRotationByAngle_iff.mpr ⟨b, hφ0, hφ1⟩
    have hb0_coe : ‖(b 0 : E)‖ = 1 := by simpa [hb0] using hu₁
    have hb1_coe : ‖(b 1 : E)‖ = 1 := by simpa [hb1] using hu₂
    have hb01_coe : ⟪(b 0 : E), (b 1 : E)⟫_ℝ = 0 := by
      simpa [hb0, hb1] using hu₁₂
    let g : ℝ → ℝ := fun θ ↦ f (greatCirclePoint hb0_coe hb1_coe hb01_coe θ)
    have hg_cont : Continuous g := hf.comp (continuous_greatCirclePoint hb0_coe hb1_coe hb01_coe)
    have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
      simp only [g, greatCirclePoint_periodic hb0_coe hb1_coe hb01_coe θ]
    obtain ⟨c₀, c₁, hc_eq⟩ := fourier_first_harmonic_of_modes_aux hg_cont hg_per hq α rfl
      fun m hm ↦ hmodes (b 0 : E) (b 1 : E) (b 0).2 (b 1).2 hb0_coe hb1_coe hb01_coe hm
    refine ⟨φ, hφ_rot, c₀ • b 0 + c₁ • b 1, fun u ↦ ?_⟩
    obtain ⟨θ, hθ⟩ := basis_greatCircle_surj b u
    have hφu : (φ u : P) = greatCircleVec (b 0) (b 1) (θ + α) := by
      rw [hθ]
      exact planeRotation_on_greatCircle hφ0 hφ1 θ
    have hinner_u : ⟪c₀ • b 0 + c₁ • b 1, (u : P)⟫_ℝ = c₀ * Real.cos θ + c₁ * Real.sin θ := by
      have h00 : ⟪b 0, b 0⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
      have h11 : ⟪b 1, b 1⟫_ℝ = 1 := by simp [b.orthonormal.norm_eq_one]
      have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
      have h10 : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
      rw [hθ, greatCircleVec_def, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right]
      simp only [real_inner_smul_left, real_inner_smul_right, h00, h01, h10, h11]
      ring
    have hlhs_eq : f ⟨((φ u : P) : E), mem_sphere_zero_iff_norm.mpr (by
        change ‖φ (u : P)‖ = 1
        rw [φ.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ = g (θ + α) := by
      dsimp only [g]
      refine congrArg f (Subtype.ext ?_)
      rw [coe_greatCirclePoint]
      have hsub : ((φ u : P) : E) = ((greatCircleVec (b 0) (b 1) (θ + α) : P) : E) :=
        congrArg (Subtype.val : P → E) hφu
      have hvec : ((greatCircleVec (b 0) (b 1) (θ + α) : P) : E) =
          greatCircleVec (b 0 : E) (b 1 : E) (θ + α) := by simp [greatCircleVec_def]
      exact hsub.trans hvec
    have hrhs_eq : f ⟨((u : P) : E), mem_sphere_zero_iff_norm.mpr (by
        change ‖(u : P)‖ = 1; exact mem_sphere_zero_iff_norm.mp u.2)⟩ = g θ := by
      dsimp only [g]
      refine congrArg f (Subtype.ext ?_)
      rw [coe_greatCirclePoint]
      have hsub : ((u : P) : E) = ((greatCircleVec (b 0) (b 1) θ : P) : E) :=
        congrArg (Subtype.val : P → E) hθ
      have hvec : ((greatCircleVec (b 0) (b 1) θ : P) : E) =
          greatCircleVec (b 0 : E) (b 1 : E) θ := by simp [greatCircleVec_def]
      exact hsub.trans hvec
    rw [hlhs_eq, hrhs_eq, hinner_u]
    exact (hc_eq θ).symm

/-- Global Fourier characterization of planar $q$-fold rotational symmetry up to linear terms: for
a continuous function $f \colon S(E) \to \mathbb{R}$ and $q \ge 3$, every `2`-dimensional subspace
$P \le E$ admits a plane rotation $\varphi$ of angle $2\pi / q$ and a vector $a \in P$ satisfying
$f(u) = f(\varphi u) + \langle a, u \rangle$ for all $u \in S(P)$ if and only if for every
orthonormal pair $(e_1, e_2)$ in $E$ and every $m \notin \{0, \pm 1\} \cup q\mathbb{Z}$, the circle
Fourier coefficient $\widehat{f \circ \gamma_{e_1,e_2}}(m)$ vanishes. -/
theorem exists_planeRotation_add_inner_eq_iff_circleFourierCoeff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) {q : ℕ} (hq : 3 ≤ q) :
    (∀ P : Submodule ℝ E, Module.finrank ℝ P = 2 →
      ∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ a : P, ∀ u : Metric.sphere (0 : P) 1,
          f ⟨((u : P) : E), mem_sphere_zero_iff_norm.mpr (by
            change ‖(u : P)‖ = 1; exact mem_sphere_zero_iff_norm.mp u.2)⟩ =
          f ⟨((φ u : P) : E), mem_sphere_zero_iff_norm.mpr (by
            change ‖φ (u : P)‖ = 1
            rw [φ.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ + ⟪a, (u : P)⟫_ℝ) ↔
    (∀ (e₁ e₂ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
      {m : ℤ}, m ∉ allowedCircleModes q →
        circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0) := by
  constructor
  · intro hP e₁ e₂ h₁ h₂ h₁₂ m hm
    obtain ⟨φ, hφ_rot, a, ha⟩ := hP (Submodule.span ℝ ({e₁, e₂} : Set E))
      (finrank_span_pair_of_orthonormal h₁ h₂ h₁₂)
    exact circleFourierCoeff_eq_zero_of_planeRotation_add_inner_eq hf
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      h₁ h₂ h₁₂ hq hφ_rot ha hm
  · intro hmodes P hP_dim
    exact (planeRotation_add_inner_eq_iff_circleFourierCoeff hf hP_dim hq).mpr
      fun e₁ e₂ _ _ h₁ h₂ h₁₂ _ hm ↦ hmodes e₁ e₂ h₁ h₂ h₁₂ hm

private lemma continuous_innerSupportFun_sphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ConvexBody E) :
    Continuous (fun u : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun (u : E)) := by
  have hfun : (fun u : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun (u : E)) =
      fun u : Metric.sphere (0 : E) 1 ↦
        K.supportFun (InnerProductSpace.toDual ℝ E (u : E)) := by
    funext u
    exact K.innerSupportFun_eq_supportFun_toDual (u : E)
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
      K.supportFun :=
    LipschitzWith.of_dist_le_mul fun ϕ ψ ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact K.abs_supportFun_sub_le ϕ ψ
  rw [hfun]
  exact hlip.continuous.comp
    ((InnerProductSpace.toDual ℝ E).continuous.comp continuous_subtype_val)

private lemma vadd_image_orthogonalProj_eq_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ConvexBody E) (P : Submodule ℝ E) (φ : P ≃ₗᵢ[ℝ] P) (a : P) :
    (a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) ↔
      ∀ u : Metric.sphere (0 : P) 1,
        K.innerSupportFun ((u : P) : E) =
          K.innerSupportFun ((φ.symm u : P) : E) + ⟪a, (u : P)⟫_ℝ := by
  have hbody_eq : a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P) ↔
      (a +ᵥ (orthogonalProj P K).map φ.toContinuousLinearMap : ConvexBody P) =
        orthogonalProj P K := by
    constructor
    · intro h
      exact ConvexBody.ext (by simpa [ConvexBody.coe_vadd, ConvexBody.coe_map] using h)
    · intro h
      simpa [ConvexBody.coe_vadd, ConvexBody.coe_map] using congrArg SetLike.coe h
  have heq_iff (A B : ConvexBody P) : A = B ↔ A.innerSupportFun = B.innerSupportFun := by
    rw [ConvexBody.eq_iff_supportFun_eq]
    constructor
    · intro h
      funext w
      rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
        ConvexBody.innerSupportFun_eq_supportFun_toDual, h]
    · intro h
      funext ϕ
      have hw := congrFun h ((InnerProductSpace.toDual ℝ P).symm ϕ)
      simpa [ConvexBody.innerSupportFun_eq_supportFun_toDual] using hw
  rw [hbody_eq, heq_iff]
  have hmap_inner (w : P) :
      ((orthogonalProj P K).map φ.toContinuousLinearMap).innerSupportFun w =
        (orthogonalProj P K).innerSupportFun (φ.symm w) := by
    rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def]
    congr 1
    ext r
    simp only [ConvexBody.coe_map, Set.mem_image]
    have hinner_eq (y : P) : ⟪φ y, w⟫_ℝ = ⟪y, φ.symm w⟫_ℝ := by
      calc ⟪φ y, w⟫_ℝ = ⟪φ y, φ (φ.symm w)⟫_ℝ := by rw [φ.apply_symm_apply]
        _ = ⟪y, φ.symm w⟫_ℝ := φ.inner_map_map y (φ.symm w)
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hr⟩
      refine ⟨y, hy, ?_⟩
      change ⟪φ y, w⟫_ℝ = r at hr
      rwa [hinner_eq y] at hr
    · rintro ⟨y, hy, hr⟩
      refine ⟨φ y, ⟨y, hy, rfl⟩, ?_⟩
      change ⟪φ y, w⟫_ℝ = r
      rwa [hinner_eq y]
  constructor
  · intro hsup u
    have hu := congrFun hsup (u : P)
    rw [ConvexBody.innerSupportFun_vadd, hmap_inner (u : P),
      innerSupportFun_orthogonalProj P K (φ.symm (u : P)),
      innerSupportFun_orthogonalProj P K (u : P)] at hu
    simpa [add_comm] using hu.symm
  · intro hsphere
    funext w
    rw [ConvexBody.innerSupportFun_vadd, hmap_inner w]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let r : ℝ := ‖w‖
      have hr_pos : 0 < r := hnorm_pos
      let u : Metric.sphere (0 : P) 1 := ⟨r⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        exact inv_mul_cancel₀ hr_pos.ne')⟩
      have hw_eq : w = r • (u : P) := by
        change w = r • (r⁻¹ • w)
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      have hu_eq := hsphere u
      have hproj1 : (orthogonalProj P K).innerSupportFun (φ.symm w) =
          r * K.innerSupportFun ((φ.symm u : P) : E) := by
        conv_lhs => rw [hw_eq]
        rw [_root_.map_smul, ConvexBody.innerSupportFun_smul_of_nonneg _ _ hr_pos.le,
          innerSupportFun_orthogonalProj P K (φ.symm (u : P))]
      have hproj2 : (orthogonalProj P K).innerSupportFun w =
          r * K.innerSupportFun ((u : P) : E) := by
        conv_lhs => rw [hw_eq]
        rw [ConvexBody.innerSupportFun_smul_of_nonneg _ _ hr_pos.le,
          innerSupportFun_orthogonalProj P K (u : P)]
      have hlin_a : ⟪a, w⟫_ℝ = r * ⟪a, (u : P)⟫_ℝ := by
        conv_lhs => rw [hw_eq]
        rw [inner_smul_right]
      rw [hproj1, hproj2, hlin_a]
      nlinarith [hu_eq]

/-- Single-plane Fourier mode vanishing for convex-body rotational projection symmetry (`q ≥ 3`):
if $P \le E$ contains an orthonormal pair $(e_1, e_2)$ and admits a plane rotation $\varphi$ of
angle $2\pi / q$ and a translation $a \in P$ with $a + \varphi(K \mid P) = K \mid P$, then every
circle Fourier coefficient of $\theta \mapsto h_K(\cos\theta\,e_1 + \sin\theta\,e_2)$ outside
`allowedCircleModes q` vanishes. -/
theorem circleFourierCoeff_innerSupportFun_eq_zero_of_planeRotation_vadd_orthogonalProj_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ConvexBody E) {P : Submodule ℝ E} {e₁ e₂ : E} (he₁ : e₁ ∈ P) (he₂ : e₂ ∈ P)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {q : ℕ} (hq : 3 ≤ q)
    {φ : P ≃ₗᵢ[ℝ] P} (hφ : IsPlaneRotationByAngle φ (2 * Real.pi / q)) {a : P}
    (ha : a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P))
    {m : ℤ} (hm : m ∉ allowedCircleModes q) :
    circleFourierCoeff (fun θ ↦ (K.innerSupportFun (greatCircleVec e₁ e₂ θ) : ℂ)) m = 0 := by
  have ha' := (vadd_image_orthogonalProj_eq_iff K P φ a).mp ha
  have hzero := circleFourierCoeff_eq_zero_of_planeRotation_add_inner_eq
    (continuous_innerSupportFun_sphere K) he₁ he₂ h₁ h₂ h₁₂ hq hφ.symm ha' hm
  simpa only [coe_greatCirclePoint] using hzero

/-- Single-plane convex-body rotational projection symmetry equivalence (`q ≥ 3`): for a convex
body `K : ConvexBody E`, a `2`-dimensional subspace $P \le E$, and `q ≥ 3`, $P$ admits a plane
rotation $\varphi$ of angle $2\pi / q$ and a translation $a \in P$ satisfying
$a + \varphi(K \mid P) = K \mid P$ if and only if for every orthonormal pair $(e_1, e_2)$ in $P$,
every circle Fourier coefficient of $\theta \mapsto h_K(\cos\theta\,e_1 + \sin\theta\,e_2)$
outside `allowedCircleModes q` vanishes. -/
theorem planeRotation_vadd_orthogonalProj_eq_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ConvexBody E) {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) {q : ℕ}
    (hq : 3 ≤ q) :
    (∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
      ∃ a : P, a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) ↔
    (∀ (e₁ e₂ : E), e₁ ∈ P → e₂ ∈ P → ‖e₁‖ = 1 → ‖e₂‖ = 1 → ⟪e₁, e₂⟫_ℝ = 0 →
      ∀ {m : ℤ}, m ∉ allowedCircleModes q →
        circleFourierCoeff (fun θ ↦ (K.innerSupportFun (greatCircleVec e₁ e₂ θ) : ℂ)) m = 0) := by
  have hiff := planeRotation_add_inner_eq_iff_circleFourierCoeff
    (continuous_innerSupportFun_sphere K) hP hq
  have hsymm_iff :
      (∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ a : P, a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) ↔
      (∃ ψ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle ψ (2 * Real.pi / q) ∧
        ∃ a : P, ∀ u : Metric.sphere (0 : P) 1,
          K.innerSupportFun ((u : P) : E) =
            K.innerSupportFun ((ψ u : P) : E) + ⟪a, (u : P)⟫_ℝ) := by
    constructor
    · rintro ⟨φ, hφ_rot, a, ha⟩
      exact ⟨φ.symm, hφ_rot.symm, a, (vadd_image_orthogonalProj_eq_iff K P φ a).mp ha⟩
    · rintro ⟨ψ, hψ_rot, a, ha⟩
      refine ⟨ψ.symm, hψ_rot.symm, a,
        (vadd_image_orthogonalProj_eq_iff K P ψ.symm a).mpr (by simpa using ha)⟩
  rw [hsymm_iff, hiff]
  simp only [coe_greatCirclePoint]

/-- Global convex-body planar rotational symmetry equivalence (`q ≥ 3`): for a convex body
`K : ConvexBody E` and `q ≥ 3`, every `2`-dimensional subspace $P \le E$ admits a rotation
$\varphi$ of angle $2\pi/q$ and a translation $a \in P$ with $a + \varphi(K \mid P) = K \mid P$
if and only if every great-circle restriction of $h_K$ has vanishing circle Fourier coefficients
outside `allowedCircleModes q`. -/
theorem exists_planeRotation_vadd_orthogonalProj_eq_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ConvexBody E) {q : ℕ} (hq : 3 ≤ q) :
    (∀ P : Submodule ℝ E, Module.finrank ℝ P = 2 →
      ∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ a : P, a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) ↔
    (∀ (e₁ e₂ : E), ‖e₁‖ = 1 → ‖e₂‖ = 1 → ⟪e₁, e₂⟫_ℝ = 0 →
      ∀ {m : ℤ}, m ∉ allowedCircleModes q →
        circleFourierCoeff
          (fun θ ↦ (K.innerSupportFun (greatCircleVec e₁ e₂ θ) : ℂ)) m = 0) := by
  constructor
  · intro hP e₁ e₂ h₁ h₂ h₁₂ m hm
    obtain ⟨φ, hφ_rot, a, ha⟩ := hP (Submodule.span ℝ ({e₁, e₂} : Set E))
      (finrank_span_pair_of_orthonormal h₁ h₂ h₁₂)
    exact circleFourierCoeff_innerSupportFun_eq_zero_of_planeRotation_vadd_orthogonalProj_eq K
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      h₁ h₂ h₁₂ hq hφ_rot ha hm
  · intro hmodes P hP_dim
    exact (planeRotation_vadd_orthogonalProj_eq_iff K hP_dim hq).mpr
      fun e₁ e₂ _ _ h₁ h₂ h₁₂ _ hm ↦ hmodes e₁ e₂ h₁ h₂ h₁₂ hm

end RotationalSymmetryModes

end Papers.arxiv_2609_27192

end
