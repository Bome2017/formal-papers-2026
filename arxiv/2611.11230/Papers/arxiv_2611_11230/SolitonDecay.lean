module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitra C. Antonopoulou, Andreas
   Chatziafratis, Spyridon Kamvissis, "An elementary observation on the Robin problem for NLS",
   arXiv:2611.11230 (v1), https://arxiv.org/abs/2611.11230. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2611_11230/README.md.
-/

public import Papers.arxiv_2611_11230.SolitonFullLine

import Mathlib.Analysis.Complex.Order

/-!
# Spatial Exponential Decay of Reflectionless $N$-Breathers

Proves explicit exponential decay bounds and limits as $x \to \infty$ for `nSoliton` and its
spatial derivative $\partial_x U(x, t)$.
-/

namespace Matrix
export PaperLib.Matrix (cauchy cauchy_apply)
end Matrix

public section
noncomputable section

open Filter Matrix Set
open scoped ComplexOrder Topology

namespace Papers.arxiv_2611_11230

/-! ### Part 2: Spatial exponential decay of the $N$-breather and its $x$-derivative -/

private lemma cauchy_re_bounds {N : ℕ} {η : Fin N → ℝ} (hN : N ≠ 0)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) :
    ∃ lamMin lamMax : ℝ, 0 < lamMin ∧ 0 < lamMax ∧
      (∀ v : Fin N → ℂ, lamMin * (∑ j : Fin N, ‖v j‖ ^ 2) ≤
        (star v ⬝ᵥ ((Matrix.cauchy η η).map Complex.ofReal *ᵥ v)).re) ∧
      (∀ v : Fin N → ℂ,
        (star v ⬝ᵥ ((Matrix.cauchy η η).map Complex.ofReal *ᵥ v)).re ≤
          lamMax * (∑ j : Fin N, ‖v j‖ ^ 2)) := by
  let K : Matrix (Fin N) (Fin N) ℂ := (Matrix.cauchy η η).map Complex.ofReal
  let q : (Fin N → ℂ) → ℝ := fun v ↦ (star v ⬝ᵥ (K *ᵥ v)).re
  let S : Set (Fin N → ℂ) := {v | ∑ j : Fin N, ‖v j‖ ^ 2 = 1}
  have hS_closed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hS_sub : S ⊆ Metric.closedBall 0 1 := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hj : ‖v j‖ ^ 2 ≤ 1 := by
      rw [← hv]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ j)
    nlinarith [norm_nonneg (v j)]
  have hS_comp : IsCompact S := (isCompact_closedBall (0 : Fin N → ℂ) 1).of_isClosed_subset
    hS_closed hS_sub
  let j₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  have hS_ne : S.Nonempty := ⟨Pi.single (M := fun _ ↦ ℂ) j₀ 1, by
    change ∑ j : Fin N, ‖Pi.single (M := fun _ ↦ ℂ) j₀ (1 : ℂ) j‖ ^ 2 = 1
    simp [Pi.single_apply, apply_ite]⟩
  have hq_cont : Continuous q := by dsimp [q, dotProduct, Matrix.mulVec]; fun_prop
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hs0 : ∑ j : Fin N, ‖(0 : Fin N → ℂ) j‖ ^ 2 = 0 := by simp
    have h1 : (1 : ℝ) = 0 := by simpa [h0, hs0] using hv₀S.symm
    norm_num at h1
  let lamMax : ℝ := 1 + ∑ j : Fin N, ∑ k : Fin N, (η j + η k)⁻¹
  have hlamMax_pos : 0 < lamMax := by
    have hsum : 0 ≤ ∑ j : Fin N, ∑ k : Fin N, (η j + η k)⁻¹ :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
        inv_nonneg.mpr (add_pos (hη_pos j) (hη_pos k)).le
    linarith
  refine ⟨q v₀, lamMax, (Complex.lt_def.mp ((complexCauchy_posDef hη_inj
    hη_pos).dotProduct_mulVec_pos hv₀_ne)).1, hlamMax_pos, fun v ↦ ?_, fun v ↦ ?_⟩
  · by_cases hv : v = 0
    · simp [hv, q]
    · set Ssq : ℝ := ∑ j : Fin N, ‖v j‖ ^ 2
      have hSsq_pos : 0 < Ssq := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
        exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj))
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ j))
      let u : Fin N → ℂ := (((Real.sqrt Ssq)⁻¹ : ℝ) : ℂ) • v
      have huS : u ∈ S := by
        change ∑ j : Fin N, ‖(((Real.sqrt Ssq)⁻¹ : ℝ) : ℂ) * v j‖ ^ 2 = 1
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt hSsq_pos.le]; exact inv_mul_cancel₀ hSsq_pos.ne'
      have hmin : q v₀ ≤ q u := hv₀_min huS
      have hscale : q u = (Real.sqrt Ssq)⁻¹ ^ 2 * q v := by
        have hdot : star u ⬝ᵥ (K *ᵥ u) =
            (((Real.sqrt Ssq)⁻¹ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (K *ᵥ v)) := by
          simp only [u, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
            Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; push_cast; ring
        simp only [q, hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
      rw [hscale, inv_pow, Real.sq_sqrt hSsq_pos.le] at hmin
      simpa [q, K, mul_comm] using (le_inv_mul_iff₀ hSsq_pos).mp hmin
  · calc q v ≤ ‖star v ⬝ᵥ (K *ᵥ v)‖ := Complex.re_le_norm _
      _ = ‖∑ j : Fin N, star (v j) * ∑ k : Fin N, K j k * v k‖ := by
          simp [dotProduct, Matrix.mulVec]
      _ ≤ ∑ j : Fin N, ‖star (v j) * ∑ k : Fin N, K j k * v k‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, ∑ k : Fin N, ‖K j k‖ * (‖v j‖ * ‖v k‖) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, norm_star]
            refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul]; exact le_of_eq (by ring)
      _ ≤ ∑ j : Fin N, ∑ k : Fin N, (η j + η k)⁻¹ * ∑ i : Fin N, ‖v i‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
            have hKjk : ‖K j k‖ = (η j + η k)⁻¹ := by
              dsimp only [K]; rw [Matrix.map_apply, Matrix.cauchy_apply, Complex.norm_real,
                Real.norm_of_nonneg (inv_nonneg.mpr (add_pos (hη_pos j) (hη_pos k)).le)]
            have hsq : ‖v j‖ * ‖v k‖ ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
              have := two_mul_le_add_sq ‖v j‖ ‖v k‖
              have := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ j)
              have := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ k)
              linarith
            rw [hKjk]
            exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (add_pos (hη_pos j) (hη_pos k)).le)
      _ ≤ lamMax * ∑ i : Fin N, ‖v i‖ ^ 2 := by
          simp_rw [← Finset.sum_mul]
          have hSsq : 0 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          nlinarith

private lemma psd_cauchy_schwarz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM_H : M.IsHermitian)
    (hM_psd : ∀ z : Fin n → ℂ, 0 ≤ (star z ⬝ᵥ (M *ᵥ z)).re) (x y : Fin n → ℂ) :
    ‖star x ⬝ᵥ (M *ᵥ y)‖ ^ 2 ≤ (star x ⬝ᵥ (M *ᵥ x)).re * (star y ⬝ᵥ (M *ᵥ y)).re := by
  set z : ℂ := star x ⬝ᵥ (M *ᵥ y)
  by_cases hz : z = 0
  · simp [hz, mul_nonneg (hM_psd x) (hM_psd y)]
  · set θ : ℂ := star z / ((‖z‖ : ℝ) : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
    have hθz : (θ * z).re = ‖z‖ := by
      have hmul : θ * z = ((‖z‖ : ℝ) : ℂ) := by
        dsimp only [θ]
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
      rw [hmul, Complex.ofReal_re]
    have hyx : star y ⬝ᵥ (M *ᵥ x) = star z := by
      calc star y ⬝ᵥ (M *ᵥ x) = star (star x ⬝ᵥ (Mᴴ *ᵥ y)) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum,
              star_sum, star_mul', Pi.star_apply, star_star]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = star z := by rw [hM_H.eq]
    have hquad : ∀ r : ℝ, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re * r ^ 2 - 2 * ‖z‖ * r +
        (star y ⬝ᵥ (M *ᵥ y)).re := fun r ↦ by
      have h0 := hM_psd (((r : ℂ) • x) - (θ • y))
      have hexp : star ((r : ℂ) • x - θ • y) ⬝ᵥ (M *ᵥ ((r : ℂ) • x - θ • y)) =
          ((r ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ (M *ᵥ x)) - (r : ℂ) * (θ * z + star (θ * z)) +
            ((‖θ‖ ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ (M *ᵥ y)) := by
        simp only [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, sub_dotProduct,
          dotProduct_sub, Matrix.mulVec_sub, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
          smul_eq_mul, hyx]
        have hθmul : starRingEnd ℂ θ * θ = ((‖θ‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        have hconj : (starRingEnd ℂ) θ * (starRingEnd ℂ) z = (starRingEnd ℂ) (θ * z) :=
          (map_mul _ _ _).symm
        rw [Complex.ofReal_pow]
        linear_combination (star y ⬝ᵥ (M *ᵥ y)) * hθmul - (r : ℂ) * hconj
      have hre : (star ((r : ℂ) • x - θ • y) ⬝ᵥ (M *ᵥ ((r : ℂ) • x - θ • y))).re =
          (star x ⬝ᵥ (M *ᵥ x)).re * r ^ 2 - 2 * ‖z‖ * r + (star y ⬝ᵥ (M *ᵥ y)).re := by
        rw [hexp, hθ_norm, one_pow, Complex.ofReal_one, one_mul,
          show θ * z + star (θ * z) = ((2 * (θ * z).re : ℝ) : ℂ) from
            Complex.ext (by simp; ring) (by simp; ring), hθz]
        simp [Complex.mul_re, sq]; ring
      linarith
    set a := (star x ⬝ᵥ (M *ᵥ x)).re; set c' := (star y ⬝ᵥ (M *ᵥ y)).re
    have ha : 0 ≤ a := hM_psd x
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have h1 := hquad ((c' + 1) / (2 * ‖z‖))
      rw [← ha0, zero_mul, zero_sub] at h1
      have hnz : 0 < 2 * ‖z‖ := by linarith [norm_pos_iff.mpr hz]
      have h2 : 2 * ‖z‖ * ((c' + 1) / (2 * ‖z‖)) = c' + 1 := by field_simp [hnz.ne']
      linarith
    · have hmin := hquad (‖z‖ / a)
      have hcalc : a * (‖z‖ / a) ^ 2 - 2 * ‖z‖ * (‖z‖ / a) + c' =
          (a * c' - ‖z‖ ^ 2) / a := by field_simp [ha_pos.ne']; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private def solA1 {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ (solaStar η c x t j * sola η c x t k) / ((η j + η k : ℝ) : ℂ)

private def solA2 {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ (solb η x t j * solbStar η x t k) / ((η j + η k : ℝ) : ℂ)

private lemma solA_eq_solA1_add_solA2 {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_pos : ∀ j, 0 < η j) (x t : ℝ) : solA η c x t = solA1 η c x t + solA2 η x t := by
  ext j k; simp [solA_apply c hη_pos x t j k, solA1, solA2, add_div]

private lemma solA1_quadForm {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) (w : Fin N → ℂ) :
    star w ⬝ᵥ (solA1 η c x t *ᵥ w) =
      star (fun j ↦ sola η c x t j * w j) ⬝ᵥ
        ((Matrix.cauchy η η).map Complex.ofReal *ᵥ (fun j ↦ sola η c x t j * w j)) := by
  simp only [dotProduct, Matrix.mulVec, solA1, Matrix.of_apply, Matrix.map_apply,
    Matrix.cauchy_apply, Complex.ofReal_inv, Complex.ofReal_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.star_apply, star_mul', solaStar_apply, Complex.star_def]; ring

private lemma solA2_quadForm {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) (w : Fin N → ℂ) :
    star w ⬝ᵥ (solA2 η x t *ᵥ w) =
      star (fun j ↦ solbStar η x t j * w j) ⬝ᵥ
        ((Matrix.cauchy η η).map Complex.ofReal *ᵥ (fun j ↦ solbStar η x t j * w j)) := by
  simp only [dotProduct, Matrix.mulVec, solA2, Matrix.of_apply, Matrix.map_apply,
    Matrix.cauchy_apply, Complex.ofReal_inv, Complex.ofReal_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.star_apply, star_mul', solbStar_apply, star_star]; ring

private lemma solA2_isHermitian {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) :
    (solA2 η x t).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, solA2, Matrix.of_apply, star_div₀, star_mul',
    solbStar_apply, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal, add_comm]
  ring

private lemma solA1_re_im {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ) (hη_inj : Function.Injective η)
    (hη_pos : ∀ j, 0 < η j) (x t : ℝ) (w : Fin N → ℂ) :
    0 ≤ (star w ⬝ᵥ (solA1 η c x t *ᵥ w)).re := by
  rw [solA1_quadForm]
  exact (Complex.le_def.mp
    ((complexCauchy_posDef hη_inj hη_pos).posSemidef.dotProduct_mulVec_nonneg _)).1

private lemma solA2_re_nonneg {N : ℕ} {η : Fin N → ℝ} (hη_inj : Function.Injective η)
    (hη_pos : ∀ j, 0 < η j) (x t : ℝ) (w : Fin N → ℂ) :
    0 ≤ (star w ⬝ᵥ (solA2 η x t *ᵥ w)).re := by
  rw [solA2_quadForm]
  exact (Complex.le_def.mp
    ((complexCauchy_posDef hη_inj hη_pos).posSemidef.dotProduct_mulVec_nonneg _)).1

private lemma norm_sola {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) (j : Fin N) :
    ‖sola η c x t j‖ = |c j| * Real.exp (η j * x) := by
  rw [sola_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

private lemma norm_solb {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) (j : Fin N) :
    ‖solb η x t j‖ = Real.exp (-η j * x) := by
  rw [solb_apply, Complex.norm_exp]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma norm_solbStar {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) (j : Fin N) :
    ‖solbStar η x t j‖ = Real.exp (-η j * x) := by rw [solbStar_apply, norm_star, norm_solb]

private lemma sum_norm_le_sqrt_mul {N : ℕ} (f : Fin N → ℂ) :
    (∑ j : Fin N, ‖f j‖) ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑ j : Fin N, ‖f j‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖f j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hcs⟩

lemma dot_hermitian_im_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (v : Fin N → ℂ) : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul', star_star,
      Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hkj : star (M k j) = M j k := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X j k) hM.eq
    rw [hkj]; ring
  have h := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at h; linarith

private lemma sola_dot_solB_mulVec_exp_bound {N : ℕ} (hN : N ≠ 0) {η : Fin N → ℝ}
    (c : Fin N → ℝ) (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j)
    (lamMin lamMax : ℝ) (hlamMin_pos : 0 < lamMin) (hlamMax_pos : 0 < lamMax)
    (hlower : ∀ v : Fin N → ℂ, lamMin * (∑ j, ‖v j‖ ^ 2) ≤
      (star v ⬝ᵥ ((Matrix.cauchy η η).map Complex.ofReal *ᵥ v)).re)
    (hupper : ∀ v : Fin N → ℂ,
      (star v ⬝ᵥ ((Matrix.cauchy η η).map Complex.ofReal *ᵥ v)).re ≤
        lamMax * (∑ j, ‖v j‖ ^ 2))
    (Rv : ℝ) (hRv : 0 ≤ Rv) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ x ≥ 0, ∀ t : ℝ, ∀ v : Fin N → ℂ,
      (∀ j, ‖v j‖ ≤ Rv * Real.exp (-η j * x)) →
      (∑ j, ‖sola η c x t j *
          (if c j = 0 then (0 : ℂ) else (solB η c x t *ᵥ v) j)‖ ^ 2) ≤
        (C * Real.exp (-2 * ε * x)) ^ 2 := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  let eps : ℝ := Finset.univ.inf' Finset.univ_nonempty η
  have heps_pos : 0 < eps := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hη_pos j
  have heps_le : ∀ j, eps ≤ η j := fun j ↦ Finset.inf'_le η (Finset.mem_univ j)
  let Cc : ℝ := ∑ j : Fin N, if c j = 0 then 0 else |c j|⁻¹
  have hCc_nn : 0 ≤ Cc := Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (abs_nonneg _)]
  have hCc_le : ∀ j, c j ≠ 0 → |c j|⁻¹ ≤ Cc := fun j hj ↦ by
    have hterm : (if c j = 0 then (0 : ℝ) else |c j|⁻¹) = |c j|⁻¹ :=
      ite_eq_right_iff.mpr fun h ↦ (hj h).elim
    rw [← hterm]
    exact Finset.single_le_sum (f := fun k ↦ if c k = 0 then 0 else |c k|⁻¹)
      (fun k _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
  let C0 : ℝ := Rv * Real.sqrt (N : ℝ) * Real.sqrt (lamMax / lamMin) + Rv * Real.sqrt (N : ℝ)
  refine ⟨Cc * C0 / lamMin, eps, by positivity, heps_pos, fun x hx t v hv ↦ ?_⟩
  let A := solA η c x t; let B := solB η c x t; let w : Fin N → ℂ := B *ᵥ v
  have hAw : A *ᵥ w = v := by
    have hu := solA_isUnit c hη_inj hη_pos x t
    dsimp only [w, B]
    rw [solB_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  have hA2_w : (star w ⬝ᵥ (solA2 η x t *ᵥ w)).re ≤ (Rv ^ 2 * N) / lamMin := by
    set Sbw : ℝ := ∑ j : Fin N, ‖solbStar η x t j * w j‖ ^ 2
    have hlow : lamMin * Sbw ≤ (star w ⬝ᵥ (solA2 η x t *ᵥ w)).re := by
      rw [solA2_quadForm]; exact hlower _
    have htot : (star w ⬝ᵥ (solA2 η x t *ᵥ w)).re ≤ (star w ⬝ᵥ (A *ᵥ w)).re := by
      have hdecomp : star w ⬝ᵥ (A *ᵥ w) =
          star w ⬝ᵥ (solA1 η c x t *ᵥ w) + star w ⬝ᵥ (solA2 η x t *ᵥ w) := by
        rw [show A = solA1 η c x t + solA2 η x t from solA_eq_solA1_add_solA2 c hη_pos x t,
          Matrix.add_mulVec, dotProduct_add]
      linarith [solA1_re_im c hη_inj hη_pos x t w, show (star w ⬝ᵥ (A *ᵥ w)).re =
        (star w ⬝ᵥ (solA1 η c x t *ᵥ w)).re + (star w ⬝ᵥ (solA2 η x t *ᵥ w)).re by
          rw [hdecomp, Complex.add_re]]
    have hrhs : (star w ⬝ᵥ (A *ᵥ w)).re ≤ Rv * Real.sqrt (N : ℝ) * Real.sqrt Sbw := by
      rw [hAw]
      calc (star w ⬝ᵥ v).re ≤ ‖star w ⬝ᵥ v‖ := Complex.re_le_norm _
        _ = ‖∑ j : Fin N, star (w j) * v j‖ := by simp [dotProduct]
        _ ≤ ∑ j : Fin N, ‖star (w j) * v j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, Rv * ‖solbStar η x t j * w j‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, norm_star, norm_mul, norm_solbStar, mul_comm (Real.exp (-η j * x))]
            exact (mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)).trans_eq (by ring)
        _ = Rv * ∑ j : Fin N, ‖solbStar η x t j * w j‖ := by rw [← Finset.mul_sum]
        _ ≤ Rv * (Real.sqrt (N : ℝ) * Real.sqrt Sbw) :=
            mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_mul _) hRv
        _ = _ := by ring
    have hSbw_sq : Real.sqrt Sbw ≤ Rv * Real.sqrt (N : ℝ) / lamMin := by
      have hSbw_nn : 0 ≤ Sbw := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have h1 : lamMin * (Real.sqrt Sbw) ^ 2 ≤ Rv * Real.sqrt (N : ℝ) * Real.sqrt Sbw := by
        rw [Real.sq_sqrt hSbw_nn]; linarith
      rcases eq_or_lt_of_le (Real.sqrt_nonneg Sbw) with h0 | _
      · rw [← h0]; positivity
      · exact (le_div_iff₀ hlamMin_pos).mpr (by nlinarith)
    calc (star w ⬝ᵥ (solA2 η x t *ᵥ w)).re ≤ Rv * Real.sqrt (N : ℝ) * Real.sqrt Sbw :=
          htot.trans hrhs
      _ ≤ Rv * Real.sqrt (N : ℝ) * (Rv * Real.sqrt (N : ℝ) / lamMin) :=
          mul_le_mul_of_nonneg_left hSbw_sq (by positivity)
      _ = (Rv ^ 2 * N) / lamMin := by
          calc Rv * Real.sqrt (N : ℝ) * (Rv * Real.sqrt (N : ℝ) / lamMin)
              = Rv ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / lamMin := by ring
            _ = (Rv ^ 2 * N) / lamMin := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
  let u : Fin N → ℂ := fun j ↦ if c j = 0 then 0 else w j
  let Sau : ℝ := ∑ j : Fin N, ‖sola η c x t j * u j‖ ^ 2
  have hSau_nn : 0 ≤ Sau := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hA1_uw : solA1 η c x t *ᵥ w = solA1 η c x t *ᵥ u := by
    ext j; simp only [Matrix.mulVec, dotProduct, solA1, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hck : c k = 0 <;> simp [u, hck, sola_apply]
  have hu_low : lamMin * Sau ≤ (star u ⬝ᵥ (solA1 η c x t *ᵥ u)).re := by
    rw [solA1_quadForm]; exact hlower _
  have hu_decomp : (star u ⬝ᵥ (solA1 η c x t *ᵥ u)).re =
      (star u ⬝ᵥ v).re - (star u ⬝ᵥ (solA2 η x t *ᵥ w)).re := by
    have h1 : star u ⬝ᵥ (solA1 η c x t *ᵥ u) = star u ⬝ᵥ v - star u ⬝ᵥ (solA2 η x t *ᵥ w) := by
      rw [← hA1_uw, ← hAw, show A = solA1 η c x t + solA2 η x t from solA_eq_solA1_add_solA2 c
        hη_pos x t, Matrix.add_mulVec, dotProduct_add]; ring
    rw [h1, Complex.sub_re]
  have hbu_le : ∀ j, ‖solbStar η x t j * u j‖ ≤ Cc * Real.exp (-2 * eps * x) *
      ‖sola η c x t j * u j‖ := fun j ↦ by
    by_cases hcj : c j = 0
    · simp [u, hcj]
    · have hexp_le : Real.exp (-2 * η j * x) ≤ Real.exp (-2 * eps * x) :=
        Real.exp_le_exp.mpr (by nlinarith [heps_le j])
      have hrel : Real.exp (-η j * x) = Real.exp (-2 * η j * x) * Real.exp (η j * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [norm_mul, norm_mul, norm_sola, norm_solbStar, hrel]
      calc Real.exp (-2 * η j * x) * Real.exp (η j * x) * ‖u j‖
          = |c j|⁻¹ * Real.exp (-2 * η j * x) * (|c j| * Real.exp (η j * x) * ‖u j‖) := by
            field_simp [(abs_pos.mpr hcj).ne']
        _ ≤ Cc * Real.exp (-2 * eps * x) * (|c j| * Real.exp (η j * x) * ‖u j‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hCc_le j hcj) hexp_le (Real.exp_pos _).le hCc_nn) (by positivity)
  have hu_v : (star u ⬝ᵥ v).re ≤ Cc * Rv * Real.sqrt (N : ℝ) * Real.exp (-2 * eps * x) *
      Real.sqrt Sau := by
    have hterm : ∀ j, ‖star (u j) * v j‖ ≤ Cc * Rv * Real.exp (-2 * eps * x) *
        ‖sola η c x t j * u j‖ := fun j ↦ by
      by_cases hcj : c j = 0
      · simp [u, hcj]
      · rw [norm_mul, norm_star]
        calc ‖u j‖ * ‖v j‖ ≤ Rv * ‖solbStar η x t j * u j‖ :=
              (mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)).trans_eq
                (by rw [norm_mul, norm_solbStar]; ring)
          _ ≤ Rv * (Cc * Real.exp (-2 * eps * x) * ‖sola η c x t j * u j‖) :=
              mul_le_mul_of_nonneg_left (hbu_le j) hRv
          _ = _ := by ring
    calc (star u ⬝ᵥ v).re ≤ ‖star u ⬝ᵥ v‖ := Complex.re_le_norm _
      _ = ‖∑ j : Fin N, star (u j) * v j‖ := by simp [dotProduct]
      _ ≤ ∑ j : Fin N, ‖star (u j) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, Cc * Rv * Real.exp (-2 * eps * x) * ‖sola η c x t j * u j‖ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = Cc * Rv * Real.exp (-2 * eps * x) * ∑ j : Fin N, ‖sola η c x t j * u j‖ := by
          rw [← Finset.mul_sum]
      _ ≤ Cc * Rv * Real.exp (-2 * eps * x) * (Real.sqrt (N : ℝ) * Real.sqrt Sau) :=
          mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_mul _) (by positivity)
      _ = _ := by ring
  have hu_A2 : -(star u ⬝ᵥ (solA2 η x t *ᵥ w)).re ≤
      Cc * Rv * Real.sqrt (N : ℝ) * Real.sqrt (lamMax / lamMin) *
        Real.exp (-2 * eps * x) * Real.sqrt Sau := by
    have hcs := psd_cauchy_schwarz (solA2 η x t) (solA2_isHermitian η x t)
      (solA2_re_nonneg hη_inj hη_pos x t) u w
    have hA2_u : (star u ⬝ᵥ (solA2 η x t *ᵥ u)).re ≤
        lamMax * (Cc * Real.exp (-2 * eps * x)) ^ 2 * Sau := by
      have hq : (star u ⬝ᵥ (solA2 η x t *ᵥ u)).re ≤
          lamMax * ∑ j : Fin N, ‖solbStar η x t j * u j‖ ^ 2 := by
        rw [solA2_quadForm]; exact hupper _
      have hsum : ∑ j : Fin N, ‖solbStar η x t j * u j‖ ^ 2 ≤
          (Cc * Real.exp (-2 * eps * x)) ^ 2 * Sau := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbu_le j) 2
      exact hq.trans ((mul_le_mul_of_nonneg_left hsum hlamMax_pos.le).trans_eq (by ring))
    have hprod_sq : ‖star u ⬝ᵥ (solA2 η x t *ᵥ w)‖ ^ 2 ≤
        (Cc * Rv * Real.sqrt (N : ℝ) * Real.sqrt (lamMax / lamMin) *
          Real.exp (-2 * eps * x) * Real.sqrt Sau) ^ 2 := by
      have hrhs_sq :
          (Cc * Rv * Real.sqrt (N : ℝ) * Real.sqrt (lamMax / lamMin) *
              Real.exp (-2 * eps * x) * Real.sqrt Sau) ^ 2 =
            (lamMax * (Cc * Real.exp (-2 * eps * x)) ^ 2 * Sau) * ((Rv ^ 2 * N) / lamMin) := by
        calc _ = Cc ^ 2 * Rv ^ 2 * Real.sqrt (N : ℝ) ^ 2 * Real.sqrt (lamMax / lamMin) ^ 2 *
              Real.exp (-2 * eps * x) ^ 2 * Real.sqrt Sau ^ 2 := by ring
          _ = Cc ^ 2 * Rv ^ 2 * N * (lamMax / lamMin) * Real.exp (-2 * eps * x) ^ 2 * Sau := by
              rw [Real.sq_sqrt (div_nonneg hlamMax_pos.le hlamMin_pos.le),
                Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hSau_nn]
          _ = _ := by ring
      rw [hrhs_sq]
      exact hcs.trans
        (mul_le_mul hA2_u hA2_w (solA2_re_nonneg hη_inj hη_pos x t w) (by positivity))
    exact (neg_le_abs _).trans
      ((Complex.abs_re_le_norm _).trans (le_of_sq_le_sq hprod_sq (by positivity)))
  have hSau_bound : Sau ≤ (Cc * C0 / lamMin * Real.exp (-2 * eps * x)) ^ 2 := by
    have h1 : lamMin * Sau ≤ Cc * C0 * Real.exp (-2 * eps * x) * Real.sqrt Sau := by
      have := add_le_add hu_v hu_A2
      have hC0eq : Cc * C0 * Real.exp (-2 * eps * x) * Real.sqrt Sau =
          Cc * Rv * Real.sqrt (N : ℝ) * Real.exp (-2 * eps * x) * Real.sqrt Sau +
            Cc * Rv * Real.sqrt (N : ℝ) * Real.sqrt (lamMax / lamMin) *
              Real.exp (-2 * eps * x) * Real.sqrt Sau := by dsimp [C0]; ring
      linarith [hu_low, hu_decomp]
    rcases eq_or_lt_of_le hSau_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hsq_pos : 0 < Real.sqrt Sau := Real.sqrt_pos.mpr hpos
      have h2 : lamMin * Real.sqrt Sau ≤ Cc * C0 * Real.exp (-2 * eps * x) := by
        nlinarith [Real.sq_sqrt hSau_nn]
      have h3 : Real.sqrt Sau ≤ Cc * C0 / lamMin * Real.exp (-2 * eps * x) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlamMin_pos]; linarith
      calc Sau = (Real.sqrt Sau) ^ 2 := (Real.sq_sqrt hSau_nn).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  simpa [Sau, u, w] using hSau_bound

private lemma tendsto_zero_of_exp_bound {f : ℝ → ℂ}
    (h : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ x ≥ 0, ‖f x‖ ≤ C * Real.exp (-ε * x)) :
    Tendsto f atTop (nhds 0) := by
  obtain ⟨C, ε, _, hε, hbd⟩ := h
  have hlim : Tendsto (fun x : ℝ ↦ C * Real.exp (-ε * x)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hε))).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop 0] with x hx using hbd x hx

/-- Spatial exponential decay bound for `nSoliton η c x t` on $[0, \infty)$. -/
theorem nSoliton_spatial_exp_bound {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (t : ℝ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ x ≥ 0, ‖nSoliton η c x t‖ ≤ C * Real.exp (-ε * x) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨0, 1, le_rfl, one_pos, fun x _ ↦ by simp [nSoliton_apply]⟩
  · obtain ⟨lamMin, lamMax, hmin, hmax, hlow, hupp⟩ :=
      cauchy_re_bounds hN hη_inj hη_pos
    obtain ⟨C0, eps, hC0, heps, hbd⟩ := sola_dot_solB_mulVec_exp_bound hN c hη_inj hη_pos
      lamMin lamMax hmin hmax hlow hupp 1 zero_le_one
    refine ⟨2 * Real.sqrt (N : ℝ) * C0, 2 * eps, by positivity, by linarith, fun x hx ↦ ?_⟩
    rw [nSoliton_eq_neg_two_mul_solf c hη_inj hη_pos x t, norm_mul, norm_neg,
      (by norm_num : ‖(2 : ℂ)‖ = 2)]
    have hSau := hbd x hx t (solb η x t) fun j ↦ by rw [norm_solb, one_mul]
    let u : Fin N → ℂ := fun j ↦ if c j = 0 then 0 else (solB η c x t *ᵥ solb η x t) j
    have hf_eq : solf η c x t = ∑ j : Fin N, sola η c x t j * u j := by
      simp only [solf_def, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hcj : c j = 0 <;> simp [u, hcj, sola_apply]
    have hf_cs : ‖solf η c x t‖ ≤ Real.sqrt (N : ℝ) * (C0 * Real.exp (-2 * eps * x)) := by
      rw [hf_eq]
      exact (norm_sum_le _ _).trans ((sum_norm_le_sqrt_mul _).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, hSau⟩)
          (Real.sqrt_nonneg _)))
    calc 2 * ‖solf η c x t‖ ≤ 2 * (Real.sqrt (N : ℝ) * (C0 * Real.exp (-2 * eps * x))) :=
          mul_le_mul_of_nonneg_left hf_cs zero_le_two
      _ = 2 * Real.sqrt (N : ℝ) * C0 * Real.exp (-(2 * eps) * x) := by rw [neg_mul]; ring

/-- Spatial exponential decay $\lim_{x \to +\infty} U(x, t) = 0$ of `nSoliton η c`. -/
theorem nSoliton_spatial_exp_decay {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (t : ℝ) :
    Tendsto (fun x ↦ nSoliton η c x t) atTop (nhds 0) :=
  tendsto_zero_of_exp_bound (nSoliton_spatial_exp_bound c hη_inj hη_pos t)

private lemma quad_solB_le {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (lamMin : ℝ) (hmin : 0 < lamMin)
    (M1 M2 : Matrix (Fin N) (Fin N) ℂ) (x t : ℝ) (v : Fin N → ℂ)
    (hsum : solA η c x t = M1 + M2)
    (hM1 : lamMin * (∑ j : Fin N, ‖star (v j) * (solB η c x t *ᵥ v) j‖ ^ 2) ≤
      (star (solB η c x t *ᵥ v) ⬝ᵥ (M1 *ᵥ (solB η c x t *ᵥ v))).re)
    (hM2 : 0 ≤ (star (solB η c x t *ᵥ v) ⬝ᵥ (M2 *ᵥ (solB η c x t *ᵥ v))).re) :
    0 ≤ (star v ⬝ᵥ (solB η c x t *ᵥ v)).re ∧
      (star v ⬝ᵥ (solB η c x t *ᵥ v)).re ≤ (N : ℝ) / lamMin := by
  set w := solB η c x t *ᵥ v
  have hAw : solA η c x t *ᵥ w = v := by
    have hu := solA_isUnit c hη_inj hη_pos x t
    dsimp only [w]
    rw [solB_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  set Sw : ℝ := ∑ j : Fin N, ‖star (v j) * w j‖ ^ 2
  have hSw_nn : 0 ≤ Sw := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htot : lamMin * Sw ≤ (star w ⬝ᵥ (solA η c x t *ᵥ w)).re := by
    have hdecomp : star w ⬝ᵥ (solA η c x t *ᵥ w) = star w ⬝ᵥ (M1 *ᵥ w) + star w ⬝ᵥ (M2 *ᵥ w) := by
      rw [hsum, Matrix.add_mulVec, dotProduct_add]
    linarith [hM1, hM2, show (star w ⬝ᵥ (solA η c x t *ᵥ w)).re =
      (star w ⬝ᵥ (M1 *ᵥ w)).re + (star w ⬝ᵥ (M2 *ᵥ w)).re by rw [hdecomp, Complex.add_re]]
  have hweq : (star w ⬝ᵥ (solA η c x t *ᵥ w)).re = (star v ⬝ᵥ w).re := by
    rw [hAw, show star w ⬝ᵥ v = star (star v ⬝ᵥ w) from by simp [dotProduct, mul_comm, star_mul'],
      Complex.star_def, Complex.conj_re]
  have hcs : (star v ⬝ᵥ w).re ≤ Real.sqrt (N : ℝ) * Real.sqrt Sw := by
    calc (star v ⬝ᵥ w).re ≤ ‖star v ⬝ᵥ w‖ := Complex.re_le_norm _
      _ = ‖∑ j : Fin N, star (v j) * w j‖ := by simp [dotProduct]
      _ ≤ ∑ j : Fin N, ‖star (v j) * w j‖ := norm_sum_le _ _
      _ ≤ Real.sqrt (N : ℝ) * Real.sqrt Sw := sum_norm_le_sqrt_mul _
  have hSw_le : Real.sqrt Sw ≤ Real.sqrt (N : ℝ) / lamMin := by
    have h1 : lamMin * Real.sqrt Sw ^ 2 ≤ Real.sqrt (N : ℝ) * Real.sqrt Sw := by
      rw [Real.sq_sqrt hSw_nn]; linarith [htot, hweq, hcs]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg Sw) with h0 | _
    · rw [← h0]; positivity
    · rw [le_div_iff₀ hmin]; nlinarith
  refine ⟨by linarith [mul_nonneg hmin.le hSw_nn, htot, hweq], ?_⟩
  calc (star v ⬝ᵥ w).re ≤ Real.sqrt (N : ℝ) * Real.sqrt Sw := hcs
    _ ≤ Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) / lamMin) :=
        mul_le_mul_of_nonneg_left hSw_le (Real.sqrt_nonneg _)
    _ = (N : ℝ) / lamMin := by rw [mul_div_assoc', Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Spatial exponential decay bound for $\partial_x U(x, t)$ on $[0, \infty)$. -/
theorem nSoliton_deriv_spatial_exp_bound {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (t : ℝ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧
      ∀ x ≥ 0, ‖deriv (fun y ↦ nSoliton η c y t) x‖ ≤ C * Real.exp (-ε * x) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨0, 1, le_rfl, one_pos, fun x _ ↦ by
      rw [show (fun y ↦ nSoliton η c y t) = fun _ ↦ 0 from funext fun _ ↦ by simp [nSoliton_apply],
        deriv_const]; simp⟩
  · obtain ⟨lamMin, lamMax, hmin, hmax, hlow, hupp⟩ :=
      cauchy_re_bounds hN hη_inj hη_pos
    let Mη : ℝ := ∑ j : Fin N, η j
    have hMη_nn : 0 ≤ Mη := Finset.sum_nonneg fun j _ ↦ (hη_pos j).le
    obtain ⟨C1, eps1, hC1, heps1, hbd1⟩ := sola_dot_solB_mulVec_exp_bound hN c hη_inj hη_pos
      lamMin lamMax hmin hmax hlow hupp 1 zero_le_one
    obtain ⟨C2, eps2, hC2, heps2, hbd2⟩ := sola_dot_solB_mulVec_exp_bound hN c hη_inj hη_pos
      lamMin lamMax hmin hmax hlow hupp Mη hMη_nn
    let eps : ℝ := min eps1 eps2
    have heps_pos : 0 < eps := lt_min heps1 heps2
    have hαβ_bd : ∀ x t : ℝ, ‖solBeta η c x t - solAlpha η c x t‖ ≤ 2 * (N : ℝ) / lamMin :=
      fun x t ↦ by
        have hα_eq : solAlpha η c x t =
            star (solaStar η c x t) ⬝ᵥ (solB η c x t *ᵥ solaStar η c x t) := by
          rw [show star (solaStar η c x t) = sola η c x t from
            funext fun j ↦ by simp [solaStar_apply], solAlpha_def]
        have hα_bds : 0 ≤ (solAlpha η c x t).re ∧ (solAlpha η c x t).re ≤ (N : ℝ) / lamMin := by
          rw [hα_eq]
          refine quad_solB_le c hη_inj hη_pos lamMin hmin (solA1 η c x t) (solA2 η x t) x t
            (solaStar η c x t) (solA_eq_solA1_add_solA2 c hη_pos x t) ?_
            (solA2_re_nonneg hη_inj hη_pos x t _)
          rw [solA1_quadForm]
          simpa [solaStar_apply] using hlow
            (fun j ↦ sola η c x t j * (solB η c x t *ᵥ solaStar η c x t) j)
        have hβ_eq : solBeta η c x t = star (solb η x t) ⬝ᵥ (solB η c x t *ᵥ solb η x t) := by
          rw [solBeta_def, show solbStar η x t = star (solb η x t) from
            funext fun j ↦ solbStar_apply η x t j]
        have hβ_bds : 0 ≤ (solBeta η c x t).re ∧ (solBeta η c x t).re ≤ (N : ℝ) / lamMin := by
          rw [hβ_eq]
          refine quad_solB_le c hη_inj hη_pos lamMin hmin (solA2 η x t) (solA1 η c x t) x t
            (solb η x t) (by rw [solA_eq_solA1_add_solA2 c hη_pos x t, add_comm]) ?_
            (solA1_re_im c hη_inj hη_pos x t _)
          rw [solA2_quadForm]
          simpa [solbStar_apply] using hlow
            (fun j ↦ solbStar η x t j * (solB η c x t *ᵥ solb η x t) j)
        have hα_im : (solAlpha η c x t).im = 0 := by
          rw [hα_eq]; exact dot_hermitian_im_eq_zero (solB_isHermitian c hη_inj hη_pos x t) _
        have hβ_im : (solBeta η c x t).im = 0 := by
          rw [hβ_eq]
          exact dot_hermitian_im_eq_zero (solB_isHermitian c hη_inj hη_pos x t) _
        rw [show solBeta η c x t - solAlpha η c x t =
            (((solBeta η c x t).re - (solAlpha η c x t).re : ℝ) : ℂ) from
            Complex.ext (by simp) (by simp [hα_im, hβ_im]),
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        have hle : (N : ℝ) / lamMin ≤ 2 * (N : ℝ) / lamMin := by
          rw [mul_div_assoc]; linarith [div_nonneg (Nat.cast_nonneg N) hmin.le]
        constructor <;> linarith [hle, hα_bds.1, hα_bds.2, hβ_bds.1, hβ_bds.2]
    refine ⟨2 * (Mη * Real.sqrt (N : ℝ) * C1 + Real.sqrt (N : ℝ) * C2 +
        (2 * (N : ℝ) / lamMin) * (Real.sqrt (N : ℝ) * C1)),
      2 * eps, by positivity, by linarith, fun x hx ↦ ?_⟩
    have hEq_y : (fun y ↦ nSoliton η c y t) = fun y ↦ -2 * solf η c y t :=
      funext fun y ↦ nSoliton_eq_neg_two_mul_solf c hη_inj hη_pos y t
    have hderiv : deriv (fun y ↦ nSoliton η c y t) x =
        -2 * (solfLB η c x t - solfBL η c x t +
          (solBeta η c x t - solAlpha η c x t) * solf η c x t) := by
      rw [hEq_y, deriv_const_mul _ (hasDerivAt_solf_x c hη_inj hη_pos x t).differentiableAt,
        (hasDerivAt_solf_x c hη_inj hη_pos x t).deriv]
    rw [hderiv, norm_mul, norm_neg, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    have hS1 := hbd1 x hx t (solb η x t) fun j ↦ by rw [norm_solb, one_mul]
    have hS2 := hbd2 x hx t (solLam η *ᵥ solb η x t) fun j ↦ by
      rw [solLam_mulVec_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hη_pos j).le, norm_solb]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ ↦ (hη_pos k).le) (Finset.mem_univ j)) (Real.exp_pos _).le
    have helper_cs : ∀ (g : Fin N → ℂ) (K : ℝ), 0 ≤ K →
        (∑ j : Fin N, ‖sola η c x t j * g j‖ ^ 2) ≤ K ^ 2 →
        ‖∑ j : Fin N, sola η c x t j * g j‖ ≤ Real.sqrt (N : ℝ) * K := fun g K hK hSq ↦
      (norm_sum_le _ _).trans ((sum_norm_le_sqrt_mul _).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hK, hSq⟩) (Real.sqrt_nonneg _)))
    let u1 : Fin N → ℂ := fun j ↦ if c j = 0 then 0 else (solB η c x t *ᵥ solb η x t) j
    let u2 : Fin N → ℂ :=
      fun j ↦ if c j = 0 then 0 else (solB η c x t *ᵥ (solLam η *ᵥ solb η x t)) j
    have hf_bd : ‖solf η c x t‖ ≤ Real.sqrt (N : ℝ) * (C1 * Real.exp (-2 * eps1 * x)) := by
      rw [show solf η c x t = ∑ j : Fin N, sola η c x t j * u1 j from by
        simp only [solf_def, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hcj : c j = 0 <;> simp [u1, hcj, sola_apply]]
      exact helper_cs u1 _ (by positivity) hS1
    have hfBL_bd : ‖solfBL η c x t‖ ≤ Real.sqrt (N : ℝ) * (C2 * Real.exp (-2 * eps2 * x)) := by
      rw [show solfBL η c x t = ∑ j : Fin N, sola η c x t j * u2 j from by
        simp only [solfBL_def, dotProduct, ← Matrix.mulVec_mulVec]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hcj : c j = 0 <;> simp [u2, hcj, sola_apply]]
      exact helper_cs u2 _ (by positivity) hS2
    have hfLB_bd : ‖solfLB η c x t‖ ≤
        Mη * Real.sqrt (N : ℝ) * (C1 * Real.exp (-2 * eps1 * x)) := by
      rw [show solfLB η c x t = ∑ j : Fin N, (η j : ℂ) * (sola η c x t j * u1 j) from by
        simp only [solfLB_def, dotProduct, ← Matrix.mulVec_mulVec, solLam_mulVec_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hcj : c j = 0
        · simp [u1, hcj, sola_apply]
        · simp [u1, hcj]; ring]
      calc ‖∑ j : Fin N, (η j : ℂ) * (sola η c x t j * u1 j)‖
          ≤ ∑ j : Fin N, ‖(η j : ℂ) * (sola η c x t j * u1 j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, Mη * ‖sola η c x t j * u1 j‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_pos j).le]
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun k _ ↦ (hη_pos k).le) (Finset.mem_univ j)) (norm_nonneg _)
        _ = Mη * ∑ j : Fin N, ‖sola η c x t j * u1 j‖ := by rw [← Finset.mul_sum]
        _ ≤ Mη * (Real.sqrt (N : ℝ) * (C1 * Real.exp (-2 * eps1 * x))) :=
            mul_le_mul_of_nonneg_left ((sum_norm_le_sqrt_mul _).trans
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, hS1⟩)
                (Real.sqrt_nonneg _))) hMη_nn
        _ = _ := by ring
    have hexp1 : Real.exp (-2 * eps1 * x) ≤ Real.exp (-2 * eps * x) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left eps1 eps2])
    have hexp2 : Real.exp (-2 * eps2 * x) ≤ Real.exp (-2 * eps * x) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right eps1 eps2])
    have htri : ‖solfLB η c x t - solfBL η c x t +
        (solBeta η c x t - solAlpha η c x t) * solf η c x t‖ ≤
        ‖solfLB η c x t‖ + ‖solfBL η c x t‖ +
          ‖solBeta η c x t - solAlpha η c x t‖ * ‖solf η c x t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_mul _ _).le)
    have hcomb := htri.trans (add_le_add (add_le_add hfLB_bd hfBL_bd)
      (mul_le_mul (hαβ_bd x t) hf_bd (norm_nonneg _) (by positivity)))
    have := mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ Mη * Real.sqrt (N : ℝ) * C1)
    have := mul_le_mul_of_nonneg_left hexp2 (by positivity : 0 ≤ Real.sqrt (N : ℝ) * C2)
    have := mul_le_mul_of_nonneg_left hexp1
      (by positivity : 0 ≤ (2 * (N : ℝ) / lamMin) * (Real.sqrt (N : ℝ) * C1))
    calc 2 * ‖solfLB η c x t - solfBL η c x t +
          (solBeta η c x t - solAlpha η c x t) * solf η c x t‖
        ≤ 2 * ((Mη * Real.sqrt (N : ℝ) * C1 + Real.sqrt (N : ℝ) * C2 +
            (2 * (N : ℝ) / lamMin) * (Real.sqrt (N : ℝ) * C1)) * Real.exp (-2 * eps * x)) := by
          linarith
      _ = _ := by rw [neg_mul]; ring

/-- Spatial exponential decay $\lim_{x \to +\infty} \partial_x U(x, t) = 0$ of `nSoliton η c`. -/
theorem nSoliton_deriv_spatial_exp_decay {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (t : ℝ) :
    Tendsto (fun x ↦ deriv (fun y ↦ nSoliton η c y t) x) atTop (nhds 0) :=
  tendsto_zero_of_exp_bound (nSoliton_deriv_spatial_exp_bound c hη_inj hη_pos t)


end Papers.arxiv_2611_11230
