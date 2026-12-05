module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Polemitis, Nicholas Christakis,
   Dimitris Drikakis, "Exact Finite-Horizon Memory, Conditioning, and Dissipative Decay in
   Coarse Upwind Finite-Volume Prediction", arXiv:2608.08633, https://arxiv.org/abs/2608.08633.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08633.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Dissipative Erasure for Periodic Upwind Finite-Volume Prediction

Formalization of Section 6 of Polemitis, Christakis, and Drikakis
(`arXiv:2608.08633`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `constOne`, `meanProj_eq_spatialMean_smul_constOne`, `meanProj_idem`, `meanProj_sub_meanProj`:
  all-ones vector $\mathbf{1}_N$ and idempotence / mean-projection identities for $P_0$.
- `norm_upwindOp_sq`: exact discrete $L^2$ dissipation identity
  $\|A_\lambda z\|_2^2 = \|z\|_2^2 - \lambda(1-\lambda)\|(I-S)z\|_2^2$.
- `decayRate_nonneg_lt_one`, `decayRate_bounds`, `norm_upwindOp_le_decayRate_mul`,
  `norm_parentAvg_le`: Fourier contraction bound $\|A_\lambda v\|_2 \le \rho_N \|v\|_2$ on
  $\ker P_0$ and coarse-restriction estimate $\|R v\|_2 \le r^{-1/2} \|v\|_2$.
- `dissipative_erasure_fine`, `dissipative_erasure`: bounded-perturbation dissipative decay,
  mean drift, and coarse parent deviation estimates.
- `stepInit`, `spatialMean_stepInit`, `stepInit_sub_mean_norm`, `stepFunction_flattening`,
  `stepFunction_flattening_exactInit`: step-function flattening corollary.
- `erasure_time_bound`, `one_sub_decayRate_ge_sin`, `one_sub_decayRate_le_sin`,
  `one_sub_decayRate_ge_div_sq`, `one_sub_decayRate_le_div_sq`,
  `tendsto_one_sub_decayRate_div`, `erasure_time_step_scaling`, `erasure_time_physical_scaling`:
  erasure time and grid-dependence bounds.
- `upwindOp_one_eq_fineShift`, `norm_upwindOp_one`, `upwindOp_one_pow_apply`,
  `norm_sub_meanProj_upwindOp_one_pow`, `stepInit_shift_invariant_at_one`:
  nondissipative endpoint $\lambda = 1$ preserving the step profile under cyclic shifts.

## Source correspondence

- `sn-article.tex`, Section 6 (`\label{sec:diss_eras}`,
  lines 1482–1754).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08633

open scoped Matrix RealInnerProductSpace

/-! ### All-ones vector, mean projection, and $L^2$ dissipation identity -/

section MeanProjectionAndDissipation

/-- All-ones vector $\mathbf{1}_N \in \mathbb{R}^N$ in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def constOne (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

/-- Definitional unfolding of `constOne`. -/
theorem constOne_def (N : ℕ) :
    constOne N = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by rfl

/-- Coordinatewise entry of `constOne`: `(constOne N).ofLp i = 1`. -/
@[simp, grind =]
theorem constOne_apply {N : ℕ} (i : Fin N) : (constOne N).ofLp i = 1 := by rfl

/-- Squared Euclidean norm of `constOne N` equals `N`. -/
theorem norm_constOne_sq (N : ℕ) : ‖constOne N‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [constOne_apply]

/-- Euclidean norm of `constOne N` equals `Real.sqrt N`. -/
theorem norm_constOne (N : ℕ) : ‖constOne N‖ = Real.sqrt (N : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (constOne N)), norm_constOne_sq]

/-- Spatial mean projection expressed via scalar multiplication of `constOne`:
$P_0 z = \bar z \mathbf{1}_N$. -/
theorem meanProj_eq_spatialMean_smul_constOne (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    meanProj N z = spatialMean z • constOne N := by
  ext i
  rw [meanProj_apply, PiLp.smul_apply, smul_eq_mul, constOne_apply, mul_one]

/-- The spatial mean of `constOne N` is `1` whenever `N ≠ 0`. -/
@[simp]
theorem spatialMean_constOne (N : ℕ) [NeZero N] : spatialMean (constOne N) = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [spatialMean_def]
  simp [constOne_apply, inv_mul_cancel₀ hN]

/-- `meanProj N` preserves the spatial mean: `spatialMean (meanProj N z) = spatialMean z`. -/
@[simp]
theorem spatialMean_meanProj (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    spatialMean (meanProj N z) = spatialMean z := by
  by_cases hN : N = 0
  · subst hN
    rw [spatialMean_def, spatialMean_def]
    simp
  · have : NeZero N := ⟨hN⟩
    rw [meanProj_eq_spatialMean_smul_constOne, spatialMean_def]
    simp_rw [PiLp.smul_apply, smul_eq_mul, constOne_apply, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hNr]

/-- Idempotence of the spatial mean projection: $P_0(P_0 z) = P_0 z$. -/
theorem meanProj_idem (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    meanProj N (meanProj N z) = meanProj N z := by
  ext i
  rw [meanProj_apply, spatialMean_meanProj, meanProj_apply]

/-- Zero-mean property of the projection residual: $P_0((I - P_0)v) = 0$. -/
theorem meanProj_sub_meanProj (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    meanProj N ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) v) = 0 := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, meanProj_idem, sub_self]

/-- Spatial mean of the projection residual is zero: `spatialMean ((I - P_0) v) = 0`. -/
theorem spatialMean_sub_meanProj (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    spatialMean ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) v) = 0 := by
  rw [spatialMean_def, LinearMap.sub_apply, LinearMap.id_apply]
  simp_rw [PiLp.sub_apply, meanProj_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hN : N = 0
  · subst hN; simp
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hsm : (N : ℝ) * spatialMean v = ∑ i : Fin N, v.ofLp i := by
      rw [spatialMean_def]
      field_simp [hNr]
    rw [← hsm, sub_self, mul_zero]

/-- Characterization of zero spatial mean projection: `meanProj N v = 0 ↔ spatialMean v = 0`. -/
theorem meanProj_eq_zero_iff_spatialMean_eq_zero (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    meanProj N v = 0 ↔ spatialMean v = 0 := by
  constructor
  · intro hv
    have hs := congrArg spatialMean hv
    simpa [spatialMean_meanProj, spatialMean_def] using hs
  · intro hv
    ext i
    rw [meanProj_apply, hv, PiLp.zero_apply]

/-- Conservation of spatial mean by the upwind step:
`spatialMean (upwindOp N lam z) = spatialMean z`. -/
theorem spatialMean_upwindOp (N : ℕ) [NeZero N] (lam : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    spatialMean (upwindOp N lam z) = spatialMean z := by
  rw [spatialMean_def, spatialMean_def]
  congr 1
  simp_rw [upwindOp_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : ∑ i : Fin N, z.ofLp (i - 1) = ∑ i : Fin N, z.ofLp i :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin N)) _ _ fun _ ↦ rfl
  rw [hshift]
  ring

/-- Conservation of the spatial mean projection under `upwindOp`:
$P_0(A_\lambda z) = P_0 z$. -/
theorem meanProj_upwindOp (N : ℕ) [NeZero N] (lam : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    meanProj N (upwindOp N lam z) = meanProj N z := by
  ext i
  rw [meanProj_apply, spatialMean_upwindOp, meanProj_apply]

/-- Constant vectors are fixed by `upwindOp`: $A_\lambda \mathbf{1}_N = \mathbf{1}_N$. -/
theorem upwindOp_constOne (N : ℕ) [NeZero N] (lam : ℝ) :
    upwindOp N lam (constOne N) = constOne N := by
  ext i
  simp [upwindOp_apply, constOne_apply]

/-- Spatial mean projection is invariant under `upwindOp`: $A_\lambda(P_0 z) = P_0 z$. -/
theorem upwindOp_meanProj (N : ℕ) [NeZero N] (lam : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    upwindOp N lam (meanProj N z) = meanProj N z := by
  rw [meanProj_eq_spatialMean_smul_constOne, map_smul, upwindOp_constOne]

/-- Commutation of `(I - P_0)` with `upwindOp`:
$(I - P_0)(A_\lambda z) = A_\lambda((I - P_0)z)$. -/
theorem sub_meanProj_upwindOp (N : ℕ) [NeZero N] (lam : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (upwindOp N lam z) =
      upwindOp N lam
        ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) z) := by
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, meanProj_upwindOp,
    upwindOp_meanProj]

/-- Linear combination decomposition of `upwindOp`:
$A_\lambda z = (1 - \lambda) z + \lambda S z$. -/
theorem upwindOp_eq_smul_add_smul_fineShift (N : ℕ) [NeZero N] (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    upwindOp N lam z = (1 - lam) • z + lam • fineShift N z := by
  ext i
  rw [upwindOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, fineShift_apply]

/-- The downstream cyclic shift `fineShift N` is an isometry on `EuclideanSpace ℝ (Fin N)`:
$\|S z\|_2 = \|z\|_2$. -/
theorem norm_fineShift (N : ℕ) [NeZero N] (z : EuclideanSpace ℝ (Fin N)) :
    ‖fineShift N z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp_rw [fineShift_apply]
  exact Fintype.sum_equiv (Equiv.subRight (1 : Fin N)) _ _ fun _ ↦ rfl

/-- Exact algebraic $L^2$ dissipation identity for periodic first-order upwind (`sn-article.tex`,
lines 1553–1557):
$\|A_\lambda z\|_2^2 = \|z\|_2^2 - \lambda(1-\lambda)\|(I-S)z\|_2^2$. -/
theorem norm_upwindOp_sq (N : ℕ) [NeZero N] (lam : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    ‖upwindOp N lam z‖ ^ 2 =
      ‖z‖ ^ 2 -
        lam * (1 - lam) *
          ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - fineShift N) z‖ ^ 2 := by
  have hS : ‖fineShift N z‖ ^ 2 = ‖z‖ ^ 2 := by rw [norm_fineShift]
  have hdiff :
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - fineShift N) z‖ ^ 2 =
        2 * ‖z‖ ^ 2 - 2 * ⟪z, fineShift N z⟫ := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, norm_sub_sq_real, hS]
    ring
  have hinner : ⟪z, fineShift N z⟫ =
      ‖z‖ ^ 2 -
        2⁻¹ *
          ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - fineShift N) z‖ ^ 2 := by
    linarith [hdiff]
  rw [upwindOp_eq_smul_add_smul_fineShift, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hS,
    real_inner_smul_left, real_inner_smul_right, hinner]
  ring

end MeanProjectionAndDissipation

/-! ### Zero-mean Fourier contraction and coarse restriction bound -/

section FourierContraction

/-- Exact formula for `(decayRate N lam) ^ 2` for any `N : ℕ` and `lam : ℝ`. -/
theorem decayRate_sq (N : ℕ) (lam : ℝ) :
    (decayRate N lam) ^ 2 =
      1 - 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 := by
  rw [decayRate_def]
  have hlam : 4 * lam * (1 - lam) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * lam)]
  have hsin_sq : (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_le_one (Real.pi / (N : ℝ)), Real.neg_one_le_sin (Real.pi / (N : ℝ))]
  have hprod_le : 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ 1 :=
    (mul_le_mul hlam hsin_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact Real.sq_sqrt (sub_nonneg.mpr hprod_le)

/-- Nonnegativity and strict sub-unit bound `0 ≤ decayRate N lam < 1` for all `2 ≤ N` and
`0 < lam < 1`. -/
theorem decayRate_nonneg_lt_one (N : ℕ) (hN : 2 ≤ N) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    0 ≤ decayRate N lam ∧ decayRate N lam < 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hθ_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  have hθ_lt_pi : Real.pi / (N : ℝ) < Real.pi := by
    calc Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hN)
      _ < Real.pi := div_lt_self Real.pi_pos (by norm_num)
  have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcoeff_pos : 0 < 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) h0) (sub_pos.mpr h1)) (sq_pos_of_pos hsin_pos)
  refine ⟨by rw [decayRate_def]; exact Real.sqrt_nonneg _, ?_⟩
  rw [decayRate_def, Real.sqrt_lt' one_pos]
  linarith

/-- Strict positivity `0 < decayRate N lam` for `2 ≤ N`, `0 < lam < 1`, whenever
`N = 2 → lam ≠ 1/2`. -/
theorem decayRate_pos_of_ne_half (N : ℕ) (hN : 2 ≤ N) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hne : N = 2 → lam ≠ 1 / 2) : 0 < decayRate N lam := by
  rw [decayRate_def, Real.sqrt_pos]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hθ_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  have hθ_le : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hN)
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (N : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le (hθ_le.trans (by linarith [Real.pi_pos]))
  have hlam_le : 4 * lam * (1 - lam) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * lam)]
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have hlam_ne : lam ≠ 1 / 2 := hne rfl
    have h12 : 1 - 2 * lam ≠ 0 := fun h ↦ hlam_ne (by linarith)
    have hlam_lt : 4 * lam * (1 - lam) < 1 := by
      have hsq : 0 < (1 - 2 * lam) ^ 2 := sq_pos_of_ne_zero h12
      nlinarith
    have hsin_sq : (Real.sin (Real.pi / (2 : ℝ))) ^ 2 = 1 := by norm_num
    rw [Nat.cast_ofNat, hsin_sq, mul_one]
    linarith
  · have hθ_lt : Real.pi / (N : ℝ) < Real.pi / 2 := by
      apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
      exact_mod_cast (by omega : 2 < N)
    have hsin_lt : Real.sin (Real.pi / (N : ℝ)) < 1 := by
      calc Real.sin (Real.pi / (N : ℝ))
          < Real.sin (Real.pi / 2) :=
            Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hθ_le⟩
              ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ_lt
        _ = 1 := Real.sin_pi_div_two
    have hsin_sq_lt : (Real.sin (Real.pi / (N : ℝ))) ^ 2 < 1 := by nlinarith
    have hprod : 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 < 1 := by
      have hcoeff_nonneg : 0 ≤ 4 * lam * (1 - lam) :=
        mul_nonneg (mul_nonneg (by norm_num) h0.le) (sub_nonneg.mpr h1.le)
      nlinarith
    linarith

/-- Strict two-sided bounds `0 < decayRate N lam < 1` for `3 ≤ N` and `0 < lam < 1` (covering in
particular `N = P * r` with `P ≥ 2, r ≥ 2`, where `N ≥ 4`). -/
theorem decayRate_bounds (N : ℕ) (hN : 3 ≤ N) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    0 < decayRate N lam ∧ decayRate N lam < 1 :=
  ⟨decayRate_pos_of_ne_half N (by omega) h0 h1 (fun h ↦ by omega),
    (decayRate_nonneg_lt_one N (by omega) h0 h1).2⟩

/-- Boundary degeneracy at `N = 2` and `lam = 1 / 2`: `decayRate 2 (1 / 2) = 0`. -/
theorem decayRate_two_half : decayRate 2 (1 / 2) = 0 := by
  rw [decayRate_def]
  norm_num

private lemma norm_upwindEigenvalue_sq (N : ℕ) [NeZero N] (hN : 2 ≤ N) (lam : ℝ) (k : Fin N) :
    ‖Matrix.dftCirculantEigenvalue
        (Complex.ofReal ∘ (Pi.single 0 (1 - lam) + Pi.single (-1) lam)) k‖ ^ 2 =
      1 - 4 * lam * (1 - lam) * (Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2 := by
  have hcomp :
      Complex.ofReal ∘ (Pi.single (0 : Fin N) (1 - lam) + Pi.single (-1) lam) =
        Pi.single (0 : Fin N) ((1 - lam : ℝ) : ℂ) + Pi.single (-1) (lam : ℂ) := by
    ext j
    simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [hcomp, Matrix.dftCirculantEigenvalue_add, Matrix.dftCirculantEigenvalue_single_zero,
    Matrix.dftCirculantEigenvalue_single]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hneg_one_val : ((-1 : Fin N) : ℕ) = N - 1 := by
    have h1_lt : 1 < N := by omega
    rw [Fin.val_neg', Fin.val_one' (n := N), Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt (by omega)]
  have hneg_one_cast : ((-1 : Fin N) : ℂ) = (N : ℂ) - 1 := by
    rw [hneg_one_val, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hexp_eq :
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((-1 : Fin N) : ℂ) / (N : ℂ)) =
        Complex.exp ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) * Complex.I) := by
    rw [hneg_one_cast]
    have hsplit :
        -2 * Real.pi * Complex.I * (k : ℂ) * ((N : ℂ) - 1) / (N : ℂ) =
          ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I +
            ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hNne]
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq, Complex.exp_mul_I]
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
  have hval :
      ((1 - lam : ℝ) : ℂ) + (lam : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) =
        (((1 - lam + lam * Real.cos θ : ℝ) : ℂ) + ((lam * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hval, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcos : Real.cos θ = 1 - 2 * (Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2 := by
    have h2 : θ = 2 * (Real.pi * (k : ℝ) / (N : ℝ)) := by simp only [θ]; ring
    rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (N : ℝ))]
  have hsin : Real.sin θ =
      2 * Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) * Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) := by
    have h2 : θ = 2 * (Real.pi * (k : ℝ) / (N : ℝ)) := by simp only [θ]; ring
    rw [h2, Real.sin_two_mul]
  rw [hcos, hsin]
  linear_combination
    (4 * lam ^ 2 * Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2) *
      Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (N : ℝ))

private lemma sin_pi_div_le_sin_pi_mul_div (N : ℕ) [NeZero N] (hN : 2 ≤ N) {k : Fin N}
    (hk : k ≠ 0) :
    (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ (Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2 := by
  have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (by simpa using Fin.val_ne_of_ne hk)
  have hk_lt : k.1 < N := k.isLt
  let m : ℕ := min k.1 (N - k.1)
  have hm_ge : 1 ≤ m := by omega
  have hm_le : 2 * m ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm_le_real : (m : ℝ) ≤ (N : ℝ) / 2 := by
    have : (2 : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le
    linarith
  have h1_le_m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have h_lo : 0 ≤ Real.pi / (N : ℝ) := (div_pos Real.pi_pos hNpos).le
  have h_mid : Real.pi / (N : ℝ) ≤ Real.pi * (m : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff_of_pos_right hNpos]
    nlinarith [Real.pi_pos]
  have h_hi : Real.pi * (m : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
    rw [mul_div_assoc]
    calc Real.pi * ((m : ℝ) / (N : ℝ)) ≤ Real.pi * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
          rw [div_le_iff₀ hNpos]
          linarith
      _ = Real.pi / 2 := by ring
  have hsin_le : Real.sin (Real.pi / (N : ℝ)) ≤ Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h_hi h_mid
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (N : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h_lo (h_mid.trans (h_hi.trans (by linarith [Real.pi_pos])))
  have hsq : (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ (Real.sin (Real.pi * (m : ℝ) / (N : ℝ))) ^ 2 :=
    sq_le_sq' (by linarith) hsin_le
  have hsin_eq : Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) =
      Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) := by
    dsimp only [m]
    rcases min_cases k.1 (N - k.1) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · rw [hm_eq]
    · rw [hm_eq, Nat.cast_sub hk_lt.le]
      have harg : Real.pi * ((N : ℝ) - (k : ℝ)) / (N : ℝ) =
          Real.pi - Real.pi * (k : ℝ) / (N : ℝ) := by
        field_simp [hNpos.ne']
      rw [harg, Real.sin_pi_sub]
  rwa [← hsin_eq]

/-- Sharp zero-mean Fourier contraction for `upwindOp` (`sn-article.tex`, line 1579):
if `2 ≤ N`, `0 < lam < 1`, and `meanProj N v = 0`, then
`‖upwindOp N lam v‖ ≤ decayRate N lam * ‖v‖`. -/
theorem norm_upwindOp_le_decayRate_mul (N : ℕ) [NeZero N] (hN : 2 ≤ N) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) {v : EuclideanSpace ℝ (Fin N)} (hv : meanProj N v = 0) :
    ‖upwindOp N lam v‖ ≤ decayRate N lam * ‖v‖ := by
  let c : Fin N → ℝ := Pi.single 0 (1 - lam) + Pi.single (-1) lam
  let μ : Fin N → ℂ := Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ c)
  let uU : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨Matrix.dftMatrix N, Matrix.dftMatrix_mem_unitaryGroup N⟩
  let T : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv uU
  let vC : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Complex.ofReal ∘ v.ofLp)
  let w : EuclideanSpace ℂ (Fin N) := T.symm vC
  let yC : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Complex.ofReal ∘ (upwindOp N lam v).ofLp)
  have hvC_norm : ‖vC‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [vC, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hyC_norm : ‖yC‖ ^ 2 = ‖upwindOp N lam v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [yC, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hw_norm : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← hvC_norm]
    simp [w]
  have hw_mulVec : w.ofLp = (Matrix.dftMatrix N)ᴴ *ᵥ vC.ofLp := by
    have hinv : w = Matrix.UnitaryGroup.toLinearIsometryEquiv uU⁻¹ vC :=
      (Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply uU vC).symm
    rw [hinv, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl
  have hw_zero : w.ofLp 0 = 0 := by
    have hsum_v : ∑ i : Fin N, v.ofLp i = 0 := by
      have hsm : spatialMean v = 0 := (meanProj_eq_zero_iff_spatialMean_eq_zero N v).mp hv
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [spatialMean_def] at hsm
      exact (mul_eq_zero.mp hsm).resolve_left (inv_ne_zero hNne)
    rw [hw_mulVec, Matrix.mulVec, dotProduct]
    have hrow0 : ∀ j : Fin N, (Matrix.dftMatrix N)ᴴ 0 j = (Real.sqrt N : ℂ)⁻¹ := by
      intro j
      rw [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply]
      simp [RCLike.star_def]
    simp_rw [hrow0, ← Finset.mul_sum]
    have hsumC : ∑ j : Fin N, vC.ofLp j = 0 := by
      change ∑ j : Fin N, (v.ofLp j : ℂ) = 0
      rw [← Complex.ofReal_sum, hsum_v, Complex.ofReal_zero]
    rw [hsumC, mul_zero]
  have hyC_eq : yC = T (WithLp.toLp 2 fun k ↦ μ k * w.ofLp k) := by
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    ext i
    have hop_mul : (upwindOp N lam v).ofLp i = (Matrix.rowCirculant c *ᵥ v.ofLp) i := by
      rw [← upwindMatrix_eq_rowCirculant N lam]
      rfl
    have hmap_mulVec :
        ((Matrix.rowCirculant c *ᵥ v.ofLp) i : ℂ) =
          ((Matrix.rowCirculant c).map Complex.ofReal *ᵥ vC.ofLp) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vC]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have hcdt :
        ((Matrix.rowCirculant c).map Complex.ofReal *ᵥ vC.ofLp) i =
          (Matrix.dftMatrix N *ᵥ
            (Matrix.diagonal μ *ᵥ ((Matrix.dftMatrix N)ᴴ *ᵥ vC.ofLp))) i := by
      rw [Matrix.rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    change ((upwindOp N lam v).ofLp i : ℂ) = (Matrix.dftMatrix N *ᵥ fun k ↦ μ k * w.ofLp k) i
    rw [hop_mul, hmap_mulVec, hcdt, ← hw_mulVec]
    congr 1
    exact funext (Matrix.mulVec_diagonal μ w.ofLp)
  have hyC_sq : ‖upwindOp N lam v‖ ^ 2 = ∑ k : Fin N, ‖μ k‖ ^ 2 * ‖w.ofLp k‖ ^ 2 := by
    have hTnorm : ‖yC‖ = ‖WithLp.toLp 2 (fun k ↦ μ k * w.ofLp k)‖ := by
      rw [hyC_eq, T.norm_map]
    rw [← hyC_norm, hTnorm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_pow]
  have hrho_sq : (decayRate N lam) ^ 2 =
      1 - 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 :=
    decayRate_sq N lam
  have hterm_le : ∀ k : Fin N,
      ‖μ k‖ ^ 2 * ‖w.ofLp k‖ ^ 2 ≤ (decayRate N lam) ^ 2 * ‖w.ofLp k‖ ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [hw_zero]
    · have hmu_sq : ‖μ k‖ ^ 2 =
          1 - 4 * lam * (1 - lam) * (Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2 :=
        norm_upwindEigenvalue_sq N hN lam k
      have hsin_le := sin_pi_div_le_sin_pi_mul_div N hN hk
      have hcoeff_nonneg : 0 ≤ 4 * lam * (1 - lam) :=
        mul_nonneg (mul_nonneg (by norm_num) h0.le) (sub_nonneg.mpr h1.le)
      have hmu_le_rho : ‖μ k‖ ^ 2 ≤ (decayRate N lam) ^ 2 := by
        rw [hmu_sq, hrho_sq]
        nlinarith [hsin_le, hcoeff_nonneg]
      exact mul_le_mul_of_nonneg_right hmu_le_rho (sq_nonneg _)
  have hsum_le : ‖upwindOp N lam v‖ ^ 2 ≤ (decayRate N lam * ‖v‖) ^ 2 := by
    calc ‖upwindOp N lam v‖ ^ 2
        = ∑ k : Fin N, ‖μ k‖ ^ 2 * ‖w.ofLp k‖ ^ 2 := hyC_sq
      _ ≤ ∑ k : Fin N, (decayRate N lam) ^ 2 * ‖w.ofLp k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = (decayRate N lam) ^ 2 * ∑ k : Fin N, ‖w.ofLp k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (decayRate N lam) ^ 2 * ‖w‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
      _ = (decayRate N lam * ‖v‖) ^ 2 := by rw [hw_norm]; ring
  have h_nonneg : 0 ≤ decayRate N lam * ‖v‖ :=
    mul_nonneg (decayRate_nonneg_lt_one N hN h0 h1).1 (norm_nonneg v)
  exact (sq_le_sq₀ (norm_nonneg _) h_nonneg).mp hsum_le

/-- Coarse parent-average restriction operator norm bound (`sn-article.tex`, line 1593):
$\|R v\|_2 \le r^{-1/2} \|v\|_2$. -/
theorem norm_parentAvg_le (P r : ℕ) [NeZero r] (v : EuclideanSpace ℝ (Fin (P * r))) :
    ‖parentAvg P r v‖ ≤ (Real.sqrt r)⁻¹ * ‖v‖ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have h_lhs : ‖parentAvg P r v‖ ^ 2 =
      ((r : ℝ)⁻¹) ^ 2 * ∑ K : Fin P, (∑ j : Fin r, v.ofLp (finProdFinEquiv (K, j))) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [parentAvg_apply, mul_pow]
    rw [← Finset.mul_sum]
  have hsq : ‖parentAvg P r v‖ ^ 2 ≤ ((Real.sqrt r)⁻¹ * ‖v‖) ^ 2 := by
    have hcs : ∀ K : Fin P,
        (∑ j : Fin r, v.ofLp (finProdFinEquiv (K, j))) ^ 2 ≤
          (r : ℝ) * ∑ j : Fin r, (v.ofLp (finProdFinEquiv (K, j))) ^ 2 := by
      intro K
      simpa [Finset.card_univ, Fintype.card_fin] using
        (_root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
          (f := fun j ↦ v.ofLp (finProdFinEquiv (K, j))))
    have hsum_le :
        ∑ K : Fin P, (∑ j : Fin r, v.ofLp (finProdFinEquiv (K, j))) ^ 2 ≤
          (r : ℝ) * ‖v‖ ^ 2 := by
      calc ∑ K : Fin P, (∑ j : Fin r, v.ofLp (finProdFinEquiv (K, j))) ^ 2
          ≤ ∑ K : Fin P, (r : ℝ) * ∑ j : Fin r, (v.ofLp (finProdFinEquiv (K, j))) ^ 2 :=
            Finset.sum_le_sum fun K _ ↦ hcs K
        _ = (r : ℝ) * ∑ K : Fin P, ∑ j : Fin r, (v.ofLp (finProdFinEquiv (K, j))) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (r : ℝ) * ∑ p : Fin P × Fin r, (v.ofLp (finProdFinEquiv p)) ^ 2 := by
            rw [Fintype.sum_prod_type]
        _ = (r : ℝ) * ∑ idx : Fin (P * r), (v.ofLp idx) ^ 2 := by
            congr 1
            exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl
        _ = (r : ℝ) * ‖v‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    rw [h_lhs]
    calc ((r : ℝ)⁻¹) ^ 2 * ∑ K : Fin P, (∑ j : Fin r, v.ofLp (finProdFinEquiv (K, j))) ^ 2
        ≤ ((r : ℝ)⁻¹) ^ 2 * ((r : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = ((Real.sqrt r)⁻¹ * ‖v‖) ^ 2 := by
          rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt hr_pos.le]
          field_simp [hr_pos.ne']
  have hrhs_nonneg : 0 ≤ (Real.sqrt r)⁻¹ * ‖v‖ :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg v)
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq

/-- Parent restriction preserves the all-ones vector:
`parentAvg P r (constOne (P * r)) = constOne P`. -/
theorem parentAvg_constOne (P r : ℕ) [NeZero r] :
    parentAvg P r (constOne (P * r)) = constOne P := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  ext K
  rw [parentAvg_apply, constOne_apply]
  simp [constOne_apply, inv_mul_cancel₀ hr]

/-- Parent restriction of the fine-grid spatial mean projection equals the coarse constant vector
$\bar z \mathbf{1}_P$. -/
theorem parentAvg_meanProj (P r : ℕ) [NeZero r]
    (z : EuclideanSpace ℝ (Fin (P * r))) :
    parentAvg P r (meanProj (P * r) z) = spatialMean z • constOne P := by
  rw [meanProj_eq_spatialMean_smul_constOne, map_smul, parentAvg_constOne]

end FourierContraction

/-! ### Bounded-perturbation dissipative erasure (`thm:erasure`) -/

section DissipativeErasureTheorem

private lemma dissipative_erasure_nonconst (N : ℕ) [NeZero N] (hN : 2 ≤ N) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin N)) (eta : ℝ)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp N lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n)‖ ≤
        eta) :
    ∀ n, ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖ ≤
      decayRate N lam ^ n *
          ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖ +
        (1 - decayRate N lam ^ n) / (1 - decayRate N lam) * eta := by
  have hrho := decayRate_nonneg_lt_one N hN h0 h1
  set rho := decayRate N lam
  have h1_rho : 1 - rho ≠ 0 := sub_ne_zero.mpr (ne_of_gt hrho.2)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hv_succ :
        (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde (n + 1)) =
          upwindOp N lam
              ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)) +
            (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n) := by
      rw [h_step n, map_add, sub_meanProj_upwindOp]
    have h_op :
        ‖upwindOp N lam
            ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n))‖ ≤
          rho *
            ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖ :=
      norm_upwindOp_le_decayRate_mul N hN h0 h1 (meanProj_sub_meanProj N (z_tilde n))
    have h_step_le :
        ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde (n + 1))‖ ≤
          rho *
              ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
                (z_tilde n)‖ +
            eta := by
      rw [hv_succ]
      exact (norm_add_le _ _).trans (add_le_add h_op (h_eta n))
    have h_geom : rho * ((1 - rho ^ n) / (1 - rho)) + 1 = (1 - rho ^ (n + 1)) / (1 - rho) := by
      field_simp [h1_rho]
      ring
    calc ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde (n + 1))‖
        ≤ rho *
              ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
                (z_tilde n)‖ +
            eta := h_step_le
      _ ≤ rho *
              (rho ^ n *
                  ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
                    (z_tilde 0)‖ +
                (1 - rho ^ n) / (1 - rho) * eta) +
            eta :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih hrho.1) eta
      _ = rho ^ (n + 1) *
              ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
                (z_tilde 0)‖ +
            (rho * ((1 - rho ^ n) / (1 - rho)) + 1) * eta := by ring
      _ = rho ^ (n + 1) *
              ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
                (z_tilde 0)‖ +
            (1 - rho ^ (n + 1)) / (1 - rho) * eta := by rw [h_geom]

/-- Fine-grid bounded-perturbation dissipative decay and mean drift theorem (the general
$2 \le N$ fine-grid form of `thm:erasure`, `sn-article.tex`, lines 1492–1547). -/
theorem dissipative_erasure_fine (N : ℕ) [NeZero N] (hN : 2 ≤ N) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin N)) (eta eta_m : ℝ)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp N lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n)‖ ≤ eta)
    (h_etam : ∀ n, |spatialMean (delta n)| ≤ eta_m) :
    (0 ≤ decayRate N lam ∧ decayRate N lam < 1) ∧
    (∀ n, ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖ ≤
      decayRate N lam ^ n *
          ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖ +
        (1 - decayRate N lam ^ n) / (1 - decayRate N lam) * eta) ∧
    (∀ n, |spatialMean (z_tilde n) - spatialMean (z_tilde 0)| ≤ (n : ℝ) * eta_m) := by
  have hrho := decayRate_nonneg_lt_one N hN h0 h1
  have h_decay := dissipative_erasure_nonconst N hN h0 h1 z_tilde delta eta h_step h_eta
  have h_mean : ∀ n, |spatialMean (z_tilde n) - spatialMean (z_tilde 0)| ≤ (n : ℝ) * eta_m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmean_succ : spatialMean (z_tilde (n + 1)) =
          spatialMean (z_tilde n) + spatialMean (delta n) := by
        rw [h_step n, spatialMean_def]
        simp_rw [PiLp.add_apply, Finset.sum_add_distrib, mul_add]
        rw [← spatialMean_def, ← spatialMean_def, spatialMean_upwindOp]
      calc |spatialMean (z_tilde (n + 1)) - spatialMean (z_tilde 0)|
          = |(spatialMean (z_tilde n) - spatialMean (z_tilde 0)) + spatialMean (delta n)| := by
            rw [hmean_succ]; ring_nf
        _ ≤ |spatialMean (z_tilde n) - spatialMean (z_tilde 0)| + |spatialMean (delta n)| :=
            abs_add_le _ _
        _ ≤ (n : ℝ) * eta_m + eta_m := add_le_add ih (h_etam n)
        _ = ((n + 1 : ℕ) : ℝ) * eta_m := by push_cast; ring
  exact ⟨hrho, h_decay, h_mean⟩

/-- **Theorem (`thm:erasure`, Dissipative decay under bounded arithmetic perturbations)**
(`sn-article.tex`, lines 1492–1547): on the coarse/fine hierarchy with $N = Pr$, $P \ge 2$,
$r \ge 2$, and $0 < \lambda < 1$, proves $0 < \rho_N < 1$, contraction of the nonconstant
component $\|(I - P_0)\tilde z^n\|_2$, linear bound on mean drift
$|\bar{\tilde z}^n - \bar{\tilde z}^0|$, and coarse parent deviation bound
$\|R\tilde z^n - \bar{\tilde z}^n \mathbf{1}_P\|_2$. -/
theorem dissipative_erasure (P r : ℕ) [NeZero P] [NeZero r] (hP : 2 ≤ P) (hr : 2 ≤ r)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin (P * r))) (eta eta_m : ℝ)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp (P * r) lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin (P * r))) - meanProj (P * r))
          (delta n)‖ ≤
        eta)
    (h_etam : ∀ n, |spatialMean (delta n)| ≤ eta_m) :
    (0 < decayRate (P * r) lam ∧ decayRate (P * r) lam < 1) ∧
    (∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin (P * r))) - meanProj (P * r))
          (z_tilde n)‖ ≤
        decayRate (P * r) lam ^ n *
            ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin (P * r))) - meanProj (P * r))
              (z_tilde 0)‖ +
          (1 - decayRate (P * r) lam ^ n) / (1 - decayRate (P * r) lam) * eta) ∧
    (∀ n, |spatialMean (z_tilde n) - spatialMean (z_tilde 0)| ≤ (n : ℝ) * eta_m) ∧
    (∀ n, ‖parentAvg P r (z_tilde n) - spatialMean (z_tilde n) • constOne P‖ ≤
      (Real.sqrt r)⁻¹ *
        (decayRate (P * r) lam ^ n *
            ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin (P * r))) - meanProj (P * r))
              (z_tilde 0)‖ +
          (1 - decayRate (P * r) lam ^ n) / (1 - decayRate (P * r) lam) * eta)) := by
  have hN3 : 3 ≤ P * r := by nlinarith
  have hN2 : 2 ≤ P * r := by omega
  have hrho := decayRate_bounds (P * r) hN3 h0 h1
  have hfine := dissipative_erasure_fine (P * r) hN2 h0 h1 z_tilde delta eta eta_m
    h_step h_eta h_etam
  refine ⟨hrho, hfine.2.1, hfine.2.2, fun n ↦ ?_⟩
  have hdiff : parentAvg P r (z_tilde n) - spatialMean (z_tilde n) • constOne P =
      parentAvg P r
        ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin (P * r))) - meanProj (P * r))
          (z_tilde n)) := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, parentAvg_meanProj]
  rw [hdiff]
  calc ‖parentAvg P r
          ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin (P * r))) - meanProj (P * r))
            (z_tilde n))‖
      ≤ (Real.sqrt r)⁻¹ *
          ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin (P * r))) - meanProj (P * r))
            (z_tilde n)‖ :=
        norm_parentAvg_le P r _
    _ ≤ (Real.sqrt r)⁻¹ *
          (decayRate (P * r) lam ^ n *
              ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin (P * r))) - meanProj (P * r))
                (z_tilde 0)‖ +
            (1 - decayRate (P * r) lam ^ n) / (1 - decayRate (P * r) lam) * eta) :=
        mul_le_mul_of_nonneg_left (hfine.2.1 n) (inv_nonneg.mpr (Real.sqrt_nonneg _))

end DissipativeErasureTheorem

/-! ### Step-function flattening corollary -/

section StepFunctionFlattening

/-- Step-function initial condition $z^0 \in \mathbb{R}^N$ equal to `1` on `0 ≤ i < m` and
`0` on `m ≤ i < N`. -/
noncomputable def stepInit (N m : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ if i.1 < m then (1 : ℝ) else 0

/-- Definitional unfolding of `stepInit`. -/
theorem stepInit_def (N m : ℕ) :
    stepInit N m = WithLp.toLp 2 fun i ↦ if i.1 < m then (1 : ℝ) else 0 := by rfl

/-- Coordinatewise entry of `stepInit`. -/
@[simp, grind =]
theorem stepInit_apply {N : ℕ} (m : ℕ) (i : Fin N) :
    (stepInit N m).ofLp i = if i.1 < m then (1 : ℝ) else 0 := by rfl

private lemma sum_ite_lt_fin (N m : ℕ) (hm : m ≤ N) (a b : ℝ) :
    (∑ i : Fin N, if i.1 < m then a else b) = (m : ℝ) * a + ((N - m : ℕ) : ℝ) * b := by
  have hrange : (∑ i : Fin N, if i.1 < m then a else b) =
      ∑ i ∈ Finset.range N, if i < m then a else b :=
    Fin.sum_univ_eq_sum_range (fun i ↦ if i < m then a else b) N
  have hsplit : Finset.range N = Finset.range m ∪ Finset.Ico m N := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  rw [hrange, hsplit, Finset.sum_union hdisj]
  have h1 : (∑ i ∈ Finset.range m, if i < m then a else b) = (m : ℝ) * a := by
    rw [Finset.sum_congr rfl fun i hi ↦
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hi) h)]
    simp
  have h2 : (∑ i ∈ Finset.Ico m N, if i < m then a else b) = ((N - m : ℕ) : ℝ) * b := by
    rw [Finset.sum_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (Finset.mem_Ico.mp hi).1))]
    simp [Nat.card_Ico]
  rw [h1, h2]

/-- Spatial mean of the step-function initial state `stepInit N m` equals `m / N`. -/
theorem spatialMean_stepInit (N m : ℕ) (hN : 1 ≤ N) (hm : m ≤ N) :
    spatialMean (stepInit N m) = (m : ℝ) / (N : ℝ) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [spatialMean_def]
  simp_rw [stepInit_apply]
  rw [sum_ite_lt_fin N m hm 1 0]
  field_simp [hNne]
  ring

/-- Exact $L^2$ deviation of `stepInit N m` from its spatial mean (`sn-article.tex`, line 1612):
$\|z^0 - \alpha \mathbf{1}\|_2 = \sqrt{N\alpha(1-\alpha)}$ for $\alpha = m/N$. -/
theorem stepInit_sub_mean_norm (N m : ℕ) (hN : 1 ≤ N) (hm : m ≤ N) :
    let alpha : ℝ := (m : ℝ) / (N : ℝ)
    ‖stepInit N m - alpha • constOne N‖ = Real.sqrt ((N : ℝ) * alpha * (1 - alpha)) := by
  intro alpha
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm_eq : (m : ℝ) = (N : ℝ) * alpha := by
    simp only [alpha]
    field_simp [hNpos.ne']
  have hNm_eq : ((N - m : ℕ) : ℝ) = (N : ℝ) * (1 - alpha) := by
    rw [Nat.cast_sub hm, hm_eq]
    ring
  have hnorm_sq : ‖stepInit N m - alpha • constOne N‖ ^ 2 = (N : ℝ) * alpha * (1 - alpha) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : Fin N,
        ((stepInit N m - alpha • constOne N).ofLp i) ^ 2 =
          if i.1 < m then (1 - alpha) ^ 2 else alpha ^ 2 := by
      intro i
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, stepInit_apply, constOne_apply, mul_one]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [sum_ite_lt_fin N m hm ((1 - alpha) ^ 2) (alpha ^ 2), hm_eq, hNm_eq]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]

/-- Norm of the zero-mean projection `(I - P_0) (stepInit N m)`. -/
theorem norm_sub_meanProj_stepInit (N m : ℕ) (hN : 1 ≤ N) (hm : m ≤ N) :
    let alpha : ℝ := (m : ℝ) / (N : ℝ)
    ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (stepInit N m)‖ =
      Real.sqrt ((N : ℝ) * alpha * (1 - alpha)) := by
  intro alpha
  have hmean : meanProj N (stepInit N m) = alpha • constOne N := by
    rw [meanProj_eq_spatialMean_smul_constOne, spatialMean_stepInit N m hN hm]
  rw [LinearMap.sub_apply, LinearMap.id_apply, hmean]
  exact stepInit_sub_mean_norm N m hN hm

/-- **Corollary (Step-function flattening)** (`sn-article.tex`, lines 1597–1687): under the
bounded-perturbation model with initial mean $\bar{\tilde z}^0 = \alpha$ and initial nonconstant
norm bounded by $\sqrt{N\alpha(1-\alpha)}$, every component satisfies
$|\tilde z_i^n - \alpha| \le \rho_N^n \sqrt{N\alpha(1-\alpha)} + \frac{1-\rho_N^n}{1-\rho_N}\eta
+ n\eta_m$. -/
theorem stepFunction_flattening (N m : ℕ) [NeZero N] (hN : 2 ≤ N) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin N)) (eta eta_m : ℝ)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp N lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n)‖ ≤ eta)
    (h_etam : ∀ n, |spatialMean (delta n)| ≤ eta_m)
    (h_init_mean : spatialMean (z_tilde 0) = (m : ℝ) / (N : ℝ))
    (h_init_norm :
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖ ≤
        Real.sqrt ((N : ℝ) * ((m : ℝ) / (N : ℝ)) * (1 - (m : ℝ) / (N : ℝ)))) :
    let alpha : ℝ := (m : ℝ) / (N : ℝ)
    ∀ n (i : Fin N),
      |(z_tilde n).ofLp i - alpha| ≤
        decayRate N lam ^ n * Real.sqrt ((N : ℝ) * alpha * (1 - alpha)) +
          (1 - decayRate N lam ^ n) / (1 - decayRate N lam) * eta + (n : ℝ) * eta_m := by
  intro alpha n i
  have hfine := dissipative_erasure_fine N hN h0 h1 z_tilde delta eta eta_m h_step h_eta h_etam
  have hcomp_le : |(z_tilde n).ofLp i - spatialMean (z_tilde n)| ≤
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖ := by
    have hsub : (z_tilde n).ofLp i - spatialMean (z_tilde n) =
        ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
          (z_tilde n)).ofLp i := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, PiLp.sub_apply, meanProj_apply]
    rw [hsub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ i
  have hrho_pow_nonneg : 0 ≤ decayRate N lam ^ n := pow_nonneg hfine.1.1 n
  have hdev_le :
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖ ≤
        decayRate N lam ^ n * Real.sqrt ((N : ℝ) * alpha * (1 - alpha)) +
          (1 - decayRate N lam ^ n) / (1 - decayRate N lam) * eta := by
    calc ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖
        ≤ decayRate N lam ^ n *
              ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
                (z_tilde 0)‖ +
            (1 - decayRate N lam ^ n) / (1 - decayRate N lam) * eta := hfine.2.1 n
      _ ≤ decayRate N lam ^ n * Real.sqrt ((N : ℝ) * alpha * (1 - alpha)) +
            (1 - decayRate N lam ^ n) / (1 - decayRate N lam) * eta :=
          add_le_add_left (mul_le_mul_of_nonneg_left h_init_norm hrho_pow_nonneg) _
  have hmean_le : |spatialMean (z_tilde n) - alpha| ≤ (n : ℝ) * eta_m := by
    dsimp only [alpha]
    rw [← h_init_mean]
    exact hfine.2.2 n
  calc |(z_tilde n).ofLp i - alpha|
      ≤ |(z_tilde n).ofLp i - spatialMean (z_tilde n)| + |spatialMean (z_tilde n) - alpha| :=
        abs_sub_le _ _ _
    _ ≤ ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖ +
          |spatialMean (z_tilde n) - alpha| :=
        add_le_add hcomp_le le_rfl
    _ ≤ (decayRate N lam ^ n * Real.sqrt ((N : ℝ) * alpha * (1 - alpha)) +
          (1 - decayRate N lam ^ n) / (1 - decayRate N lam) * eta) + (n : ℝ) * eta_m :=
        add_le_add hdev_le hmean_le

/-- Specialization of `stepFunction_flattening` to the exact initial step profile
`z_tilde 0 = stepInit N m`. -/
theorem stepFunction_flattening_exactInit (N m : ℕ) [NeZero N] (hN : 2 ≤ N) (hm : m ≤ N)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin N)) (eta eta_m : ℝ)
    (h_init : z_tilde 0 = stepInit N m)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp N lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n)‖ ≤ eta)
    (h_etam : ∀ n, |spatialMean (delta n)| ≤ eta_m) :
    let alpha : ℝ := (m : ℝ) / (N : ℝ)
    ∀ n (i : Fin N),
      |(z_tilde n).ofLp i - alpha| ≤
        decayRate N lam ^ n * Real.sqrt ((N : ℝ) * alpha * (1 - alpha)) +
          (1 - decayRate N lam ^ n) / (1 - decayRate N lam) * eta + (n : ℝ) * eta_m := by
  have hN1 : 1 ≤ N := by omega
  have h_init_mean : spatialMean (z_tilde 0) = (m : ℝ) / (N : ℝ) := by
    rw [h_init]
    exact spatialMean_stepInit N m hN1 hm
  have h_init_norm :
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖ ≤
        Real.sqrt ((N : ℝ) * ((m : ℝ) / (N : ℝ)) * (1 - (m : ℝ) / (N : ℝ))) := by
    rw [h_init]
    exact (norm_sub_meanProj_stepInit N m hN1 hm).le
  exact stepFunction_flattening N m hN h0 h1 z_tilde delta eta eta_m h_step h_eta h_etam
    h_init_mean h_init_norm

end StepFunctionFlattening

/-! ### Erasure time, grid dependence, and the nondissipative endpoint `λ = 1` -/

section ErasureTimeAndEndpoint

/-- General erasure-time tolerance bound assuming `0 < decayRate N lam` (`rem:erasure-time`,
`sn-article.tex`, lines 1690–1708). -/
theorem erasure_time_bound_of_pos_decayRate (N : ℕ) [NeZero N] (hN : 2 ≤ N) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hrho_pos : 0 < decayRate N lam)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin N)) (eta zeta : ℝ)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp N lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n)‖ ≤ eta)
    (hE0 :
      0 < ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖)
    (hzeta : eta / (1 - decayRate N lam) < zeta)
    (n : ℕ)
    (hn :
      Real.log
          (‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖ /
            (zeta - eta / (1 - decayRate N lam))) /
          (-Real.log (decayRate N lam)) ≤
        (n : ℝ)) :
    ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖ ≤
      zeta := by
  set rho := decayRate N lam
  set E0 := ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖
  set Efloor := eta / (1 - rho)
  have hrho_lt : rho < 1 := (decayRate_nonneg_lt_one N hN h0 h1).2
  have heta_nonneg : 0 ≤ eta := (norm_nonneg _).trans (h_eta 0)
  have h1_rho_pos : 0 < 1 - rho := sub_pos.mpr hrho_lt
  have hEfloor_nonneg : 0 ≤ Efloor := div_nonneg heta_nonneg h1_rho_pos.le
  have hgap_pos : 0 < zeta - Efloor := sub_pos.mpr hzeta
  have hneg_log_pos : 0 < -Real.log rho := neg_pos.mpr (Real.log_neg hrho_pos hrho_lt)
  have hlog_mul : Real.log (E0 / (zeta - Efloor)) ≤ (n : ℝ) * (-Real.log rho) :=
    (div_le_iff₀ hneg_log_pos).mp hn
  have hlog_prod : Real.log (rho ^ n * E0) ≤ Real.log (zeta - Efloor) := by
    rw [Real.log_mul (pow_pos hrho_pos n).ne' hE0.ne', Real.log_pow]
    rw [Real.log_div hE0.ne' hgap_pos.ne'] at hlog_mul
    linarith
  have hterm_le : rho ^ n * E0 ≤ zeta - Efloor :=
    (Real.log_le_log_iff (mul_pos (pow_pos hrho_pos n) hE0) hgap_pos).mp hlog_prod
  have hdecay := dissipative_erasure_nonconst N hN h0 h1 z_tilde delta eta h_step h_eta n
  have hfloor_bound : (1 - rho ^ n) / (1 - rho) * eta ≤ Efloor := by
    have h1_le : 1 - rho ^ n ≤ 1 := sub_le_self 1 (pow_nonneg hrho_pos.le n)
    calc (1 - rho ^ n) / (1 - rho) * eta
        = (1 - rho ^ n) * Efloor := by simp only [Efloor]; ring
      _ ≤ 1 * Efloor := mul_le_mul_of_nonneg_right h1_le hEfloor_nonneg
      _ = Efloor := one_mul Efloor
  calc ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖
      ≤ rho ^ n * E0 + (1 - rho ^ n) / (1 - rho) * eta := hdecay
    _ ≤ (zeta - Efloor) + Efloor := add_le_add hterm_le hfloor_bound
    _ = zeta := by ring

/-- **Remark (`rem:erasure-time`, Erasure time bound)** (`sn-article.tex`, lines 1690–1708):
for $N \ge 3$ and $0 < \lambda < 1$, if $E_0 > 0$, $\zeta > E_{\mathrm{floor}}$, and
$n \ge \log(E_0 / (\zeta - E_{\mathrm{floor}})) / (-\log \rho_N)$, then
$\|(I - P_0)\tilde z^n\|_2 \le \zeta$. -/
theorem erasure_time_bound (N : ℕ) [NeZero N] (hN : 3 ≤ N) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin N)) (eta zeta : ℝ)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp N lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n)‖ ≤ eta)
    (hE0 :
      0 < ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖)
    (hzeta : eta / (1 - decayRate N lam) < zeta)
    (n : ℕ)
    (hn :
      Real.log
          (‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖ /
            (zeta - eta / (1 - decayRate N lam))) /
          (-Real.log (decayRate N lam)) ≤
        (n : ℝ)) :
    ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖ ≤
      zeta :=
  erasure_time_bound_of_pos_decayRate N (by omega) h0 h1 (decayRate_bounds N hN h0 h1).1
    z_tilde delta eta zeta h_step h_eta hE0 hzeta n hn

/-- Degenerate `E_0 = 0` case of the erasure-time tolerance bound: if
$\|(I - P_0)\tilde z^0\|_2 = 0$ and $\eta / (1 - \rho_N) \le \zeta$, then
$\|(I - P_0)\tilde z^n\|_2 \le \zeta$ for all $n$. -/
theorem erasure_time_bound_zero_init (N : ℕ) [NeZero N] (hN : 2 ≤ N) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin N)) (eta zeta : ℝ)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp N lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n)‖ ≤ eta)
    (hE0 :
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖ = 0)
    (hzeta : eta / (1 - decayRate N lam) ≤ zeta) (n : ℕ) :
    ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖ ≤
      zeta := by
  have hrho := decayRate_nonneg_lt_one N hN h0 h1
  have heta_nonneg : 0 ≤ eta := (norm_nonneg _).trans (h_eta 0)
  have h1_rho_pos : 0 < 1 - decayRate N lam := sub_pos.mpr hrho.2
  have hEfloor_nonneg : 0 ≤ eta / (1 - decayRate N lam) := div_nonneg heta_nonneg h1_rho_pos.le
  have hdecay := dissipative_erasure_nonconst N hN h0 h1 z_tilde delta eta h_step h_eta n
  rw [hE0, mul_zero, zero_add] at hdecay
  have h1_le : 1 - decayRate N lam ^ n ≤ 1 := sub_le_self 1 (pow_nonneg hrho.1 n)
  calc ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde n)‖
      ≤ (1 - decayRate N lam ^ n) / (1 - decayRate N lam) * eta := hdecay
    _ = (1 - decayRate N lam ^ n) * (eta / (1 - decayRate N lam)) := by ring
    _ ≤ 1 * (eta / (1 - decayRate N lam)) := mul_le_mul_of_nonneg_right h1_le hEfloor_nonneg
    _ ≤ zeta := by linarith

private lemma one_sub_decayRate_identity (N : ℕ) (lam : ℝ) :
    (1 - decayRate N lam) * (1 + decayRate N lam) =
      4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 := by
  rw [decayRate_def]
  have hlam : 4 * lam * (1 - lam) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * lam)]
  have hsin_sq : (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_le_one (Real.pi / (N : ℝ)), Real.neg_one_le_sin (Real.pi / (N : ℝ))]
  have hprod_le : 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ 1 :=
    (mul_le_mul hlam hsin_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsq : (Real.sqrt (1 - 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2)) ^ 2 =
      1 - 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hprod_le)
  linarith [hsq]

private lemma decayRate_le_one_of_nonneg (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    0 ≤ decayRate N lam ∧ decayRate N lam ≤ 1 := by
  rw [decayRate_def]
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
  have hnonneg : 0 ≤ 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.mpr h1)) (sq_nonneg _)
  linarith

/-- Trigonometric lower bound on `1 - decayRate N lam`:
$2\lambda(1-\lambda)\sin^2(\pi/N) \le 1 - \rho_N$. -/
theorem one_sub_decayRate_ge_sin (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    2 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ 1 - decayRate N lam := by
  have hid := one_sub_decayRate_identity N lam
  have hbd := decayRate_le_one_of_nonneg N h0 h1
  have hle2 : 1 + decayRate N lam ≤ 2 := by linarith [hbd.2]
  have hnonneg : 0 ≤ 1 - decayRate N lam := sub_nonneg.mpr hbd.2
  nlinarith [hid, hle2, hnonneg]

/-- Trigonometric upper bound on `1 - decayRate N lam`:
$1 - \rho_N \le 4\lambda(1-\lambda)\sin^2(\pi/N)$. -/
theorem one_sub_decayRate_le_sin (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    1 - decayRate N lam ≤ 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 := by
  have hid := one_sub_decayRate_identity N lam
  have hbd := decayRate_le_one_of_nonneg N h0 h1
  have hge1 : 1 ≤ 1 + decayRate N lam := by linarith [hbd.1]
  have hnonneg : 0 ≤ 1 - decayRate N lam := sub_nonneg.mpr hbd.2
  nlinarith [hid, hge1, hnonneg]

/-- Explicit grid-dependent lower bound on `1 - decayRate N lam` via Jordan's inequality
(`2 ≤ N`): $8\lambda(1-\lambda) / N^2 \le 1 - \rho_N$. -/
theorem one_sub_decayRate_ge_div_sq (N : ℕ) (hN : 2 ≤ N) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    8 * lam * (1 - lam) / (N : ℝ) ^ 2 ≤ 1 - decayRate N lam := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hθ_nonneg : 0 ≤ Real.pi / (N : ℝ) := (div_pos Real.pi_pos hNpos).le
  have hθ_le : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hN)
  have hjordan : 2 / (N : ℝ) ≤ Real.sin (Real.pi / (N : ℝ)) := by
    have h := Real.mul_le_sin hθ_nonneg hθ_le
    have heq : 2 / Real.pi * (Real.pi / (N : ℝ)) = 2 / (N : ℝ) := by
      field_simp [Real.pi_ne_zero, hNpos.ne']
    linarith [h, heq]
  have hsq : (2 / (N : ℝ)) ^ 2 ≤ (Real.sin (Real.pi / (N : ℝ))) ^ 2 :=
    sq_le_sq' (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le]) hjordan
  have hcoeff : 0 ≤ 2 * lam * (1 - lam) :=
    mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.mpr h1)
  have h_eq : 8 * lam * (1 - lam) / (N : ℝ) ^ 2 = 2 * lam * (1 - lam) * (2 / (N : ℝ)) ^ 2 := by
    ring
  calc 8 * lam * (1 - lam) / (N : ℝ) ^ 2
      = 2 * lam * (1 - lam) * (2 / (N : ℝ)) ^ 2 := h_eq
    _ ≤ 2 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hcoeff
    _ ≤ 1 - decayRate N lam := one_sub_decayRate_ge_sin N h0 h1

/-- Explicit grid-dependent upper bound on `1 - decayRate N lam`:
$1 - \rho_N \le 4\pi^2 \lambda(1-\lambda) / N^2$. -/
theorem one_sub_decayRate_le_div_sq (N : ℕ) (hN : 1 ≤ N) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    1 - decayRate N lam ≤ 4 * Real.pi ^ 2 * lam * (1 - lam) / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hθ_nonneg : 0 ≤ Real.pi / (N : ℝ) := (div_pos Real.pi_pos hNpos).le
  have hθ_le_pi : Real.pi / (N : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast hN)
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (N : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg hθ_le_pi
  have hsin_le : Real.sin (Real.pi / (N : ℝ)) ≤ Real.pi / (N : ℝ) := Real.sin_le hθ_nonneg
  have hsq : (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ (Real.pi / (N : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) hsin_le
  have hcoeff : 0 ≤ 4 * lam * (1 - lam) :=
    mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.mpr h1)
  have h_eq : 4 * lam * (1 - lam) * (Real.pi / (N : ℝ)) ^ 2 =
      4 * Real.pi ^ 2 * lam * (1 - lam) / (N : ℝ) ^ 2 := by ring
  calc 1 - decayRate N lam
      ≤ 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2 :=
        one_sub_decayRate_le_sin N h0 h1
    _ ≤ 4 * lam * (1 - lam) * (Real.pi / (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hcoeff
    _ = 4 * Real.pi ^ 2 * lam * (1 - lam) / (N : ℝ) ^ 2 := h_eq

open scoped Topology in
/-- Asymptotic grid scaling (`rem:erasure-time`, `sn-article.tex`, line 1711):
$1 - \rho_N \sim \frac{2\pi^2 \lambda(1 - \lambda)}{N^2}$ as $N \to \infty$. -/
theorem tendsto_one_sub_decayRate_div {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 - decayRate N lam) / (2 * Real.pi ^ 2 * lam * (1 - lam) / (N : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
  have hθ_tendsto : Filter.Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hθ_ne : ∀ᶠ N : ℕ in Filter.atTop, Real.pi / (N : ℝ) ≠ 0 := by
    rw [Filter.eventually_atTop]
    exact ⟨1, fun N hN ↦ div_ne_zero Real.pi_ne_zero (by exact_mod_cast (by omega : N ≠ 0))⟩
  have hθ_within :
      Filter.Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) Filter.atTop
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθ_tendsto, hθ_ne⟩
  have hsinc :
      Filter.Tendsto (fun N : ℕ ↦ Real.sin (Real.pi / (N : ℝ)) / (Real.pi / (N : ℝ)))
        Filter.atTop (nhds 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hθ_within
  have hsinc_sq :
      Filter.Tendsto (fun N : ℕ ↦ (Real.sin (Real.pi / (N : ℝ)) / (Real.pi / (N : ℝ))) ^ 2)
        Filter.atTop (nhds 1) := by
    simpa using hsinc.pow 2
  have hsin_sq_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ (Real.sin (Real.pi / (N : ℝ))) ^ 2) Filter.atTop (nhds 0) := by
    simpa using (Real.continuous_sin.tendsto 0 |>.comp hθ_tendsto).pow 2
  have hrho_tendsto : Filter.Tendsto (fun N : ℕ ↦ decayRate N lam) Filter.atTop (nhds 1) := by
    simp_rw [decayRate_def]
    have hinner : Filter.Tendsto
        (fun N : ℕ ↦ 1 - 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hsin_sq_tendsto)
    simpa using Filter.Tendsto.sqrt hinner
  have hfac :
      Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / (1 + decayRate N lam)) Filter.atTop (nhds 1) := by
    have hdenom : Filter.Tendsto (fun N : ℕ ↦ 1 + decayRate N lam) Filter.atTop (nhds (1 + 1)) :=
      tendsto_const_nhds.add hrho_tendsto
    rw [one_add_one_eq_two] at hdenom
    have hq : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / (1 + decayRate N lam))
        Filter.atTop (nhds (2 / 2)) :=
      tendsto_const_nhds.div hdenom (by norm_num)
    rwa [div_self (by norm_num)] at hq
  have hprod :
      Filter.Tendsto (fun N : ℕ ↦
          ((2 : ℝ) / (1 + decayRate N lam)) *
            (Real.sin (Real.pi / (N : ℝ)) / (Real.pi / (N : ℝ))) ^ 2)
        Filter.atTop (nhds 1) := by
    simpa using hfac.mul hsinc_sq
  refine hprod.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun N _hN ↦ ?_⟩
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hlam_ne : lam ≠ 0 := h0.ne'
  have h1lam_ne : 1 - lam ≠ 0 := (sub_pos.mpr h1).ne'
  have hbd := decayRate_le_one_of_nonneg N h0.le h1.le
  have h1p_ne : 1 + decayRate N lam ≠ 0 := by linarith [hbd.1]
  have hid := one_sub_decayRate_identity N lam
  have h1sub : 1 - decayRate N lam =
      (4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2) / (1 + decayRate N lam) :=
    eq_div_of_mul_eq h1p_ne hid
  rw [h1sub]
  field_simp [hNne, Real.pi_ne_zero, hlam_ne, h1lam_ne, h1p_ne]
  ring

private lemma log_ratio_div_neg_log_le_step_scaling (N : ℕ) (hN : 3 ≤ N) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) {E0 Efloor zeta : ℝ}
    (hgap : 0 < zeta - Efloor) (hE0 : zeta - Efloor ≤ E0) :
    Real.log (E0 / (zeta - Efloor)) / (-Real.log (decayRate N lam)) ≤
      (N : ℝ) ^ 2 / (8 * lam * (1 - lam)) * Real.log (E0 / (zeta - Efloor)) := by
  have hrho := decayRate_bounds N hN h0 h1
  have hlog_nonneg : 0 ≤ Real.log (E0 / (zeta - Efloor)) :=
    Real.log_nonneg ((one_le_div hgap).mpr hE0)
  have hneg_log_ge : 1 - decayRate N lam ≤ -Real.log (decayRate N lam) := by
    have hlog := Real.log_le_sub_one_of_pos hrho.1
    linarith
  have hgrid_lb := one_sub_decayRate_ge_div_sq N (by omega) h0.le h1.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hden_pos : 0 < 8 * lam * (1 - lam) / (N : ℝ) ^ 2 :=
    div_pos (mul_pos (mul_pos (by norm_num) h0) (sub_pos.mpr h1)) (sq_pos_of_pos hNpos)
  have hle_neg_log : 8 * lam * (1 - lam) / (N : ℝ) ^ 2 ≤ -Real.log (decayRate N lam) :=
    hgrid_lb.trans hneg_log_ge
  have hinv_le : (-Real.log (decayRate N lam))⁻¹ ≤ (8 * lam * (1 - lam) / (N : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ hden_pos hle_neg_log
  have hinv_eq : (8 * lam * (1 - lam) / (N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ 2 / (8 * lam * (1 - lam)) := by
    rw [inv_div]
  rw [div_eq_mul_inv]
  calc Real.log (E0 / (zeta - Efloor)) * (-Real.log (decayRate N lam))⁻¹
      ≤ Real.log (E0 / (zeta - Efloor)) * (8 * lam * (1 - lam) / (N : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le hlog_nonneg
    _ = (N : ℝ) ^ 2 / (8 * lam * (1 - lam)) * Real.log (E0 / (zeta - Efloor)) := by
        rw [hinv_eq, mul_comm]

/-- Explicit $O(N^2 / [\lambda(1 - \lambda)] \log(E_0 / (\zeta - E_{\mathrm{floor}})))$
step-count bound (`rem:erasure-time`, `sn-article.tex`, lines 1717–1725): for $N \ge 3$,
$0 < \lambda < 1$, and $\zeta - E_{\mathrm{floor}} \le E_0$, bounds the logarithmic erasure-step
threshold by $\frac{N^2}{8\lambda(1-\lambda)} \log\frac{E_0}{\zeta - E_{\mathrm{floor}}}$ and
guarantees $\|(I - P_0)\tilde z^n\|_2 \le \zeta$ for every step $n$ above that threshold. -/
theorem erasure_time_step_scaling (N : ℕ) [NeZero N] (hN : 3 ≤ N) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin N)) (eta zeta : ℝ)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp N lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n)‖ ≤ eta)
    (hzeta : eta / (1 - decayRate N lam) < zeta)
    (hE0_ge :
      zeta - eta / (1 - decayRate N lam) ≤
        ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖) :
    let E0 : ℝ :=
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖
    let Efloor : ℝ := eta / (1 - decayRate N lam)
    Real.log (E0 / (zeta - Efloor)) / (-Real.log (decayRate N lam)) ≤
        (N : ℝ) ^ 2 / (8 * lam * (1 - lam)) * Real.log (E0 / (zeta - Efloor)) ∧
      ∀ n : ℕ,
        (N : ℝ) ^ 2 / (8 * lam * (1 - lam)) * Real.log (E0 / (zeta - Efloor)) ≤ (n : ℝ) →
          ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
              (z_tilde n)‖ ≤
            zeta := by
  intro E0 Efloor
  have hgap : 0 < zeta - Efloor := sub_pos.mpr hzeta
  have hE0_pos : 0 < E0 := hgap.trans_le hE0_ge
  have hscale := log_ratio_div_neg_log_le_step_scaling N hN h0 h1 hgap hE0_ge
  refine ⟨hscale, fun n hn ↦ ?_⟩
  exact erasure_time_bound N hN h0 h1 z_tilde delta eta zeta h_step h_eta hE0_pos hzeta n
    (hscale.trans hn)

/-- Physical-time erasure scaling (`rem:erasure-time`, `sn-article.tex`, lines 1728–1746):
with $h = L_{\mathrm{dom}} / N$ and $\Delta t = \lambda h / a = \lambda L_{\mathrm{dom}} / (aN)$,
bounds the physical erasure time by
$\frac{L_{\mathrm{dom}} N}{8 a (1 - \lambda)} \log\frac{E_0}{\zeta - E_{\mathrm{floor}}}$ and
guarantees $\|(I - P_0)\tilde z^n\|_2 \le \zeta$ once $n \Delta t$ exceeds that threshold. -/
theorem erasure_time_physical_scaling (N : ℕ) [NeZero N] (hN : 3 ≤ N) {lam L_dom a : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hL : 0 < L_dom) (ha : 0 < a)
    (z_tilde delta : ℕ → EuclideanSpace ℝ (Fin N)) (eta zeta : ℝ)
    (h_step : ∀ n, z_tilde (n + 1) = upwindOp N lam (z_tilde n) + delta n)
    (h_eta : ∀ n,
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (delta n)‖ ≤ eta)
    (hzeta : eta / (1 - decayRate N lam) < zeta)
    (hE0_ge :
      zeta - eta / (1 - decayRate N lam) ≤
        ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖) :
    let E0 : ℝ :=
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) (z_tilde 0)‖
    let Efloor : ℝ := eta / (1 - decayRate N lam)
    let dt : ℝ := lam * (L_dom / (N : ℝ)) / a
    (Real.log (E0 / (zeta - Efloor)) / (-Real.log (decayRate N lam))) * dt ≤
        L_dom * (N : ℝ) / (8 * a * (1 - lam)) * Real.log (E0 / (zeta - Efloor)) ∧
      ∀ n : ℕ,
        L_dom * (N : ℝ) / (8 * a * (1 - lam)) * Real.log (E0 / (zeta - Efloor)) ≤
            (n : ℝ) * dt →
          ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
              (z_tilde n)‖ ≤
            zeta := by
  intro E0 Efloor dt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdt_pos : 0 < dt := div_pos (mul_pos h0 (div_pos hL hNpos)) ha
  have hstep :=
    erasure_time_step_scaling N hN h0 h1 z_tilde delta eta zeta h_step h_eta hzeta hE0_ge
  have heq : (N : ℝ) ^ 2 / (8 * lam * (1 - lam)) * Real.log (E0 / (zeta - Efloor)) * dt =
      L_dom * (N : ℝ) / (8 * a * (1 - lam)) * Real.log (E0 / (zeta - Efloor)) := by
    simp only [dt]
    have hlam_ne : lam ≠ 0 := h0.ne'
    have h1lam_ne : 1 - lam ≠ 0 := (sub_pos.mpr h1).ne'
    field_simp [hNpos.ne', ha.ne', hlam_ne, h1lam_ne]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · calc (Real.log (E0 / (zeta - Efloor)) / (-Real.log (decayRate N lam))) * dt
        ≤ ((N : ℝ) ^ 2 / (8 * lam * (1 - lam)) * Real.log (E0 / (zeta - Efloor))) * dt :=
          mul_le_mul_of_nonneg_right hstep.1 hdt_pos.le
      _ = L_dom * (N : ℝ) / (8 * a * (1 - lam)) * Real.log (E0 / (zeta - Efloor)) := heq
  · rw [← heq] at hn
    exact hstep.2 n (le_of_mul_le_mul_right hn hdt_pos)

/-- At the Courant endpoint $\lambda = 1$, `upwindOp N 1` equals the exact cyclic shift
`fineShift N` (`sn-article.tex`, lines 1750–1753). -/
theorem upwindOp_one_eq_fineShift (N : ℕ) [NeZero N] : upwindOp N 1 = fineShift N := by
  ext z i
  rw [upwindOp_apply, fineShift_apply]
  ring

/-- At $\lambda = 1$, `upwindOp N 1` is isometric: `‖upwindOp N 1 z‖ = ‖z‖`. -/
theorem norm_upwindOp_one (N : ℕ) [NeZero N] (z : EuclideanSpace ℝ (Fin N)) :
    ‖upwindOp N 1 z‖ = ‖z‖ := by
  rw [upwindOp_one_eq_fineShift, norm_fineShift]

/-- Coordinatewise cyclic translation of iterated `upwindOp N 1`:
$((A_1^n) z)_i = z_{i - n \bmod N}$. -/
theorem upwindOp_one_pow_apply (N : ℕ) [NeZero N] (n : ℕ) (z : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    ((upwindOp N 1 ^ n) z).ofLp i = z.ofLp (i - Fin.ofNat N n) := by
  rw [upwindOp_one_eq_fineShift]
  induction n generalizing i with
  | zero =>
    have hz : Fin.ofNat N 0 = 0 := Fin.ext (Nat.zero_mod N)
    rw [pow_zero, one_apply_eq_self, hz, sub_zero]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, fineShift_apply, ih (i - 1)]
    refine congrArg z.ofLp ?_
    have hsucc : Fin.ofNat N (n + 1) = Fin.ofNat N n + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' (n := N)]
      change (n + 1) % N = (n % N + 1 % N) % N
      simp [Nat.add_mod]
    rw [hsucc, sub_sub, add_comm (1 : Fin N)]

/-- At $\lambda = 1$, the nonconstant $L^2$ norm $\|(I - P_0)(A_1^n z)\|_2$ is exactly conserved
for every step $n$. -/
theorem norm_sub_meanProj_upwindOp_one_pow (N : ℕ) [NeZero N] (n : ℕ)
    (z : EuclideanSpace ℝ (Fin N)) :
    ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
        ((upwindOp N 1 ^ n) z)‖ =
      ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N) z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, sub_meanProj_upwindOp, norm_upwindOp_one, ih]

/-- **Remark ($\lambda = 1$ nondissipative shift)** (`sn-article.tex`, lines 1750–1753):
at $\lambda = 1$, the step profile `stepInit N m` translates purely cyclically without numerical
flattening, preserving its nonconstant $L^2$ norm $\sqrt{N\alpha(1-\alpha)}$ for all $n$. -/
theorem stepInit_shift_invariant_at_one (N m n : ℕ) [NeZero N] (hm : m ≤ N) :
    (∀ i : Fin N, ((upwindOp N 1 ^ n) (stepInit N m)).ofLp i =
      (stepInit N m).ofLp (i - Fin.ofNat N n)) ∧
    ‖(LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) - meanProj N)
        ((upwindOp N 1 ^ n) (stepInit N m))‖ =
      Real.sqrt ((N : ℝ) * ((m : ℝ) / (N : ℝ)) * (1 - (m : ℝ) / (N : ℝ))) := by
  refine ⟨fun i ↦ upwindOp_one_pow_apply N n (stepInit N m) i, ?_⟩
  rw [norm_sub_meanProj_upwindOp_one_pow]
  exact norm_sub_meanProj_stepInit N m (NeZero.pos N) hm

end ErasureTimeAndEndpoint

end Papers.arxiv_2608_08633
