module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolu Wang, Jiang Hu, Hoi-To Wai,
   "Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation",
   arXiv:2608.04406, https://arxiv.org/abs/2608.04406. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04406.Defs

import PaperLib.Analysis.Matrix.GrassmannMultiplier
import PaperLib.Analysis.Matrix.MetricProjection
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.Polar.Finite
import TauCeti.Analysis.Matrix.Frobenius

/-!
# One-Step Analysis for GRASSIA

Shift-invariant Lipschitz continuity of component Grassmannian Riemannian gradients, spectral and
Frobenius bounds on component and aggregated directions, polar step injectivity and Grassmann
logarithm domain membership, geodesic step bounds, second-order Grassmann logarithm decomposition,
Grassmannian second-order Taylor inequality, and delayed one-step descent from Section 3.2 and
Appendix B of `grassia-arxiv.tex` (`arXiv:2608.04406`).

## Main declarations

* `compRiemGrad_lipschitz`: `‖grad F_i(W) - grad F_i(W')‖_F ≤ 6 ν_i ‖W - W'‖_F` on `St(d, k)`.
* `compRiemGrad_spectralNorm_le`, `compRiemGrad_norm_le`, `totalRiemGrad_spectralNorm_le`,
  `totalRiemGrad_norm_le`, `GrassiaTrajectory.G_spectralNorm_le`, `GrassiaTrajectory.G_norm_le`:
  uniform bounds `‖G^t‖_2 ≤ ν_avg` and `‖G^t‖_F ≤ √k ν_avg`.
* `polar_step_injective`, `GrassiaTrajectory.mem_stiefelMatrixSet`,
  `GrassiaTrajectory.polar_step_injective`: polar projection and `θ_i(W^t, W^{t+1}) < π / 2`.
* `polar_step_affineCoord_and_geodesicDist_le`, `GrassiaTrajectory.geodesicDist_step_le`:
  geodesic step bound `dist_Gr(W^{t+1}, W^t) ≤ 2 η ‖G^t‖_F ≤ 2 η √k ν_avg`.
* `GrassiaTrajectory.grassmannLog_decomp`: `Log_{W^t}(W^{t+1}) = -η P_W(G^t) + E^t` with
  `‖E^t‖_F ≤ C_po η^2 ‖G^t‖_F^2`.
* `totalObj_sub_le_grassmannTaylor`, `GrassiaTrajectory.one_step_descent`: Grassmannian Taylor
  inequality and delayed one-step descent for `0 < η ≤ η_0`.

## Source correspondence

Corresponds to `grassia-arxiv.tex`:
* `\label{lem:smooth}`: `compRiemGrad_lipschitz`.
* `\label{lem:D_G-explicit}`: `compRiemGrad_spectralNorm_le`, `compRiemGrad_norm_le`,
  `GrassiaTrajectory.G_spectralNorm_le`, `GrassiaTrajectory.G_norm_le`.
* `\label{lem:polar-inj-general}`: `polar_step_injective`,
  `GrassiaTrajectory.mem_stiefelMatrixSet`, `GrassiaTrajectory.polar_step_injective`.
* `\label{lem:geodesic-step}`: `polar_step_affineCoord_and_geodesicDist_le`,
  `GrassiaTrajectory.geodesicDist_step_le`.
* `\label{lem:log-decomp}`: `GrassiaTrajectory.grassmannLog_decomp`.
* `\label{prop:one-step-descent}`: `totalObj_sub_le_grassmannTaylor`,
  `GrassiaTrajectory.one_step_descent`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

/-! ### Private Matrix, Spectral, and Trigonometric Helpers -/

section PrivateHelpers

private lemma toEuclideanLin_one_apply {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma frobenius_norm_sq_eq_sum_entries {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma frobenius_norm_sq_diagonal {m : ℕ} (v : Fin m → ℝ) :
    ‖Matrix.diagonal v‖ ^ 2 = ∑ i : Fin m, v i ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_entries]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hne ↦ by simp [hne.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.diagonal_apply_eq]

private lemma frobenius_norm_le_sqrt_mul_spectralNorm {d k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) :
    ‖M‖ ≤ Real.sqrt k * Matrix.spectralNorm M := by
  refine (sq_le_sq₀ (norm_nonneg M)
    (mul_nonneg (Real.sqrt_nonneg k) (Matrix.spectralNorm_nonneg M))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), frobenius_norm_sq_eq_sum_entries,
    Finset.sum_comm]
  have hcol : ∀ j : Fin k, ∑ i : Fin d, M i j ^ 2 ≤ Matrix.spectralNorm M ^ 2 := fun j ↦ by
    have hnorm : ‖M.toEuclideanLin (EuclideanSpace.single j 1)‖ ≤ Matrix.spectralNorm M := by
      simpa only [PiLp.norm_single, norm_one, mul_one] using
        Matrix.norm_toEuclideanLin_le_spectralNorm M (EuclideanSpace.single j 1)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    have hentry : ∀ i : Fin d,
        (M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))).ofLp i = M i j := fun i ↦ by
      change (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = M i j
      simp [Matrix.mulVec, dotProduct, PiLp.single_apply, eq_comm]
    simpa only [hentry] using hsq
  calc
    ∑ j : Fin k, ∑ i : Fin d, M i j ^ 2
        ≤ ∑ _ : Fin k, Matrix.spectralNorm M ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (k : ℝ) * Matrix.spectralNorm M ^ 2 := by simp

private lemma spectralNorm_sub_smul_one_le {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) (c M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ μ : ℝ,
      hB.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩ ≤ μ →
      μ ≤ hB.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ → |μ - c| ≤ M) :
    Matrix.spectralNorm (B - c • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ M := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B' := B - c • (1 : Matrix (Fin d) (Fin d) ℝ)
  let U : Matrix (Fin d) (Fin d) ℝ := hB.eigenvectorUnitary
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa only [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.prop
  have hspec : B' = U * Matrix.diagonal (fun i : Fin d ↦ hB.eigenvalues i - c) * Uᵀ := by
    have hdiag : Matrix.diagonal (fun _ : Fin d ↦ c) = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [← Matrix.diagonal_one]; ext i j; by_cases hij : i = j <;> simp [hij]
    have h1 : (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hB.eigenvectorUnitary)
        (Matrix.diagonal (fun _ ↦ c)) = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [hdiag, map_smul, map_one]
    have hB'eq : B' = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
        hB.eigenvectorUnitary (Matrix.diagonal (fun i ↦ hB.eigenvalues i - c)) := by
      dsimp only [B']; conv_lhs => lhs; rw [hB.spectral_theorem]
      rw [← h1, ← map_sub]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hB'eq, Unitary.conjStarAlgAut_apply]
    simp only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hnorm_eq : Matrix.spectralNorm B' = ‖fun i : Fin d ↦ hB.eigenvalues i - c‖ := by
    rw [hspec, hU_orth.spectralNorm_mul_transpose_right, hU_orth.spectralNorm_mul_left]
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  change Matrix.spectralNorm B' ≤ M
  rw [hnorm_eq, pi_norm_le_iff_of_nonneg hM]
  intro i; rw [Real.norm_eq_abs, Matrix.IsHermitian.eigenvalues]
  refine hbound _ (hB.eigenvalues₀_antitone ?_) (hB.eigenvalues₀_antitone (Fin.zero_le _))
  have hlt :
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm i).1 < d := by
    have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
    have hi := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm i).isLt
    omega
  exact Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt)

private lemma spectralNorm_sub_minEig_le_spectralSpread {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) :
    Matrix.spectralNorm
      (B - (hB.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩) •
        (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ spectralSpread hd hB := by
  refine spectralNorm_sub_smul_one_le hd hB _ (spectralSpread hd hB)
    (spectralSpread_nonneg hd hB) fun μ hlow _ ↦ ?_
  rw [spectralSpread_def, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

private lemma spectralNorm_sub_midEig_le_half_spectralSpread {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) :
    Matrix.spectralNorm
      (B - ((hB.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ +
        hB.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩) / 2) •
        (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ spectralSpread hd hB / 2 := by
  refine spectralNorm_sub_smul_one_le hd hB _ (spectralSpread hd hB / 2)
    (div_nonneg (spectralSpread_nonneg hd hB) zero_le_two) fun μ hlow hhigh ↦ ?_
  rw [spectralSpread_def, abs_le]; constructor <;> linarith

private lemma isUnit_of_toEuclideanLin_injective {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hinj : Function.Injective M.toEuclideanLin) : IsUnit M := by
  let e := LinearEquiv.ofBijective M.toEuclideanLin
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine isUnit_iff_exists_inv.mpr ⟨Matrix.toEuclideanLin.symm e.symm.toLinearMap, ?_⟩
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [mul_toEuclideanLin_apply, LinearEquiv.apply_symm_apply, toEuclideanLin_one_apply]
  exact e.apply_symm_apply x

private lemma isUnit_and_spectralNorm_inv_one_sub {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : Matrix.spectralNorm H < 1) :
    IsUnit (1 - H) ∧ Matrix.spectralNorm (1 - H)⁻¹ ≤ (1 - Matrix.spectralNorm H)⁻¹ := by
  have hpos : 0 < 1 - Matrix.spectralNorm H := sub_pos.mpr hH
  have hlower : ∀ x : EuclideanSpace ℝ (Fin k),
      (1 - Matrix.spectralNorm H) * ‖x‖ ≤ ‖(1 - H).toEuclideanLin x‖ := fun x ↦ by
    have h1 : ‖x‖ ≤ ‖(1 - H).toEuclideanLin x‖ + ‖H.toEuclideanLin x‖ := by
      calc ‖x‖ = ‖(1 - H).toEuclideanLin x + H.toEuclideanLin x‖ := by
            congr 1; rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [Matrix.norm_toEuclideanLin_le_spectralNorm H x]
  have hinj : Function.Injective (1 - H).toEuclideanLin := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hge := hlower x; rw [hx, norm_zero] at hge
    have hx0 : ‖x‖ ≤ 0 := le_of_mul_le_mul_left (by simpa only [mul_zero] using hge) hpos
    exact norm_eq_zero.mp (le_antisymm hx0 (norm_nonneg x))
  have hunit : IsUnit (1 - H) := isUnit_of_toEuclideanLin_injective hinj
  refine ⟨hunit, (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hpos.le)).mpr fun y ↦ ?_⟩
  set x := (1 - H)⁻¹.toEuclideanLin y
  have hxy : (1 - H).toEuclideanLin x = y := by
    rw [← mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      toEuclideanLin_one_apply]
  have hge := hlower x; rw [hxy] at hge
  rw [← mul_le_mul_iff_of_pos_left hpos, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  exact hge

private lemma sub_arctan_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.arctan x ∧ x - Real.arctan x ≤ x ^ 3 / 3 := by
  refine ⟨Real.arctan_le_self hx |> sub_nonneg.mpr, ?_⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3 - (u - Real.arctan u))
      (t ^ 4 / (1 + t ^ 2)) t := fun t ↦ by
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hpow := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have hsub := (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    have heq : (fun u : ℝ ↦ u ^ 3 / 3 - (u - Real.arctan u)) =
        (fun u : ℝ ↦ u ^ 3 / 3) - (id - Real.arctan) := funext fun _ ↦ rfl
    rw [heq]; convert hpow.sub hsub using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; field_simp [hpos.ne']; ring
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ 3 / 3 - (t - Real.arctan t)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
        rw [(hd t).deriv]; positivity
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.arctan_zero, sub_self] at h0
  linarith

private lemma sin_pow_four_add_sub_cos_mul_sin_sq_le_pow_four {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.sin θ ^ 4 + (θ - Real.cos θ * Real.sin θ) ^ 2 ≤ θ ^ 4 := by
  let φ : ℝ → ℝ := fun t ↦ t ^ 4 - Real.sin t ^ 4 - (t - Real.cos t * Real.sin t) ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt φ (4 * t * (t ^ 2 - Real.sin t ^ 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin u ^ 4) (4 * Real.sin t ^ 3 * Real.cos t) t := by
      simpa [mul_assoc] using (Real.hasDerivAt_sin t).fun_pow 4
    have hcs := (Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)
    have h3 : HasDerivAt (fun u : ℝ ↦ (u - Real.cos u * Real.sin u) ^ 2)
        (2 * (t - Real.cos t * Real.sin t) *
          (1 - (-Real.sin t * Real.sin t + Real.cos t * Real.cos t))) t := by
      simpa [pow_one] using ((hasDerivAt_id t).sub hcs).fun_pow 2
    convert (h1.sub h2).sub h3 using 1
    linear_combination -2 * (t - Real.cos t * Real.sin t) * (Real.cos_sq_add_sin_sq t)
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hderiv t).deriv]
        exact mul_nonneg (mul_nonneg (by norm_num) (interior_subset ht))
          (sub_nonneg.mpr Real.sin_sq_le_sq)
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hθ hθ
  simp only [φ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sin_zero,
    Real.cos_zero, mul_zero, sub_self] at h0
  linarith

private lemma two_by_two_symm_quad_bound {a b c ν : ℝ}
    (hquad : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → |x ^ 2 * a + 2 * x * y * c + y ^ 2 * b| ≤ ν / 2) :
    (a - b) ^ 2 + (2 * c) ^ 2 ≤ ν ^ 2 := by
  let r : ℝ := Real.sqrt ((a - b) ^ 2 + (2 * c) ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (a - b) ^ 2 + (2 * c) ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · rw [← hr_sq, hr0]; nlinarith
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    let cos2 : ℝ := (a - b) / r
    let sin2 : ℝ := (2 * c) / r
    have hcs2 : cos2 ^ 2 + sin2 ^ 2 = 1 := by
      dsimp only [cos2, sin2]
      rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
    let p : ℝ := Real.sqrt ((1 + cos2) / 2)
    let q : ℝ := Real.sqrt ((1 - cos2) / 2)
    have hp_sq : p ^ 2 = (1 + cos2) / 2 := Real.sq_sqrt (by nlinarith [sq_nonneg sin2])
    have hq_sq : q ^ 2 = (1 - cos2) / 2 := Real.sq_sqrt (by nlinarith [sq_nonneg sin2])
    have h2pq_sq : (2 * p * q) ^ 2 = sin2 ^ 2 := by
      calc (2 * p * q) ^ 2 = 4 * p ^ 2 * q ^ 2 := by ring
        _ = 1 - cos2 ^ 2 := by rw [hp_sq, hq_sq]; ring
        _ = sin2 ^ 2 := by linarith
    let y1 : ℝ := if 0 ≤ sin2 then q else -q
    have hx1y1 : p ^ 2 + y1 ^ 2 = 1 := by dsimp only [y1]; split_ifs <;> linarith
    have h2x1y1 : 2 * p * y1 = sin2 := by
      dsimp only [y1]; split_ifs with hs
      · exact (sq_eq_sq₀ (by positivity) hs).mp h2pq_sq
      · push Not at hs
        have hpos : 0 ≤ -(2 * p * (-q)) := by
          have : 0 ≤ 2 * p * q := by positivity
          linarith
        have hsq' : (-(2 * p * (-q))) ^ 2 = (-sin2) ^ 2 := by linear_combination h2pq_sq
        linarith [(sq_eq_sq₀ hpos (by linarith)).mp hsq']
    have hx1_sub_y1 : p ^ 2 - y1 ^ 2 = cos2 := by dsimp only [y1]; split_ifs <;> linarith
    have hq_plus := hquad p y1 hx1y1
    have hq_minus := hquad (-y1) p (by linarith)
    have hdiff_q : (p ^ 2 * a + 2 * p * y1 * c + y1 ^ 2 * b) -
        ((-y1) ^ 2 * a + 2 * (-y1) * p * c + p ^ 2 * b) = r := by
      calc _ = (p ^ 2 - y1 ^ 2) * (a - b) + (2 * p * y1) * (2 * c) := by ring
        _ = cos2 * (a - b) + sin2 * (2 * c) := by rw [hx1_sub_y1, h2x1y1]
        _ = ((a - b) ^ 2 + (2 * c) ^ 2) / r := by dsimp only [cos2, sin2]; ring
        _ = r := by rw [← hr_sq, sq, mul_div_cancel_right₀ r hr_pos.ne']
    have hr_le_ν : r ≤ ν := by linarith [(abs_le.mp hq_plus).2, (abs_le.mp hq_minus).1]
    rw [← hr_sq]; exact pow_le_pow_left₀ hr_nn hr_le_ν 2

private lemma col_mul_mat_mul_col_eq_inner {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (U W : Matrix (Fin d) (Fin k) ℝ) (i : Fin k) :
    (Uᵀ * A * W) i i =
      ⟪(WithLp.toLp 2 (U.col i) : EuclideanSpace ℝ (Fin d)),
        A.toEuclideanLin (WithLp.toLp 2 (W.col i))⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eta_half_lt_inv {η ν_avg : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * ν_avg)) :
    0 < ν_avg ∧ η * ν_avg ≤ 1 / 2 ∧ η < 1 / ν_avg := by
  have h2ν_pos : 0 < 2 * ν_avg := one_div_pos.mp (lt_of_lt_of_le hη_pos hη_le)
  have hην_half : η * ν_avg ≤ 1 / 2 := by have := (le_div_iff₀ h2ν_pos).mp hη_le; linarith
  exact ⟨by linarith, hην_half, (lt_div_iff₀ (by linarith)).mpr (by linarith)⟩

private lemma diag_sin_cos_affine_norm_sq {d k : ℕ}
    {W W' U : Matrix (Fin d) (Fin k) ℝ} {Q₁ R : Matrix (Fin k) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hQ₁t : Q₁ᵀ * Q₁ = 1) (hQ₁ : Q₁ * Q₁ᵀ = 1) (hRt : Rᵀ * R = 1) (hR : R * Rᵀ = 1)
    (hWU : Wᵀ * U = 0)
    (hUtU : ∀ i j : Fin k,
      (Uᵀ * U) i j = if i = j ∧ 0 < Matrix.principalAngle W W' i then 1 else 0)
    (hframe : W' * R =
      W * Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (Matrix.principalAngle W W' i)) +
      U * Matrix.diagonal (fun i : Fin k ↦ Real.sin (Matrix.principalAngle W W' i)))
    (hlt : ∀ i : Fin k, Matrix.principalAngle W W' i < Real.pi / 2) :
    ‖W' * (Wᵀ * W')⁻¹ - W‖ ^ 2 = ∑ i : Fin k, Real.tan (Matrix.principalAngle W W' i) ^ 2 := by
  let θ : Fin k → ℝ := fun i ↦ Matrix.principalAngle W W' i
  have hθ_nn : ∀ i : Fin k, 0 ≤ θ i := fun i ↦ Matrix.principalAngle_nonneg W W' i
  have hcos_pos : ∀ i : Fin k, 0 < Real.cos (θ i) := fun i ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_nn i, Real.pi_pos], hlt i⟩
  have hWtW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have hWtW' : Wᵀ * W' = Q₁ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Rᵀ := by
    have hmul : Wᵀ * (W' * R) = Q₁ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
      rw [hframe, Matrix.mul_add, ← Matrix.mul_assoc Wᵀ, ← Matrix.mul_assoc Wᵀ W, hWtW,
        Matrix.one_mul, ← Matrix.mul_assoc Wᵀ U, hWU, Matrix.zero_mul, add_zero]
    rw [← hmul]; simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
  let invCos : Fin k → ℝ := fun i ↦ (Real.cos (θ i))⁻¹
  have hdiag1 : Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i) * invCos i) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [invCos, mul_inv_cancel₀ (hcos_pos i).ne']
    · simp [hij]
  have hinv_eq : (Wᵀ * W')⁻¹ = R * Matrix.diagonal invCos * Q₁ᵀ := by
    refine Matrix.inv_eq_right_inv ?_; rw [hWtW']; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal, hdiag1, Matrix.one_mul, hQ₁]
  have hL : W' * (Wᵀ * W')⁻¹ - W =
      U * Matrix.diagonal (fun i : Fin k ↦ Real.tan (θ i)) * Q₁ᵀ := by
    have hW'R : W' = (W * Q₁ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) +
        U * Matrix.diagonal (fun i ↦ Real.sin (θ i))) * Rᵀ := by
      rw [← hframe, Matrix.mul_assoc, hR, Matrix.mul_one]
    have h1 : W' * (Wᵀ * W')⁻¹ =
        W * Q₁ * Q₁ᵀ + U * Matrix.diagonal (fun i ↦ Real.tan (θ i)) * Q₁ᵀ := by
      rw [hinv_eq, hW'R]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul, Matrix.add_mul]
      congr 1
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal, hdiag1,
          Matrix.one_mul]
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        congr 2; ext i; simp [invCos, Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    rw [h1, Matrix.mul_assoc W Q₁ Q₁ᵀ, hQ₁, Matrix.mul_one, add_sub_cancel_left]
  rw [hL, ← real_inner_self_eq_norm_sq]
  have htr := Matrix.frobenius_inner_eq_trace_conjTranspose_mul
    (U * Matrix.diagonal (fun i ↦ Real.tan (θ i)) * Q₁ᵀ)
    (U * Matrix.diagonal (fun i ↦ Real.tan (θ i)) * Q₁ᵀ)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at htr
  rw [htr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  have hdiag_UtU : Matrix.diagonal (fun i ↦ Real.tan (θ i)) * (Uᵀ * U) *
      Matrix.diagonal (fun i ↦ Real.tan (θ i)) =
      Matrix.diagonal (fun i : Fin k ↦ Real.tan (θ i) ^ 2) := by
    ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hUtU]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, true_and]
      by_cases hpos : 0 < θ i
      · have hpos' : 0 < Matrix.principalAngle W W' i := hpos; simp [hpos', sq]
      · have hθ0 : θ i = 0 := le_antisymm (not_lt.mp hpos) (hθ_nn i); simp [hθ0]
    · simp [hij]
  have hassoc : Q₁ * (Matrix.diagonal (fun i ↦ Real.tan (θ i)) * Uᵀ) *
      (U * Matrix.diagonal (fun i ↦ Real.tan (θ i)) * Q₁ᵀ) =
      Q₁ * (Matrix.diagonal (fun i ↦ Real.tan (θ i)) * (Uᵀ * U) *
        Matrix.diagonal (fun i ↦ Real.tan (θ i)) * Q₁ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hdiag_UtU, Matrix.trace_mul_comm Q₁, Matrix.mul_assoc _ Q₁ᵀ Q₁, hQ₁t,
    Matrix.mul_one, Matrix.trace_diagonal]

end PrivateHelpers

/-! ### 1. Component Gradient Lipschitz Continuity -/

section GradientLipschitz

/-- **Component Riemannian gradient Lipschitzness**: for any symmetric `A_i` and
`W, W' ∈ St(d, k)`, `‖grad F_i(W) - grad F_i(W')‖_F ≤ 6 ν_i ‖W - W'‖_F`. -/
theorem compRiemGrad_lipschitz {d k : ℕ} (hd : 0 < d)
    {A_i : Matrix (Fin d) (Fin d) ℝ} (hA_i : A_i.IsHermitian)
    {W W' : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hW' : W' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    ‖compRiemGrad A_i W - compRiemGrad A_i W'‖ ≤ 6 * spectralSpread hd hA_i * ‖W - W'‖ := by
  let lamMin : ℝ := hA_i.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩
  let A_tilde : Matrix (Fin d) (Fin d) ℝ := A_i - lamMin • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA_tilde_norm : Matrix.spectralNorm A_tilde ≤ spectralSpread hd hA_i :=
    spectralNorm_sub_minEig_le_spectralSpread hd hA_i
  have hshiftW : compRiemGrad A_i W = compRiemGrad A_tilde W := by
    have h := compRiemGrad_add_smul_one A_i (-lamMin) hW
    rw [neg_smul, ← sub_eq_add_neg] at h; exact h.symm
  have hshiftW' : compRiemGrad A_i W' = compRiemGrad A_tilde W' := by
    have h := compRiemGrad_add_smul_one A_i (-lamMin) hW'
    rw [neg_smul, ← sub_eq_add_neg] at h; exact h.symm
  let complW : Matrix (Fin d) (Fin d) ℝ := Matrix.orthonormalComplProjMat W
  let complW' : Matrix (Fin d) (Fin d) ℝ := Matrix.orthonormalComplProjMat W'
  have hcompl_diff : complW - complW' = (W' - W) * W'ᵀ + W * (W' - W)ᵀ := by
    simp only [complW, complW', Matrix.orthonormalComplProjMat_def, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.transpose_sub]; abel
  have hcompl_diff_norm : ‖complW - complW'‖ ≤ 2 * ‖W - W'‖ := by
    rw [hcompl_diff]
    have h1 : ‖(W' - W) * W'ᵀ‖ ≤ ‖W - W'‖ := by
      calc
        ‖(W' - W) * W'ᵀ‖ ≤ ‖W' - W‖ * Matrix.spectralNorm W'ᵀ :=
          Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
        _ = ‖W - W'‖ * Matrix.spectralNorm W' := by
            rw [norm_sub_rev, Matrix.spectralNorm_transpose]
        _ ≤ ‖W - W'‖ * 1 := mul_le_mul_of_nonneg_left hW'.spectralNorm_le_one (norm_nonneg _)
        _ = ‖W - W'‖ := mul_one _
    have h2 : ‖W * (W' - W)ᵀ‖ ≤ ‖W - W'‖ := by
      calc
        ‖W * (W' - W)ᵀ‖ ≤ Matrix.spectralNorm W * ‖(W' - W)ᵀ‖ :=
          Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
        _ = Matrix.spectralNorm W * ‖W - W'‖ := by
            rw [Matrix.frobenius_norm_transpose, norm_sub_rev]
        _ ≤ 1 * ‖W - W'‖ := mul_le_mul_of_nonneg_right hW.spectralNorm_le_one (norm_nonneg _)
        _ = ‖W - W'‖ := one_mul _
    linarith [norm_add_le ((W' - W) * W'ᵀ) (W * (W' - W)ᵀ)]
  have hdecomp : compRiemGrad A_i W - compRiemGrad A_i W' =
      (-2 : ℝ) • (complW * (A_tilde * (W - W')) + (complW - complW') * (A_tilde * W')) := by
    rw [hshiftW, hshiftW', compRiemGrad_def, compRiemGrad_def, ← smul_sub]
    congr 1
    simp only [complW, complW', Matrix.orthonormalComplProjMat_def, Matrix.mul_sub,
      Matrix.sub_mul]; abel
  have hterm1 : ‖complW * (A_tilde * (W - W'))‖ ≤ spectralSpread hd hA_i * ‖W - W'‖ := by
    calc
      ‖complW * (A_tilde * (W - W'))‖
          ≤ Matrix.spectralNorm complW * ‖A_tilde * (W - W')‖ :=
            Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
      _ ≤ 1 * (Matrix.spectralNorm A_tilde * ‖W - W'‖) :=
            mul_le_mul hW.spectralNorm_one_sub_mul_transpose_self_le_one
              (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (spectralSpread hd hA_i * ‖W - W'‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hA_tilde_norm (norm_nonneg _)) zero_le_one
      _ = spectralSpread hd hA_i * ‖W - W'‖ := one_mul _
  have hterm2 :
      ‖(complW - complW') * (A_tilde * W')‖ ≤ 2 * spectralSpread hd hA_i * ‖W - W'‖ := by
    calc
      ‖(complW - complW') * (A_tilde * W')‖
          ≤ ‖complW - complW'‖ * Matrix.spectralNorm (A_tilde * W') :=
            Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
      _ ≤ (2 * ‖W - W'‖) * (Matrix.spectralNorm A_tilde * Matrix.spectralNorm W') :=
            mul_le_mul hcompl_diff_norm (Matrix.spectralNorm_mul_le _ _)
              (Matrix.spectralNorm_nonneg _) (by positivity)
      _ ≤ (2 * ‖W - W'‖) * (spectralSpread hd hA_i * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hA_tilde_norm hW'.spectralNorm_le_one
                (Matrix.spectralNorm_nonneg _) (spectralSpread_nonneg hd hA_i))
              (by positivity)
      _ = 2 * spectralSpread hd hA_i * ‖W - W'‖ := by ring
  rw [hdecomp, norm_smul, Real.norm_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg]
  linarith [norm_add_le (complW * (A_tilde * (W - W'))) ((complW - complW') * (A_tilde * W'))]

end GradientLipschitz

/-! ### 2. Gradient Norm Bounds and Polar Injectivity -/

section GradientBoundsAndPolarInjectivity

/-- **Component Riemannian gradient spectral norm bound**:
`‖grad F_i(W)‖_2 ≤ ν_i` for `W ∈ St(d, k)`. -/
theorem compRiemGrad_spectralNorm_le {d k : ℕ} (hd : 0 < d)
    {A_i : Matrix (Fin d) (Fin d) ℝ} (hA_i : A_i.IsHermitian)
    {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    Matrix.spectralNorm (compRiemGrad A_i W) ≤ spectralSpread hd hA_i := by
  let c_i : ℝ := (hA_i.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ +
    hA_i.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩) / 2
  let A_mid : Matrix (Fin d) (Fin d) ℝ := A_i - c_i • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hshift : compRiemGrad A_i W = compRiemGrad A_mid W := by
    have h := compRiemGrad_add_smul_one A_i (-c_i) hW
    rw [neg_smul, ← sub_eq_add_neg] at h; exact h.symm
  rw [hshift, compRiemGrad_def, Matrix.spectralNorm_smul,
    abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg]
  calc
    2 * Matrix.spectralNorm ((1 - W * Wᵀ) * (A_mid * W))
        ≤ 2 * (Matrix.spectralNorm (1 - W * Wᵀ) * Matrix.spectralNorm (A_mid * W)) :=
          mul_le_mul_of_nonneg_left (Matrix.spectralNorm_mul_le _ _) zero_le_two
    _ ≤ 2 * (1 * (Matrix.spectralNorm A_mid * Matrix.spectralNorm W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hW.spectralNorm_one_sub_mul_transpose_self_le_one
            (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _) zero_le_one)
            zero_le_two
    _ ≤ 2 * (1 * ((spectralSpread hd hA_i / 2) * 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul (spectralNorm_sub_midEig_le_half_spectralSpread hd hA_i)
              hW.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
              (div_nonneg (spectralSpread_nonneg hd hA_i) zero_le_two))
            zero_le_one) zero_le_two
    _ = spectralSpread hd hA_i := by ring

/-- **Component Riemannian gradient Frobenius norm bound**:
`‖grad F_i(W)‖_F ≤ √k ν_i` for `W ∈ St(d, k)`. -/
theorem compRiemGrad_norm_le {d k : ℕ} (hd : 0 < d)
    {A_i : Matrix (Fin d) (Fin d) ℝ} (hA_i : A_i.IsHermitian)
    {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    ‖compRiemGrad A_i W‖ ≤ Real.sqrt k * spectralSpread hd hA_i :=
  (frobenius_norm_le_sqrt_mul_spectralNorm _).trans
    (mul_le_mul_of_nonneg_left (compRiemGrad_spectralNorm_le hd hA_i hW) (Real.sqrt_nonneg k))

/-- **Total Riemannian gradient spectral norm bound**:
`‖grad F(W)‖_2 ≤ ν` for `W ∈ St(d, k)`. -/
theorem totalRiemGrad_spectralNorm_le {d k n : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    Matrix.spectralNorm (totalRiemGrad A_comp W) ≤ spectralSpread hd hA :=
  compRiemGrad_spectralNorm_le hd hA hW

/-- **Total Riemannian gradient Frobenius norm bound**:
`‖grad F(W)‖_F ≤ √k ν` for `W ∈ St(d, k)`. -/
theorem totalRiemGrad_norm_le {d k n : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    ‖totalRiemGrad A_comp W‖ ≤ Real.sqrt k * spectralSpread hd hA :=
  compRiemGrad_norm_le hd hA hW

private lemma spectralNorm_finset_sum_le {d k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin k) ℝ) :
    Matrix.spectralNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Matrix.spectralNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.spectralNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma aggRiemGrad_spectralNorm_le {d k n : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {W_past : Fin n → Matrix (Fin d) (Fin k) ℝ}
    (hW_past : ∀ i : Fin n, W_past i ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    Matrix.spectralNorm (((n : ℝ)⁻¹) • ∑ i : Fin n, compRiemGrad (A_comp i) (W_past i)) ≤
      avgSpectralSpread hd hA_comp := by
  rw [avgSpectralSpread_def, Matrix.spectralNorm_smul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    Matrix.spectralNorm (∑ i : Fin n, compRiemGrad (A_comp i) (W_past i))
        ≤ ∑ i : Fin n, Matrix.spectralNorm (compRiemGrad (A_comp i) (W_past i)) :=
          spectralNorm_finset_sum_le Finset.univ _
    _ ≤ ∑ i : Fin n, spectralSpread hd (hA_comp i) :=
          Finset.sum_le_sum fun i _ ↦ compRiemGrad_spectralNorm_le hd (hA_comp i) (hW_past i)

/-- **Injectivity of the polar step**: for `W ∈ St(d, k)` and
`G ∈ ℝ^{d × k}` with `0 < η` and `η * spectralNorm G < 1`:
1. `W - η • G` has full column rank `k`,
2. `Matrix.stiefelPolarFactor (W - η • G)` is the unique Frobenius metric projection of
   `W - η • G` onto `St(d, k)` and lies in `St(d, k)`,
3. `Wᵀ * Matrix.stiefelPolarFactor (W - η • G)` is invertible (`IsUnit`),
4. every principal angle `θ_i(W, Polar(W - η • G))` (`i : Fin k`) is strictly less than `π / 2`,
5. `Polar(W - η • G) * (Wᵀ * Polar(W - η • G))⁻¹ - W = -η • grassmannTangentProj W G *
   (1 - η • (Wᵀ * G))⁻¹`. -/
theorem polar_step_injective {d k : ℕ}
    {W G : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {η : ℝ} (hη_pos : 0 < η) (hηG : η * Matrix.spectralNorm G < 1) :
    let X := W - η • G
    let W_next := Matrix.stiefelPolarFactor X
    X.rank = k ∧
      (∃! B, B ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k)) X) ∧
      W_next ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
      IsUnit (1 - η • (Wᵀ * G)) ∧
      Matrix.spectralNorm (1 - η • (Wᵀ * G))⁻¹ ≤ (1 - η * Matrix.spectralNorm G)⁻¹ ∧
      IsUnit (Wᵀ * W_next) ∧
      (∀ i : Fin k, Matrix.principalAngle W W_next i < Real.pi / 2) ∧
      W_next * (Wᵀ * W_next)⁻¹ - W =
        -(η • grassmannTangentProj W G) * (1 - η • (Wᵀ * G))⁻¹ := by
  intro X W_next
  have hH_norm : Matrix.spectralNorm (η • (Wᵀ * G)) ≤ η * Matrix.spectralNorm G := by
    rw [Matrix.spectralNorm_smul, abs_of_nonneg hη_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
    calc
      Matrix.spectralNorm (Wᵀ * G) ≤ Matrix.spectralNorm Wᵀ * Matrix.spectralNorm G :=
        Matrix.spectralNorm_mul_le _ _
      _ = Matrix.spectralNorm W * Matrix.spectralNorm G := by rw [Matrix.spectralNorm_transpose]
      _ ≤ 1 * Matrix.spectralNorm G :=
        mul_le_mul_of_nonneg_right hW.spectralNorm_le_one (Matrix.spectralNorm_nonneg G)
      _ = Matrix.spectralNorm G := one_mul _
  obtain ⟨hunit_H, hinv_H_norm⟩ :=
    isUnit_and_spectralNorm_inv_one_sub (lt_of_le_of_lt hH_norm hηG)
  have hdet_H : IsUnit (1 - η • (Wᵀ * G)).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit_H
  have hinv_H_bound :
      Matrix.spectralNorm (1 - η • (Wᵀ * G))⁻¹ ≤ (1 - η * Matrix.spectralNorm G)⁻¹ :=
    hinv_H_norm.trans (inv_anti₀ (sub_pos.mpr hηG) (sub_le_sub_left hH_norm 1))
  have hWtX : Wᵀ * X = 1 - η • (Wᵀ * G) := by
    dsimp only [X]; rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.isOrthonormalCols_iff.mp hW]
  have hX_inj : Function.Injective X.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    calc
      v = (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin v := (toEuclideanLin_one_apply v).symm
      _ = ((1 - η • (Wᵀ * G))⁻¹ * (1 - η • (Wᵀ * G))).toEuclideanLin v := by
            rw [Matrix.nonsing_inv_mul _ hdet_H]
      _ = (1 - η • (Wᵀ * G))⁻¹.toEuclideanLin (Wᵀ.toEuclideanLin (X.toEuclideanLin v)) := by
            rw [mul_toEuclideanLin_apply, ← hWtX, mul_toEuclideanLin_apply]
      _ = 0 := by rw [hv, map_zero, map_zero]
  have hX_rank_card : X.rank = Fintype.card (Fin k) :=
    (Matrix.rank_eq_card_iff_ker_toEuclideanLin_eq_bot X).mpr (LinearMap.ker_eq_bot.mpr hX_inj)
  have huniq : ∃! B, B ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k)) X :=
    (Matrix.existsUnique_mem_metricProjSet_stiefelMatrixSet_iff hW.card_le X).mpr hX_rank_card
  have hW_next_mem : W_next ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
    obtain ⟨B, hB, _⟩ := huniq
    have hsing := Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hX_rank_card
    have hB_eq : B = W_next := by
      dsimp only [W_next]
      rw [Matrix.stiefelPolarFactor_def]
      exact Set.mem_singleton_iff.mp (hsing ▸ hB)
    exact hB_eq ▸ (NormedSpace.mem_metricProjSet_iff.mp hB).1
  let S_abs : Matrix (Fin k) (Fin k) ℝ := Matrix.toEuclideanLin.symm X.toEuclideanLin.operatorAbs
  have hX_polar : X = W_next * S_abs := by
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun v ↦ ?_
    rw [mul_toEuclideanLin_apply, LinearEquiv.apply_symm_apply,
      Matrix.toEuclideanLin_stiefelPolarFactor]
    exact (LinearMap.polarFactor_operatorAbs_apply X.toEuclideanLin v).symm
  have hS_inj : Function.Injective S_abs.toEuclideanLin := fun v₁ v₂ hv ↦ hX_inj <| by
    rw [hX_polar, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, hv]
  have hS_det : IsUnit S_abs.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_toEuclideanLin_injective hS_inj)
  have hW_next_eq : W_next = X * S_abs⁻¹ := by
    rw [hX_polar, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one]
  have hWtW_next : Wᵀ * W_next = (1 - η • (Wᵀ * G)) * S_abs⁻¹ := by
    rw [hW_next_eq, ← Matrix.mul_assoc, hWtX]
  have hWtW_next_unit : IsUnit (Wᵀ * W_next) := by
    rw [hWtW_next]
    exact hunit_H.mul (isUnit_iff_exists_inv.mpr ⟨S_abs, Matrix.nonsing_inv_mul _ hS_det⟩)
  have hangles : ∀ i : Fin k, Matrix.principalAngle W W_next i < Real.pi / 2 := fun i ↦
    lt_of_le_of_lt (Matrix.principalAngle_monotone W W_next (by omega))
      ((Matrix.principalAngle_fin_lt_pi_div_two_iff_isUnit
        (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2) hW hW_next_mem).mpr hWtW_next_unit)
  have hinv_WtW_next : (Wᵀ * W_next)⁻¹ = S_abs * (1 - η • (Wᵀ * G))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hWtW_next, Matrix.mul_assoc, ← Matrix.mul_assoc S_abs⁻¹ S_abs,
      Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet_H]
  have haffine : W_next * (Wᵀ * W_next)⁻¹ - W =
      -(η • grassmannTangentProj W G) * (1 - η • (Wᵀ * G))⁻¹ := by
    have h1 : W_next * (Wᵀ * W_next)⁻¹ = X * (1 - η • (Wᵀ * G))⁻¹ := by
      conv_lhs => rhs; rw [hinv_WtW_next]
      conv_lhs => lhs; rw [hW_next_eq]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc S_abs⁻¹ S_abs,
        Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
    have h2 : W = W * (1 - η • (Wᵀ * G)) * (1 - η • (Wᵀ * G))⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_H, Matrix.mul_one]
    rw [h1]; conv_lhs => rhs; rw [h2]
    rw [← Matrix.sub_mul]; congr 1
    dsimp only [X]
    rw [grassmannTangentProj_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.one_mul, smul_sub, neg_sub, Matrix.mul_assoc]
    abel
  exact ⟨hX_rank_card.trans (Fintype.card_fin k), huniq, hW_next_mem, hunit_H, hinv_H_bound,
    hWtW_next_unit, hangles, haffine⟩

/-- Every iterate `traj.W t` of `GrassiaTrajectory` remains on `St(d, k)` and satisfies
`‖traj.G t‖_2 ≤ ν_avg` and `‖traj.G t‖_F ≤ √k ν_avg` whenever `0 < η < 1 / ν_avg`. -/
theorem GrassiaTrajectory.mem_stiefel_and_G_bounds {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / avgSpectralSpread hd hA_comp)
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) :
    traj.W t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
      Matrix.spectralNorm (traj.G t) ≤ avgSpectralSpread hd hA_comp ∧
      ‖traj.G t‖ ≤ Real.sqrt k * avgSpectralSpread hd hA_comp := by
  have hν_pos : 0 < avgSpectralSpread hd hA_comp := one_div_pos.mp (lt_trans hη_pos hη_lt)
  have hην : η * avgSpectralSpread hd hA_comp < 1 := (lt_div_iff₀ hν_pos).mp hη_lt
  have hW_all : ∀ s : ℕ, traj.W s ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      cases s with
      | zero => exact traj.init_mem
      | succ m =>
        have hpast : ∀ i : Fin n, traj.W (m - traj.staleness m i) ∈
            Matrix.stiefelMatrixSet (Fin d) (Fin k) := fun i ↦ ih _ (by omega)
        have hGm : Matrix.spectralNorm (traj.G m) ≤ avgSpectralSpread hd hA_comp := by
          rw [traj.agg_eq m]; simp_rw [traj.cache_eq m]
          exact aggRiemGrad_spectralNorm_le hd hA_comp hpast
        have hηGm : η * Matrix.spectralNorm (traj.G m) < 1 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hGm hη_pos.le) hην
        rw [traj.step_W m]
        exact (Papers.arxiv_2608_04406.polar_step_injective
          (ih m (Nat.lt_succ_self m)) hη_pos hηGm).2.2.1
  have hGt : Matrix.spectralNorm (traj.G t) ≤ avgSpectralSpread hd hA_comp := by
    rw [traj.agg_eq t]; simp_rw [traj.cache_eq t]
    exact aggRiemGrad_spectralNorm_le hd hA_comp fun i ↦ hW_all _
  exact ⟨hW_all t, hGt, (frobenius_norm_le_sqrt_mul_spectralNorm _).trans
    (mul_le_mul_of_nonneg_left hGt (Real.sqrt_nonneg k))⟩

/-- **Trajectory Stiefel invariance**: `traj.W t ∈ St(d, k)` for all `t ≥ 0`. -/
theorem GrassiaTrajectory.mem_stiefelMatrixSet {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / avgSpectralSpread hd hA_comp)
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) :
    traj.W t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) :=
  (traj.mem_stiefel_and_G_bounds hd hA_comp hη_pos hη_lt t).1

/-- **Aggregated gradient spectral norm bound**:
`‖G^t‖_2 ≤ ν_avg` for all `t ≥ 0`. -/
theorem GrassiaTrajectory.G_spectralNorm_le {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / avgSpectralSpread hd hA_comp)
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) :
    Matrix.spectralNorm (traj.G t) ≤ avgSpectralSpread hd hA_comp :=
  (traj.mem_stiefel_and_G_bounds hd hA_comp hη_pos hη_lt t).2.1

/-- **Aggregated gradient Frobenius norm bound**:
`‖G^t‖_F ≤ √k ν_avg` for all `t ≥ 0`. -/
theorem GrassiaTrajectory.G_norm_le {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / avgSpectralSpread hd hA_comp)
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) :
    ‖traj.G t‖ ≤ Real.sqrt k * avgSpectralSpread hd hA_comp :=
  (traj.mem_stiefel_and_G_bounds hd hA_comp hη_pos hη_lt t).2.2

/-- **Trajectory polar injectivity**: for `0 < η < 1 / ν_avg`,
`traj.W (t + 1)` is the unique Stiefel polar projection of `traj.W t - η • traj.G t` and
satisfies `θ_i(traj.W t, traj.W (t + 1)) < π / 2` for all `i : Fin k`. -/
theorem GrassiaTrajectory.polar_step_injective {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / avgSpectralSpread hd hA_comp)
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) :
    (traj.W t - η • traj.G t).rank = k ∧
      (∃! B, B ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k))
        (traj.W t - η • traj.G t)) ∧
      IsUnit ((traj.W t)ᵀ * traj.W (t + 1)) ∧
      (∀ i : Fin k, Matrix.principalAngle (traj.W t) (traj.W (t + 1)) i < Real.pi / 2) := by
  have hν_pos : 0 < avgSpectralSpread hd hA_comp := one_div_pos.mp (lt_trans hη_pos hη_lt)
  have hην : η * avgSpectralSpread hd hA_comp < 1 := (lt_div_iff₀ hν_pos).mp hη_lt
  obtain ⟨hWt, hGt, _⟩ := traj.mem_stiefel_and_G_bounds hd hA_comp hη_pos hη_lt t
  have hηGt : η * Matrix.spectralNorm (traj.G t) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hGt hη_pos.le) hην
  obtain ⟨hrank, huniq, _, _, _, hunit, hangles, _⟩ :=
    Papers.arxiv_2608_04406.polar_step_injective hWt hη_pos hηGt
  rw [traj.step_W t]
  exact ⟨hrank, huniq, hunit, hangles⟩

end GradientBoundsAndPolarInjectivity

/-! ### 3. Geodesic Step Bound and Logarithm Decomposition -/

section GeodesicStepAndLogDecomposition

/-- **Single-step affine coordinate and geodesic distance bound**:
for `W ∈ St(d, k)` and `G ∈ ℝ^{d × k}` with `0 < η` and `η * spectralNorm G ≤ 1 / 2`,
setting `W_next := Matrix.stiefelPolarFactor (W - η • G)` and `L := W_next * (Wᵀ * W_next)⁻¹ - W`,
one has `‖L‖ ≤ 2 η ‖G‖_F` and `dist_Gr(W_next, W) ≤ ‖L‖ ≤ 2 η ‖G‖_F`. -/
theorem polar_step_affineCoord_and_geodesicDist_le {d k : ℕ}
    {W G : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {η : ℝ} (hη_pos : 0 < η) (hηG : η * Matrix.spectralNorm G ≤ 1 / 2) :
    let W_next := Matrix.stiefelPolarFactor (W - η • G)
    let L := W_next * (Wᵀ * W_next)⁻¹ - W
    ‖L‖ ≤ 2 * η * ‖G‖ ∧
      Matrix.grassmannGeodesicDist W_next W ≤ ‖L‖ ∧
      Matrix.grassmannGeodesicDist W_next W ≤ 2 * η * ‖G‖ := by
  intro W_next L
  obtain ⟨_, _, hW_next_mem, _, hinv_bound, _, hangles, haffine⟩ :=
    Papers.arxiv_2608_04406.polar_step_injective hW hη_pos (by linarith)
  have hinv_le_two : Matrix.spectralNorm (1 - η • (Wᵀ * G))⁻¹ ≤ 2 := by
    refine hinv_bound.trans ?_
    rw [inv_le_comm₀ (by linarith : 0 < 1 - η * Matrix.spectralNorm G) zero_lt_two]; linarith
  have hL_norm : ‖L‖ ≤ 2 * η * ‖G‖ := by
    dsimp only [L, W_next]
    rw [haffine, Matrix.neg_mul, Matrix.smul_mul, norm_neg, norm_smul,
      Real.norm_of_nonneg hη_pos.le]
    calc
      η * ‖grassmannTangentProj W G * (1 - η • (Wᵀ * G))⁻¹‖
          ≤ η * (‖grassmannTangentProj W G‖ * Matrix.spectralNorm (1 - η • (Wᵀ * G))⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _) hη_pos.le
      _ ≤ η * (‖G‖ * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (frobenius_norm_grassmannTangentProj_le hW G) hinv_le_two
                (Matrix.spectralNorm_nonneg _) (norm_nonneg G)) hη_pos.le
      _ = 2 * η * ‖G‖ := by ring
  obtain ⟨Q₁, R, U, hQ₁t, hQ₁, hRt, hR, hWU, hUtU, hframe⟩ :=
    Matrix.exists_grassmann_geodesic_frame hW hW_next_mem
  have hL_tan_sq := diag_sin_cos_affine_norm_sq hW hQ₁t hQ₁ hRt hR hWU hUtU hframe hangles
  have hdist_le_L : Matrix.grassmannGeodesicDist W_next W ≤ ‖L‖ := by
    rw [Matrix.grassmannGeodesicDist_comm]
    refine (sq_le_sq₀ (Matrix.grassmannGeodesicDist_nonneg W W_next) (norm_nonneg L)).mp ?_
    rw [Matrix.sq_grassmannGeodesicDist, Matrix.grassmannGeodesicDistSq_fin, hL_tan_sq]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (Matrix.principalAngle_nonneg W W_next i)
      (Real.le_tan (Matrix.principalAngle_nonneg W W_next i) (hangles i)) 2
  exact ⟨hL_norm, hdist_le_L, hdist_le_L.trans hL_norm⟩

/-- **Geodesic step bound**: for `0 < η ≤ 1 / (2 ν_avg)`,
`dist_Gr(W^{t+1}, W^t) ≤ 2 η ‖G^t‖_F ≤ 2 η √k ν_avg`. -/
theorem GrassiaTrajectory.geodesicDist_step_le {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * avgSpectralSpread hd hA_comp))
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) :
    Matrix.grassmannGeodesicDist (traj.W (t + 1)) (traj.W t) ≤ 2 * η * ‖traj.G t‖ ∧
      2 * η * ‖traj.G t‖ ≤ 2 * η * Real.sqrt k * avgSpectralSpread hd hA_comp := by
  obtain ⟨_, hην_half, hη_lt⟩ := eta_half_lt_inv hη_pos hη_le
  obtain ⟨hWt, hGt, hGt_frob⟩ := traj.mem_stiefel_and_G_bounds hd hA_comp hη_pos hη_lt t
  have hηGt : η * Matrix.spectralNorm (traj.G t) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hGt hη_pos.le).trans hην_half
  obtain ⟨_, _, hdist⟩ := polar_step_affineCoord_and_geodesicDist_le hWt hη_pos hηGt
  rw [traj.step_W t]
  exact ⟨hdist, by nlinarith [mul_le_mul_of_nonneg_left hGt_frob (by positivity : 0 ≤ 2 * η)]⟩

/-- **Decomposition of logarithm map**: for `0 < η ≤ 1 / (2 ν_avg)`,
`Log_{W^t}(W^{t+1}) = -η P_{T_{[W^t]} Gr(d, k)}(G^t) + E^t` with
`‖E^t‖_F ≤ C_po η^2 ‖G^t‖_F^2`. -/
theorem GrassiaTrajectory.grassmannLog_decomp {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * avgSpectralSpread hd hA_comp))
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) :
    ∃ E : Matrix (Fin d) (Fin k) ℝ,
      grassmannLog (traj.W t) (traj.W (t + 1)) =
        -(η • grassmannTangentProj (traj.W t) (traj.G t)) + E ∧
      ‖E‖ ≤ cPo k * η ^ 2 * ‖traj.G t‖ ^ 2 := by
  obtain ⟨_, hην_half, hη_lt⟩ := eta_half_lt_inv hη_pos hη_le
  obtain ⟨hWt, hGt, hGt_frob⟩ := traj.mem_stiefel_and_G_bounds hd hA_comp hη_pos hη_lt t
  have hηGt : η * Matrix.spectralNorm (traj.G t) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hGt hη_pos.le).trans hην_half
  obtain ⟨_, _, _, hunit_H, hinv_bound, _, _, haffine⟩ :=
    Papers.arxiv_2608_04406.polar_step_injective hWt hη_pos (by linarith)
  obtain ⟨hL_norm, _, _⟩ := polar_step_affineCoord_and_geodesicDist_le hWt hη_pos hηGt
  rw [traj.step_W t]
  let W_next := Matrix.stiefelPolarFactor (traj.W t - η • traj.G t)
  let L := W_next * ((traj.W t)ᵀ * W_next)⁻¹ - traj.W t
  let G_perp := grassmannTangentProj (traj.W t) (traj.G t)
  let H := (traj.W t)ᵀ * traj.G t
  let E₁ := L + η • G_perp
  let E₂ := grassmannLog (traj.W t) W_next - L
  refine ⟨E₁ + E₂, by dsimp only [E₁, E₂]; abel, ?_⟩
  have hinv_le_two : Matrix.spectralNorm (1 - η • H)⁻¹ ≤ 2 := by
    refine hinv_bound.trans ?_
    rw [inv_le_comm₀ (by linarith : 0 < 1 - η * Matrix.spectralNorm (traj.G t)) zero_lt_two]
    linarith
  have hdet_H : IsUnit (1 - η • H).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit_H
  have hE₁_id : E₁ = -((η • G_perp) * ((1 - η • H)⁻¹ * (η • H))) := by
    have hmul_H : (1 - η • H)⁻¹ * (η • H) = (1 - η • H)⁻¹ - 1 := by
      have hsub : η • H = 1 - (1 - η • H) := by abel
      conv_lhs => rhs; rw [hsub]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet_H]
    have hE₁_expand : E₁ = -(η • G_perp) * ((1 - η • H)⁻¹ - 1) := by
      dsimp only [E₁, L, W_next, G_perp, H]
      rw [haffine, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_one]
      abel
    rw [hE₁_expand, hmul_H, Matrix.neg_mul]
  have hH_norm : Matrix.spectralNorm H ≤ ‖traj.G t‖ := by
    calc
      Matrix.spectralNorm ((traj.W t)ᵀ * traj.G t)
          ≤ Matrix.spectralNorm (traj.W t)ᵀ * Matrix.spectralNorm (traj.G t) :=
            Matrix.spectralNorm_mul_le _ _
      _ ≤ 1 * ‖traj.G t‖ := by
            rw [Matrix.spectralNorm_transpose]
            exact mul_le_mul hWt.spectralNorm_le_one (Matrix.spectralNorm_le_frobenius_norm _)
              (Matrix.spectralNorm_nonneg _) zero_le_one
      _ = ‖traj.G t‖ := one_mul _
  have hE₁_norm : ‖E₁‖ ≤ 2 * η ^ 2 * ‖traj.G t‖ ^ 2 := by
    rw [hE₁_id, norm_neg, Matrix.smul_mul, norm_smul, Real.norm_of_nonneg hη_pos.le]
    have hprod_norm : Matrix.spectralNorm ((1 - η • H)⁻¹ * (η • H)) ≤ 2 * (η * ‖traj.G t‖) := by
      calc
        Matrix.spectralNorm ((1 - η • H)⁻¹ * (η • H))
            ≤ Matrix.spectralNorm (1 - η • H)⁻¹ * Matrix.spectralNorm (η • H) :=
              Matrix.spectralNorm_mul_le _ _
        _ ≤ 2 * (η * ‖traj.G t‖) := by
            rw [Matrix.spectralNorm_smul, abs_of_nonneg hη_pos.le]
            exact mul_le_mul hinv_le_two (mul_le_mul_of_nonneg_left hH_norm hη_pos.le)
              (mul_nonneg hη_pos.le (Matrix.spectralNorm_nonneg H)) zero_le_two
    calc
      η * ‖G_perp * ((1 - η • H)⁻¹ * (η • H))‖
          ≤ η * (‖G_perp‖ * Matrix.spectralNorm ((1 - η • H)⁻¹ * (η • H))) :=
            mul_le_mul_of_nonneg_left
              (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _) hη_pos.le
      _ ≤ η * (‖traj.G t‖ * (2 * (η * ‖traj.G t‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul
              (frobenius_norm_grassmannTangentProj_le hWt (traj.G t)) hprod_norm
              (Matrix.spectralNorm_nonneg _) (norm_nonneg _)) hη_pos.le
      _ = 2 * η ^ 2 * ‖traj.G t‖ ^ 2 := by ring
  let D := Matrix.canonicalThinSVD L
  have hD : D.IsOrderedThinSVD L := Matrix.isOrderedThinSVD_canonicalThinSVD L
  have hL_eval : L = D.U * Matrix.diagonal D.s * D.Vᵀ := by
    rw [← Matrix.CompactSVD.eval_def D]; exact hD.1.2.2.2
  have hE₂_svd : E₂ =
      D.U * Matrix.diagonal (fun i : Fin (min d k) ↦ Real.arctan (D.s i) - D.s i) * D.Vᵀ := by
    dsimp only [E₂]; rw [grassmannLog_def]
    change D.U * Matrix.diagonal (fun i : Fin (min d k) ↦ Real.arctan (D.s i)) * D.Vᵀ - L = _
    conv_lhs => rhs; rw [hL_eval]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hE₂_norm_eq :
      ‖E₂‖ = ‖Matrix.diagonal (fun i : Fin (min d k) ↦ Real.arctan (D.s i) - D.s i)‖ := by
    rw [hE₂_svd, hD.1.2.1.frobenius_norm_mul_transpose_right, hD.1.1.frobenius_norm_mul_left_eq]
  have hL_norm_eq : ‖L‖ = ‖Matrix.diagonal D.s‖ := by
    rw [hL_eval, hD.1.2.1.frobenius_norm_mul_transpose_right, hD.1.1.frobenius_norm_mul_left_eq]
  have hE₂_cube : ‖E₂‖ ≤ (1 / 3 : ℝ) * ‖L‖ ^ 3 := by
    refine (sq_le_sq₀ (norm_nonneg E₂) (by positivity)).mp ?_
    rw [hE₂_norm_eq, frobenius_norm_sq_diagonal]
    have hL_sq : ‖L‖ ^ 2 = ∑ i : Fin (min d k), D.s i ^ 2 := by
      rw [hL_norm_eq, frobenius_norm_sq_diagonal]
    have hsum_sixth : ∑ i : Fin (min d k), (Real.arctan (D.s i) - D.s i) ^ 2 ≤
        (1 / 9 : ℝ) * ∑ i : Fin (min d k), (D.s i ^ 2) ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨hlow, hhigh⟩ := sub_arctan_bounds (hD.1.2.2.1 i)
      have hsq := pow_le_pow_left₀ hlow hhigh 2
      linarith [show (Real.arctan (D.s i) - D.s i) ^ 2 = (D.s i - Real.arctan (D.s i)) ^ 2
          by ring, show (D.s i ^ 3 / 3) ^ 2 = (1 / 9 : ℝ) * (D.s i ^ 2) ^ 3 by ring]
    have hsum_cube : ∑ i : Fin (min d k), (D.s i ^ 2) ^ 3 ≤
        (∑ i : Fin (min d k), D.s i ^ 2) ^ 3 := by
      have hle : ∀ i : Fin (min d k), D.s i ^ 2 ≤ ∑ j : Fin (min d k), D.s j ^ 2 := fun i ↦
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (D.s j)) (Finset.mem_univ i)
      calc
        ∑ i : Fin (min d k), (D.s i ^ 2) ^ 3
            ≤ ∑ i : Fin (min d k), (D.s i ^ 2) * (∑ j : Fin (min d k), D.s j ^ 2) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [show (D.s i ^ 2) ^ 3 = (D.s i ^ 2) * (D.s i ^ 2) ^ 2 by ring]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (sq_nonneg _) (hle i) 2) (sq_nonneg _)
        _ = (∑ j : Fin (min d k), D.s j ^ 2) ^ 3 := by rw [← Finset.sum_mul]; ring
    calc
      ∑ i : Fin (min d k), (Real.arctan (D.s i) - D.s i) ^ 2
          ≤ (1 / 9 : ℝ) * (∑ i : Fin (min d k), D.s i ^ 2) ^ 3 :=
            hsum_sixth.trans (mul_le_mul_of_nonneg_left hsum_cube (by norm_num))
      _ = ((1 / 3 : ℝ) * ‖L‖ ^ 3) ^ 2 := by rw [← hL_sq]; ring
  have hL_le_sqrtk : ‖L‖ ≤ Real.sqrt k := by
    calc ‖L‖ ≤ 2 * η * ‖traj.G t‖ := hL_norm
      _ ≤ 2 * (η * avgSpectralSpread hd hA_comp) * Real.sqrt k := by
          nlinarith [mul_le_mul_of_nonneg_left hGt_frob (by positivity : 0 ≤ 2 * η)]
      _ ≤ 2 * (1 / 2) * Real.sqrt k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hην_half zero_le_two)
            (Real.sqrt_nonneg k)
      _ = Real.sqrt k := by ring
  have hE₂_norm : ‖E₂‖ ≤ (4 * Real.sqrt k / 3) * η ^ 2 * ‖traj.G t‖ ^ 2 := by
    calc ‖E₂‖ ≤ (1 / 3 : ℝ) * ‖L‖ ^ 2 * ‖L‖ := by linarith [hE₂_cube]
      _ ≤ (1 / 3 : ℝ) * (2 * η * ‖traj.G t‖) ^ 2 * Real.sqrt k :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg L) hL_norm 2) (by norm_num))
            hL_le_sqrtk (norm_nonneg L) (by positivity)
      _ = (4 * Real.sqrt k / 3) * η ^ 2 * ‖traj.G t‖ ^ 2 := by ring
  calc
    ‖E₁ + E₂‖ ≤ ‖E₁‖ + ‖E₂‖ := norm_add_le E₁ E₂
    _ ≤ 2 * η ^ 2 * ‖traj.G t‖ ^ 2 + (4 * Real.sqrt k / 3) * η ^ 2 * ‖traj.G t‖ ^ 2 :=
        add_le_add hE₁_norm hE₂_norm
    _ = cPo k * η ^ 2 * ‖traj.G t‖ ^ 2 := by rw [cPo_def]; ring

end GeodesicStepAndLogDecomposition

/-! ### 4. Grassmannian Second-Order Taylor Bound and One-Step Descent -/

section OneStepDescent

private lemma one_step_descent_scalar_combine
    {η K ν_avg τ_r fdiff grad_ip g_norm_sq grad_norm_sq dg_norm_sq sum_g_sq : ℝ}
    (hη_nn : 0 ≤ η) (hK_nn : 0 ≤ K) (hKη : K * η ≤ 1 / 8)
    (hsum_nn : 0 ≤ sum_g_sq)
    (htaylor : fdiff ≤ -η * grad_ip + K * η ^ 2 * g_norm_sq)
    (hinner : grad_ip = (1 / 2 : ℝ) * grad_norm_sq + (1 / 2 : ℝ) * g_norm_sq -
      (1 / 2 : ℝ) * dg_norm_sq)
    (hg_bound : g_norm_sq ≤ 2 * dg_norm_sq + 2 * grad_norm_sq)
    (hdg_bound : dg_norm_sq ≤ 144 * ν_avg ^ 2 * η ^ 2 * τ_r * sum_g_sq)
    (hgrad_nn : 0 ≤ grad_norm_sq) (hpos_fac : 0 ≤ ν_avg ^ 2 * τ_r * η ^ 3) :
    fdiff ≤ -(1 / 4 : ℝ) * η * grad_norm_sq - (1 / 2 : ℝ) * η * g_norm_sq +
      144 * ν_avg ^ 2 * τ_r * η ^ 3 * sum_g_sq := by
  have hg_term : K * η ^ 2 * g_norm_sq ≤ K * η ^ 2 * (2 * dg_norm_sq + 2 * grad_norm_sq) :=
    mul_le_mul_of_nonneg_left hg_bound (by positivity)
  have h1 : fdiff ≤ -((1 / 2 : ℝ) * η - 2 * K * η ^ 2) * grad_norm_sq -
      (1 / 2 : ℝ) * η * g_norm_sq + ((1 / 2 : ℝ) * η + 2 * K * η ^ 2) * dg_norm_sq := by
    calc fdiff ≤ -η * grad_ip + K * η ^ 2 * g_norm_sq := htaylor
      _ ≤ -η * ((1 / 2 : ℝ) * grad_norm_sq + (1 / 2 : ℝ) * g_norm_sq - (1 / 2 : ℝ) * dg_norm_sq) +
            K * η ^ 2 * (2 * dg_norm_sq + 2 * grad_norm_sq) := by
          rw [hinner]; exact add_le_add le_rfl hg_term
      _ = _ := by ring
  have hcoeff1 : (1 / 4 : ℝ) * η ≤ (1 / 2 : ℝ) * η - 2 * K * η ^ 2 := by nlinarith
  have hgrad_term : -((1 / 2 : ℝ) * η - 2 * K * η ^ 2) * grad_norm_sq ≤
      -(1 / 4 : ℝ) * η * grad_norm_sq := by nlinarith
  have hdg_term : ((1 / 2 : ℝ) * η + 2 * K * η ^ 2) * dg_norm_sq ≤
      (72 + 288 * (K * η)) * (ν_avg ^ 2 * τ_r * η ^ 3) * sum_g_sq := by
    calc ((1 / 2 : ℝ) * η + 2 * K * η ^ 2) * dg_norm_sq
        ≤ ((1 / 2 : ℝ) * η + 2 * K * η ^ 2) * (144 * ν_avg ^ 2 * η ^ 2 * τ_r * sum_g_sq) :=
          mul_le_mul_of_nonneg_left hdg_bound (by positivity)
      _ = (72 + 288 * (K * η)) * (ν_avg ^ 2 * τ_r * η ^ 3) * sum_g_sq := by ring
  have hcoeff2 : (72 + 288 * (K * η)) * (ν_avg ^ 2 * τ_r * η ^ 3) * sum_g_sq ≤
      144 * ν_avg ^ 2 * τ_r * η ^ 3 * sum_g_sq :=
    mul_le_mul_of_nonneg_right (by nlinarith) hsum_nn
  linarith

/-- **Grassmannian second-order Taylor inequality for `F(W) = -tr(Wᵀ A W)`**:
for any `W, W' ∈ St(d, k)` with `θ_i(W, W') < π / 2` for all `i : Fin k`,
`F(W') - F(W) ≤ ⟪grad F(W), Log_W(W')⟫_ℝ + ν dist_Gr(W, W')^2`. -/
theorem totalObj_sub_le_grassmannTaylor {d k n : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {W W' : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hW' : W' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hlt : ∀ i : Fin k, Matrix.principalAngle W W' i < Real.pi / 2) :
    totalObj A_comp W' - totalObj A_comp W ≤
      ⟪totalRiemGrad A_comp W, grassmannLog W W'⟫_ℝ +
        spectralSpread hd hA * Matrix.grassmannGeodesicDistSq W W' := by
  let A := avgMatrix A_comp
  let ν := spectralSpread hd hA
  let c_mid : ℝ := (hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ +
    hA.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩) / 2
  let A_shift : Matrix (Fin d) (Fin d) ℝ := A - c_mid • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA_shift_norm : Matrix.spectralNorm A_shift ≤ ν / 2 :=
    spectralNorm_sub_midEig_le_half_spectralSpread hd hA
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  obtain ⟨Q₁, R, U, hQ₁t, hQ₁, hRt, hR, hWU, hUtU, hframe⟩ :=
    Matrix.exists_grassmann_geodesic_frame hW hW'
  let θ : Fin k → ℝ := fun i ↦ Matrix.principalAngle W W' i
  have hlog : grassmannLog W W' = U * Matrix.diagonal θ * Q₁ᵀ :=
    grassmannLog_eq_of_geodesic_frame hW hQ₁t hQ₁ hRt hR hWU hUtU hframe hlt
  let W_tilde : Matrix (Fin d) (Fin k) ℝ := W * Q₁
  have hW_tilde : W_tilde ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    dsimp only [W_tilde]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W,
      Matrix.isOrthonormalCols_iff.mp hW, Matrix.one_mul, hQ₁t]
  have hW_tilde_U : W_tildeᵀ * U = 0 := by
    dsimp only [W_tilde]; rw [Matrix.transpose_mul, Matrix.mul_assoc, hWU, Matrix.mul_zero]
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i ↦ Real.cos (θ i))
  let S : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i ↦ Real.sin (θ i))
  have hCS_comm : C * S = S * C := by
    ext i j; dsimp only [C, S]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  have hFW' : totalObj A_comp W' =
      -((W_tildeᵀ * A * W_tilde) * C ^ 2).trace -
        2 * ((Uᵀ * A * W_tilde) * (C * S)).trace - ((Uᵀ * A * U) * S ^ 2).trace := by
    rw [← totalObj_mul_orthogonal A_comp W' hR, totalObj_def]
    change -((W' * R)ᵀ * A * (W' * R)).trace = _
    rw [hframe]
    have hexp : (W_tilde * C + U * S)ᵀ * A * (W_tilde * C + U * S) =
        C * (W_tildeᵀ * A * W_tilde) * C + C * (W_tildeᵀ * A * U) * S +
        S * (Uᵀ * A * W_tilde) * C + S * (Uᵀ * A * U) * S := by
      simp only [C, S, Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have ht1 : (C * (W_tildeᵀ * A * W_tilde) * C).trace =
        ((W_tildeᵀ * A * W_tilde) * C ^ 2).trace := by
      rw [Matrix.trace_mul_comm _ C, ← Matrix.mul_assoc C C, ← sq, Matrix.trace_mul_comm]
    have ht2 : (C * (W_tildeᵀ * A * U) * S).trace = ((Uᵀ * A * W_tilde) * (C * S)).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAt]
      have hCt : Cᵀ = C := by dsimp only [C]; rw [Matrix.diagonal_transpose]
      have hSt : Sᵀ = S := by dsimp only [S]; rw [Matrix.diagonal_transpose]
      rw [hCt, hSt, Matrix.trace_mul_comm S]
      simp only [Matrix.mul_assoc]
    have ht3 : (S * (Uᵀ * A * W_tilde) * C).trace = ((Uᵀ * A * W_tilde) * (C * S)).trace := by
      rw [Matrix.trace_mul_comm _ C, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    have ht4 : (S * (Uᵀ * A * U) * S).trace = ((Uᵀ * A * U) * S ^ 2).trace := by
      rw [Matrix.trace_mul_comm _ S, ← Matrix.mul_assoc S S, ← sq, Matrix.trace_mul_comm]
    rw [ht1, ht2, ht3, ht4]; ring
  have hFW : totalObj A_comp W =
      -((W_tildeᵀ * A * W_tilde) * C ^ 2).trace - ((W_tildeᵀ * A * W_tilde) * S ^ 2).trace := by
    rw [← totalObj_mul_orthogonal A_comp W hQ₁, totalObj_def]
    change -(W_tildeᵀ * A * W_tilde).trace = _
    have hCS : C ^ 2 + S ^ 2 = 1 := by
      ext i j; dsimp only [C, S]
      rw [sq, sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.add_apply]
      by_cases hij : i = j
      · subst hij; simp [← sq]
      · simp [hij]
    conv_lhs => rw [← Matrix.mul_one (W_tildeᵀ * A * W_tilde), ← hCS, Matrix.mul_add,
      Matrix.trace_add]
    ring
  have hinner : ⟪totalRiemGrad A_comp W, grassmannLog W W'⟫_ℝ =
      -2 * ((Uᵀ * A * W_tilde) * Matrix.diagonal θ).trace := by
    rw [totalRiemGrad_def, hlog]
    change ⟪(-2 : ℝ) • ((1 - W * Wᵀ) * (A * W)), U * Matrix.diagonal θ * Q₁ᵀ⟫_ℝ = _
    rw [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]
    have htr := Matrix.frobenius_inner_eq_trace_conjTranspose_mul
      ((1 - W * Wᵀ) * (A * W)) (U * Matrix.diagonal θ * Q₁ᵀ)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at htr
    rw [htr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose, hAt]
    have hcompU : (1 - W * Wᵀ) * U = U := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hWU, Matrix.mul_zero, sub_zero]
    have hassoc : Wᵀ * A * (1 - W * Wᵀ) * (U * Matrix.diagonal θ * Q₁ᵀ) =
        (Wᵀ * A * ((1 - W * Wᵀ) * U)) * Matrix.diagonal θ * Q₁ᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hcompU, Matrix.trace_mul_comm _ Q₁ᵀ]
    simp only [Matrix.mul_assoc]
    have hWt_tr : Q₁ᵀ * Wᵀ = W_tildeᵀ := by
      dsimp only [W_tilde]; rw [Matrix.transpose_mul]
    rw [← Matrix.mul_assoc Q₁ᵀ Wᵀ, hWt_tr, ← Matrix.trace_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose, hAt]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (Matrix.diagonal θ), ← Matrix.mul_assoc Uᵀ]
    simp only [Matrix.mul_assoc]
  have hdiff : totalObj A_comp W' - totalObj A_comp W -
      ⟪totalRiemGrad A_comp W, grassmannLog W W'⟫_ℝ =
      ∑ i : Fin k,
        (Real.sin (θ i) ^ 2 * ((W_tildeᵀ * A * W_tilde) i i - (Uᵀ * A * U) i i) +
          2 * (θ i - Real.cos (θ i) * Real.sin (θ i)) * (Uᵀ * A * W_tilde) i i) := by
    rw [hFW', hFW, hinner]
    have hmat :
        ((W_tildeᵀ * A * W_tilde - Uᵀ * A * U) * S ^ 2 +
          (2 : ℝ) • ((Uᵀ * A * W_tilde) * (Matrix.diagonal θ - C * S))).trace =
        -((W_tildeᵀ * A * W_tilde) * C ^ 2).trace -
          2 * ((Uᵀ * A * W_tilde) * (C * S)).trace - ((Uᵀ * A * U) * S ^ 2).trace -
          (-((W_tildeᵀ * A * W_tilde) * C ^ 2).trace -
            ((W_tildeᵀ * A * W_tilde) * S ^ 2).trace) -
          -2 * ((Uᵀ * A * W_tilde) * Matrix.diagonal θ).trace := by
      rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul, Matrix.trace_sub,
        Matrix.mul_sub, Matrix.trace_sub]; ring
    rw [← hmat, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag1 : ∀ M : Matrix (Fin k) (Fin k) ℝ,
        (M * S ^ 2) i i = M i i * Real.sin (θ i) ^ 2 := fun M ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hne ↦ by
          dsimp only [S]
          rw [sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hne, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      dsimp only [S]; rw [sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, sq]
    have hdiag2 : ∀ M : Matrix (Fin k) (Fin k) ℝ,
        (M * (Matrix.diagonal θ - C * S)) i i =
          M i i * (θ i - Real.cos (θ i) * Real.sin (θ i)) := fun M ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hne ↦ by
          dsimp only [C, S]
          rw [Matrix.diagonal_mul_diagonal, Matrix.sub_apply,
            Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hne, sub_zero, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      dsimp only [C, S]
      rw [Matrix.diagonal_mul_diagonal, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_eq]
    rw [Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hdiag1, hdiag2,
      Matrix.sub_apply]; ring
  rw [Matrix.grassmannGeodesicDistSq_fin, Finset.mul_sum]
  suffices hterm_le : ∀ i : Fin k,
      Real.sin (θ i) ^ 2 * ((W_tildeᵀ * A * W_tilde) i i - (Uᵀ * A * U) i i) +
        2 * (θ i - Real.cos (θ i) * Real.sin (θ i)) * (Uᵀ * A * W_tilde) i i ≤ ν * θ i ^ 2 by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le i
    exact sub_le_iff_le_add'.mp (hdiff.symm ▸ hsum)
  intro i
  by_cases hθ0 : θ i = 0
  · simp [hθ0]
  · have hθ_pos : 0 < θ i := lt_of_le_of_ne (Matrix.principalAngle_nonneg W W' i) (Ne.symm hθ0)
    let w_vec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (W_tilde.col i)
    let u_vec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (U.col i)
    have hw_norm : ‖w_vec‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.real_norm_sq_eq]
      have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hW_tilde) i) i
      dsimp only [w_vec]
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        Matrix.col_apply, sq] using h
    have hu_norm : ‖u_vec‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.real_norm_sq_eq]
      have h := hUtU i i; have hpos' : 0 < Matrix.principalAngle W W' i := hθ_pos
      simp only [Matrix.mul_apply, Matrix.transpose_apply, true_and, hpos', ↓reduceIte] at h
      dsimp only [u_vec]; simpa only [Matrix.col_apply, sq] using h
    have hwu_inner : ⟪w_vec, u_vec⟫_ℝ = 0 := by
      have h := congrFun (congrFun hW_tilde_U i) i
      simpa only [w_vec, u_vec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Matrix.col_apply,
        mul_comm] using h
    have huw_inner : ⟪u_vec, w_vec⟫_ℝ = 0 := (real_inner_comm w_vec u_vec).trans hwu_inner
    let a : ℝ := ⟪w_vec, A_shift.toEuclideanLin w_vec⟫_ℝ
    let b : ℝ := ⟪u_vec, A_shift.toEuclideanLin u_vec⟫_ℝ
    let c : ℝ := ⟪u_vec, A_shift.toEuclideanLin w_vec⟫_ℝ
    have hinner_shift : ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪x, A_shift.toEuclideanLin y⟫_ℝ + c_mid * ⟪x, y⟫_ℝ :=
      fun x y ↦ by
        dsimp only [A_shift]
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
          real_inner_smul_right, toEuclideanLin_one_apply]; ring
    have ha_eq : (W_tildeᵀ * A * W_tilde) i i - (Uᵀ * A * U) i i = a - b := by
      rw [col_mul_mat_mul_col_eq_inner A W_tilde W_tilde i,
        col_mul_mat_mul_col_eq_inner A U U i, hinner_shift w_vec w_vec, hinner_shift u_vec u_vec,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw_norm, hu_norm]
      dsimp only [a, b]; ring
    have hc_eq : (Uᵀ * A * W_tilde) i i = c := by
      rw [col_mul_mat_mul_col_eq_inner A U W_tilde i, hinner_shift u_vec w_vec, huw_inner]
      dsimp only [c]; ring
    have hA_shift_symm : A_shift.IsHermitian :=
      hA.sub (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial c_mid)))
    have hr_sq : (a - b) ^ 2 + (2 * c) ^ 2 ≤ ν ^ 2 := by
      refine two_by_two_symm_quad_bound fun x y hxy1 ↦ ?_
      let v : EuclideanSpace ℝ (Fin d) := x • w_vec + y • u_vec
      have hv_norm : ‖v‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [← real_inner_self_eq_norm_sq]; dsimp only [v]
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, hwu_inner, huw_inner, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hw_norm, hu_norm]
        linear_combination hxy1
      have hsymm : ⟪w_vec, A_shift.toEuclideanLin u_vec⟫_ℝ = c := by
        dsimp only [c]
        have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_shift_symm
        exact (hsym w_vec u_vec).symm.trans (real_inner_comm _ _).symm
      have hform : ⟪v, A_shift.toEuclideanLin v⟫_ℝ = x ^ 2 * a + 2 * x * y * c + y ^ 2 * b := by
        dsimp only [v, a, b, c]
        rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, hsymm]
        ring
      rw [← hform]
      calc |⟪v, A_shift.toEuclideanLin v⟫_ℝ| ≤ ‖v‖ * ‖A_shift.toEuclideanLin v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ 1 * (Matrix.spectralNorm A_shift * ‖v‖) :=
            mul_le_mul (le_of_eq hv_norm) (Matrix.norm_toEuclideanLin_le_spectralNorm A_shift v)
              (norm_nonneg _) zero_le_one
        _ ≤ ν / 2 := by rw [hv_norm]; linarith
    rw [ha_eq, hc_eq]
    have hprod_sq : (Real.sin (θ i) ^ 2 * (a - b) +
        2 * (θ i - Real.cos (θ i) * Real.sin (θ i)) * c) ^ 2 ≤ (ν * θ i ^ 2) ^ 2 := by
      have hcs : (Real.sin (θ i) ^ 2 * (a - b) +
          2 * (θ i - Real.cos (θ i) * Real.sin (θ i)) * c) ^ 2 ≤
          (Real.sin (θ i) ^ 4 + (θ i - Real.cos (θ i) * Real.sin (θ i)) ^ 2) *
            ((a - b) ^ 2 + (2 * c) ^ 2) := by
        nlinarith [sq_nonneg (Real.sin (θ i) ^ 2 * (2 * c) -
          (θ i - Real.cos (θ i) * Real.sin (θ i)) * (a - b))]
      calc _ ≤ θ i ^ 4 * ν ^ 2 := hcs.trans <| mul_le_mul
            (sin_pow_four_add_sub_cos_mul_sin_sq_le_pow_four hθ_pos.le) hr_sq
            (by positivity) (by positivity)
        _ = (ν * θ i ^ 2) ^ 2 := by ring
    have hν_nn : 0 ≤ ν := spectralSpread_nonneg hd hA
    by_cases hsign : Real.sin (θ i) ^ 2 * (a - b) +
        2 * (θ i - Real.cos (θ i) * Real.sin (θ i)) * c ≤ 0
    · exact hsign.trans (by positivity)
    · exact (sq_le_sq₀ (not_le.mp hsign).le (by positivity)).mp hprod_sq

private lemma trajectory_step_diff_norm_le {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / avgSpectralSpread hd hA_comp)
    (traj : GrassiaTrajectory d k n A_comp η τ) (s : ℕ) :
    ‖traj.W (s + 1) - traj.W s‖ ≤ 2 * η * ‖traj.G s‖ := by
  have hν_pos : 0 < avgSpectralSpread hd hA_comp := one_div_pos.mp (lt_trans hη_pos hη_lt)
  have hην : η * avgSpectralSpread hd hA_comp < 1 := (lt_div_iff₀ hν_pos).mp hη_lt
  have hWs := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt s
  have hGs := traj.G_spectralNorm_le hd hA_comp hη_pos hη_lt s
  have hηGs : η * Matrix.spectralNorm (traj.G s) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hGs hη_pos.le) hην
  obtain ⟨hrank_s, huniq_s, _, _, _, _, _, _⟩ :=
    Papers.arxiv_2608_04406.polar_step_injective hWs hη_pos hηGs
  obtain ⟨B, hB, _⟩ := huniq_s
  have hBs : B = traj.W (s + 1) := by
    have hsing := Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor
      (hrank_s.trans (Fintype.card_fin k).symm)
    rw [traj.step_W s, Matrix.stiefelPolarFactor_def]
    exact Set.mem_singleton_iff.mp (hsing ▸ hB)
  have hproj : ‖(traj.W s - η • traj.G s) - traj.W (s + 1)‖ ≤
      ‖(traj.W s - η • traj.G s) - traj.W s‖ := by
    rw [← hBs, ← dist_eq_norm, ← dist_eq_norm]
    exact (NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨traj.W s, hWs⟩ |>.mp hB).2
      (traj.W s) hWs
  have htri : ‖traj.W (s + 1) - traj.W s‖ ≤
      ‖(traj.W s - η • traj.G s) - traj.W (s + 1)‖ +
        ‖(traj.W s - η • traj.G s) - traj.W s‖ := by
    rw [norm_sub_rev (traj.W s - η • traj.G s) (traj.W (s + 1))]
    simpa using norm_sub_le_norm_sub_add_norm_sub
      (traj.W (s + 1)) (traj.W s - η • traj.G s) (traj.W s)
  have hsub_id : ‖(traj.W s - η • traj.G s) - traj.W s‖ = η * ‖traj.G s‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
  linarith

/-- **One-step descent of function value**:
for any `GrassiaTrajectory` with bounded staleness `τ` and stepsize `0 < η ≤ η_0`,
`F(W^{t+1}) - F(W^t) ≤ -(1/4) η ‖grad F(W^t)‖_F^2 - (1/2) η ‖G^t‖_F^2 +
144 ν_avg^2 τ η^3 ∑_{s = [t - τ]_+}^{t - 1} ‖G^s‖_F^2` for all `t ≥ 0`. -/
theorem GrassiaTrajectory.one_step_descent {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ etaZero (spectralSpread hd (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread hd hA_comp) k)
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) :
    totalObj A_comp (traj.W (t + 1)) - totalObj A_comp (traj.W t) ≤
      -(1 / 4 : ℝ) * η * ‖totalRiemGrad A_comp (traj.W t)‖ ^ 2 -
        (1 / 2 : ℝ) * η * ‖traj.G t‖ ^ 2 +
        144 * avgSpectralSpread hd hA_comp ^ 2 * (τ : ℝ) * η ^ 3 *
          ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
  let hA := isHermitian_avgMatrix hA_comp
  let ν := spectralSpread hd hA
  let ν_avg := avgSpectralSpread hd hA_comp
  let K := (cPo k * Real.sqrt k + 4) * ν
  have hν_nn : 0 ≤ ν := spectralSpread_nonneg hd hA
  have hc_nn : 0 ≤ cPo k := (two_le_cPo k).trans' zero_le_two
  have hη_half_bound : η ≤ 1 / (2 * ν_avg) :=
    hη_le.trans (by rw [etaZero_def]; exact min_le_left _ _)
  have hη_K_bound : η ≤ 1 / (8 * K) := by
    refine hη_le.trans ?_; rw [etaZero_def]
    calc min (1 / (2 * ν_avg)) (1 / (8 * ν * (cPo k * Real.sqrt k + 4)))
        ≤ 1 / (8 * ν * (cPo k * Real.sqrt k + 4)) := min_le_right _ _
      _ = 1 / (8 * K) := by dsimp only [K]; ring
  obtain ⟨_, _, hη_lt⟩ := eta_half_lt_inv hη_pos hη_half_bound
  have h8K_pos : 0 < 8 * K := one_div_pos.mp (lt_of_lt_of_le hη_pos hη_K_bound)
  have hKη : K * η ≤ 1 / 8 := by have := (le_div_iff₀ h8K_pos).mp hη_K_bound; linarith
  have hWt := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt t
  have hWt1 := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt (t + 1)
  have hangles := (traj.polar_step_injective hd hA_comp hη_pos hη_lt t).2.2.2
  obtain ⟨hdist_le, _⟩ := traj.geodesicDist_step_le hd hA_comp hη_pos hη_half_bound t
  obtain ⟨E, hlog_eq, hE_norm⟩ := traj.grassmannLog_decomp hd hA_comp hη_pos hη_half_bound t
  have hgrad_norm := totalRiemGrad_norm_le hd hA hWt
  have hgrad_inner : ⟪totalRiemGrad A_comp (traj.W t),
      grassmannTangentProj (traj.W t) (traj.G t)⟫_ℝ =
      ⟪totalRiemGrad A_comp (traj.W t), traj.G t⟫_ℝ := by
    rw [totalRiemGrad_def]
    change ⟪(-2 : ℝ) • grassmannTangentProj (traj.W t) (avgMatrix A_comp * traj.W t),
      grassmannTangentProj (traj.W t) (traj.G t)⟫_ℝ =
      ⟪(-2 : ℝ) • grassmannTangentProj (traj.W t) (avgMatrix A_comp * traj.W t), traj.G t⟫_ℝ
    rw [Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left,
      starRingEnd_apply, star_trivial]
    conv_rhs => rw [inner_grassmannTangentProj_left hWt]
  have htaylor1 : totalObj A_comp (traj.W (t + 1)) - totalObj A_comp (traj.W t) ≤
      -η * ⟪totalRiemGrad A_comp (traj.W t), traj.G t⟫_ℝ +
        K * η ^ 2 * ‖traj.G t‖ ^ 2 := by
    have ht := totalObj_sub_le_grassmannTaylor hd hA hWt hWt1 hangles
    have hdist_sq : Matrix.grassmannGeodesicDistSq (traj.W t) (traj.W (t + 1)) ≤
        4 * η ^ 2 * ‖traj.G t‖ ^ 2 := by
      rw [Matrix.grassmannGeodesicDistSq_comm, ← Matrix.sq_grassmannGeodesicDist]
      calc Matrix.grassmannGeodesicDist (traj.W (t + 1)) (traj.W t) ^ 2
          ≤ (2 * η * ‖traj.G t‖) ^ 2 :=
            pow_le_pow_left₀ (Matrix.grassmannGeodesicDist_nonneg _ _) hdist_le 2
        _ = 4 * η ^ 2 * ‖traj.G t‖ ^ 2 := by ring
    have hinner_E : ⟪totalRiemGrad A_comp (traj.W t), E⟫_ℝ ≤
        cPo k * Real.sqrt k * ν * η ^ 2 * ‖traj.G t‖ ^ 2 := by
      calc ⟪totalRiemGrad A_comp (traj.W t), E⟫_ℝ
          ≤ ‖totalRiemGrad A_comp (traj.W t)‖ * ‖E‖ := real_inner_le_norm _ _
        _ ≤ (Real.sqrt k * ν) * (cPo k * η ^ 2 * ‖traj.G t‖ ^ 2) :=
            mul_le_mul hgrad_norm hE_norm (norm_nonneg E) (by positivity)
        _ = cPo k * Real.sqrt k * ν * η ^ 2 * ‖traj.G t‖ ^ 2 := by ring
    have hlog_ip :
        ⟪totalRiemGrad A_comp (traj.W t), grassmannLog (traj.W t) (traj.W (t + 1))⟫_ℝ =
        -η * ⟪totalRiemGrad A_comp (traj.W t), traj.G t⟫_ℝ +
          ⟪totalRiemGrad A_comp (traj.W t), E⟫_ℝ := by
      rw [hlog_eq, inner_add_right, inner_neg_right]
      have hsmul : ⟪totalRiemGrad A_comp (traj.W t),
          η • grassmannTangentProj (traj.W t) (traj.G t)⟫_ℝ =
          η * ⟪totalRiemGrad A_comp (traj.W t), traj.G t⟫_ℝ := by
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_comm, hgrad_inner]
      rw [hsmul]; ring
    rw [hlog_ip] at ht
    have hν_dist : ν * Matrix.grassmannGeodesicDistSq (traj.W t) (traj.W (t + 1)) ≤
        4 * ν * η ^ 2 * ‖traj.G t‖ ^ 2 := by
      calc ν * Matrix.grassmannGeodesicDistSq (traj.W t) (traj.W (t + 1))
          ≤ ν * (4 * η ^ 2 * ‖traj.G t‖ ^ 2) := mul_le_mul_of_nonneg_left hdist_sq hν_nn
        _ = 4 * ν * η ^ 2 * ‖traj.G t‖ ^ 2 := by ring
    have hK_eq : K * η ^ 2 * ‖traj.G t‖ ^ 2 =
        cPo k * Real.sqrt k * ν * η ^ 2 * ‖traj.G t‖ ^ 2 +
          4 * ν * η ^ 2 * ‖traj.G t‖ ^ 2 := by dsimp only [K]; ring
    linarith
  have hlag_diff : ∀ i : Fin n,
      ‖traj.W (t - traj.staleness t i) - traj.W t‖ ≤
        2 * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ := fun i ↦ by
    rw [norm_sub_rev]
    have htele : ∀ a b : ℕ, a ≤ b → traj.W b - traj.W a =
        ∑ s ∈ Finset.Ico a b, (traj.W (s + 1) - traj.W s) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ← ih]; abel
    rw [htele (t - traj.staleness t i) t (Nat.sub_le t _)]
    calc ‖∑ s ∈ Finset.Ico (t - traj.staleness t i) t, (traj.W (s + 1) - traj.W s)‖
        ≤ ∑ s ∈ Finset.Ico (t - traj.staleness t i) t, ‖traj.W (s + 1) - traj.W s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.Ico (t - traj.staleness t i) t, (2 * η * ‖traj.G s‖) :=
          Finset.sum_le_sum fun s _ ↦
            trajectory_step_diff_norm_le hd hA_comp hη_pos hη_lt traj s
      _ = 2 * η * ∑ s ∈ Finset.Ico (t - traj.staleness t i) t, ‖traj.G s‖ := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_left (Nat.sub_le_sub_left (traj.staleness_le_tau t i) t))
              fun _ _ _ ↦ norm_nonneg _)
            (by positivity)
  let ΔG : Matrix (Fin d) (Fin k) ℝ := traj.G t - totalRiemGrad A_comp (traj.W t)
  have hΔG_norm : ‖ΔG‖ ≤ 12 * ν_avg * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ := by
    have hΔG_eq : ΔG = ((n : ℝ)⁻¹) • ∑ i : Fin n,
        (compRiemGrad (A_comp i) (traj.W (t - traj.staleness t i)) -
          compRiemGrad (A_comp i) (traj.W t)) := by
      dsimp only [ΔG]
      rw [traj.agg_eq t, totalRiemGrad_eq_avg, ← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [traj.cache_eq t]
    rw [hΔG_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n,
          (compRiemGrad (A_comp i) (traj.W (t - traj.staleness t i)) -
            compRiemGrad (A_comp i) (traj.W t))‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖compRiemGrad (A_comp i) (traj.W (t - traj.staleness t i)) -
              compRiemGrad (A_comp i) (traj.W t)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (6 * spectralSpread hd (hA_comp i) *
              (2 * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          have hWi := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt (t - traj.staleness t i)
          exact (compRiemGrad_lipschitz hd (hA_comp i) hWi hWt).trans
            (mul_le_mul_of_nonneg_left (hlag_diff i)
              (mul_nonneg (by norm_num) (spectralSpread_nonneg hd (hA_comp i))))
      _ = 12 * ν_avg * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ := by
          have hterm_eq : ∀ i : Fin n,
              6 * spectralSpread hd (hA_comp i) *
                (2 * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) =
              spectralSpread hd (hA_comp i) *
                (12 * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) := fun i ↦ by ring
          simp_rw [hterm_eq, ← Finset.sum_mul]; dsimp only [ν_avg]
          rw [avgSpectralSpread_def]; ring
  have hΔG_sq :
      ‖ΔG‖ ^ 2 ≤ 144 * ν_avg ^ 2 * η ^ 2 * (τ : ℝ) *
        ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
    have hcs : (∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) ^ 2 ≤
        ((Finset.Ico (t - τ) t).card : ℝ) * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (t - τ) t)
        (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖traj.G s‖)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
    have hcard_le : ((Finset.Ico (t - τ) t).card : ℝ) ≤ (τ : ℝ) := by
      rw [Nat.card_Ico]; exact Nat.cast_le.mpr (by omega)
    calc ‖ΔG‖ ^ 2 ≤ (12 * ν_avg * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg ΔG) hΔG_norm 2
      _ = 144 * ν_avg ^ 2 * η ^ 2 * (∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) ^ 2 := by ring
      _ ≤ 144 * ν_avg ^ 2 * η ^ 2 *
            ((τ : ℝ) * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hcard_le
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (by positivity)
      _ = 144 * ν_avg ^ 2 * η ^ 2 * (τ : ℝ) * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 :=
          by ring
  have hinner_grad_G : ⟪totalRiemGrad A_comp (traj.W t), traj.G t⟫_ℝ =
      (1 / 2 : ℝ) * ‖totalRiemGrad A_comp (traj.W t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖traj.G t‖ ^ 2 - (1 / 2 : ℝ) * ‖ΔG‖ ^ 2 := by
    have hsub_sq := norm_sub_sq_real (traj.G t) (totalRiemGrad A_comp (traj.W t))
    rw [real_inner_comm] at hsub_sq; dsimp only [ΔG]; linarith
  have hGt_sq : ‖traj.G t‖ ^ 2 ≤ 2 * ‖ΔG‖ ^ 2 + 2 * ‖totalRiemGrad A_comp (traj.W t)‖ ^ 2 := by
    have hG_split : traj.G t = ΔG + totalRiemGrad A_comp (traj.W t) := by dsimp only [ΔG]; abel
    rw [hG_split]
    have htri := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le ΔG (totalRiemGrad A_comp (traj.W t))) 2
    nlinarith [sq_nonneg (‖ΔG‖ - ‖totalRiemGrad A_comp (traj.W t)‖)]
  exact one_step_descent_scalar_combine hη_pos.le (by dsimp only [K]; positivity) hKη
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htaylor1 hinner_grad_G hGt_sq hΔG_sq
    (sq_nonneg _) (by positivity)

end OneStepDescent

end Papers.arxiv_2608_04406
