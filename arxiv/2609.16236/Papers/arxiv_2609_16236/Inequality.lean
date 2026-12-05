module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Fuad Kittaneh,
   Yicen Ma, "A proof of the Fong--Tsui conjecture", arXiv:2609.16236,
   https://arxiv.org/abs/2609.16236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.LyapunovEquation

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

/-!
# An Operator Lyapunov Inequality on Complex Hilbert Spaces

Formalizes the quadratic-commutator operator inequality for bounded linear operators on a
complete complex Hilbert space: if `H = H^* ≥ δ • 1` with `δ > 0`, `X = X^*`, `F ≥ 0`, and
`X ^ 2 + Complex.I • (H * X - X * H) + H * F + F * H ≤ 0`, then `X = 0` and `F = 0`.

## Main declarations

- `Papers.arxiv_2609_16236.sq_add_commutator_identity`: the anticommutator-commutator square
  identity `(H * Y + Y * H) ^ 2 = H * (2 • (Y * H * Y)) + (2 • (Y * H * Y)) * H + [H, Y]^* [H, Y]`
  for self-adjoint `H, Y`.
- `Papers.arxiv_2609_16236.commutator_add_commutator_identity`: the algebraic identity
  `H * (H * Y - Y * H) + (H * Y - Y * H) * H = H * (H * Y + Y * H) - (H * Y + Y * H) * H`.
- `Papers.arxiv_2609_16236.quadratic_commutator_eq_zero`: vanishing `X = 0 ∧ F = 0` from the
  quadratic-commutator operator inequality under uniform positivity of `H`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_16236

section Identities

/-- For self-adjoint operators `H` and `Y` on a complex Hilbert space, the square of the
anticommutator `H * Y + Y * H` decomposes into `H * (2 • (Y * H * Y)) + (2 • (Y * H * Y)) * H`
plus the positive commutator square `star (H * Y - Y * H) * (H * Y - Y * H)`. -/
theorem sq_add_commutator_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H Y : E →L[ℂ] E} (hH : IsSelfAdjoint H) (hY : IsSelfAdjoint Y) :
    (H * Y + Y * H) ^ 2 =
      H * ((2 : ℂ) • (Y * H * Y)) + ((2 : ℂ) • (Y * H * Y)) * H +
        star (H * Y - Y * H) * (H * Y - Y * H) := by
  have hstar : star (H * Y - Y * H) = Y * H - H * Y := by
    simp only [star_sub, star_mul, hH.star_eq, hY.star_eq]
  rw [hstar]
  simp only [two_smul]
  noncomm_ring

/-- For any bounded operators `H` and `Y`, the anticommutator of `H` with `[H, Y]` equals the
commutator of `H` with `H * Y + Y * H`. -/
theorem commutator_add_commutator_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (H Y : E →L[ℂ] E) :
    H * (H * Y - Y * H) + (H * Y - Y * H) * H = H * (H * Y + Y * H) - (H * Y + Y * H) * H := by
  noncomm_ring

end Identities

section MainInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma re_inner_algebraMap_apply (r : ℝ) (x : E) :
    RCLike.re ⟪(algebraMap ℝ (E →L[ℂ] E) r) x, x⟫_ℂ = r * ‖x‖ ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ r (1 : E →L[ℂ] E),
    smul_apply, one_apply_eq_self, inner_smul_left,
    RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    mul_comm]

private lemma re_inner_sq_selfAdjoint {Y : E →L[ℂ] E} (hY : IsSelfAdjoint Y) (x : E) :
    RCLike.re ⟪(Y ^ 2) x, x⟫_ℂ = ‖Y x‖ ^ 2 := by
  have hinner : ⟪(Y ^ 2) x, x⟫_ℂ = ⟪Y x, Y x⟫_ℂ := by
    calc
      ⟪(Y ^ 2) x, x⟫_ℂ = ⟪Y (Y x), x⟫_ℂ := by simp [sq]
      _ = ⟪Y x, star Y x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right Y (Y x) x).symm
      _ = ⟪Y x, Y x⟫_ℂ := by rw [hY.star_eq]
  rw [hinner, inner_self_eq_norm_sq]

omit [CompleteSpace E] in
private lemma algebraMap_real_mul_eq_smul (r : ℝ) (A : E →L[ℂ] E) :
    algebraMap ℝ (E →L[ℂ] E) r * A = r • A := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma one_add_four_nsmul_sq_le_pow {Y : E →L[ℂ] E} (hY : IsSelfAdjoint Y) (n : ℕ) :
    1 + algebraMap ℝ (E →L[ℂ] E) (4 * (n : ℝ)) * Y ^ 2 ≤
      (1 + algebraMap ℝ (E →L[ℂ] E) 4 * Y ^ 2) ^ n := by
  let V : E →L[ℂ] E := 1 + ((2 : ℂ) * Complex.I) • Y
  have hV_star : star V = 1 - ((2 : ℂ) * Complex.I) • Y := by
    dsimp [V]
    rw [star_add, star_one, star_smul, hY.star_eq]
    have hconj : star ((2 : ℂ) * Complex.I) = -((2 : ℂ) * Complex.I) := by
      simp [Complex.conj_I]
    rw [hconj, neg_smul, ← sub_eq_add_neg]
  have hI2 : ((2 : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I) = -4 := by
    calc
      ((2 : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I)
          = 4 * (Complex.I * Complex.I) := by ring
      _ = 4 * (-1) := by rw [Complex.I_mul_I]
      _ = -4 := by norm_num
  have hVV : star V * V = 1 + algebraMap ℝ (E →L[ℂ] E) 4 * Y ^ 2 := by
    rw [hV_star, algebraMap_real_mul_eq_smul, ← algebraMap_smul ℂ (4 : ℝ) (Y ^ 2)]
    dsimp [V]
    simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub, sq]
    norm_num
    rw [smul_smul, hI2]
    module
  have hcomm_starV_Y2 : Commute (star V) (Y ^ 2) := by
    rw [Commute, SemiconjBy, hV_star]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq, mul_assoc]
  have hY2_sa : IsSelfAdjoint (Y ^ 2) := hY.pow 2
  induction n with
  | zero => simp
  | succ n ih =>
    have hconj :
        star V * (1 + algebraMap ℝ (E →L[ℂ] E) (4 * (n : ℝ)) * Y ^ 2) * V ≤
          star V * ((1 + algebraMap ℝ (E →L[ℂ] E) 4 * Y ^ 2) ^ n) * V :=
      star_left_conjugate_le_conjugate ih V
    have hcomm_lhs :
        Commute (star V) (1 + algebraMap ℝ (E →L[ℂ] E) (4 * (n : ℝ)) * Y ^ 2) := by
      rw [algebraMap_real_mul_eq_smul]
      exact (Commute.one_right (star V)).add_right (hcomm_starV_Y2.smul_right _)
    have hcomm_rhs :
        Commute (star V) ((1 + algebraMap ℝ (E →L[ℂ] E) 4 * Y ^ 2) ^ n) := by
      rw [algebraMap_real_mul_eq_smul]
      exact ((Commute.one_right (star V)).add_right (hcomm_starV_Y2.smul_right _)).pow_right n
    have hrhs_eq :
        star V * ((1 + algebraMap ℝ (E →L[ℂ] E) 4 * Y ^ 2) ^ n) * V =
          (1 + algebraMap ℝ (E →L[ℂ] E) 4 * Y ^ 2) ^ (n + 1) := by
      rw [hcomm_rhs.eq, mul_assoc, hVV, ← pow_succ]
    have hlhs_eq :
        star V * (1 + algebraMap ℝ (E →L[ℂ] E) (4 * (n : ℝ)) * Y ^ 2) * V =
          1 + algebraMap ℝ (E →L[ℂ] E) (4 * ((n + 1 : ℕ) : ℝ)) * Y ^ 2 +
            (16 * (n : ℝ)) • (star (Y ^ 2) * Y ^ 2) := by
      rw [hcomm_lhs.eq, mul_assoc, hVV]
      simp only [algebraMap_real_mul_eq_smul, Nat.cast_add, Nat.cast_one, add_smul, mul_add,
        add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hY2_sa.star_eq]
      module
    have hrem_nonneg : 0 ≤ (16 * (n : ℝ)) • (star (Y ^ 2) * Y ^ 2) :=
      smul_nonneg (by positivity) (star_mul_self_nonneg (Y ^ 2))
    rw [hlhs_eq, hrhs_eq] at hconj
    exact le_trans (le_add_of_nonneg_right hrem_nonneg) hconj

/-- If `H, X, F : E →L[ℂ] E` on a complete complex Hilbert space satisfy `H = H^* ≥ δ • 1` with
`δ > 0`, `X = X^*`, `F ≥ 0`, and `X ^ 2 + Complex.I • (H * X - X * H) + H * F + F * H ≤ 0`,
then `X = 0` and `F = 0`. -/
theorem quadratic_commutator_eq_zero {H X F : E →L[ℂ] E} {δ : ℝ} (hδ : 0 < δ)
    (hH_sa : IsSelfAdjoint H) (hH_ge : algebraMap ℝ (E →L[ℂ] E) δ ≤ H)
    (hX_sa : IsSelfAdjoint X) (hF_nonneg : 0 ≤ F)
    (hineq : X ^ 2 + Complex.I • (H * X - X * H) + H * F + F * H ≤ 0) :
    X = 0 ∧ F = 0 := by
  let Y : E →L[ℂ] E := ContinuousLinearMap.lyapunovIntegral H X
  have hY_eq : H * Y + Y * H = X := ContinuousLinearMap.lyapunovIntegral_spec hδ hH_sa hH_ge
  have hY_sa : IsSelfAdjoint Y :=
    ContinuousLinearMap.isSelfAdjoint_lyapunovIntegral hδ hH_sa hH_ge hX_sa
  let Z : E →L[ℂ] E := (2 : ℂ) • (Y * H * Y) + Complex.I • (H * Y - Y * H) + F
  have hF_sa : IsSelfAdjoint F :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hF_nonneg).isSelfAdjoint
  have hZ_sa : IsSelfAdjoint Z := by
    dsimp [Z]
    refine IsSelfAdjoint.add (IsSelfAdjoint.add ?_ ?_) hF_sa
    · rw [IsSelfAdjoint, star_smul, star_mul, star_mul, hH_sa.star_eq, hY_sa.star_eq, mul_assoc]
      norm_num
    · rw [IsSelfAdjoint, star_smul, star_sub, star_mul, star_mul, hH_sa.star_eq, hY_sa.star_eq,
        Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hHZ_eq :
      H * Z + Z * H =
        X ^ 2 + Complex.I • (H * X - X * H) + H * F + F * H -
          star (H * Y - Y * H) * (H * Y - Y * H) := by
    have h1 : H * Z + Z * H =
        (H * ((2 : ℂ) • (Y * H * Y)) + ((2 : ℂ) • (Y * H * Y)) * H) +
          Complex.I • (H * (H * Y - Y * H) + (H * Y - Y * H) * H) + (H * F + F * H) := by
      dsimp [Z]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
      abel
    have hsq :
        H * ((2 : ℂ) • (Y * H * Y)) + ((2 : ℂ) • (Y * H * Y)) * H =
          X ^ 2 - star (H * Y - Y * H) * (H * Y - Y * H) := by
      rw [← hY_eq, sq_add_commutator_identity hH_sa hY_sa]
      abel
    rw [h1, hsq, commutator_add_commutator_identity H Y, hY_eq]
    abel
  have hHZ_nonpos : H * Z + Z * H ≤ 0 := by
    rw [hHZ_eq]
    refine sub_nonpos.mpr (le_trans hineq ?_)
    exact star_mul_self_nonneg _
  have hZ_nonpos : Z ≤ 0 :=
    ContinuousLinearMap.nonpos_of_isSelfAdjoint_of_lyapunov_nonpos hδ hH_sa hH_ge hZ_sa hHZ_nonpos
  let V : E →L[ℂ] E := 1 + ((2 : ℂ) * Complex.I) • Y
  have hI2 : ((2 : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I) = -4 := by
    calc
      ((2 : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I)
          = 4 * (Complex.I * Complex.I) := by ring
      _ = 4 * (-1) := by rw [Complex.I_mul_I]
      _ = -4 := by norm_num
  have hV_star : star V = 1 - ((2 : ℂ) * Complex.I) • Y := by
    dsimp [V]
    rw [star_add, star_one, star_smul, hY_sa.star_eq]
    have hconj : star ((2 : ℂ) * Complex.I) = -((2 : ℂ) * Complex.I) := by
      simp [Complex.conj_I]
    rw [hconj, neg_smul, ← sub_eq_add_neg]
  have hVHV_eq : star V * H * V = H + (2 : ℂ) • Z - (2 : ℂ) • F := by
    rw [hV_star]
    dsimp [V, Z]
    simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      hI2, smul_add, smul_sub]
    module
  have hVHV_le : star V * H * V ≤ H := by
    rw [hVHV_eq]
    have h2Z : (2 : ℂ) • Z ≤ 0 := by
      have hcast : (2 : ℂ) • Z = (2 : ℝ) • Z := by
        rw [← algebraMap_smul ℂ (2 : ℝ) Z]
        norm_num
      rw [hcast]
      exact smul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) hZ_nonpos
    have h2F : 0 ≤ (2 : ℂ) • F := by
      have hcast : (2 : ℂ) • F = (2 : ℝ) • F := by
        rw [← algebraMap_smul ℂ (2 : ℝ) F]
        norm_num
      rw [hcast]
      exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hF_nonneg
    have h1 : H + (2 : ℂ) • Z ≤ H := add_le_of_nonpos_right h2Z
    exact le_trans (sub_le_self _ h2F) h1
  have hVnHVn_le : ∀ n : ℕ, star (V ^ n) * H * V ^ n ≤ H := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : star (V ^ (n + 1)) * H * V ^ (n + 1) =
          star V * (star (V ^ n) * H * V ^ n) * V := by
        rw [pow_succ, star_mul]
        simp only [mul_assoc]
      rw [hstep]
      exact le_trans (star_left_conjugate_le_conjugate ih V) hVHV_le
  have hVV_eq : star V * V = 1 + algebraMap ℝ (E →L[ℂ] E) 4 * Y ^ 2 := by
    rw [hV_star, algebraMap_real_mul_eq_smul, ← algebraMap_smul ℂ (4 : ℝ) (Y ^ 2)]
    dsimp [V]
    simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub, sq]
    norm_num
    rw [smul_smul, hI2]
    module
  have hcomm_V : Commute (star V) V := by
    rw [Commute, SemiconjBy, hVV_eq, hV_star, algebraMap_real_mul_eq_smul,
      ← algebraMap_smul ℂ (4 : ℝ) (Y ^ 2)]
    dsimp [V]
    simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq]
    norm_num
    rw [smul_smul, hI2]
    module
  have hVnVn_eq : ∀ n : ℕ, star (V ^ n) * V ^ n = (star V * V) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        star (V ^ (n + 1)) * V ^ (n + 1)
            = star V * (star (V ^ n) * V ^ n) * V := by
                rw [pow_succ, star_mul]
                simp only [mul_assoc]
        _ = star V * (star V * V) ^ n * V := by rw [ih]
        _ = (star V * V) ^ n * star V * V := by
            have hc : Commute (star V) ((star V * V) ^ n) :=
              ((Commute.refl (star V)).mul_right hcomm_V).pow_right n
            rw [hc.eq]
        _ = (star V * V) ^ (n + 1) := by rw [mul_assoc, ← pow_succ]
  have hbound_op : ∀ n : ℕ,
      algebraMap ℝ (E →L[ℂ] E) δ * (1 + algebraMap ℝ (E →L[ℂ] E) (4 * (n : ℝ)) * Y ^ 2) ≤
        algebraMap ℝ (E →L[ℂ] E) ‖H‖ := by
    intro n
    have h1 :
        algebraMap ℝ (E →L[ℂ] E) δ * (1 + algebraMap ℝ (E →L[ℂ] E) (4 * (n : ℝ)) * Y ^ 2) ≤
          algebraMap ℝ (E →L[ℂ] E) δ * (star (V ^ n) * V ^ n) := by
      rw [hVnVn_eq, hVV_eq, algebraMap_real_mul_eq_smul, algebraMap_real_mul_eq_smul]
      exact smul_le_smul_of_nonneg_left (one_add_four_nsmul_sq_le_pow hY_sa n) (le_of_lt hδ)
    have h2 :
        algebraMap ℝ (E →L[ℂ] E) δ * (star (V ^ n) * V ^ n) ≤ star (V ^ n) * H * V ^ n := by
      have hconj := star_left_conjugate_le_conjugate hH_ge (V ^ n)
      have hcomm_δ : star (V ^ n) * algebraMap ℝ (E →L[ℂ] E) δ * V ^ n =
          algebraMap ℝ (E →L[ℂ] E) δ * (star (V ^ n) * V ^ n) := by
        rw [← Algebra.commutes δ (star (V ^ n)), mul_assoc]
      rwa [hcomm_δ] at hconj
    exact le_trans h1 (le_trans h2 (le_trans (hVnHVn_le n) hH_sa.le_algebraMap_norm_self))
  have hbound_vec : ∀ (n : ℕ) (x : E),
      4 * (n : ℝ) * δ * ‖Y x‖ ^ 2 ≤ (‖H‖ - δ) * ‖x‖ ^ 2 := by
    intro n x
    have hop := hbound_op n
    rw [ContinuousLinearMap.le_def] at hop
    have hpos := hop.re_inner_nonneg_left x
    rw [sub_apply, inner_sub_left, map_sub] at hpos
    have hlhs :
        RCLike.re
            ⟪(algebraMap ℝ (E →L[ℂ] E) δ *
                (1 + algebraMap ℝ (E →L[ℂ] E) (4 * (n : ℝ)) * Y ^ 2) : E →L[ℂ] E) x, x⟫_ℂ =
          δ * ‖x‖ ^ 2 + 4 * (n : ℝ) * δ * ‖Y x‖ ^ 2 := by
      have hexp :
          algebraMap ℝ (E →L[ℂ] E) δ * (1 + algebraMap ℝ (E →L[ℂ] E) (4 * (n : ℝ)) * Y ^ 2) =
            algebraMap ℝ (E →L[ℂ] E) δ + algebraMap ℝ (E →L[ℂ] E) (δ * (4 * (n : ℝ))) * Y ^ 2 := by
        rw [mul_add, mul_one, ← mul_assoc, ← map_mul]
      have hexp_x :
          (algebraMap ℝ (E →L[ℂ] E) δ *
              (1 + algebraMap ℝ (E →L[ℂ] E) (4 * (n : ℝ)) * Y ^ 2) : E →L[ℂ] E) x =
            (algebraMap ℝ (E →L[ℂ] E) δ +
              algebraMap ℝ (E →L[ℂ] E) (δ * (4 * (n : ℝ))) * Y ^ 2 : E →L[ℂ] E) x := by
        rw [hexp]
      rw [hexp_x, add_apply, inner_add_left, map_add, re_inner_algebraMap_apply]
      have hterm2 :
          RCLike.re ⟪(algebraMap ℝ (E →L[ℂ] E) (δ * (4 * (n : ℝ))) * Y ^ 2) x, x⟫_ℂ =
            4 * (n : ℝ) * δ * ‖Y x‖ ^ 2 := by
        rw [algebraMap_real_mul_eq_smul, ← algebraMap_smul ℂ (δ * (4 * (n : ℝ))) (Y ^ 2),
          smul_apply, inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul, re_inner_sq_selfAdjoint hY_sa x]
        ring
      rw [hterm2]
    rw [re_inner_algebraMap_apply, hlhs] at hpos
    linarith
  have hY_zero : Y = 0 := by
    ext x
    rw [zero_apply]
    by_contra hx
    have hYx_pos : 0 < ‖Y x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    have hc_pos : 0 < 4 * δ * ‖Y x‖ ^ 2 := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((‖H‖ - δ) * ‖x‖ ^ 2 / (4 * δ * ‖Y x‖ ^ 2))
    have hlt : (‖H‖ - δ) * ‖x‖ ^ 2 < (n : ℝ) * (4 * δ * ‖Y x‖ ^ 2) := (div_lt_iff₀ hc_pos).mp hn
    have hle := hbound_vec n x
    linarith [show 4 * (n : ℝ) * δ * ‖Y x‖ ^ 2 = (n : ℝ) * (4 * δ * ‖Y x‖ ^ 2) by ring]
  have hX_zero : X = 0 := by
    rw [← hY_eq, hY_zero, mul_zero, zero_mul, add_zero]
  have hF_nonpos : F ≤ 0 := by
    have hZF : Z = F := by
      dsimp [Z]
      rw [hY_zero]
      simp
    rwa [← hZF]
  exact ⟨hX_zero, le_antisymm hF_nonpos hF_nonneg⟩

end MainInequality

end Papers.arxiv_2609_16236
