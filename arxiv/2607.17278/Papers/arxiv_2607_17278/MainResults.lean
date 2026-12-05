module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Suijie Wang, "Log-Concavity of
   Conic Intrinsic Volumes", arXiv:2607.17278 (v1), https://arxiv.org/abs/2607.17278. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConicIntrinsicVolume.Basic
public import Papers.arxiv_2607_17278.SetIdentity
public import Papers.arxiv_2607_17278.GammaDuplication
public import Papers.arxiv_2607_17278.TakemuraKuriki
public import Papers.arxiv_2607_17278.CircularCone

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Refined Log-Concavity of Conic Intrinsic Volumes and Amelunxen's Conjecture

This module synthesizes the geometric, analytic, and probabilistic developments of
Houshan Fu and Suijie Wang, *Log-Concavity of Conic Intrinsic Volumes* (`arXiv:2607.17278v1`),
proving the strengthened conic log-concavity inequality, resolving Amelunxen's log-concavity
conjecture in arbitrary finite-dimensional real inner product spaces, and bundling the Section 4
witnesses and circular-cone counterexamples to ultra-log-concavity:

1. **Refined log-concavity (`refined_logConcavity_conicIntrinsicVolume`)**: combines the
   Takemura–Kuriki mixed-volume formula with the Aleksandrov–Fenchel inequality on
   `coneBallBody C` and `polarBallBody C`, together with the binomial-and-ball-volume ratio
   identity, to yield `v_k(C)^2 ≥ \rho_k \rho_{n - k} v_{k - 1}(C) v_{k + 1}(C)` for all
   `1 ≤ k ≤ n - 1` and all proper cones `C`.
2. **Coordinate-free extension (`refined_logConcavity_conicIntrinsicVolume_of_innerProductSpace`)**:
   transports the inequality from `EuclideanSpace ℝ (Fin n)` to any finite-dimensional real inner
   product space `E` via `(stdOrthonormalBasis ℝ E).repr` and orthogonal invariance of
   `ProperCone.conicIntrinsicVolume`.
3. **Amelunxen's conjecture and strictness**: deduces
   `logConcavity_conicIntrinsicVolume` and `logConcavity_conicIntrinsicVolume_of_innerProductSpace`
   from `1 < \rho_k \rho_{n - k}` (`one_lt_rho_mul_rho`), and establishes strict log-concavity
   `strict_logConcavity_of_pos_adjacent` whenever adjacent intrinsic volumes are positive.
4. **Concrete witnesses and counterexample synthesis**: evaluates `\rho_1 = \pi / 2`
   (`rho_one_eq`), verifies the strict gap for `ProperCone.nonnegOrthant (Fin 2)`
   (`nonnegOrthant_fin2_strict_refined_logConcavity`), checks degenerate cones
   `ProperCone.planarHalfspace` and `ProperCone.planarRay`, confirms full interval support of
   `\mathrm{Circ}_4(\pi / 3)` (`circFourThirdPi_pos_on_support`), and bundles the complete
   Section 4 synthesis (`circFourThirdPi_logConcave_and_not_ulc`).

## Main declarations

- `Papers.arxiv_2607_17278.refined_logConcavity_conicIntrinsicVolume`
- `Papers.arxiv_2607_17278.refined_logConcavity_conicIntrinsicVolume_of_innerProductSpace`
- `Papers.arxiv_2607_17278.logConcavity_conicIntrinsicVolume`
- `Papers.arxiv_2607_17278.logConcavity_conicIntrinsicVolume_of_innerProductSpace`
- `Papers.arxiv_2607_17278.strict_logConcavity_of_pos_adjacent`
- `Papers.arxiv_2607_17278.strict_logConcavity_of_pos_adjacent_of_innerProductSpace`
- `Papers.arxiv_2607_17278.rho_one_eq`
- `Papers.arxiv_2607_17278.nonnegOrthant_fin2_strict_refined_logConcavity`
- `Papers.arxiv_2607_17278.planarHalfspace_refined_logConcavity`
- `Papers.arxiv_2607_17278.planarRay_refined_logConcavity`
- `Papers.arxiv_2607_17278.circFourThirdPi_pos_on_support`
- `Papers.arxiv_2607_17278.exists_polyhedral_subcone_pos_support_not_ulc`
- `Papers.arxiv_2607_17278.circFourThirdPi_logConcave_and_not_ulc`

## Source correspondence

Formalizes `Manuscript.tex` Section 1,
Amelunxen's conic log-concavity conjecture, and Section 4 (`\label{sec:refined}`, and the
circular-cone and polyhedral counterexamples to Poisson and binomial
ultra-log-concavity), proved in Lean with standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_17278

/-! ### Main refined log-concavity theorem and Amelunxen's conjecture -/

section MainTheorems

/-- **Refined log-concavity of conic intrinsic volumes**: for `1 ≤ n`, every proper cone `C` in
`EuclideanSpace ℝ (Fin n)` and every `1 ≤ k ≤ n - 1` satisfy
`v_k(C)^2 ≥ \rho_k \rho_{n - k} v_{k - 1}(C) v_{k + 1}(C)`. -/
theorem refined_logConcavity_conicIntrinsicVolume {n : ℕ} (hn : 1 ≤ n)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    C.conicIntrinsicVolume k ^ 2 ≥
      rho k * rho (n - k) * C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) := by
  have hkn_add : k + 1 ≤ n := by omega
  have hk_le : k ≤ n := by omega
  have hkm_le : k - 1 ≤ n := by omega
  have hAF := binaryMixedVolume_coneBallBody_polarBallBody_sq_ge_mul C hk1 hkn_add
  rw [takemura_kuriki_mixedVolume hn C hk_le, takemura_kuriki_mixedVolume hn C hkm_le,
    takemura_kuriki_mixedVolume hn C hkn_add] at hAF
  have hsub1 : n - (k - 1) = n - k + 1 := by omega
  have hsub2 : n - (k + 1) = n - k - 1 := by omega
  rw [hsub1, hsub2] at hAF
  let c_k : ℝ := omega k * omega (n - k) / (Nat.choose n k : ℝ)
  let c_m : ℝ := omega (k - 1) * omega (n - k + 1) / (Nat.choose n (k - 1) : ℝ)
  let c_p : ℝ := omega (k + 1) * omega (n - k - 1) / (Nat.choose n (k + 1) : ℝ)
  have hc_k : 0 < c_k := div_pos (mul_pos (omega_pos k) (omega_pos (n - k)))
    (Nat.cast_pos.mpr (Nat.choose_pos hk_le))
  have hch_k : (Nat.choose n k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos hk_le)).ne'
  have hch_m : (Nat.choose n (k - 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos hkm_le)).ne'
  have hch_p : (Nat.choose n (k + 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos hkn_add)).ne'
  have hω_k : omega k ≠ 0 := omega_ne_zero k
  have hω_nk : omega (n - k) ≠ 0 := omega_ne_zero (n - k)
  have hratio : c_m * c_p / c_k ^ 2 = rho k * rho (n - k) := by
    rw [← choose_ratio_mul_omega_ratio hk1 hkn_add]
    dsimp [c_m, c_p, c_k]
    field_simp [hch_k, hch_m, hch_p, hω_k, hω_nk]
  have hAF' : (c_m * c_p) * C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) ≤
      C.conicIntrinsicVolume k ^ 2 * c_k ^ 2 := by
    have h1 : (c_k * C.conicIntrinsicVolume k) ^ 2 = C.conicIntrinsicVolume k ^ 2 * c_k ^ 2 := by
      ring
    have h2 : (c_m * C.conicIntrinsicVolume (k - 1)) * (c_p * C.conicIntrinsicVolume (k + 1)) =
        (c_m * c_p) * C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) := by
      ring
    dsimp only [c_k, c_m, c_p] at h1 h2
    linarith
  have hdiv : (c_m * c_p / c_k ^ 2) * C.conicIntrinsicVolume (k - 1) *
      C.conicIntrinsicVolume (k + 1) ≤ C.conicIntrinsicVolume k ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hc_k)]
    exact hAF'
  rwa [hratio] at hdiv

/-- **Refined log-concavity of conic intrinsic volumes on an arbitrary finite-dimensional real
inner product space**: for `1 ≤ Module.finrank ℝ E`, every proper cone `C : ProperCone ℝ E`
and every `1 ≤ k ≤ Module.finrank ℝ E - 1` satisfy
`v_k(C)^2 ≥ \rho_k \rho_{n - k} v_{k - 1}(C) v_{k + 1}(C)`. -/
theorem refined_logConcavity_conicIntrinsicVolume_of_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : 1 ≤ Module.finrank ℝ E)
    (C : ProperCone ℝ E) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank ℝ E - 1) :
    C.conicIntrinsicVolume k ^ 2 ≥
      rho k * rho (Module.finrank ℝ E - k) * C.conicIntrinsicVolume (k - 1) *
        C.conicIntrinsicVolume (k + 1) := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr
  let C' : ProperCone ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    C.map (e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have hmain := refined_logConcavity_conicIntrinsicVolume hE C' hk1 hkn
  simpa only [C', ProperCone.conicIntrinsicVolume_map_linearIsometryEquiv] using hmain

/-- **Amelunxen's conic log-concavity conjecture**: for `1 ≤ n`, every proper cone `C` in
`EuclideanSpace ℝ (Fin n)` satisfies `v_k(C)^2 ≥ v_{k - 1}(C) v_{k + 1}(C)` for all
`1 ≤ k ≤ n - 1`. -/
theorem logConcavity_conicIntrinsicVolume {n : ℕ} (hn : 1 ≤ n)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    C.conicIntrinsicVolume k ^ 2 ≥
      C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) := by
  have href := refined_logConcavity_conicIntrinsicVolume hn C hk1 hkn
  have hrho : 1 ≤ rho k * rho (n - k) := (one_lt_rho_mul_rho hk1 (by omega)).le
  have hprod : 0 ≤ C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) :=
    mul_nonneg (C.conicIntrinsicVolume_nonneg (k - 1)) (C.conicIntrinsicVolume_nonneg (k + 1))
  have hmul : C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) ≤
      rho k * rho (n - k) * C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) := by
    calc
      C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1)
        = 1 * (C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1)) := (one_mul _).symm
      _ ≤ (rho k * rho (n - k)) *
            (C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1)) :=
          mul_le_mul_of_nonneg_right hrho hprod
      _ = rho k * rho (n - k) * C.conicIntrinsicVolume (k - 1) *
            C.conicIntrinsicVolume (k + 1) := by ring
  exact hmul.trans href

/-- **Amelunxen's conic log-concavity conjecture on an arbitrary finite-dimensional real inner
product space**: for `1 ≤ Module.finrank ℝ E`, every proper cone `C : ProperCone ℝ E` satisfies
`v_k(C)^2 ≥ v_{k - 1}(C) v_{k + 1}(C)` for all `1 ≤ k ≤ Module.finrank ℝ E - 1`. -/
theorem logConcavity_conicIntrinsicVolume_of_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : 1 ≤ Module.finrank ℝ E)
    (C : ProperCone ℝ E) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank ℝ E - 1) :
    C.conicIntrinsicVolume k ^ 2 ≥
      C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) := by
  have href := refined_logConcavity_conicIntrinsicVolume_of_innerProductSpace hE C hk1 hkn
  have hrho : 1 ≤ rho k * rho (Module.finrank ℝ E - k) :=
    (one_lt_rho_mul_rho hk1 (by omega)).le
  have hprod : 0 ≤ C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) :=
    mul_nonneg (C.conicIntrinsicVolume_nonneg (k - 1)) (C.conicIntrinsicVolume_nonneg (k + 1))
  have hmul : C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) ≤
      rho k * rho (Module.finrank ℝ E - k) * C.conicIntrinsicVolume (k - 1) *
        C.conicIntrinsicVolume (k + 1) := by
    calc
      C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1)
        = 1 * (C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1)) := (one_mul _).symm
      _ ≤ (rho k * rho (Module.finrank ℝ E - k)) *
            (C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1)) :=
          mul_le_mul_of_nonneg_right hrho hprod
      _ = rho k * rho (Module.finrank ℝ E - k) * C.conicIntrinsicVolume (k - 1) *
            C.conicIntrinsicVolume (k + 1) := by ring
  exact hmul.trans href

/-- **Strict log-concavity when adjacent intrinsic volumes are positive**: whenever
`0 < v_{k - 1}(C)` and `0 < v_{k + 1}(C)` for `1 ≤ k ≤ n - 1`, the refined lower bound
strictly exceeds `v_{k - 1}(C) v_{k + 1}(C)`, forcing strict log-concavity
`v_{k - 1}(C) v_{k + 1}(C) < v_k(C)^2`. -/
theorem strict_logConcavity_of_pos_adjacent {n : ℕ} (hn : 1 ≤ n)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hprev : 0 < C.conicIntrinsicVolume (k - 1))
    (hnext : 0 < C.conicIntrinsicVolume (k + 1)) :
    C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) <
        rho k * rho (n - k) * C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) ∧
      C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) <
        C.conicIntrinsicVolume k ^ 2 := by
  have href := refined_logConcavity_conicIntrinsicVolume hn C hk1 hkn
  have hrho : 1 < rho k * rho (n - k) := one_lt_rho_mul_rho hk1 (by omega)
  have hprod : 0 < C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) :=
    mul_pos hprev hnext
  have hstrict : C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) <
      rho k * rho (n - k) * C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) := by
    calc
      C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1)
        = 1 * (C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1)) := (one_mul _).symm
      _ < (rho k * rho (n - k)) *
            (C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1)) :=
          mul_lt_mul_of_pos_right hrho hprod
      _ = rho k * rho (n - k) * C.conicIntrinsicVolume (k - 1) *
            C.conicIntrinsicVolume (k + 1) := by ring
  exact ⟨hstrict, lt_of_lt_of_le hstrict href⟩

/-- **Strict log-concavity on an arbitrary finite-dimensional real inner product space when
adjacent intrinsic volumes are positive**: whenever `0 < v_{k - 1}(C)` and `0 < v_{k + 1}(C)`
for `1 ≤ k ≤ Module.finrank ℝ E - 1`, the refined lower bound strictly exceeds
`v_{k - 1}(C) v_{k + 1}(C)`, forcing strict log-concavity
`v_{k - 1}(C) v_{k + 1}(C) < v_k(C)^2`. -/
theorem strict_logConcavity_of_pos_adjacent_of_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : 1 ≤ Module.finrank ℝ E)
    (C : ProperCone ℝ E) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank ℝ E - 1)
    (hprev : 0 < C.conicIntrinsicVolume (k - 1))
    (hnext : 0 < C.conicIntrinsicVolume (k + 1)) :
    C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) <
        rho k * rho (Module.finrank ℝ E - k) * C.conicIntrinsicVolume (k - 1) *
          C.conicIntrinsicVolume (k + 1) ∧
      C.conicIntrinsicVolume (k - 1) * C.conicIntrinsicVolume (k + 1) <
        C.conicIntrinsicVolume k ^ 2 := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr
  let C' : ProperCone ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    C.map (e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have hprev' : 0 < C'.conicIntrinsicVolume (k - 1) := by
    simpa only [C', ProperCone.conicIntrinsicVolume_map_linearIsometryEquiv] using hprev
  have hnext' : 0 < C'.conicIntrinsicVolume (k + 1) := by
    simpa only [C', ProperCone.conicIntrinsicVolume_map_linearIsometryEquiv] using hnext
  have hstrict := strict_logConcavity_of_pos_adjacent hE C' hk1 hkn hprev' hnext'
  simpa only [C', ProperCone.conicIntrinsicVolume_map_linearIsometryEquiv] using hstrict

end MainTheorems

/-! ### Concrete domain witnesses and counterexample synthesis -/

section WitnessesAndSynthesis

/-- Exact evaluation `\rho_1 = \pi / 2`. -/
theorem rho_one_eq : rho 1 = Real.pi / 2 := by
  have homega2 : omega 2 = Real.pi := by
    rw [omega_eq_pi_rpow_div_gamma]
    norm_num [Real.Gamma_two]
  rw [rho_def, omega_zero, omega_one, homega2]
  norm_num
  ring

/-- Nonnegative orthant witness in `ℝ²`: verifies `v_0 = 1/4`, `v_1 = 1/2`, `v_2 = 1/4` and
the strict refined gap `\rho_1^2 v_0 v_2 = \pi^2 / 64 < 1/4 = v_1^2`. -/
theorem nonnegOrthant_fin2_strict_refined_logConcavity :
    (ProperCone.nonnegOrthant (Fin 2)).conicIntrinsicVolume 0 = 1 / 4 ∧
      (ProperCone.nonnegOrthant (Fin 2)).conicIntrinsicVolume 1 = 1 / 2 ∧
      (ProperCone.nonnegOrthant (Fin 2)).conicIntrinsicVolume 2 = 1 / 4 ∧
      rho 1 * rho (2 - 1) * (ProperCone.nonnegOrthant (Fin 2)).conicIntrinsicVolume 0 *
          (ProperCone.nonnegOrthant (Fin 2)).conicIntrinsicVolume 2 <
        (ProperCone.nonnegOrthant (Fin 2)).conicIntrinsicVolume 1 ^ 2 ∧
      (Real.pi / 2) ^ 2 * (1 / 4) * (1 / 4) < (1 / 2) ^ 2 := by
  have hv := ProperCone.conicIntrinsicVolume_nonnegOrthant_fin2
  have hgap : (Real.pi / 2) ^ 2 * (1 / 4) * (1 / 4) < (1 / 2) ^ 2 := by
    have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    linarith
  refine ⟨hv.1, hv.2.1, hv.2.2, ?_, hgap⟩
  rw [show (2 - 1 : ℕ) = 1 from rfl, rho_one_eq, hv.1, hv.2.1, hv.2.2]
  simpa [sq] using hgap

/-- Degenerate non-salient cone witness `ProperCone.planarHalfspace` in `ℝ²`: verifies
failure of salience, exact evaluation `1 / 4 ≥ 0` at `k = 1`, and refined log-concavity. -/
theorem planarHalfspace_refined_logConcavity :
    ¬ ProperCone.planarHalfspace.IsSalient ∧
      ProperCone.planarHalfspace.conicIntrinsicVolume 1 ^ 2 = 1 / 4 ∧
      rho 1 * rho (2 - 1) * ProperCone.planarHalfspace.conicIntrinsicVolume 0 *
          ProperCone.planarHalfspace.conicIntrinsicVolume 2 = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 →
        ProperCone.planarHalfspace.conicIntrinsicVolume k ^ 2 ≥
          rho k * rho (2 - k) * ProperCone.planarHalfspace.conicIntrinsicVolume (k - 1) *
            ProperCone.planarHalfspace.conicIntrinsicVolume (k + 1) := by
  have hv := ProperCone.conicIntrinsicVolume_planarHalfspace
  refine ⟨ProperCone.not_isSalient_planarHalfspace, ?_, ?_, fun k hk1 hkn ↦
    refined_logConcavity_conicIntrinsicVolume (by omega) ProperCone.planarHalfspace hk1 hkn⟩
  · rw [hv.2.1]; norm_num
  · rw [hv.1, hv.2.2]; ring

/-- Degenerate lower-dimensional cone witness `ProperCone.planarRay` in `ℝ²`: verifies
failure of solidity, exact evaluation `1 / 4 ≥ 0` at `k = 1`, and refined log-concavity. -/
theorem planarRay_refined_logConcavity :
    ¬ ProperCone.planarRay.IsSolid ∧
      ProperCone.planarRay.conicIntrinsicVolume 1 ^ 2 = 1 / 4 ∧
      rho 1 * rho (2 - 1) * ProperCone.planarRay.conicIntrinsicVolume 0 *
          ProperCone.planarRay.conicIntrinsicVolume 2 = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 →
        ProperCone.planarRay.conicIntrinsicVolume k ^ 2 ≥
          rho k * rho (2 - k) * ProperCone.planarRay.conicIntrinsicVolume (k - 1) *
            ProperCone.planarRay.conicIntrinsicVolume (k + 1) := by
  have hv := ProperCone.conicIntrinsicVolume_planarRay
  refine ⟨ProperCone.not_isSolid_planarRay, ?_, ?_, fun k hk1 hkn ↦
    refined_logConcavity_conicIntrinsicVolume (by omega) ProperCone.planarRay hk1 hkn⟩
  · rw [hv.2.1]; norm_num
  · rw [hv.1, hv.2.2]; ring

/-- Full interval support of `\mathrm{Circ}_4(\pi / 3)`: all five conic intrinsic volumes
`v_0, \dots, v_4` are strictly positive. -/
theorem circFourThirdPi_pos_on_support :
    ∀ k ≤ 4, 0 < circFourThirdPi.conicIntrinsicVolume k := by
  have hsqrt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hdiv : Real.sqrt 3 / (4 * Real.pi) < 1 / 6 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  intro k hk
  rcases k with _ | _ | _ | _ | _ | k
  · rw [conicIntrinsicVolume_circFourThirdPi_zero, circFourThirdPiV0_def]
    linarith
  · rw [conicIntrinsicVolume_circFourThirdPi_one, circFourThirdPiV1_def]
    norm_num
  · rw [conicIntrinsicVolume_circFourThirdPi_two, circFourThirdPiV2_def]
    positivity
  · rw [conicIntrinsicVolume_circFourThirdPi_three, circFourThirdPiV3_def]
    norm_num
  · rw [conicIntrinsicVolume_circFourThirdPi_four, circFourThirdPiV4_def]
    linarith
  · omega

/-- Arbitrarily close inscribed finitely generated polyhedral subcones of
`\mathrm{Circ}_4(\pi / 3)` have full interval support `0 < v_k` for all `k ≤ 4` while violating
both Poisson ultra-log-concavity and binomial `\mathrm{ULC}(4)`. -/
theorem exists_polyhedral_subcone_pos_support_not_ulc :
    ∀ ε > 0, ∃ (m : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin 4)),
      ProperCone.fgSpan g ≤ circFourThirdPi ∧
      ProperCone.conicDist (ProperCone.fgSpan g) circFourThirdPi < ε ∧
      (∀ k ≤ 4, 0 < (ProperCone.fgSpan g).conicIntrinsicVolume k) ∧
      ¬ IsPoissonULC 4 (ProperCone.fgSpan g).conicIntrinsicVolume ∧
      ¬ IsBinomialULC 4 (ProperCone.fgSpan g).conicIntrinsicVolume := by
  intro ε hε
  let d : ProperCone ℝ (EuclideanSpace ℝ (Fin 4)) → ℝ :=
    fun P ↦ ProperCone.conicDist P circFourThirdPi
  let l := Filter.comap d (nhds (0 : ℝ))
  have hl : Filter.Tendsto d l (nhds (0 : ℝ)) := Filter.tendsto_comap
  have hpos_all : ∀ k ∈ Finset.range 5,
      ∀ᶠ P in l, 0 < P.conicIntrinsicVolume k := fun k hk ↦ by
    have hk4 : k ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (ProperCone.tendsto_conicIntrinsicVolume_of_tendsto_conicDist hl k).eventually
      (lt_mem_nhds (circFourThirdPi_pos_on_support k hk4))
  have hev := Filter.eventually_comap.mp
    (((Filter.eventually_all_finset (Finset.range 5)).mpr hpos_all).and
      (eventually_not_ulc_of_tendsto_conicDist_circFourThirdPi hl))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨m, g, hg_mem, hdist⟩ :=
    circFourThirdPi.exists_fgSpan_le_conicDist_lt (lt_min hε hδ_pos)
  have hclose := hball (y := d (ProperCone.fgSpan g)) (by
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (ProperCone.conicDist_nonneg (ProperCone.fgSpan g) circFourThirdPi)]
    exact lt_of_lt_of_le hdist (min_le_right ε δ)) (ProperCone.fgSpan g) rfl
  exact ⟨m, g, ProperCone.fgSpan_le_iff.mpr hg_mem, lt_of_lt_of_le hdist (min_le_left ε δ),
    fun k hk ↦ hclose.1 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
    hclose.2.1, hclose.2.2⟩

/-- Combined counterexample synthesis for `\mathrm{Circ}_4(\pi / 3)` and its inscribed
polyhedral approximations: `\mathrm{Circ}_4(\pi / 3)` satisfies both refined and unrefined
log-concavity and has strictly positive intrinsic volumes across `{0, \dots, 4}`, yet violates
both `IsPoissonULC 4` and `IsBinomialULC 4`; moreover, arbitrarily close inscribed polyhedral
cones `ProperCone.fgSpan g ≤ circFourThirdPi` also have strictly positive intrinsic volumes
across `{0, \dots, 4}` and satisfy refined log-concavity while violating both `IsPoissonULC 4`
and `IsBinomialULC 4`. -/
theorem circFourThirdPi_logConcave_and_not_ulc :
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      circFourThirdPi.conicIntrinsicVolume k ^ 2 ≥
        rho k * rho (4 - k) * circFourThirdPi.conicIntrinsicVolume (k - 1) *
          circFourThirdPi.conicIntrinsicVolume (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        circFourThirdPi.conicIntrinsicVolume k ^ 2 ≥
          circFourThirdPi.conicIntrinsicVolume (k - 1) *
            circFourThirdPi.conicIntrinsicVolume (k + 1)) ∧
      (∀ k ≤ 4, 0 < circFourThirdPi.conicIntrinsicVolume k) ∧
      ¬ IsPoissonULC 4 circFourThirdPi.conicIntrinsicVolume ∧
      ¬ IsBinomialULC 4 circFourThirdPi.conicIntrinsicVolume ∧
      (∀ ε > 0, ∃ (m : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin 4)),
        ProperCone.fgSpan g ≤ circFourThirdPi ∧
        ProperCone.conicDist (ProperCone.fgSpan g) circFourThirdPi < ε ∧
        (∀ k ≤ 4, 0 < (ProperCone.fgSpan g).conicIntrinsicVolume k) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
          (ProperCone.fgSpan g).conicIntrinsicVolume k ^ 2 ≥
            rho k * rho (4 - k) * (ProperCone.fgSpan g).conicIntrinsicVolume (k - 1) *
              (ProperCone.fgSpan g).conicIntrinsicVolume (k + 1)) ∧
        ¬ IsPoissonULC 4 (ProperCone.fgSpan g).conicIntrinsicVolume ∧
        ¬ IsBinomialULC 4 (ProperCone.fgSpan g).conicIntrinsicVolume) := by
  refine ⟨fun k hk1 hk3 ↦ refined_logConcavity_conicIntrinsicVolume (by omega) circFourThirdPi
      hk1 hk3,
    fun k hk1 hk3 ↦ logConcavity_conicIntrinsicVolume (by omega) circFourThirdPi hk1 hk3,
    circFourThirdPi_pos_on_support, not_isPoissonULC_circFourThirdPi,
    not_isBinomialULC_circFourThirdPi, fun ε hε ↦ ?_⟩
  obtain ⟨m, g, hg_le, hdist, hpos, hnotP, hnotB⟩ :=
    exists_polyhedral_subcone_pos_support_not_ulc ε hε
  exact ⟨m, g, hg_le, hdist, hpos,
    fun k hk1 hk3 ↦ refined_logConcavity_conicIntrinsicVolume (by omega) (ProperCone.fgSpan g)
      hk1 hk3,
    hnotP, hnotB⟩

end WitnessesAndSynthesis

end Papers.arxiv_2607_17278

end
