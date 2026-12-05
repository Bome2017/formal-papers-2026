module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hajlasz, Christopher Musco,
   Jonathan Weare, Robert J. Webber, "Dimension-independent eigenvalue approximation for sparse
   matrices", arXiv:2610.14620, https://arxiv.org/abs/2610.14620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceIteration
public import Mathlib.Analysis.MeanInequalitiesPow
public import Papers.arxiv_2610_14620.Algorithms
public import Papers.arxiv_2610_14620.Spectrum

/-!
# Classical Power Method Convergence (Gapless PSD and Gapped Cases)

Convergence analysis of the classical power method (`alg:power` / `powerMethod`) for Hermitian
matrices in `arXiv:2610.14620`:

1. Equivalence `powerMethodLoop_eq_powerIter` between the breakdown-guarded loop
   `powerMethodLoop` and normalized `Matrix.powerIter` whenever `l₁ ≠ 0` and `⟪v₁, x₀⟫ ≠ 0`.
2. Gapless positive-semidefinite eigenvalue error bound `prop_gapped_power_gapless`
   (`prop:gapped_power`, item 1) via weighted generalized mean / Hölder moment monotonicity
   `M_{2q}^{2q+1} ≤ M_{2q+1}^{2q}`.
3. Gapped eigenvector overlap and eigenvalue error bounds `prop_gapped_power_gapped`
   (`prop:gapped_power`, item 2) and combined proposition `prop_gapped_power`.

## Source correspondence

- `paper.tex` (`arXiv:2610.14620`):
  - Section 4.2 (`prop:gapped_power`, L808--862): `powerMethodLoop_eq_powerIter`,
    `prop_gapped_power_gapless`, `prop_gapped_power_gapped`, `prop_gapped_power`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14620

open Polynomial
open scoped ComplexOrder InnerProductSpace Matrix

section PowerMethod

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private lemma pow_toEuclideanLin_eq (A : Matrix ι ι 𝕜) (t : ℕ) :
    (A ^ t).toEuclideanLin = (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 ι)) ^ t := by
  induction t with
  | zero =>
    ext x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  | succ t ih =>
    rw [pow_succ', pow_succ', Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, ← ih]
    rfl

private lemma inner_leading_pow_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    (x₀ : EuclideanSpace 𝕜 ι) (t : ℕ) :
    ⟪v₁, (A ^ t).toEuclideanLin x₀⟫_𝕜 = (l₁ : 𝕜) ^ t * ⟪v₁, x₀⟫_𝕜 := by
  have hv₁_eig : A.toEuclideanLin v₁ = (l₁ : 𝕜) • v₁ :=
    ((isEigenpair_def A l₁ v₁).mp ((isLeadingEigenpair_def A hA l₁ v₁).mp hl₁).1).2
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  induction t with
  | zero => simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  | succ t ih =>
    rw [pow_toEuclideanLin_eq, pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
      ← hsym v₁ _, hv₁_eig, inner_smul_left, RCLike.conj_ofReal, ← pow_toEuclideanLin_eq, ih]
    ring

/-- When `(l₁, v₁)` is a leading eigenpair with `l₁ ≠ 0`, `‖x₀‖ = 1`, and `⟪v₁, x₀⟫_𝕜 ≠ 0`, the
power method loop never terminates early, coincides with `Matrix.powerIter A x₀ t`, maintains
unit norm, and keeps `(A ^ t).toEuclideanLin x₀ ≠ 0`. -/
theorem powerMethodLoop_eq_powerIter {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    (hl₁0 : l₁ ≠ 0) {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : ‖x₀‖ = 1) (hov : ⟪v₁, x₀⟫_𝕜 ≠ 0)
    (t : ℕ) :
    (powerMethodLoop A x₀ t).1 = false ∧
      (powerMethodLoop A x₀ t).2 = Matrix.powerIter A x₀ t ∧
      ‖(powerMethodLoop A x₀ t).2‖ = 1 ∧
      (A ^ t).toEuclideanLin x₀ ≠ 0 := by
  have hpow_ne : ∀ k : ℕ, (A ^ k).toEuclideanLin x₀ ≠ 0 := fun k hk0 ↦ by
    have hinner := inner_leading_pow_eq hA hl₁ x₀ k
    rw [hk0, inner_zero_right] at hinner
    have hl₁k : (l₁ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hl₁0
    exact mul_ne_zero (pow_ne_zero k hl₁k) hov hinner.symm
  have hstep : ∀ k : ℕ,
      (powerMethodLoop A x₀ k).1 = false ∧
        (powerMethodLoop A x₀ k).2 = Matrix.powerIter A x₀ k ∧
        ‖(powerMethodLoop A x₀ k).2‖ = 1 := fun k ↦ by
    induction k with
    | zero =>
      rw [powerMethodLoop_zero]
      refine ⟨rfl, ?_, hx₀⟩
      simp [Matrix.powerIter_zero, hx₀]
    | succ k ih =>
      rcases ih with ⟨hflag, hvec, -⟩
      have hAk : (A ^ k).toEuclideanLin x₀ ≠ 0 := hpow_ne k
      have hAk1 : (A ^ (k + 1)).toEuclideanLin x₀ ≠ 0 := hpow_ne (k + 1)
      have hray : Matrix.powerIter A x₀ k =
          (‖(A ^ k).toEuclideanLin x₀‖ : 𝕜)⁻¹ • (A ^ k).toEuclideanLin x₀ :=
        Matrix.powerIter_eq_inv_norm_smul_pow A x₀ hAk
      have hy_eq : A.toEuclideanLin (Matrix.powerIter A x₀ k) =
          (‖(A ^ k).toEuclideanLin x₀‖ : 𝕜)⁻¹ • (A ^ (k + 1)).toEuclideanLin x₀ := by
        rw [hray, map_smul, pow_toEuclideanLin_eq A k, pow_toEuclideanLin_eq A (k + 1),
          pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      have hy_ne : A.toEuclideanLin (powerMethodLoop A x₀ k).2 ≠ 0 := by
        rw [hvec, hy_eq, smul_ne_zero_iff]
        refine ⟨inv_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hAk)), hAk1⟩
      have hsucc : powerMethodLoop A x₀ (k + 1) =
          (false, (‖A.toEuclideanLin (powerMethodLoop A x₀ k).2‖ : 𝕜)⁻¹ •
            A.toEuclideanLin (powerMethodLoop A x₀ k).2) := by
        rw [powerMethodLoop_succ]
        dsimp only
        rw [hflag]
        simp [hy_ne]
      rw [hsucc, hvec, ← Matrix.powerIter_succ]
      exact ⟨rfl, rfl, Matrix.norm_powerIter_eq_one A x₀ hAk1⟩
  exact ⟨(hstep t).1, (hstep t).2.1, (hstep t).2.2, hpow_ne t⟩

private lemma powerMethod_eq_ray_formulas {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    (hl₁0 : l₁ ≠ 0) {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : ‖x₀‖ = 1) (hov : ⟪v₁, x₀⟫_𝕜 ≠ 0)
    (q : ℕ) :
    let z := (A ^ q).toEuclideanLin x₀
    z ≠ 0 ∧
      ‖(powerMethod A x₀ q).2‖ = 1 ∧
      (powerMethod A x₀ q).1 = RCLike.re ⟪z, A.toEuclideanLin z⟫_𝕜 / ‖z‖ ^ 2 ∧
      ∀ u : EuclideanSpace 𝕜 ι,
        ‖⟪u, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2 = ‖⟪u, z⟫_𝕜‖ ^ 2 / ‖z‖ ^ 2 := by
  intro z
  obtain ⟨hflag, hvec, hnorm, hz_ne⟩ := powerMethodLoop_eq_powerIter hl₁ hl₁0 hx₀ hov q
  have hpm : powerMethod A x₀ q =
      (RCLike.re ⟪Matrix.powerIter A x₀ q, A.toEuclideanLin (Matrix.powerIter A x₀ q)⟫_𝕜,
        Matrix.powerIter A x₀ q) := by
    rw [powerMethod_def]
    dsimp only
    rw [hflag, hvec]
    rfl
  have hray : Matrix.powerIter A x₀ q = (‖z‖ : 𝕜)⁻¹ • z :=
    Matrix.powerIter_eq_inv_norm_smul_pow A x₀ hz_ne
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  refine ⟨hz_ne, ?_, ?_, ?_⟩
  · rw [hpm]
    simpa [hvec] using hnorm
  · rw [hpm, hray]
    dsimp only
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_inv, RCLike.conj_ofReal]
    have hmul : ((‖z‖ : 𝕜)⁻¹ * ((‖z‖ : 𝕜)⁻¹ * ⟪z, A.toEuclideanLin z⟫_𝕜)) =
        (((‖z‖ ^ 2 : ℝ)⁻¹ : ℝ) : 𝕜) * ⟪z, A.toEuclideanLin z⟫_𝕜 := by
      push_cast
      ring
    rw [hmul, RCLike.re_ofReal_mul, inv_mul_eq_div]
  · intro u
    rw [hpm, hray, inner_smul_right, norm_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hnorm_pos, mul_pow, inv_pow, inv_mul_eq_div]

private lemma re_inner_nonneg_of_posSemidef {A : Matrix ι ι 𝕜} (hA_psd : A.PosSemidef)
    (u : EuclideanSpace 𝕜 ι) :
    0 ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 := by
  have heq : ⟪u, A.toEuclideanLin u⟫_𝕜 = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply, RCLike.star_def,
      mul_comm]
  rw [heq]
  exact hA_psd.re_dotProduct_nonneg u.ofLp

/-- **Power method convergence (`prop:gapped_power`, gapless PSD case, L812--816)**:
for positive-semidefinite `A` with leading eigenpair `(l₁, v₁)`, unit vector `x₀` with
`⟪v₁, x₀⟫_𝕜 ≠ 0`, `ε ∈ (0, 1)`, and `q ≥ (1 / (2ε)) * log(1 / |⟪v₁, x₀⟫|²)`,
`|l₁ - (powerMethod A x₀ q).1| ≤ ε * |l₁|`. -/
theorem prop_gapped_power_gapless {A : Matrix ι ι 𝕜} (hA_psd : A.PosSemidef)
    {hA : A.IsHermitian} {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι}
    (hl₁ : IsLeadingEigenpair A hA l₁ v₁) {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : ‖x₀‖ = 1)
    (hov : ⟪v₁, x₀⟫_𝕜 ≠ 0) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {q : ℕ}
    (hq : (1 / (2 * ε)) * Real.log (1 / ‖⟪v₁, x₀⟫_𝕜‖ ^ 2) ≤ q) :
    |l₁ - (powerMethod A x₀ q).1| ≤ ε * |l₁| := by
  by_cases hl0 : l₁ = 0
  · subst hl0
    have hA_zero : ∀ x : EuclideanSpace 𝕜 ι, A.toEuclideanLin x = 0 := fun x ↦ by
      have hbd := norm_toEuclideanLin_le_of_isLeadingEigenpair hl₁ x
      simp only [abs_zero, zero_mul] at hbd
      exact norm_le_zero_iff.mp hbd
    have hpm0 : (powerMethod A x₀ q).1 = 0 := by
      cases q with
      | zero =>
        rw [powerMethod_def, powerMethodLoop_zero]
        dsimp only
        simp [hA_zero x₀]
      | succ k =>
        have hstep : ∀ t : ℕ, powerMethodLoop A x₀ (t + 1) = (true, x₀) := fun t ↦ by
          induction t with
          | zero =>
            rw [powerMethodLoop_succ, powerMethodLoop_zero]
            simp [hA_zero x₀]
          | succ t ih =>
            rw [powerMethodLoop_succ, ih]
            simp
        rw [powerMethod_def, hstep k]
        simp
    simp [hpm0]
  have hl₁_nn : 0 ≤ l₁ := by
    have hv₁_norm : ‖v₁‖ = 1 :=
      ((isEigenpair_def A l₁ v₁).mp ((isLeadingEigenpair_def A hA l₁ v₁).mp hl₁).1).1
    have hv₁_eig : A.toEuclideanLin v₁ = (l₁ : 𝕜) • v₁ :=
      ((isEigenpair_def A l₁ v₁).mp ((isLeadingEigenpair_def A hA l₁ v₁).mp hl₁).1).2
    have hre := re_inner_nonneg_of_posSemidef hA_psd v₁
    rw [hv₁_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv₁_norm] at hre
    simpa using hre
  have hl₁_pos : 0 < l₁ := lt_of_le_of_ne hl₁_nn (Ne.symm hl0)
  have hl₁_abs : |l₁| = l₁ := abs_of_pos hl₁_pos
  obtain ⟨hn, lam, v, hsys, hv0, hlam0⟩ := exists_isEigenSystem_of_isLeadingEigenpair hA hl₁
  let n := Fintype.card ι
  let i₀ : Fin n := ⟨0, hn⟩
  have hAb := ((isEigenSystem_def A n lam v).mp hsys).1
  have hanti := ((isEigenSystem_def A n lam v).mp hsys).2
  let μ : Fin n → ℝ := fun i ↦ lam i / l₁
  let c : Fin n → ℝ := fun i ↦ ‖⟪v i, x₀⟫_𝕜‖ ^ 2
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ by
    have hre := re_inner_nonneg_of_posSemidef hA_psd (v i)
    rw [hAb i, inner_smul_right, inner_self_eq_norm_sq_to_K, v.norm_eq_one i] at hre
    simpa using hre
  have hμ_mem : ∀ i : Fin n, μ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hle : lam i ≤ l₁ := by
      have h1 : |lam i| ≤ |lam i₀| := hanti (Fin.le_def.mpr (Nat.zero_le i.1))
      rw [hlam0, hl₁_abs, abs_of_nonneg (hlam_nn i)] at h1
      exact h1
    exact ⟨div_nonneg (hlam_nn i) hl₁_pos.le, (div_le_one hl₁_pos).mpr hle⟩
  have hμ0 : μ i₀ = 1 := by simp [μ, hlam0, i₀, div_self hl0]
  have hc_nn : ∀ i : Fin n, 0 ≤ c i := fun _ ↦ sq_nonneg _
  have hc_sum : ∑ i : Fin n, c i = 1 := by
    have hs := v.sum_sq_norm_inner_right x₀
    rwa [hx₀, one_pow] at hs
  have hci0 : c i₀ = ‖⟪v₁, x₀⟫_𝕜‖ ^ 2 := by simp [c, hv0, i₀]
  have hci0_pos : 0 < c i₀ := by
    rw [hci0]
    exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hov)
  let M : ℕ → ℝ := fun t ↦ ∑ i : Fin n, c i * μ i ^ t
  have hM_lb : ∀ t : ℕ, c i₀ ≤ M t := fun t ↦ by
    have hterm : c i₀ = c i₀ * μ i₀ ^ t := by rw [hμ0, one_pow, mul_one]
    rw [hterm]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hc_nn i) (pow_nonneg (hμ_mem i).1 t))
      (Finset.mem_univ i₀)
  have hM_pos : ∀ t : ℕ, 0 < M t := fun t ↦ lt_of_lt_of_le hci0_pos (hM_lb t)
  have hM_mono : M (2 * q + 1) ≤ M (2 * q) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hc_nn i)
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (hμ_mem i).1 _) (hμ_mem i).2
  obtain ⟨hz_ne, _, hpm_eq, _⟩ := powerMethod_eq_ray_formulas hl₁ hl0 hx₀ hov q
  set z := (A ^ q).toEuclideanLin x₀
  have hz_poly : z = Polynomial.aeval A.toEuclideanLin
      (((Polynomial.X ^ q : ℝ[X])).map (algebraMap ℝ 𝕜)) x₀ := by
    simp only [z, Polynomial.map_pow, Polynomial.map_X, Polynomial.aeval_X_pow,
      pow_toEuclideanLin_eq]
  have hz_norm : ‖z‖ ^ 2 = l₁ ^ (2 * q) * M (2 * q) := by
    rw [hz_poly, norm_sq_aeval_map_toEuclideanLin_eq_sum A v lam hAb (Polynomial.X ^ q) x₀,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_pow, eval_X, c, μ, div_pow, ← pow_mul, mul_comm q 2]
    have hpow_ne : l₁ ^ (2 * q) ≠ 0 := pow_ne_zero _ hl0
    field_simp [hpow_ne]
  have hz_ray : RCLike.re ⟪z, A.toEuclideanLin z⟫_𝕜 = l₁ ^ (2 * q + 1) * M (2 * q + 1) := by
    rw [hz_poly, re_inner_aeval_map_toEuclideanLin_eq_sum A v lam hAb (Polynomial.X ^ q) x₀,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_pow, eval_X, c, μ, div_pow]
    have hpow_ne : l₁ ^ (2 * q + 1) ≠ 0 := pow_ne_zero _ hl0
    field_simp [hpow_ne]
    rw [show 2 * q + 1 = q + q + 1 by ring]
    ring
  have hratio_eq : (powerMethod A x₀ q).1 / l₁ = M (2 * q + 1) / M (2 * q) := by
    rw [hpm_eq, hz_ray, hz_norm]
    have hpow_ne : l₁ ^ (2 * q) ≠ 0 := pow_ne_zero _ hl0
    have hM_ne : M (2 * q) ≠ 0 := (hM_pos (2 * q)).ne'
    rw [pow_succ']
    field_simp [hl0, hpow_ne, hM_ne]
  have hholder : M (2 * q) ^ (2 * q + 1) ≤ M (2 * q + 1) ^ (2 * q) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp only [mul_zero, zero_add, pow_one, pow_zero]
      have hM0 : M 0 = 1 := by simpa [M] using hc_sum
      rw [hM0]
    · let r : ℝ := (2 * (q : ℝ) + 1) / (2 * (q : ℝ))
      have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
      have hr_ge : 1 ≤ r := (one_le_div h2q_pos).mpr (by linarith)
      have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ c
        (fun i ↦ μ i ^ (2 * q)) (fun i _ ↦ hc_nn i) hc_sum
        (fun i _ ↦ pow_nonneg (hμ_mem i).1 _) hr_ge
      have hjensen' : M (2 * q) ^ r ≤ M (2 * q + 1) := by
        refine hjensen.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        congr 1
        rw [← Real.rpow_natCast (μ i) (2 * q), ← Real.rpow_mul (hμ_mem i).1]
        have hexp : ((2 * q : ℕ) : ℝ) * r = ((2 * q + 1 : ℕ) : ℝ) := by
          dsimp [r]
          push_cast
          field_simp [h2q_pos.ne']
        rw [hexp, Real.rpow_natCast]
      have hpow_r : (M (2 * q) ^ r) ^ (2 * (q : ℝ)) ≤ M (2 * q + 1) ^ (2 * (q : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hM_pos _).le _) hjensen' h2q_pos.le
      rw [← Real.rpow_mul (hM_pos _).le] at hpow_r
      have hexp2 : r * (2 * (q : ℝ)) = ((2 * q + 1 : ℕ) : ℝ) := by
        dsimp [r]
        push_cast
        field_simp [h2q_pos.ne']
      rw [hexp2, Real.rpow_natCast] at hpow_r
      have hrhs_cast : M (2 * q + 1) ^ (2 * (q : ℝ)) = M (2 * q + 1) ^ (2 * q) := by
        rw [← Real.rpow_natCast]
        congr 1
        push_cast
        rfl
      rwa [hrhs_cast] at hpow_r
  have hmoment_lb : c i₀ ≤ (M (2 * q + 1) / M (2 * q)) ^ (2 * q + 1) := by
    have hM2q_pos : 0 < M (2 * q) := hM_pos (2 * q)
    have hM2q1_pos : 0 < M (2 * q + 1) := hM_pos (2 * q + 1)
    have hmul : M (2 * q + 1) * M (2 * q) ^ (2 * q + 1) ≤ M (2 * q + 1) ^ (2 * q + 1) := by
      calc
        M (2 * q + 1) * M (2 * q) ^ (2 * q + 1)
            ≤ M (2 * q + 1) * M (2 * q + 1) ^ (2 * q) :=
              mul_le_mul_of_nonneg_left hholder hM2q1_pos.le
        _ = M (2 * q + 1) ^ (2 * q + 1) := (pow_succ' _ _).symm
    have hdiv : M (2 * q + 1) ≤ (M (2 * q + 1) / M (2 * q)) ^ (2 * q + 1) := by
      rw [div_pow, le_div_iff₀ (pow_pos hM2q_pos _)]
      exact hmul
    exact (hM_lb (2 * q + 1)).trans hdiv
  have hexp_lb : Real.exp (-ε) ≤ M (2 * q + 1) / M (2 * q) := by
    have h2ε_pos : 0 < 2 * ε := by linarith [hε.1]
    have hlog1 : Real.log (1 / c i₀) ≤ 2 * (q : ℝ) * ε := by
      have hmul := mul_le_mul_of_nonneg_left hq h2ε_pos.le
      rw [one_div, mul_inv_cancel_left₀ h2ε_pos.ne'] at hmul
      rw [← hci0] at hmul
      linarith
    have hlog2 : -(2 * (q : ℝ) + 1) * ε ≤ Real.log (c i₀) := by
      rw [one_div, Real.log_inv] at hlog1
      linarith [hε.1]
    have hexp_c : Real.exp (-ε) ^ (2 * q + 1) ≤ c i₀ := by
      rw [← Real.exp_nat_mul]
      have hexp_arg : ((2 * q + 1 : ℕ) : ℝ) * (-ε) ≤ Real.log (c i₀) := by
        push_cast
        linarith
      exact (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log hci0_pos)
    have hpow_le : Real.exp (-ε) ^ (2 * q + 1) ≤
        (M (2 * q + 1) / M (2 * q)) ^ (2 * q + 1) :=
      hexp_c.trans hmoment_lb
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _)
      (div_nonneg (hM_pos _).le (hM_pos _).le) hpow_le
  have h1_sub_le : 1 - ε ≤ (powerMethod A x₀ q).1 / l₁ := by
    have hexp_lin : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    rw [hratio_eq]
    exact hexp_lin.trans hexp_lb
  have hle_one : (powerMethod A x₀ q).1 / l₁ ≤ 1 := by
    rw [hratio_eq]
    exact (div_le_one (hM_pos (2 * q))).mpr hM_mono
  have h1 : (1 - ε) * l₁ ≤ (powerMethod A x₀ q).1 := (le_div_iff₀ hl₁_pos).mp h1_sub_le
  have h2 : (powerMethod A x₀ q).1 ≤ l₁ := by
    have := (div_le_one hl₁_pos).mp hle_one
    exact this
  rw [hl₁_abs, abs_of_nonneg (sub_nonneg.mpr h2)]
  linarith

/-- **Power method convergence (`prop:gapped_power`, gapped case, L817--824)**:
for a Hermitian matrix `A` with magnitude-ordered eigensystem `(lam, v)` (`2 ≤ Fintype.card ι`)
and strict gap `|lam 1| < |lam 0|`, unit vector `x₀` with `⟪v 0, x₀⟫_𝕜 ≠ 0`, `ε ∈ (0, 1)`, and
`q ≥ 1 / (2 * (1 - |lam 1 / lam 0|)) * log(2 / (ε * |⟪v 0, x₀⟫|²))`, the power method returns
`(lamHat, vHat)` satisfying `1 - ε / 2 ≤ |⟪v 0, vHat⟫|²` and `|lam 0 - lamHat| ≤ ε * |lam 0|`. -/
theorem prop_gapped_power_gapped {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {lam : Fin (Fintype.card ι) → ℝ}
    {v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hn : 2 ≤ Fintype.card ι) (hsys : IsEigenSystem A (Fintype.card ι) lam v)
    (hgap : |lam ⟨1, hn⟩| < |lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩|)
    {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : ‖x₀‖ = 1)
    (hov : ⟪v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, x₀⟫_𝕜 ≠ 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {q : ℕ}
    (hq : 1 / (2 * (1 - |lam ⟨1, hn⟩ / lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩|)) *
      Real.log (2 / (ε * ‖⟪v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, x₀⟫_𝕜‖ ^ 2)) ≤ q) :
    1 - ε / 2 ≤
        ‖⟪v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2 ∧
      |lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ - (powerMethod A x₀ q).1| ≤
        ε * |lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩| := by
  let n := Fintype.card ι
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hl₁ : IsLeadingEigenpair A hA (lam i₀) (v i₀) :=
    hsys.isLeadingEigenpair_zero hA (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
  have hl0_pos : 0 < |lam i₀| := lt_of_le_of_lt (abs_nonneg _) hgap
  have hl0_ne : lam i₀ ≠ 0 := abs_pos.mp hl0_pos
  have hAb := ((isEigenSystem_def A n lam v).mp hsys).1
  have hanti := ((isEigenSystem_def A n lam v).mp hsys).2
  obtain ⟨hz_ne, hpm_norm, hpm_ray, hpm_ov⟩ :=
    powerMethod_eq_ray_formulas hl₁ hl0_ne hx₀ hov q
  set z := (A ^ q).toEuclideanLin x₀
  have hz_poly : z = Polynomial.aeval A.toEuclideanLin
      (((Polynomial.X ^ q : ℝ[X])).map (algebraMap ℝ 𝕜)) x₀ := by
    simp only [z, Polynomial.map_pow, Polynomial.map_X, Polynomial.aeval_X_pow,
      pow_toEuclideanLin_eq]
  let c : Fin n → ℝ := fun i ↦ ‖⟪v i, x₀⟫_𝕜‖ ^ 2
  have hc_nn : ∀ i : Fin n, 0 ≤ c i := fun _ ↦ sq_nonneg _
  have hc_sum : ∑ i : Fin n, c i = 1 := by
    have hs := v.sum_sq_norm_inner_right x₀
    rwa [hx₀, one_pow] at hs
  have hci0_pos : 0 < c i₀ := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hov)
  have hcoord : ∀ i : Fin n, ‖⟪v i, z⟫_𝕜‖ ^ 2 = c i * lam i ^ (2 * q) := fun i ↦ by
    rw [hz_poly, aeval_map_toEuclideanLin_eq_sum A v lam hAb (Polynomial.X ^ q) x₀, inner_sum]
    have hinner : ∑ j : Fin n, ⟪v i,
        ((((Polynomial.X ^ q : ℝ[X]).eval (lam j) : ℝ) : 𝕜) * ⟪v j, x₀⟫_𝕜) • v j⟫_𝕜 =
        ((lam i ^ q : ℝ) : 𝕜) * ⟪v i, x₀⟫_𝕜 := by
      simp_rw [inner_smul_right, v.inner_eq_ite, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, eval_pow, eval_X]
    rw [hinner, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, ← pow_mul, mul_comm q 2]
    ring
  have hz_sq : ‖z‖ ^ 2 = ∑ i : Fin n, c i * lam i ^ (2 * q) := by
    rw [hz_poly, norm_sq_aeval_map_toEuclideanLin_eq_sum A v lam hAb (Polynomial.X ^ q) x₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_pow, eval_X, ← pow_mul, mul_comm q 2, c]
    ring
  have htail : 1 - ‖⟪v i₀, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2 =
      (∑ i ∈ Finset.univ.erase i₀, c i * lam i ^ (2 * q)) /
        (∑ i : Fin n, c i * lam i ^ (2 * q)) := by
    have hparseval : ∑ i : Fin n, ‖⟪v i, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2 = 1 := by
      have hs := v.sum_sq_norm_inner_right (powerMethod A x₀ q).2
      rwa [hpm_norm, one_pow] at hs
    have hsplit : 1 - ‖⟪v i₀, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase i₀, ‖⟪v i, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2 := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun i ↦ ‖⟪v i, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2) (Finset.mem_univ i₀)
      linarith
    rw [hsplit]
    simp_rw [hpm_ov, hcoord, ← Finset.sum_div, hz_sq]
  have hz_sq_pos : 0 < ∑ i : Fin n, c i * lam i ^ (2 * q) := by
    rw [← hz_sq]
    exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hz_ne)
  have hnum_le : ∑ i ∈ Finset.univ.erase i₀, c i * lam i ^ (2 * q) ≤ |lam i₁| ^ (2 * q) := by
    calc
      ∑ i ∈ Finset.univ.erase i₀, c i * lam i ^ (2 * q)
          ≤ ∑ i ∈ Finset.univ.erase i₀, c i * |lam i₁| ^ (2 * q) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (hc_nn i)
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            have hi1_le : i₁ ≤ i := by
              rw [Fin.le_def]
              have hv_ne : i.1 ≠ 0 := fun hz ↦ hne (Fin.ext hz)
              change 1 ≤ i.1
              omega
            rw [pow_mul (lam i) 2 q, ← sq_abs (lam i), ← pow_mul (|lam i|) 2 q]
            have habs_le : |lam i| ≤ |lam i₁| := hanti hi1_le
            exact pow_le_pow_left₀ (abs_nonneg _) habs_le (2 * q)
      _ = (∑ i ∈ Finset.univ.erase i₀, c i) * |lam i₁| ^ (2 * q) := by rw [← Finset.sum_mul]
      _ ≤ 1 * |lam i₁| ^ (2 * q) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg _) _)
            rw [← hc_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
              hc_nn _
      _ = |lam i₁| ^ (2 * q) := one_mul _
  have hden_ge : c i₀ * |lam i₀| ^ (2 * q) ≤ ∑ i : Fin n, c i * lam i ^ (2 * q) := by
    have hterm : c i₀ * |lam i₀| ^ (2 * q) = c i₀ * lam i₀ ^ (2 * q) := by
      congr 1
      rw [pow_mul (lam i₀) 2 q, ← sq_abs (lam i₀), ← pow_mul (|lam i₀|) 2 q]
    rw [hterm]
    exact Finset.single_le_sum (f := fun i ↦ c i * lam i ^ (2 * q)) (fun i _ ↦
      mul_nonneg (hc_nn i) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q))
      (Finset.mem_univ i₀)
  let r : ℝ := |lam i₁ / lam i₀|
  have hr_eq : r = |lam i₁| / |lam i₀| := abs_div _ _
  have hr_nn : 0 ≤ r := abs_nonneg _
  have hr_lt : r < 1 := by
    rw [hr_eq, div_lt_one hl0_pos]
    exact hgap
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have htail_le_pow : 1 - ‖⟪v i₀, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2 ≤ (1 / c i₀) * r ^ (2 * q) := by
    rw [htail]
    have hden_pos : 0 < c i₀ * |lam i₀| ^ (2 * q) := mul_pos hci0_pos (pow_pos hl0_pos _)
    have hstep : (∑ i ∈ Finset.univ.erase i₀, c i * lam i ^ (2 * q)) /
        (∑ i : Fin n, c i * lam i ^ (2 * q)) ≤
        |lam i₁| ^ (2 * q) / (c i₀ * |lam i₀| ^ (2 * q)) :=
      div_le_div₀ (pow_nonneg (abs_nonneg _) _) hnum_le hden_pos hden_ge
    refine hstep.trans_eq ?_
    rw [hr_eq, div_pow]
    field_simp [hci0_pos.ne', (pow_pos hl0_pos (2 * q)).ne']
  have hexp_bound : r ^ (2 * q) ≤ ε * c i₀ / 2 := by
    have hr_exp : r ≤ Real.exp (-(1 - r)) := by
      rw [neg_sub]
      linarith [Real.add_one_le_exp (r - 1)]
    have hpow_exp : r ^ (2 * q) ≤ Real.exp (-(2 * (q : ℝ) * (1 - r))) := by
      calc
        r ^ (2 * q) ≤ Real.exp (-(1 - r)) ^ (2 * q) := pow_le_pow_left₀ hr_nn hr_exp (2 * q)
        _ = Real.exp (((2 * q : ℕ) : ℝ) * (-(1 - r))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(2 * (q : ℝ) * (1 - r))) := by congr 1; push_cast; ring
    have h2gap : 0 < 2 * (1 - r) := by linarith
    have hlog_le : Real.log (2 / (ε * c i₀)) ≤ 2 * (q : ℝ) * (1 - r) := by
      have hmul := mul_le_mul_of_nonneg_left hq h2gap.le
      rw [one_div, mul_inv_cancel_left₀ h2gap.ne'] at hmul
      dsimp only [r, i₁, i₀, c]
      linarith
    have hneg_log : -(2 * (q : ℝ) * (1 - r)) ≤ Real.log (ε * c i₀ / 2) := by
      have hinv : -Real.log (2 / (ε * c i₀)) = Real.log (ε * c i₀ / 2) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have hpos_rhs : 0 < ε * c i₀ / 2 := div_pos (mul_pos hε.1 hci0_pos) two_pos
    exact hpow_exp.trans ((Real.exp_le_exp.mpr hneg_log).trans_eq (Real.exp_log hpos_rhs))
  have hov_lb : 1 - ε / 2 ≤ ‖⟪v i₀, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2 := by
    have h1 : (1 / c i₀) * r ^ (2 * q) ≤ (1 / c i₀) * (ε * c i₀ / 2) :=
      mul_le_mul_of_nonneg_left hexp_bound (one_div_nonneg.mpr hci0_pos.le)
    have h2 : (1 / c i₀) * (ε * c i₀ / 2) = ε / 2 := by field_simp [hci0_pos.ne']
    linarith [htail_le_pow]
  have hlam_bd : |lam i₀ - (powerMethod A x₀ q).1| ≤ ε * |lam i₀| := by
    have hray_pm : (powerMethod A x₀ q).1 =
        RCLike.re ⟪(powerMethod A x₀ q).2, A.toEuclideanLin (powerMethod A x₀ q).2⟫_𝕜 := by
      obtain ⟨hflag, _, _, _⟩ := powerMethodLoop_eq_powerIter hl₁ hl0_ne hx₀ hov q
      rw [powerMethod_def]
      dsimp only
      rw [hflag]
      rfl
    rw [hray_pm]
    exact rayleigh_error_le_of_overlap_sq hl₁ hpm_norm hov_lb
  exact ⟨hov_lb, hlam_bd⟩

/-- **Proposition (`prop:gapped_power`, combined statement, L808--825)**:
for a Hermitian matrix `A` with magnitude-ordered eigensystem `(lam, v)` (`2 ≤ Fintype.card ι`),
unit vector `x₀` with `⟪v 0, x₀⟫_𝕜 ≠ 0`, and `ε ∈ (0, 1)`, gives both the gapless PSD error bound
and the gapped eigenvector-overlap / eigenvalue-error bounds. -/
theorem prop_gapped_power {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {lam : Fin (Fintype.card ι) → ℝ}
    {v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hn : 2 ≤ Fintype.card ι) (hsys : IsEigenSystem A (Fintype.card ι) lam v)
    {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : ‖x₀‖ = 1)
    (hov : ⟪v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, x₀⟫_𝕜 ≠ 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (A.PosSemidef → ∀ q : ℕ,
      (1 / (2 * ε)) * Real.log (1 / ‖⟪v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, x₀⟫_𝕜‖ ^ 2) ≤
        q →
      |lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ - (powerMethod A x₀ q).1| ≤
        ε * |lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩|) ∧
      (|lam ⟨1, hn⟩| < |lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩| → ∀ q : ℕ,
        1 / (2 * (1 - |lam ⟨1, hn⟩ / lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩|)) *
          Real.log (2 / (ε * ‖⟪v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, x₀⟫_𝕜‖ ^ 2)) ≤
          q →
        1 - ε / 2 ≤
          ‖⟪v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩, (powerMethod A x₀ q).2⟫_𝕜‖ ^ 2 ∧
        |lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ - (powerMethod A x₀ q).1| ≤
          ε * |lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩|) := by
  have hl₁ : IsLeadingEigenpair A hA (lam ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩)
      (v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩) :=
    hsys.isLeadingEigenpair_zero hA (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
  exact ⟨fun hpsd q hq ↦ prop_gapped_power_gapless hpsd hl₁ hx₀ hov hε hq,
    fun hgap q hq ↦ prop_gapped_power_gapped hA hn hsys hgap hx₀ hov hε hq⟩

end PowerMethod

end Papers.arxiv_2610_14620
