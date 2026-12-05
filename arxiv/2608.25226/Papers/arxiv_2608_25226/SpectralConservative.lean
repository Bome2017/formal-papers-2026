module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, William
   Artiles Roqueta, "Optimal Polynomial Stabilization of the Linearized Periodic
   Whitham--Boussinesq System", arXiv:2608.25226v1, https://arxiv.org/abs/2608.25226. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.25226/README.md.
-/

public import Papers.arxiv_2608_25226.WellPosedness

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Spectral Analysis of the Conservative Whitham--Boussinesq Operator

This module formalizes the spectral theory of the conservative Whitham--Boussinesq operator
`𝒜(h, u) = (T_β u, -h_x)` on the periodic energy space `ℋ = L²(𝕋) × H^{-1/2}(𝕋)` for dispersion
parameter `β > 0`, under standard Lean axioms.

## Main results

* **Mode matrix and dispersion sequence**: `modeMatrix`, `modeMatrix_zero`, `omega_pos`,
  `charpoly_modeMatrix`, `modeMatrix_eigenvalues_distinct`, `finrank_ker_modeMatrix_pos`,
  `finrank_ker_modeMatrix_neg`, `omega_even`, `strictMono_omega_nat`, `tendsto_omega_div_sqrt`,
  `tendsto_omega_nat_div_sqrt`, `tendsto_omega_nat_atTop`.
* **Compact resolvent**: `hasCompactResolvent_conservativeOp`.
* **Complete spectral characterization**: `constModeH`, `constModeU`, `eigenModePos`,
  `eigenModeNeg`, `spectrum_conservativeOp`, `ker_conservativeOp_zero`,
  `ker_conservativeOp_pos_I_omega`, `mem_ker_conservativeOp_pos_I_omega_iff`,
  `ker_conservativeOp_neg_I_omega`, `mem_ker_conservativeOp_neg_I_omega_iff`,
  `finrank_eigenspace_conservativeOp`, `finrank_rieszProjection_conservativeOp`,
  `not_accPt_spectrum_conservativeOp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25226

open TauCeti Filter Topology
open scoped InnerProductSpace Matrix TauCeti.CircleSobolev

/-! ### 1. Fourier mode matrix and dispersion sequence properties -/

/-- The `2 × 2` Fourier-mode matrix `A(k)` of the conservative operator `𝒜` at mode `k ∈ ℤ`. -/
def modeMatrix (β : ℝ) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(0 : ℂ), -Complex.I * (mSymbol β k : ℂ)], ![-Complex.I * (k : ℂ), (0 : ℂ)]]

theorem modeMatrix_def (β : ℝ) (k : ℤ) :
    modeMatrix β k =
      Matrix.of
        ![![(0 : ℂ), -Complex.I * (mSymbol β k : ℂ)],
          ![-Complex.I * (k : ℂ), (0 : ℂ)]] := by
  rfl

/-- At the zero Fourier mode, `A(0) = 0`. -/
@[simp]
theorem modeMatrix_zero (β : ℝ) : modeMatrix β 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [modeMatrix]

/-- For `β > 0` and every nonzero mode `k ≠ 0`, the dispersion frequency `ω_k` is strictly
positive. -/
theorem omega_pos {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) : 0 < omega β k := by
  rw [omega_def]
  exact Real.sqrt_pos.mpr (mul_mSymbol_pos hβ hk)

private theorem mSymbol_neg_param (β : ℝ) (k : ℤ) : mSymbol (-β) k = mSymbol β k := by
  rw [mSymbol_def, mSymbol_def, neg_mul, Real.tanh_neg, neg_div_neg_eq]

private theorem mul_mSymbol_nonneg_all (β : ℝ) (k : ℤ) : 0 ≤ (k : ℝ) * mSymbol β k := by
  rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · rw [← mSymbol_neg_param]
    exact mul_mSymbol_nonneg (neg_pos.mpr hβ) k
  · simp [mSymbol_def]
  · exact mul_mSymbol_nonneg hβ k

/-- The characteristic determinant of `A(k)` is `det(μ I - A(k)) = μ² + ω_k²`. -/
theorem charpoly_modeMatrix (β : ℝ) (k : ℤ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeMatrix β k).det = μ ^ 2 + (omega β k : ℂ) ^ 2 := by
  have hsq : (omega β k : ℂ) ^ 2 = (k : ℂ) * (mSymbol β k : ℂ) := by
    have hreal : omega β k ^ 2 = (k : ℝ) * mSymbol β k := by
      rw [omega_def, Real.sq_sqrt (mul_mSymbol_nonneg_all β k)]
    exact_mod_cast hreal
  rw [modeMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, ↓reduceIte, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one,
    mul_one, mul_zero, sub_zero, zero_sub, hsq]
  linear_combination -((k : ℂ) * (mSymbol β k : ℂ)) * Complex.I_sq

/-- For `β > 0` and `k ≠ 0`, the two eigenvalues `± i ω_k` of `A(k)` are distinct. -/
theorem modeMatrix_eigenvalues_distinct {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) :
    Complex.I * (omega β k : ℂ) ≠ -(Complex.I * (omega β k : ℂ)) := by
  intro heq
  have hzero : (2 : ℂ) * (Complex.I * (omega β k : ℂ)) = 0 := by linear_combination heq
  have hω : (omega β k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_pos hβ hk).ne'
  exact mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero hω) hzero

private theorem mulVec_modeMatrix_sub_eq_zero_iff (β : ℝ) (k : ℤ) (μ : ℂ) (v : Fin 2 → ℂ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeMatrix β k) *ᵥ v = 0 ↔
      μ * v 0 + Complex.I * (mSymbol β k : ℂ) * v 1 = 0 ∧
        Complex.I * (k : ℂ) * v 0 + μ * v 1 = 0 := by
  have h0 : ((μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeMatrix β k) *ᵥ v) 0 =
      μ * v 0 + Complex.I * (mSymbol β k : ℂ) * v 1 := by
    rw [modeMatrix_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : ((μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeMatrix β k) *ᵥ v) 1 =
      Complex.I * (k : ℂ) * v 0 + μ * v 1 := by
    rw [modeMatrix_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro hv
    exact ⟨h0.symm.trans (congrFun hv 0), h1.symm.trans (congrFun hv 1)⟩
  · rintro ⟨hr0, hr1⟩
    ext i
    fin_cases i
    · exact h0.trans hr0
    · exact h1.trans hr1

private theorem ker_modeMatrix_sign_eq_span {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0)
    {σ : ℂ} (hσ : σ ^ 2 = 1) :
    LinearMap.ker ((σ * Complex.I * (omega β k : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        modeMatrix β k).mulVecLin =
      Submodule.span ℂ {![(1 : ℂ), -(σ * (k : ℂ) / (omega β k : ℂ))]} := by
  have hω : (omega β k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_pos hβ hk).ne'
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have hsq : (omega β k : ℂ) ^ 2 = (k : ℂ) * (mSymbol β k : ℂ) := by
    exact_mod_cast omega_sq_eq hβ k
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_modeMatrix_sub_eq_zero_iff,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, h1⟩
    have hv1 : v 1 = -(σ * (k : ℂ) / (omega β k : ℂ)) * v 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hσ0 Complex.I_ne_zero) hω)
      have hmul : σ * Complex.I * (omega β k : ℂ) * (-(σ * (k : ℂ) / (omega β k : ℂ)) * v 0) =
          -(σ ^ 2 * Complex.I * (k : ℂ) * v 0) := by
        field_simp [hω]
      rw [hmul]
      linear_combination h1 + Complex.I * (k : ℂ) * v 0 * hσ
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [hv1, mul_comm]
  · rintro ⟨c, rfl⟩
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
    constructor
    · field_simp [hω]
      linear_combination σ * Complex.I * c * hsq
    · field_simp [hω]
      linear_combination -(Complex.I * (k : ℂ) * c * hσ)

private theorem finrank_ker_modeMatrix_sign {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0)
    {σ : ℂ} (hσ : σ ^ 2 = 1) :
    Module.finrank ℂ
      (LinearMap.ker ((σ * Complex.I * (omega β k : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        modeMatrix β k).mulVecLin) = 1 := by
  rw [ker_modeMatrix_sign_eq_span hβ hk hσ]
  refine finrank_span_singleton fun hzero ↦ ?_
  have h0 := congrFun hzero 0
  simp at h0

/-- For `β > 0` and `k ≠ 0`, the eigenvalue `+i ω_k` of `A(k)` is simple (eigenspace dimension
one). -/
theorem finrank_ker_modeMatrix_pos {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) :
    Module.finrank ℂ
      (LinearMap.ker ((Complex.I * (omega β k : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        modeMatrix β k).mulVecLin) = 1 := by
  have h := finrank_ker_modeMatrix_sign hβ hk (σ := 1) (by norm_num)
  rwa [one_mul] at h

/-- For `β > 0` and `k ≠ 0`, the eigenvalue `-i ω_k` of `A(k)` is simple (eigenspace dimension
one). -/
theorem finrank_ker_modeMatrix_neg {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) :
    Module.finrank ℂ
      (LinearMap.ker ((-(Complex.I * (omega β k : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        modeMatrix β k).mulVecLin) = 1 := by
  have h := finrank_ker_modeMatrix_sign hβ hk (σ := -1) (by norm_num)
  rwa [show (-1 : ℂ) * Complex.I * (omega β k : ℂ) = -(Complex.I * (omega β k : ℂ)) by ring] at h

/-- The dispersion sequence `(ω_k)_{k ∈ ℤ}` is even: `ω_{-k} = ω_k`. -/
theorem omega_even (β : ℝ) (k : ℤ) : omega β (-k) = omega β k :=
  omega_neg β k

/-- For `β > 0`, the nonnegative dispersion frequencies satisfy `0 = ω_0 < ω_1 < ω_2 < ⋯`. -/
theorem strictMono_omega_nat {β : ℝ} (hβ : 0 < β) :
    StrictMono (fun n : ℕ ↦ omega β (n : ℤ)) := by
  intro m n hmn
  dsimp only
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero, omega_zero]
    exact omega_pos hβ (by omega)
  · have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hmnr : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    have htanh_pos : 0 < Real.tanh (β * (m : ℝ)) := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono (mul_pos hβ hm)
    have htanh_lt : Real.tanh (β * (m : ℝ)) < Real.tanh (β * (n : ℝ)) :=
      Real.tanh_strictMono (mul_lt_mul_of_pos_left hmnr hβ)
    have hdiv_pos : 0 < Real.tanh (β * (m : ℝ)) / β := div_pos htanh_pos hβ
    have hdiv_lt : Real.tanh (β * (m : ℝ)) / β < Real.tanh (β * (n : ℝ)) / β :=
      div_lt_div_of_pos_right htanh_lt hβ
    rw [omega_def, omega_def, mSymbol_def, mSymbol_def]
    exact Real.sqrt_lt_sqrt (mul_nonneg hm.le hdiv_pos.le)
      (mul_lt_mul'' hmnr hdiv_lt hm.le hdiv_pos.le)

private theorem omega_div_sqrt_eq {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) :
    omega β k / (β ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ)) =
      √(Real.tanh (β * |(k : ℝ)|)) := by
  have habs : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hmul : (k : ℝ) * mSymbol β k = |(k : ℝ)| * (Real.tanh (β * |(k : ℝ)|) / β) := by
    rw [mSymbol_def]
    rcases le_or_gt 0 (k : ℝ) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.tanh_neg, neg_div]
      ring
  have hden : β ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) = √(|(k : ℝ)| / β) := by
    rw [Real.rpow_neg hβ.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
      ← Real.sqrt_mul (inv_nonneg.mpr hβ.le), inv_mul_eq_div]
  have hden_ne : √(|(k : ℝ)| / β) ≠ 0 := (Real.sqrt_pos.mpr (div_pos habs hβ)).ne'
  rw [omega_def, hmul, hden, show |(k : ℝ)| * (Real.tanh (β * |(k : ℝ)|) / β) =
      (|(k : ℝ)| / β) * Real.tanh (β * |(k : ℝ)|) by ring,
    Real.sqrt_mul (div_pos habs hβ).le, mul_div_cancel_left₀ _ hden_ne]

/-- High-frequency asymptotics: `ω_k / (β^{-1/2} |k|^{1/2}) → 1` as `|k| → ∞`. -/
theorem tendsto_omega_div_sqrt {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k : ℤ ↦ omega β k / (β ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ)))
      cofinite (𝓝 1) := by
  have habs : Tendsto (fun k : ℤ ↦ |(k : ℝ)|) cofinite atTop := by
    rw [tendsto_atTop]
    intro b
    rw [Filter.eventually_cofinite]
    refine (Set.finite_Icc (-(⌈b⌉ + 1)) (⌈b⌉ + 1)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hk
    have hlt : |(k : ℝ)| < ((⌈b⌉ + 1 : ℤ) : ℝ) := by
      have hb : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
      push_cast
      linarith
    have habs_int : |k| < ⌈b⌉ + 1 := by exact_mod_cast hlt
    exact ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩
  have hmul : Tendsto (fun k : ℤ ↦ β * |(k : ℝ)|) cofinite atTop :=
    (tendsto_id.const_mul_atTop hβ).comp habs
  have htanh : Tendsto (fun k : ℤ ↦ √(Real.tanh (β * |(k : ℝ)|))) cofinite (𝓝 1) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp (Real.tendsto_tanh_atTop.comp hmul)
    rwa [Real.sqrt_one] at h1
  refine htanh.congr' ?_
  have hne : ∀ᶠ k : ℤ in cofinite, k ≠ 0 := by rw [Filter.eventually_cofinite]; simp
  filter_upwards [hne] with k hk
  exact (omega_div_sqrt_eq hβ hk).symm

/-- High-frequency asymptotics along `ℕ`: `ω_n / (β^{-1/2} n^{1/2}) → 1` as `n → ∞`. -/
theorem tendsto_omega_nat_div_sqrt {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ omega β (n : ℤ) / (β ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)))
      atTop (𝓝 1) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℤ)) atTop cofinite :=
    Nat.cofinite_eq_atTop ▸ (Nat.cast_injective (R := ℤ)).tendsto_cofinite
  refine ((tendsto_omega_div_sqrt hβ).comp hcast).congr fun n ↦ ?_
  simp only [Function.comp_apply, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- The dispersion frequencies diverge: `ω_n → ∞` as `n → ∞`. -/
theorem tendsto_omega_nat_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ omega β (n : ℤ)) atTop atTop := by
  have hc : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hpow : Tendsto (fun n : ℕ ↦ β ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_id.const_mul_atTop hc).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  have hprod : Tendsto (fun n : ℕ ↦
      (omega β (n : ℤ) / (β ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ))) *
        (β ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ))) atTop atTop :=
    Tendsto.pos_mul_atTop zero_lt_one (tendsto_omega_nat_div_sqrt hβ) hpow
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hden : β ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 :=
    (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).ne'
  exact div_mul_cancel₀ _ hden

/-! ### 2. Compact resolvent of the conservative operator -/

/-- The conservative Whitham--Boussinesq operator `𝒜` has compact resolvent. -/
theorem hasCompactResolvent_conservativeOp {β : ℝ} (hβ : 0 < β) :
    (conservativeOp hβ).HasCompactResolvent :=
  LinearPMap.hasCompactResolvent_of_compact_embedding (isCompactOperator_domainEmb hβ)
    (conservativeOp_domain hβ) (conservativeOp_domainEmb hβ)
    (resolventSubEquiv hβ zero_lt_one) (resolventSubEquiv_apply hβ zero_lt_one)

/-! ### 3. Eigenvector modes and spectral characterization of `𝒜` -/

/-- The constant elevation mode `(1, 0)` in `ℋ`. -/
def constModeH {β : ℝ} (hβ : 0 < β) : EnergySpace β hβ :=
  ⟨CircleSobolev.single 0 1, 0⟩

@[simp] theorem constModeH_h {β : ℝ} (hβ : 0 < β) :
    (constModeH hβ).h = CircleSobolev.single 0 1 := by rfl

@[simp] theorem constModeH_u {β : ℝ} (hβ : 0 < β) : (constModeH hβ).u = 0 := by rfl

/-- The constant velocity mode `(0, 1)` in `ℋ`. -/
def constModeU {β : ℝ} (hβ : 0 < β) : EnergySpace β hβ :=
  ⟨0, CircleSobolev.single 0 1⟩

@[simp] theorem constModeU_h {β : ℝ} (hβ : 0 < β) : (constModeU hβ).h = 0 := by rfl

@[simp] theorem constModeU_u {β : ℝ} (hβ : 0 < β) :
    (constModeU hβ).u = CircleSobolev.single 0 1 := by rfl

/-- The positive-frequency eigenvector mode `Φ_k^+ = (e^{ikx}, -(k / ω_k) e^{ikx})` for `k ≠ 0`. -/
def eigenModePos {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) : EnergySpace β hβ :=
  let ωu : ℂˣ := Units.mk0 (omega β k : ℂ) (Complex.ofReal_ne_zero.mpr (omega_pos hβ hk).ne')
  ⟨CircleSobolev.single k 1, CircleSobolev.single k (-(k : ℂ) * (ωu⁻¹ : ℂ))⟩

@[simp] theorem eigenModePos_h {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) :
    (eigenModePos hβ k hk).h = CircleSobolev.single k 1 := by rfl

@[simp] theorem eigenModePos_u {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) :
    (eigenModePos hβ k hk).u = CircleSobolev.single k (-((k : ℂ) / (omega β k : ℂ))) := by
  change CircleSobolev.single k _ = _
  congr 1
  simp [div_eq_mul_inv, neg_mul]

/-- The negative-frequency eigenvector mode `Φ_k^- = (e^{ikx}, +(k / ω_k) e^{ikx})` for `k ≠ 0`. -/
def eigenModeNeg {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) : EnergySpace β hβ :=
  let ωu : ℂˣ := Units.mk0 (omega β k : ℂ) (Complex.ofReal_ne_zero.mpr (omega_pos hβ hk).ne')
  ⟨CircleSobolev.single k 1, CircleSobolev.single k ((k : ℂ) * (ωu⁻¹ : ℂ))⟩

@[simp] theorem eigenModeNeg_h {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) :
    (eigenModeNeg hβ k hk).h = CircleSobolev.single k 1 := by rfl

@[simp] theorem eigenModeNeg_u {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) :
    (eigenModeNeg hβ k hk).u = CircleSobolev.single k ((k : ℂ) / (omega β k : ℂ)) := by
  change CircleSobolev.single k _ = _
  congr 1

private theorem coeff_derivative_two_pi_eq {s t : ℝ} (h : s + 1 ≤ t) (a : CircleSobolev t ℂ)
    (k : ℤ) :
    (CircleSobolev.derivative (2 * Real.pi) h a).coeff k =
      Complex.I * (k : ℂ) * a.coeff k := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  simp only [CircleSobolev.coeff_derivative, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (2 * (Real.pi : ℂ))) =
      Complex.I * (k : ℂ) by field_simp]

private theorem coeff_conservativeOp {β : ℝ} (hβ : 0 < β) (Z : (conservativeOp hβ).domain)
    (k : ℤ) :
    (conservativeOp hβ Z).h.coeff k = -Complex.I * (mSymbol β k : ℂ) * Z.1.u.coeff k ∧
    (conservativeOp hβ Z).u.coeff k = -Complex.I * (k : ℂ) * Z.1.h.coeff k := by
  obtain ⟨d, hd⟩ := (mem_conservativeOp_domain_iff hβ Z.1).mp Z.2
  have hZ : Z = ⟨domainEmb hβ d, (mem_conservativeOp_domain_iff hβ _).mpr ⟨d, rfl⟩⟩ :=
    Subtype.ext hd.symm
  rw [hZ, conservativeOp_domainEmb]
  constructor
  · simp [conservativeOpDom_apply_h, domainEmb_apply_u]
  · rw [conservativeOpDom_apply_u, domainEmb_apply_h, CircleSobolev.coeff_neg, Pi.neg_apply,
      coeff_derivative_two_pi_eq, CircleSobolev.coeff_inclusion]
    ring

private theorem conservativeOp_eq_smul_iff {β : ℝ} (hβ : 0 < β) (Z : (conservativeOp hβ).domain)
    (μ : ℂ) :
    conservativeOp hβ Z = μ • (Z : EnergySpace β hβ) ↔
      ∀ k : ℤ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeMatrix β k) *ᵥ
        ![Z.1.h.coeff k, Z.1.u.coeff k] = 0 := by
  simp_rw [mulVec_modeMatrix_sub_eq_zero_iff]
  constructor
  · intro heq k
    have hh := congrArg (fun W : EnergySpace β hβ ↦ W.h.coeff k) heq
    have hu := congrArg (fun W : EnergySpace β hβ ↦ W.u.coeff k) heq
    rw [(coeff_conservativeOp hβ Z k).1, EnergySpace.smul_h, CircleSobolev.coeff_smul,
      Pi.smul_apply, smul_eq_mul] at hh
    rw [(coeff_conservativeOp hβ Z k).2, EnergySpace.smul_u, CircleSobolev.coeff_smul,
      Pi.smul_apply, smul_eq_mul] at hu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linear_combination -hh, by linear_combination -hu⟩
  · intro hmode
    refine EnergySpace.ext ?_ ?_
    · ext k
      have h0 := (hmode k).1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      rw [(coeff_conservativeOp hβ Z k).1, EnergySpace.smul_h, CircleSobolev.coeff_smul,
        Pi.smul_apply, smul_eq_mul]
      linear_combination -h0
    · ext k
      have h1 := (hmode k).2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      rw [(coeff_conservativeOp hβ Z k).2, EnergySpace.smul_u, CircleSobolev.coeff_smul,
        Pi.smul_apply, smul_eq_mul]
      linear_combination -h1

private theorem single_pair_mem_domain {β : ℝ} (hβ : 0 < β) (k : ℤ) (a b : ℂ) :
    (⟨CircleSobolev.single k a, CircleSobolev.single k b⟩ : EnergySpace β hβ) ∈
      (conservativeOp hβ).domain := by
  refine (mem_conservativeOp_domain_iff hβ _).mpr
    ⟨WithLp.toLp 2 (CircleSobolev.single (s := 1 / 2) k a,
      CircleSobolev.single (s := 0) k b), ?_⟩
  refine EnergySpace.ext ?_ ?_ <;> (ext m; simp [CircleSobolev.coeff_single])

/-- `constModeH hβ` belongs to `D(𝒜)`. -/
theorem constModeH_mem_domain {β : ℝ} (hβ : 0 < β) :
    constModeH hβ ∈ (conservativeOp hβ).domain := by
  simpa [constModeH] using single_pair_mem_domain hβ 0 1 0

/-- `constModeU hβ` belongs to `D(𝒜)`. -/
theorem constModeU_mem_domain {β : ℝ} (hβ : 0 < β) :
    constModeU hβ ∈ (conservativeOp hβ).domain := by
  simpa [constModeU] using single_pair_mem_domain hβ 0 0 1

/-- `eigenModePos hβ k hk` belongs to `D(𝒜)`. -/
theorem eigenModePos_mem_domain {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) :
    eigenModePos hβ k hk ∈ (conservativeOp hβ).domain := by
  have h := single_pair_mem_domain hβ k 1 (-((k : ℂ) / (omega β k : ℂ)))
  convert h using 1
  exact EnergySpace.ext (eigenModePos_h hβ k hk) (eigenModePos_u hβ k hk)

/-- `eigenModeNeg hβ k hk` belongs to `D(𝒜)`. -/
theorem eigenModeNeg_mem_domain {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) :
    eigenModeNeg hβ k hk ∈ (conservativeOp hβ).domain := by
  have h := single_pair_mem_domain hβ k 1 ((k : ℂ) / (omega β k : ℂ))
  convert h using 1
  exact EnergySpace.ext (eigenModeNeg_h hβ k hk) (eigenModeNeg_u hβ k hk)

/-- `𝒜 (constModeH hβ) = 0`. -/
theorem conservativeOp_constModeH {β : ℝ} (hβ : 0 < β) :
    conservativeOp hβ ⟨constModeH hβ, constModeH_mem_domain hβ⟩ = 0 := by
  rw [show (0 : EnergySpace β hβ) = (0 : ℂ) • constModeH hβ by simp,
    conservativeOp_eq_smul_iff]
  intro k
  rw [mulVec_modeMatrix_sub_eq_zero_iff]
  constructor
  · simp [constModeH]
  · by_cases hk : k = 0 <;> simp [constModeH, hk, CircleSobolev.coeff_single]

/-- `𝒜 (constModeU hβ) = 0`. -/
theorem conservativeOp_constModeU {β : ℝ} (hβ : 0 < β) :
    conservativeOp hβ ⟨constModeU hβ, constModeU_mem_domain hβ⟩ = 0 := by
  rw [show (0 : EnergySpace β hβ) = (0 : ℂ) • constModeU hβ by simp,
    conservativeOp_eq_smul_iff]
  intro k
  rw [mulVec_modeMatrix_sub_eq_zero_iff]
  constructor
  · by_cases hk : k = 0 <;> simp [constModeU, hk, CircleSobolev.coeff_single]
  · simp [constModeU]

private theorem conservativeOp_single_eigenMode {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0)
    {σ : ℂ} (hσ : σ ^ 2 = 1) (E : EnergySpace β hβ)
    (hEh : E.h = CircleSobolev.single k 1)
    (hEu : E.u = CircleSobolev.single k (-(σ * (k : ℂ) / (omega β k : ℂ))))
    (hmem : E ∈ (conservativeOp hβ).domain) :
    conservativeOp hβ ⟨E, hmem⟩ = (σ * Complex.I * (omega β k : ℂ)) • E := by
  rw [conservativeOp_eq_smul_iff]
  intro j
  rw [mulVec_modeMatrix_sub_eq_zero_iff]
  have hω : (omega β k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_pos hβ hk).ne'
  have hsq : (omega β k : ℂ) ^ 2 = (k : ℂ) * (mSymbol β k : ℂ) := by
    exact_mod_cast omega_sq_eq hβ k
  by_cases hjk : j = k
  · subst hjk
    simp only [hEh, hEu, CircleSobolev.coeff_single, Pi.single_eq_same,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · field_simp [hω]
      linear_combination σ * Complex.I * hsq
    · field_simp [hω]
      linear_combination -(Complex.I * (j : ℂ) * hσ)
  · simp [hEh, hEu, CircleSobolev.coeff_single, Ne.symm hjk]

/-- `𝒜 (eigenModePos hβ k hk) = (i ω_k) • eigenModePos hβ k hk`. -/
theorem conservativeOp_eigenModePos {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) :
    conservativeOp hβ ⟨eigenModePos hβ k hk, eigenModePos_mem_domain hβ k hk⟩ =
      (Complex.I * (omega β k : ℂ)) • eigenModePos hβ k hk := by
  simpa only [one_mul] using conservativeOp_single_eigenMode hβ hk (σ := 1) (by norm_num)
    (eigenModePos hβ k hk) (eigenModePos_h hβ k hk) (by simp [eigenModePos_u])
    (eigenModePos_mem_domain hβ k hk)

/-- `𝒜 (eigenModeNeg hβ k hk) = (-i ω_k) • eigenModeNeg hβ k hk`. -/
theorem conservativeOp_eigenModeNeg {β : ℝ} (hβ : 0 < β) (k : ℤ) (hk : k ≠ 0) :
    conservativeOp hβ ⟨eigenModeNeg hβ k hk, eigenModeNeg_mem_domain hβ k hk⟩ =
      (-(Complex.I * (omega β k : ℂ))) • eigenModeNeg hβ k hk := by
  have h := conservativeOp_single_eigenMode hβ hk (σ := -1) (by norm_num)
    (eigenModeNeg hβ k hk) (eigenModeNeg_h hβ k hk)
    (by simp [eigenModeNeg_u, neg_div]) (eigenModeNeg_mem_domain hβ k hk)
  rwa [show (-1 : ℂ) * Complex.I * (omega β k : ℂ) = -(Complex.I * (omega β k : ℂ)) by ring] at h

private theorem omega_natAbs (β : ℝ) (k : ℤ) : omega β (k.natAbs : ℤ) = omega β k := by
  rcases Int.natAbs_eq k with h | h
  · rw [← h]
  · rw [← omega_even β (k.natAbs : ℤ), ← h]

private theorem mode_vec_eq_zero_of_det_ne_zero {β : ℝ} {k : ℤ} {μ : ℂ}
    (hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeMatrix β k).det ≠ 0)
    {v : Fin 2 → ℂ}
    (hv : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeMatrix β k) *ᵥ v = 0) :
    v = 0 := by
  by_contra hne
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩)

/-- Complete spectrum of the conservative operator:
`σ(𝒜) = {0} ∪ {i ω_n : n ≥ 1} ∪ {-i ω_n : n ≥ 1}`. -/
theorem spectrum_conservativeOp {β : ℝ} (hβ : 0 < β) :
    (conservativeOp hβ).spectrum =
      {0} ∪ Set.range (fun n : ℕ ↦ Complex.I * (omega β ((n + 1 : ℕ) : ℤ) : ℂ)) ∪
        Set.range (fun n : ℕ ↦ -(Complex.I * (omega β ((n + 1 : ℕ) : ℤ) : ℂ))) := by
  ext μ
  rw [(hasCompactResolvent_conservativeOp hβ).mem_spectrum_iff_exists_eigenvector]
  constructor
  · rintro ⟨Z, hZne, hZeq⟩
    have hmode := (conservativeOp_eq_smul_iff hβ Z μ).mp hZeq
    have hex : ∃ k : ℤ, ![Z.1.h.coeff k, Z.1.u.coeff k] ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hZne
      refine EnergySpace.ext ?_ ?_
      · ext k; simpa using congrFun (hall k) 0
      · ext k; simpa using congrFun (hall k) 1
    obtain ⟨k, hkvec⟩ := hex
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeMatrix β k).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hkvec, hmode k⟩
    rw [charpoly_modeMatrix] at hdet
    have hfac : (μ - Complex.I * (omega β k : ℂ)) * (μ + Complex.I * (omega β k : ℂ)) = 0 := by
      linear_combination hdet - (omega β k : ℂ) ^ 2 * Complex.I_sq
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [omega_zero, Complex.ofReal_zero, mul_zero, sub_zero, add_zero, mul_self_eq_zero]
        at hfac
      exact Or.inl (Or.inl hfac)
    · have hnat : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      let n : ℕ := k.natAbs - 1
      have hω : omega β k = omega β ((n + 1 : ℕ) : ℤ) := by
        rw [show ((n + 1 : ℕ) : ℤ) = (k.natAbs : ℤ) by omega, omega_natAbs]
      rcases mul_eq_zero.mp hfac with hpos | hneg
      · exact Or.inl (Or.inr ⟨n, by dsimp only; rw [← hω]; exact (sub_eq_zero.mp hpos).symm⟩)
      · exact Or.inr ⟨n, by dsimp only; rw [← hω]; exact (eq_neg_of_add_eq_zero_left hneg).symm⟩
  · rintro ((rfl | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · refine ⟨⟨constModeH hβ, constModeH_mem_domain hβ⟩, ?_, ?_⟩
      · intro hzero
        have h0 := congrArg (fun Z : EnergySpace β hβ ↦ Z.h.coeff 0) hzero
        simp [constModeH, CircleSobolev.coeff_single] at h0
      · simp [conservativeOp_constModeH]
    · have hk : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      refine ⟨⟨eigenModePos hβ ((n + 1 : ℕ) : ℤ) hk,
          eigenModePos_mem_domain hβ ((n + 1 : ℕ) : ℤ) hk⟩, ?_, ?_⟩
      · intro hzero
        have h0 := congrArg (fun Z : EnergySpace β hβ ↦ Z.h.coeff ((n + 1 : ℕ) : ℤ)) hzero
        simp [eigenModePos_h, CircleSobolev.coeff_single] at h0
      · exact conservativeOp_eigenModePos hβ ((n + 1 : ℕ) : ℤ) hk
    · have hk : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      refine ⟨⟨eigenModeNeg hβ ((n + 1 : ℕ) : ℤ) hk,
          eigenModeNeg_mem_domain hβ ((n + 1 : ℕ) : ℤ) hk⟩, ?_, ?_⟩
      · intro hzero
        have h0 := congrArg (fun Z : EnergySpace β hβ ↦ Z.h.coeff ((n + 1 : ℕ) : ℤ)) hzero
        simp [eigenModeNeg_h, CircleSobolev.coeff_single] at h0
      · exact conservativeOp_eigenModeNeg hβ ((n + 1 : ℕ) : ℤ) hk

/-- The kernel of `𝒜` is `span {(1, 0), (0, 1)}`. -/
theorem ker_conservativeOp_zero {β : ℝ} (hβ : 0 < β) :
    Submodule.map (conservativeOp hβ).domain.subtype (LinearMap.ker (conservativeOp hβ).toFun) =
      Submodule.span ℂ {constModeH hβ, constModeU hβ} := by
  apply le_antisymm
  · rintro _ ⟨Z, hZker, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hZker
    have hmode := (conservativeOp_eq_smul_iff hβ Z 0).mp (by simpa using hZker)
    have hzero : ∀ k : ℤ, k ≠ 0 → Z.1.h.coeff k = 0 ∧ Z.1.u.coeff k = 0 := by
      intro k hk
      have hdet : ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeMatrix β k).det ≠ 0 := by
        rw [charpoly_modeMatrix]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          pow_eq_zero_iff]
        exact Complex.ofReal_ne_zero.mpr (omega_pos hβ hk).ne'
      have hv := mode_vec_eq_zero_of_det_ne_zero hdet (hmode k)
      exact ⟨by simpa using congrFun hv 0, by simpa using congrFun hv 1⟩
    have hZeq : (Z : EnergySpace β hβ) =
        Z.1.h.coeff 0 • constModeH hβ + Z.1.u.coeff 0 • constModeU hβ := by
      refine EnergySpace.ext ?_ ?_
      · ext k
        by_cases hk : k = 0
        · subst hk; simp [constModeH, constModeU, CircleSobolev.coeff_single]
        · simp [constModeH, constModeU, CircleSobolev.coeff_single, Ne.symm hk, (hzero k hk).1]
      · ext k
        by_cases hk : k = 0
        · subst hk; simp [constModeH, constModeU, CircleSobolev.coeff_single]
        · simp [constModeH, constModeU, CircleSobolev.coeff_single, Ne.symm hk, (hzero k hk).2]
    rw [Submodule.coe_subtype, hZeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro Z hZ
    rcases hZ with rfl | rfl
    · exact ⟨⟨constModeH hβ, constModeH_mem_domain hβ⟩,
        SetLike.mem_coe.mpr (LinearMap.mem_ker.mpr (conservativeOp_constModeH hβ)), rfl⟩
    · exact ⟨⟨constModeU hβ, constModeU_mem_domain hβ⟩,
        SetLike.mem_coe.mpr (LinearMap.mem_ker.mpr (conservativeOp_constModeU hβ)), rfl⟩

private theorem det_ne_zero_of_natAbs_ne {β : ℝ} (hβ : 0 < β) {n : ℕ} {k : ℤ}
    (hkn : k.natAbs ≠ n) {σ : ℂ} (hσ : σ ^ 2 = 1) :
    ((σ * Complex.I * (omega β (n : ℤ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      modeMatrix β k).det ≠ 0 := by
  rw [charpoly_modeMatrix]
  have hval : (σ * Complex.I * (omega β (n : ℤ) : ℂ)) ^ 2 + (omega β k : ℂ) ^ 2 =
      ((omega β k ^ 2 - omega β (n : ℤ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (omega β (n : ℤ) : ℂ) ^ 2 * Complex.I ^ 2 * hσ +
      (omega β (n : ℤ) : ℂ) ^ 2 * Complex.I_sq
  rw [hval, Complex.ofReal_ne_zero]
  intro hsq
  have habs : omega β k = omega β (n : ℤ) := by
    have h1 : omega β k ^ 2 = omega β (n : ℤ) ^ 2 := sub_eq_zero.mp hsq
    nlinarith [omega_nonneg β k, omega_nonneg β (n : ℤ)]
  rw [← omega_natAbs β k] at habs
  exact hkn ((strictMono_omega_nat hβ).injective habs)

private theorem ker_conservativeOp_sign_I_omega {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 0 < n)
    {σ : ℂ} (hσ : σ ^ 2 = 1) (Ep Em : EnergySpace β hβ)
    (hEph : Ep.h = CircleSobolev.single (n : ℤ) 1)
    (hEpu : Ep.u = CircleSobolev.single (n : ℤ) (-(σ * (n : ℂ) / (omega β (n : ℤ) : ℂ))))
    (hEmh : Em.h = CircleSobolev.single (-(n : ℤ)) 1)
    (hEmu : Em.u = CircleSobolev.single (-(n : ℤ)) (-(σ * (-(n : ℤ) : ℂ) / (omega β (n : ℤ) : ℂ))))
    (hEp_mem : Ep ∈ (conservativeOp hβ).domain) (hEm_mem : Em ∈ (conservativeOp hβ).domain) :
    Submodule.map (conservativeOp hβ).domain.subtype
      (LinearMap.ker ((σ * Complex.I * (omega β (n : ℤ) : ℂ)) •
        (conservativeOp hβ).domain.subtype - (conservativeOp hβ).toFun)) =
      Submodule.span ℂ {Ep, Em} := by
  have hn_ne : (n : ℤ) ≠ 0 := by omega
  have hneg_ne : -(n : ℤ) ≠ 0 := by omega
  have hne_pm : (n : ℤ) ≠ -(n : ℤ) := by omega
  apply le_antisymm
  · rintro _ ⟨Z, hZker, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.coe_subtype, sub_eq_zero] at hZker
    have hmode := (conservativeOp_eq_smul_iff hβ Z _).mp hZker.symm
    have hother : ∀ k : ℤ, k ≠ (n : ℤ) → k ≠ -(n : ℤ) →
        Z.1.h.coeff k = 0 ∧ Z.1.u.coeff k = 0 := by
      intro k hk1 hk2
      have hv := mode_vec_eq_zero_of_det_ne_zero
        (det_ne_zero_of_natAbs_ne hβ (by omega : k.natAbs ≠ n) hσ) (hmode k)
      exact ⟨by simpa using congrFun hv 0, by simpa using congrFun hv 1⟩
    have hrel : ∀ k : ℤ, k = (n : ℤ) ∨ k = -(n : ℤ) →
        Z.1.u.coeff k = -(σ * (k : ℂ) / (omega β (n : ℤ) : ℂ)) * Z.1.h.coeff k := by
      intro k hk
      have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> omega
      have hωk : omega β k = omega β (n : ℤ) := by
        rcases hk with rfl | rfl
        · rfl
        · exact omega_even β (n : ℤ)
      have hmem : ![Z.1.h.coeff k, Z.1.u.coeff k] ∈
          LinearMap.ker ((σ * Complex.I * (omega β k : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            modeMatrix β k).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hωk]
        exact hmode k
      rw [ker_modeMatrix_sign_eq_span hβ hk0 hσ, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc0 : c = Z.1.h.coeff k := by simpa using congrFun hc 0
      have h1 := congrFun hc 1
      simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
        hc0, hωk] at h1
      exact h1.symm.trans (mul_comm _ _)
    have hZeq : (Z : EnergySpace β hβ) =
        Z.1.h.coeff (n : ℤ) • Ep + Z.1.h.coeff (-(n : ℤ)) • Em := by
      refine EnergySpace.ext ?_ ?_
      · ext k
        by_cases hk1 : k = (n : ℤ)
        · subst hk1; simp [hEph, hEmh, CircleSobolev.coeff_single, hne_pm]
        · by_cases hk2 : k = -(n : ℤ)
          · subst hk2; simp [hEph, hEmh, CircleSobolev.coeff_single, Ne.symm hne_pm]
          · simp [hEph, hEmh, CircleSobolev.coeff_single, Ne.symm hk1, Ne.symm hk2,
              (hother k hk1 hk2).1]
      · ext k
        by_cases hk1 : k = (n : ℤ)
        · subst hk1
          simp [hEpu, hEmu, CircleSobolev.coeff_single, hne_pm, hrel _ (Or.inl rfl), mul_comm]
        · by_cases hk2 : k = -(n : ℤ)
          · subst hk2
            simp [hEpu, hEmu, CircleSobolev.coeff_single, Ne.symm hne_pm,
              hrel _ (Or.inr rfl), mul_comm]
          · simp [hEpu, hEmu, CircleSobolev.coeff_single, Ne.symm hk1, Ne.symm hk2,
              (hother k hk1 hk2).2]
    rw [Submodule.coe_subtype, hZeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro Z hZ
    rcases hZ with hZ | hZ
    · rw [hZ]
      refine ⟨⟨Ep, hEp_mem⟩, SetLike.mem_coe.mpr ?_, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
        sub_eq_zero]
      exact (conservativeOp_single_eigenMode hβ hn_ne hσ Ep hEph (by simpa using hEpu)
        hEp_mem).symm
    · rw [hZ]
      refine ⟨⟨Em, hEm_mem⟩, SetLike.mem_coe.mpr ?_, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
        sub_eq_zero]
      have heq := conservativeOp_single_eigenMode hβ hneg_ne hσ Em hEmh
        (by simpa [omega_even] using hEmu) hEm_mem
      rw [omega_even] at heq
      exact heq.symm

/-- For every `n ≥ 1`, the `+i ω_n` eigenspace of `𝒜` is spanned by the two Fourier modes
`Φ_n^+` and `Φ_{-n}^+`. -/
theorem ker_conservativeOp_pos_I_omega {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 0 < n) :
    Submodule.map (conservativeOp hβ).domain.subtype
      (LinearMap.ker ((Complex.I * (omega β (n : ℤ) : ℂ)) • (conservativeOp hβ).domain.subtype -
        (conservativeOp hβ).toFun)) =
      Submodule.span ℂ {eigenModePos hβ (n : ℤ) (by omega),
        eigenModePos hβ (-(n : ℤ)) (by omega)} := by
  have h := ker_conservativeOp_sign_I_omega hβ hn (σ := 1) (by norm_num)
    (eigenModePos hβ (n : ℤ) (by omega)) (eigenModePos hβ (-(n : ℤ)) (by omega))
    (eigenModePos_h hβ (n : ℤ) (by omega)) (by simp [eigenModePos_u])
    (eigenModePos_h hβ (-(n : ℤ)) (by omega)) (by simp [eigenModePos_u])
    (eigenModePos_mem_domain hβ (n : ℤ) (by omega))
    (eigenModePos_mem_domain hβ (-(n : ℤ)) (by omega))
  simpa only [one_mul] using h

/-- Explicit Fourier-mode characterization of `ker(i ω_n I - 𝒜)` for `n ≥ 1`. -/
theorem mem_ker_conservativeOp_pos_I_omega_iff {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 0 < n)
    (Z : EnergySpace β hβ) :
    Z ∈ Submodule.map (conservativeOp hβ).domain.subtype
      (LinearMap.ker ((Complex.I * (omega β (n : ℤ) : ℂ)) • (conservativeOp hβ).domain.subtype -
        (conservativeOp hβ).toFun)) ↔
      ∃ c₁ c₂ : ℂ,
        Z.h = c₁ • CircleSobolev.single (n : ℤ) 1 + c₂ • CircleSobolev.single (-(n : ℤ)) 1 ∧
        Z.u = -((n : ℂ) / (omega β (n : ℤ) : ℂ)) •
          (c₁ • CircleSobolev.single (n : ℤ) 1 - c₂ • CircleSobolev.single (-(n : ℤ)) 1) := by
  rw [ker_conservativeOp_pos_I_omega hβ hn, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c₁, c₂, rfl⟩
    refine ⟨c₁, c₂, by simp [eigenModePos_h], ?_⟩
    ext k
    simp only [EnergySpace.add_u, EnergySpace.smul_u, eigenModePos_u, omega_even,
      CircleSobolev.coeff_add, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, CircleSobolev.coeff_single, Pi.single_apply,
      smul_eq_mul, Int.cast_neg, Int.cast_natCast]
    split_ifs <;> ring
  · rintro ⟨c₁, c₂, hh, hu⟩
    refine ⟨c₁, c₂, EnergySpace.ext (by simp [hh, eigenModePos_h]) ?_⟩
    ext k
    rw [hu]
    simp only [EnergySpace.add_u, EnergySpace.smul_u, eigenModePos_u, omega_even,
      CircleSobolev.coeff_add, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, CircleSobolev.coeff_single, Pi.single_apply,
      smul_eq_mul, Int.cast_neg, Int.cast_natCast]
    split_ifs <;> ring

/-- For every `n ≥ 1`, the `-i ω_n` eigenspace of `𝒜` is spanned by the two Fourier modes
`Φ_n^-` and `Φ_{-n}^-`. -/
theorem ker_conservativeOp_neg_I_omega {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 0 < n) :
    Submodule.map (conservativeOp hβ).domain.subtype
      (LinearMap.ker ((-(Complex.I * (omega β (n : ℤ) : ℂ))) •
        (conservativeOp hβ).domain.subtype - (conservativeOp hβ).toFun)) =
      Submodule.span ℂ {eigenModeNeg hβ (n : ℤ) (by omega),
        eigenModeNeg hβ (-(n : ℤ)) (by omega)} := by
  have h := ker_conservativeOp_sign_I_omega hβ hn (σ := -1) (by norm_num)
    (eigenModeNeg hβ (n : ℤ) (by omega)) (eigenModeNeg hβ (-(n : ℤ)) (by omega))
    (eigenModeNeg_h hβ (n : ℤ) (by omega)) (by simp [eigenModeNeg_u, neg_div])
    (eigenModeNeg_h hβ (-(n : ℤ)) (by omega)) (by simp [eigenModeNeg_u, neg_div])
    (eigenModeNeg_mem_domain hβ (n : ℤ) (by omega))
    (eigenModeNeg_mem_domain hβ (-(n : ℤ)) (by omega))
  rwa [show (-1 : ℂ) * Complex.I * (omega β (n : ℤ) : ℂ) =
      -(Complex.I * (omega β (n : ℤ) : ℂ)) by ring] at h

/-- Explicit Fourier-mode characterization of `ker(-i ω_n I - 𝒜)` for `n ≥ 1`. -/
theorem mem_ker_conservativeOp_neg_I_omega_iff {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 0 < n)
    (Z : EnergySpace β hβ) :
    Z ∈ Submodule.map (conservativeOp hβ).domain.subtype
      (LinearMap.ker ((-(Complex.I * (omega β (n : ℤ) : ℂ))) •
        (conservativeOp hβ).domain.subtype - (conservativeOp hβ).toFun)) ↔
      ∃ c₁ c₂ : ℂ,
        Z.h = c₁ • CircleSobolev.single (n : ℤ) 1 + c₂ • CircleSobolev.single (-(n : ℤ)) 1 ∧
        Z.u = ((n : ℂ) / (omega β (n : ℤ) : ℂ)) •
          (c₁ • CircleSobolev.single (n : ℤ) 1 - c₂ • CircleSobolev.single (-(n : ℤ)) 1) := by
  rw [ker_conservativeOp_neg_I_omega hβ hn, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c₁, c₂, rfl⟩
    refine ⟨c₁, c₂, by simp [eigenModeNeg_h], ?_⟩
    ext k
    simp only [EnergySpace.add_u, EnergySpace.smul_u, eigenModeNeg_u, omega_even,
      CircleSobolev.coeff_add, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, CircleSobolev.coeff_single, Pi.single_apply,
      smul_eq_mul, Int.cast_neg, Int.cast_natCast]
    split_ifs <;> ring
  · rintro ⟨c₁, c₂, hh, hu⟩
    refine ⟨c₁, c₂, EnergySpace.ext (by simp [hh, eigenModeNeg_h]) ?_⟩
    ext k
    rw [hu]
    simp only [EnergySpace.add_u, EnergySpace.smul_u, eigenModeNeg_u, omega_even,
      CircleSobolev.coeff_add, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, CircleSobolev.coeff_single, Pi.single_apply,
      smul_eq_mul, Int.cast_neg, Int.cast_natCast]
    split_ifs <;> ring

private theorem finrank_span_pair_of_linIndep {E : Type*} [AddCommGroup E] [Module ℂ E]
    {x y : E} (hli : ∀ a b : ℂ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    Module.finrank ℂ (Submodule.span ℂ ({x, y} : Set E)) = 2 := by
  have hli' : LinearIndependent ℂ (fun i : Fin 2 ↦ if i = 0 then x else y) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨h0, h1⟩ := hli (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
    intro i
    fin_cases i <;> assumption
  have hrange : Set.range (fun i : Fin 2 ↦ if i = 0 then x else y) = {x, y} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
  rw [← hrange, finrank_span_eq_card hli', Fintype.card_fin]

private theorem finrank_span_pair_of_single_h {β : ℝ} {hβ : 0 < β} {k : ℤ} (hk : k ≠ 0)
    {x y : EnergySpace β hβ}
    (hx : x.h = CircleSobolev.single k 1) (hy : y.h = CircleSobolev.single (-k) 1) :
    Module.finrank ℂ (Submodule.span ℂ ({x, y} : Set (EnergySpace β hβ))) = 2 := by
  refine finrank_span_pair_of_linIndep fun a b hab ↦ ?_
  have hne : k ≠ -k := by omega
  have h1 := congrArg (fun Z : EnergySpace β hβ ↦ Z.h.coeff k) hab
  have h2 := congrArg (fun Z : EnergySpace β hβ ↦ Z.h.coeff (-k)) hab
  simp only [EnergySpace.add_h, EnergySpace.smul_h, EnergySpace.zero_h, hx, hy,
    CircleSobolev.coeff_add, CircleSobolev.coeff_smul, CircleSobolev.coeff_zero,
    CircleSobolev.coeff_single, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_apply,
    smul_eq_mul, ↓reduceIte, hne, hne.symm, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- Every eigenvalue `μ ∈ σ(𝒜)` has geometric multiplicity two. -/
theorem finrank_eigenspace_conservativeOp {β : ℝ} (hβ : 0 < β) {μ : ℂ}
    (hμ : μ ∈ (conservativeOp hβ).spectrum) :
    Module.finrank ℂ
      (LinearMap.ker (μ • (conservativeOp hβ).domain.subtype - (conservativeOp hβ).toFun)) = 2 := by
  rw [(Submodule.equivMapOfInjective (conservativeOp hβ).domain.subtype
      (conservativeOp hβ).domain.subtype_injective _).finrank_eq]
  rw [spectrum_conservativeOp hβ] at hμ
  rcases hμ with (rfl | ⟨n, rfl⟩) | ⟨n, rfl⟩
  · have hker : LinearMap.ker ((0 : ℂ) • (conservativeOp hβ).domain.subtype -
        (conservativeOp hβ).toFun) = LinearMap.ker (conservativeOp hβ).toFun := by
      ext Z; simp [LinearMap.mem_ker]
    rw [hker, ker_conservativeOp_zero hβ]
    refine finrank_span_pair_of_linIndep fun a b hab ↦ ?_
    have hh := congrArg (fun Z : EnergySpace β hβ ↦ Z.h.coeff 0) hab
    have hu := congrArg (fun Z : EnergySpace β hβ ↦ Z.u.coeff 0) hab
    exact ⟨by simpa [constModeH, constModeU, CircleSobolev.coeff_single] using hh,
      by simpa [constModeH, constModeU, CircleSobolev.coeff_single] using hu⟩
  · rw [ker_conservativeOp_pos_I_omega hβ (Nat.succ_pos n)]
    exact finrank_span_pair_of_single_h (by omega)
      (eigenModePos_h hβ ((n + 1 : ℕ) : ℤ) (by omega))
      (eigenModePos_h hβ (-((n + 1 : ℕ) : ℤ)) (by omega))
  · rw [ker_conservativeOp_neg_I_omega hβ (Nat.succ_pos n)]
    exact finrank_span_pair_of_single_h (by omega)
      (eigenModeNeg_h hβ ((n + 1 : ℕ) : ℤ) (by omega))
      (eigenModeNeg_h hβ (-((n + 1 : ℕ) : ℤ)) (by omega))

/-- Because `𝒜` is skew-adjoint (hence normal), every eigenvalue `μ ∈ σ(𝒜)` has algebraic
multiplicity equal to its geometric multiplicity, namely two. -/
theorem finrank_rieszProjection_conservativeOp {β : ℝ} (hβ : 0 < β) {μ : ℂ}
    (hμ : μ ∈ (conservativeOp hβ).spectrum) :
    Module.finrank ℂ
      (LinearMap.range ((conservativeOp hβ).pointRieszProjection μ).toLinearMap) = 2 := by
  rw [LinearPMap.finrank_range_pointRieszProjection_eq_finrank_eigenspace_of_adjoint_eq_neg
    (adjoint_conservativeOp_eq_neg hβ) (hasCompactResolvent_conservativeOp hβ) μ]
  exact finrank_eigenspace_conservativeOp hβ hμ

/-- The spectrum of the conservative operator `𝒜` has no finite accumulation point. -/
theorem not_accPt_spectrum_conservativeOp {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    ¬ AccPt z (𝓟 (conservativeOp hβ).spectrum) :=
  (hasCompactResolvent_conservativeOp hβ).not_accPt_spectrum z

end Papers.arxiv_2608_25226
