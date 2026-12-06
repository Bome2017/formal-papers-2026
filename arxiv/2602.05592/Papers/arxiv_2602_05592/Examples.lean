module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Garate, Felipe Osorio, Federico
   Crudu, "An invariant modification of the bilinear form test", arXiv:2602.05592v1,
   https://arxiv.org/abs/2602.05592. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05592.Invariance
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concrete Examples and Non-Vacuity Witnesses

This module formalizes the mathematical examples in Sections 4 and 5 of Gárate, Osorio, and Crudu,
*An invariant modification of the bilinear form test* (`arXiv:2602.05592v1`):

1. **Section 4.1 — Goh–King (1996) power reparameterization (`BF_invariance.tex:363-409`)**:
   - Equivalent null hypotheses `g(γ, β) = β - 1 = 0` and `g_*(γ_*, β_*) = β_*^k - 1 = 0` for
     nonzero `k : ℤ`, with `φ⁻¹(γ_*, β_*) = (γ_*, β_*^k)`.
   - Exact Fréchet-derivative Jacobian `K(θ_*) = diag(1, k β_*^(k-1))` and Moore–Penrose
     pseudoinverse `G_*^+(θ_*) = [0, k⁻¹ β_*^(1-k)]ᵀ` (`gohKing_jacobian_phiInv`,
     `gohKing_pinv_gStar`), verifying Assumptions B1, B2, and B6.
   - Joint non-vacuity witness on a non-degenerate linear regression OLS objective (Equation (4.3))
     showing all hypotheses of Theorem 3.1 hold simultaneously and `BF_n^c = BF_n = 2 ≠ 0` for
     every nonzero `k : ℤ` (`gohKing_ols_invariance_witness`).
2. **Section 5 — Gregory–Veall (1985) counterexample to B2 (`BF_invariance.tex:432-443`)**:
   - Equivalent null hypotheses `g(θ₁, θ₂) = θ₁ - 1/θ₂ = 0` and `g_*(θ_{*1}, θ_{*2}) =
     θ_{*1} θ_{*2} - 1 = 0`, with involutive reparameterization
     `φ⁻¹(θ_{*1}, θ_{*2}) = ((θ_{*1} + 1) θ_{*2} - 1, 1/θ_{*2})`.
   - Verification of Equation (3.1) / B6 (`gregoryVeall_B6`), B1 (`gregoryVeall_B1`), and
     invertibility of `K` (`gregoryVeall_K_isUnit`), alongside a proof that Assumption B2 fails at
     `(1, 1) ∈ H_0^*` (`gregoryVeall_not_B2`) and that `bfStat` is not invariant when B2 fails
     (`gregoryVeall_bfStat_not_invariant`).
-/

public section

namespace Papers.arxiv_2602_05592

open Matrix

/-! ### Helper lemmas for derivatives on `Fin 2 → ℝ` -/

section Helpers

private lemma hasFDerivAt_proj2 (i : Fin 2) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun v : Fin 2 → ℝ ↦ v i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_fin2_pair {f₀ f₁ : (Fin 2 → ℝ) → ℝ}
    {L₀ L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ} {x : Fin 2 → ℝ}
    (h₀ : HasFDerivAt f₀ L₀ x) (h₁ : HasFDerivAt f₁ L₁ x) :
    HasFDerivAt (fun v ↦ ![f₀ v, f₁ v]) (ContinuousLinearMap.pi ![L₀, L₁]) x := by
  have hpi : HasFDerivAt (fun v i ↦ (![f₀, f₁] i) v) (ContinuousLinearMap.pi ![L₀, L₁]) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact h₀
    · exact h₁
  have heq : (fun v ↦ ![f₀ v, f₁ v]) = (fun v i ↦ (![f₀, f₁] i) v) := by
    ext v i; fin_cases i <;> rfl
  rwa [heq]

private lemma hasFDerivAt_fin1 {f : (Fin 2 → ℝ) → ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ} {x : Fin 2 → ℝ}
    (h : HasFDerivAt f L x) :
    HasFDerivAt (fun v (_ : Fin 1) ↦ f v) (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L) x :=
  hasFDerivAt_pi.mpr fun _ ↦ h

private lemma matrix_inv_one_fin1 :
    (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private lemma pinv_row_fin1_fin2 (a b : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    (Matrix.of ![![a, b]] : Matrix (Fin 1) (Fin 2) ℝ).pinv =
      Matrix.of ![![a / (a ^ 2 + b ^ 2)], ![b / (a ^ 2 + b ^ 2)]] := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j <;>
      simp [Matrix.mul_apply] <;> field_simp
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> field_simp
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> ring

end Helpers

/-! ### Section 4.1: Goh–King (1996) power reparameterization and OLS witness -/

section GohKing

/-- Linear null hypothesis `g(γ, β) = β - 1` of Equation (4.1) (`BF_invariance.tex:364`). -/
@[nolint defsWithUnderscore]
def gohKingG (θ : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ θ 1 - 1

/-- Definitional unfolding of `gohKingG`. -/
theorem gohKingG_def (θ : Fin 2 → ℝ) : gohKingG θ = fun _ ↦ θ 1 - 1 := by rfl

/-- Coordinate evaluation of `gohKingG`. -/
@[simp]
theorem gohKingG_apply (θ : Fin 2 → ℝ) (i : Fin 1) : gohKingG θ i = θ 1 - 1 := by rfl

/-- Nonlinear null hypothesis `g_*(γ_*, β_*) = β_*^k - 1` of Equation (4.2)
(`BF_invariance.tex:365`). -/
@[nolint defsWithUnderscore]
noncomputable def gohKingGStar (k : ℤ) (θs : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (θs 1) ^ k - 1

/-- Definitional unfolding of `gohKingGStar`. -/
theorem gohKingGStar_def (k : ℤ) (θs : Fin 2 → ℝ) :
    gohKingGStar k θs = fun _ ↦ (θs 1) ^ k - 1 := by rfl

/-- Coordinate evaluation of `gohKingGStar`. -/
@[simp]
theorem gohKingGStar_apply (k : ℤ) (θs : Fin 2 → ℝ) (i : Fin 1) :
    gohKingGStar k θs i = (θs 1) ^ k - 1 := by rfl

/-- Inverse reparameterization `φ⁻¹(γ_*, β_*) = (γ_*, β_*^k)` (`BF_invariance.tex:394`). -/
@[nolint defsWithUnderscore]
noncomputable def gohKingPhiInv (k : ℤ) (θs : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![θs 0, (θs 1) ^ k]

/-- Definitional unfolding of `gohKingPhiInv`. -/
theorem gohKingPhiInv_def (k : ℤ) (θs : Fin 2 → ℝ) :
    gohKingPhiInv k θs = ![θs 0, (θs 1) ^ k] := by rfl

/-- Forward reparameterization `φ(γ, β) = (γ, β^(1/k))` on `{β > 0}`. -/
@[nolint defsWithUnderscore]
noncomputable def gohKingPhi (k : ℤ) (θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![θ 0, (θ 1) ^ (1 / (k : ℝ))]

/-- Definitional unfolding of `gohKingPhi`. -/
theorem gohKingPhi_def (k : ℤ) (θ : Fin 2 → ℝ) :
    gohKingPhi k θ = ![θ 0, (θ 1) ^ (1 / (k : ℝ))] := by rfl

/-- On `{β > 0}`, `φ⁻¹(φ(θ)) = θ` for every nonzero integer `k`. -/
theorem gohKing_leftInv {k : ℤ} (hk : k ≠ 0) {θ : Fin 2 → ℝ} (hβ : 0 < θ 1) :
    gohKingPhiInv k (gohKingPhi k θ) = θ := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  ext i
  fin_cases i
  · simp [gohKingPhiInv_def, gohKingPhi_def]
  · change ((θ 1) ^ (1 / (k : ℝ))) ^ k = θ 1
    rw [← Real.rpow_intCast, ← Real.rpow_mul hβ.le, one_div_mul_cancel hkR, Real.rpow_one]

/-- On `{β_* > 0}`, `φ(φ⁻¹(θ_*)) = θ_*` for every nonzero integer `k`. -/
theorem gohKing_rightInv {k : ℤ} (hk : k ≠ 0) {θs : Fin 2 → ℝ} (hβ : 0 < θs 1) :
    gohKingPhi k (gohKingPhiInv k θs) = θs := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  ext i
  fin_cases i
  · simp [gohKingPhiInv_def, gohKingPhi_def]
  · change ((θs 1) ^ k) ^ (1 / (k : ℝ)) = θs 1
    rw [← Real.rpow_intCast, ← Real.rpow_mul hβ.le, mul_one_div_cancel hkR, Real.rpow_one]

/-- Condition B6 for Goh–King (`BF_invariance.tex:391-396`): `g_*(θ_*) = g(φ⁻¹(θ_*))`. -/
theorem gohKing_B6 (k : ℤ) (θs : Fin 2 → ℝ) :
    gohKingGStar k θs = gohKingG (gohKingPhiInv k θs) := by
  ext i
  simp [gohKingPhiInv_def]

/-- Algebraic equivalence of `H_0` and `H_0^*` on `{β_* > 0}` for any nonzero integer `k`. -/
theorem gohKing_null_iff {k : ℤ} (hk : k ≠ 0) {θs : Fin 2 → ℝ} (hβ : 0 < θs 1) :
    gohKingGStar k θs = 0 ↔ θs 1 = 1 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  constructor
  · intro h
    have h0 : (θs 1) ^ k - 1 = 0 := congrFun h 0
    have hpow : (θs 1) ^ (k : ℝ) = 1 := by
      rw [Real.rpow_intCast]; linarith
    have h1 := congrArg (fun t : ℝ ↦ t ^ (1 / (k : ℝ))) hpow
    rw [← Real.rpow_mul hβ.le, mul_one_div_cancel hkR, Real.rpow_one, Real.one_rpow] at h1
    exact h1
  · intro h
    ext i
    simp [h]

/-- For odd nonzero `k : ℤ`, the null-hypothesis equivalence `g_*(γ_*, β_*) = 0 ↔ β_* = 1`
holds on all of `ℝ²` without restricting to `{β_* > 0}`. -/
theorem gohKing_null_iff_of_odd {k : ℤ} (hk : k ≠ 0) (hk_odd : Odd k) (θs : Fin 2 → ℝ) :
    gohKingGStar k θs = 0 ↔ θs 1 = 1 := by
  rcases lt_trichotomy (θs 1) 0 with hneg | hzero | hpos
  · constructor
    · intro h
      have h0 : (θs 1) ^ k - 1 = 0 := congrFun h 0
      have hpow : (θs 1) ^ k = 1 := sub_eq_zero.mp h0
      obtain ⟨m, rfl⟩ := hk_odd
      have hneg1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), _root_.zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
          _root_.one_zpow, one_mul, zpow_one]
      have hpos_neg : 0 < (-θs 1) ^ (2 * m + 1) := zpow_pos (neg_pos.mpr hneg) _
      have hval : (-θs 1) ^ (2 * m + 1) = -1 := by
        rw [show -θs 1 = (-1 : ℝ) * θs 1 by ring, mul_zpow, hneg1, hpow, mul_one]
      linarith
    · intro h
      linarith
  · constructor
    · intro h
      have h0 : (θs 1) ^ k - 1 = 0 := congrFun h 0
      rw [hzero, _root_.zero_zpow k hk] at h0
      norm_num at h0
    · intro h
      linarith
  · exact gohKing_null_iff hk hpos

/-- For even `k : ℤ` (such as `k ∈ {-2, 2}` in Table 1), `(γ, -1)` also lies in `H_0^*` and
collides with `(γ, 1)` under `φ⁻¹`, showing why restricting to `{β > 0}` is necessary for
bijectivity and null-hypothesis equivalence. -/
theorem gohKing_even_neg_one_mem_null {k : ℤ} (hk_even : Even k) (γ : ℝ) :
    gohKingGStar k ![γ, -1] = 0 ∧
      gohKingPhiInv k ![γ, -1] = gohKingPhiInv k ![γ, 1] := by
  obtain ⟨m, rfl⟩ := hk_even
  have hpow : (-1 : ℝ) ^ (m + m) = 1 := by
    rw [show m + m = 2 * m by ring, _root_.zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow]
  refine ⟨?_, ?_⟩
  · ext i
    simp [gohKingGStar_apply, hpow]
  · ext i
    fin_cases i <;> simp [gohKingPhiInv_def, hpow]

private lemma gohKing_hasFDerivAt_g (θ : Fin 2 → ℝ) :
    HasFDerivAt gohKingG
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) θ := by
  have h1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1 - 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) θ := by
    have hsub := (hasFDerivAt_proj2 1 θ).sub (hasFDerivAt_const (1 : ℝ) θ)
    rw [sub_zero] at hsub
    exact hsub
  have heq : gohKingG = fun v (_ : Fin 1) ↦ v 1 - 1 := by funext v i; rfl
  rw [heq]
  exact hasFDerivAt_fin1 h1

/-- `gohKingG` is differentiable everywhere. -/
theorem gohKing_differentiableAt_g (θ : Fin 2 → ℝ) : DifferentiableAt ℝ gohKingG θ :=
  (gohKing_hasFDerivAt_g θ).differentiableAt

/-- Exact Jacobian of `gohKingG`: `G(θ) = [0, 1]`. -/
theorem gohKing_jacobian_g (θ : Fin 2 → ℝ) :
    jacobian gohKingG θ = Matrix.of ![![0, 1]] := by
  have hfd := (gohKing_hasFDerivAt_g θ).fderiv
  ext i j
  fin_cases i; fin_cases j <;> simp [jacobian_apply, hfd]

private lemma gohKing_hasFDerivAt_phiInv (k : ℤ) {θs : Fin 2 → ℝ} (hβ : θs 1 ≠ 0) :
    HasFDerivAt (gohKingPhiInv k)
      (ContinuousLinearMap.pi
        ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0,
          ((k : ℝ) * (θs 1) ^ (k - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]) θs := by
  have h0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) θs := hasFDerivAt_proj2 0 θs
  have hz : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * (θs 1) ^ (k - 1)) (θs 1) :=
    hasDerivAt_zpow k (θs 1) (Or.inl hβ)
  have h1 := HasDerivAt.comp_hasFDerivAt θs hz (hasFDerivAt_proj2 1 θs)
  have heq : gohKingPhiInv k = fun v ↦ ![v 0, (v 1) ^ k] := by funext v; rfl
  rw [heq]
  exact hasFDerivAt_fin2_pair h0 h1

/-- `gohKingPhiInv k` is differentiable whenever `θs 1 ≠ 0`. -/
theorem gohKing_differentiableAt_phiInv (k : ℤ) {θs : Fin 2 → ℝ} (hβ : θs 1 ≠ 0) :
    DifferentiableAt ℝ (gohKingPhiInv k) θs :=
  (gohKing_hasFDerivAt_phiInv k hβ).differentiableAt

/-- Exact Jacobian `K(θ_*) = diag(1, k β_*^(k-1))` (`BF_invariance.tex:398-401`). -/
theorem gohKing_jacobian_phiInv (k : ℤ) {θs : Fin 2 → ℝ} (hβ : θs 1 ≠ 0) :
    jacobian (gohKingPhiInv k) θs = Matrix.of ![![1, 0], ![0, (k : ℝ) * (θs 1) ^ (k - 1)]] := by
  have hfd := (gohKing_hasFDerivAt_phiInv k hβ).fderiv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian_apply, hfd]

/-- Condition B1 for Goh–King (`BF_invariance.tex:406`). -/
theorem gohKing_B1 (k : ℤ) {θs : Fin 2 → ℝ} (hβ : θs 1 ≠ 0) :
    jacobian (gohKingGStar k) θs =
      jacobian gohKingG (gohKingPhiInv k θs) * jacobian (gohKingPhiInv k) θs := by
  have heq : gohKingGStar k = gohKingG ∘ gohKingPhiInv k := funext (gohKing_B6 k)
  rw [heq]
  exact jacobian_comp (gohKing_differentiableAt_g _) (gohKing_differentiableAt_phiInv k hβ)

/-- Exact Jacobian of `gohKingGStar`: `G_*(θ_*) = [0, k β_*^(k-1)]`. -/
theorem gohKing_jacobian_gStar (k : ℤ) {θs : Fin 2 → ℝ} (hβ : θs 1 ≠ 0) :
    jacobian (gohKingGStar k) θs = Matrix.of ![![0, (k : ℝ) * (θs 1) ^ (k - 1)]] := by
  rw [gohKing_B1 k hβ, gohKing_jacobian_g, gohKing_jacobian_phiInv k hβ]
  ext i j
  fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Invertibility of `K(θ_*)` for nonzero `k` and `β_* ≠ 0`. -/
theorem gohKing_K_isUnit {k : ℤ} (hk : k ≠ 0) {θs : Fin 2 → ℝ} (hβ : θs 1 ≠ 0) :
    IsUnit (jacobian (gohKingPhiInv k) θs) := by
  rw [gohKing_jacobian_phiInv k hβ, Matrix.isUnit_iff_isUnit_det]
  have hdet : (Matrix.of ![![1, 0], ![0, (k : ℝ) * (θs 1) ^ (k - 1)]] :
      Matrix (Fin 2) (Fin 2) ℝ).det = (k : ℝ) * (θs 1) ^ (k - 1) := by
    simp [Matrix.det_fin_two]
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hk) (zpow_ne_zero _ hβ))

/-- Exact Moore–Penrose pseudoinverse `G_*^+(θ_*) = [0, k⁻¹ β_*^(1-k)]ᵀ`
(`BF_invariance.tex:401-404`). -/
theorem gohKing_pinv_gStar {k : ℤ} (hk : k ≠ 0) {θs : Fin 2 → ℝ} (hβ : θs 1 ≠ 0) :
    (jacobian (gohKingGStar k) θs).pinv =
      Matrix.of ![![0], ![(k : ℝ)⁻¹ * (θs 1) ^ (1 - k)]] := by
  rw [gohKing_jacobian_gStar k hβ]
  have hc : (k : ℝ) * (θs 1) ^ (k - 1) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) (zpow_ne_zero _ hβ)
  have hsq : (0 : ℝ) ^ 2 + ((k : ℝ) * (θs 1) ^ (k - 1)) ^ 2 ≠ 0 := by
    simp [pow_ne_zero 2 hc]
  rw [pinv_row_fin1_fin2 0 ((k : ℝ) * (θs 1) ^ (k - 1)) hsq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · have hpow : ((θs 1) ^ (k - 1))⁻¹ = (θs 1) ^ (1 - k) := by
      rw [← _root_.zpow_neg, neg_sub]
    change ((k : ℝ) * (θs 1) ^ (k - 1)) / ((0 : ℝ) ^ 2 + ((k : ℝ) * (θs 1) ^ (k - 1)) ^ 2) =
      (k : ℝ)⁻¹ * (θs 1) ^ (1 - k)
    rw [zero_pow (by decide : 2 ≠ 0), zero_add, sq, div_mul_eq_div_div, div_self hc, one_div,
      mul_inv, hpow]

/-- Verification of Greville's condition (3.2) and Assumption B2 for Goh–King
(`BF_invariance.tex:406`). -/
theorem gohKing_B2 {k : ℤ} (hk : k ≠ 0) {θ θs : Fin 2 → ℝ} (hβ : θs 1 ≠ 0) :
    (jacobian gohKingG θ * jacobian (gohKingPhiInv k) θs).pinv =
      (jacobian (gohKingPhiInv k) θs).pinv * (jacobian gohKingG θ).pinv := by
  rw [greville_cond_iff_B2 _ (gohKing_K_isUnit hk hβ)]
  have hGpinv : (jacobian gohKingG θ).pinv = Matrix.of ![![0], ![1]] := by
    rw [gohKing_jacobian_g, pinv_row_fin1_fin2 0 1 (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hKT : (Matrix.of ![![1, 0], ![0, (k : ℝ) * (θs 1) ^ (k - 1)]] :
      Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      Matrix.of ![![1, 0], ![0, (k : ℝ) * (θs 1) ^ (k - 1)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hGpinv, gohKing_jacobian_g, gohKing_jacobian_phiInv k hβ, hKT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Least-squares / Gaussian log-likelihood objective for the linear model
`y = x₁ γ + x₂ β + ε` of Equation (4.3) (`BF_invariance.tex:369-373`). -/
@[nolint defsWithUnderscore]
noncomputable def olsObjective {n : ℕ} (x₁ x₂ y : Fin n → ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin n, (y i - x₁ i * θ 0 - x₂ i * θ 1) ^ 2

/-- Definitional unfolding of `olsObjective`. -/
theorem olsObjective_def {n : ℕ} (x₁ x₂ y : Fin n → ℝ) (θ : Fin 2 → ℝ) :
    olsObjective x₁ x₂ y θ =
      -(1 / 2 : ℝ) * ∑ i : Fin n, (y i - x₁ i * θ 0 - x₂ i * θ 1) ^ 2 := by rfl

/-- Joint non-vacuity witness on a non-degenerate `n = 2` OLS regression model (`BF_invariance.tex`
Sections 3–4): for `x₁ = (1, 0)ᵀ`, `x₂ = (0, 1)ᵀ`, `y = (1, 2)ᵀ`, `A = -I₂`, `B = I₂ = -A`,
`θTilde = (1, 1)ᵀ`, `θHat = (1, 2)ᵀ`, and every nonzero integer `k : ℤ` (in particular
`k ∈ {-5, -2, 2, 5}`), all hypotheses of Theorem 3.1 hold jointly, the estimators are genuine
unrestricted and constrained extremum maximizers on `Θ = {β > 0}`, and
`BF_n^c = BF_n = 2 ≠ 0`. -/
theorem gohKing_ols_invariance_witness (k : ℤ) (hk : k ≠ 0) :
    let Q := olsObjective (![1, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)
    let Θ : Set (Fin 2 → ℝ) := {θ | 0 < θ 1}
    let θTilde : Fin 2 → ℝ := ![1, 1]
    let θHat : Fin 2 → ℝ := ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K := jacobian (gohKingPhiInv k) (gohKingPhi k θTilde)
    IsUnrestrictedExtremumEstimator Q Θ θHat ∧
      IsConstrainedExtremumEstimator Q gohKingG Θ θTilde ∧
      feasibleBfStat 2 Q gohKingG θTilde θHat A B = 2 ∧
      correctedBfStat 2 (Q ∘ gohKingPhiInv k) (gohKingGStar k)
        (gohKingPhi k θTilde) (gohKingPhi k θTilde) (gohKingPhi k θHat)
        (Kᵀ * A * K) (Kᵀ * B * K) =
        feasibleBfStat 2 Q gohKingG θTilde θHat A B := by
  intro Q Θ θTilde θHat A B K
  have hQformula : ∀ θ : Fin 2 → ℝ, Q θ = -(1 / 2 : ℝ) * ((1 - θ 0) ^ 2 + (2 - θ 1) ^ 2) := by
    intro θ
    simp [Q, olsObjective_def, Fin.sum_univ_two]
  have hUnrest : IsUnrestrictedExtremumEstimator Q Θ θHat := by
    rw [isUnrestrictedExtremumEstimator_def]
    refine ⟨by norm_num [Θ, θHat], fun θ _ ↦ ?_⟩
    rw [hQformula θ, hQformula θHat]
    have h0 : 0 ≤ (1 - θ 0) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (2 - θ 1) ^ 2 := sq_nonneg _
    norm_num [θHat]
    linarith
  have hConstr : IsConstrainedExtremumEstimator Q gohKingG Θ θTilde := by
    rw [isConstrainedExtremumEstimator_def]
    refine ⟨by norm_num [Θ, θTilde], ?_, fun θ _ hg ↦ ?_⟩
    · ext i; simp [θTilde]
    · have hθ1 : θ 1 = 1 := by
        have h0 : θ 1 - 1 = 0 := congrFun hg 0
        linarith
      rw [hQformula θ, hQformula θTilde, hθ1]
      have h0 : 0 ≤ (1 - θ 0) ^ 2 := sq_nonneg _
      norm_num [θTilde]
      linarith
  have hQderiv : HasFDerivAt Q
      ((1 - θTilde 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (2 - θTilde 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) θTilde := by
    have hfun : Q = fun θ : Fin 2 → ℝ ↦
        -(1 / 2 : ℝ) * ((1 - θ 0) ^ 2 + (2 - θ 1) ^ 2) := funext hQformula
    rw [hfun]
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have ha : HasFDerivAt (fun θ : Fin 2 → ℝ ↦ (1 - θ 0) ^ 2)
        ((-2 * (1 - θTilde 0)) • p0) θTilde := by
      have hsub : HasFDerivAt (fun θ : Fin 2 → ℝ ↦ 1 - θ 0) (-p0) θTilde := by
        have hs := (hasFDerivAt_const (1 : ℝ) θTilde).sub (hasFDerivAt_proj2 0 θTilde)
        rw [zero_sub] at hs
        exact hs
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ (2 : ℕ)) (2 * (1 - θTilde 0)) (1 - θTilde 0) := by
        simpa using hasDerivAt_pow 2 (1 - θTilde 0)
      have hc := HasDerivAt.comp_hasFDerivAt θTilde hsq hsub
      have hL : (2 * (1 - θTilde 0)) • (-p0) = (-2 * (1 - θTilde 0)) • p0 := by
        ext v; simp
      rwa [hL] at hc
    have hb : HasFDerivAt (fun θ : Fin 2 → ℝ ↦ (2 - θ 1) ^ 2)
        ((-2 * (2 - θTilde 1)) • p1) θTilde := by
      have hsub : HasFDerivAt (fun θ : Fin 2 → ℝ ↦ 2 - θ 1) (-p1) θTilde := by
        have hs := (hasFDerivAt_const (2 : ℝ) θTilde).sub (hasFDerivAt_proj2 1 θTilde)
        rw [zero_sub] at hs
        exact hs
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ (2 : ℕ)) (2 * (2 - θTilde 1)) (2 - θTilde 1) := by
        simpa using hasDerivAt_pow 2 (2 - θTilde 1)
      have hc := HasDerivAt.comp_hasFDerivAt θTilde hsq hsub
      have hL : (2 * (2 - θTilde 1)) • (-p1) = (-2 * (2 - θTilde 1)) • p1 := by
        ext v; simp
      rwa [hL] at hc
    have hsum := (ha.add hb).const_mul (-(1 / 2 : ℝ))
    have hL : (-(1 / 2 : ℝ)) •
          ((-2 * (1 - θTilde 0)) • p0 + (-2 * (2 - θTilde 1)) • p1) =
        (1 - θTilde 0) • p0 + (2 - θTilde 1) • p1 := by
      ext v; simp; ring
    rwa [hL] at hsum
  have hgrad : grad Q θTilde = ![0, 1] := by
    have hfd := hQderiv.fderiv
    ext j
    fin_cases j <;> norm_num [grad_apply, hfd, θTilde]
  have hGpinv : (jacobian gohKingG θTilde).pinv = Matrix.of ![![0], ![1]] := by
    rw [gohKing_jacobian_g, pinv_row_fin1_fin2 0 1 (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS : bfMatrixS (jacobian gohKingG θTilde) A = 1 := by
    have hGT : (Matrix.of ![![(0 : ℝ), 1]] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ =
        Matrix.of ![![0], ![1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [bfMatrixS_def, gohKing_jacobian_g, hGT]
    have hneg : (-A)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h1 : -A = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [A]
      rw [h1]
      exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [hneg, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAunit : IsUnit A := by
    change IsUnit (-1 : Matrix (Fin 2) (Fin 2) ℝ)
    exact isUnit_one.neg
  have hVal : feasibleBfStat 2 Q gohKingG θTilde θHat A B = 2 := by
    have hOm : bfMatrixOmega (jacobian gohKingG θTilde) A B = 1 := by
      have hBA : B = -A := by simp [A, B]
      rw [hBA, bfMatrixOmega_eq_bfMatrixS_of_eq_neg _ hAunit, hS]
    rw [feasibleBfStat_def, bfStatFun_def, bfStat_def, hS, hOm, matrix_inv_one_fin1,
      Matrix.mul_one, Matrix.mul_one, hgrad, hGpinv]
    norm_num [θHat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hPhiTilde : gohKingPhi k θTilde = ![1, 1] := by
    ext i; fin_cases i <;> simp [gohKingPhi_def, θTilde]
  have hβTilde : (gohKingPhi k θTilde) 1 ≠ 0 := by rw [hPhiTilde]; norm_num
  have hgstarEq : gohKingGStar k = gohKingG ∘ gohKingPhiInv k := funext (gohKing_B6 k)
  have hInv : correctedBfStat 2 (Q ∘ gohKingPhiInv k) (gohKingGStar k)
      (gohKingPhi k θTilde) (gohKingPhi k θTilde) (gohKingPhi k θHat)
      (Kᵀ * A * K) (Kᵀ * B * K) =
      feasibleBfStat 2 Q gohKingG θTilde θHat A B := by
    rw [hgstarEq]
    exact correctedBfStat_feasible_invariant 2
      (gohKing_leftInv hk (by norm_num [θTilde]))
      (gohKing_leftInv hk (by norm_num [θHat]))
      (gohKing_differentiableAt_g θTilde)
      hQderiv.differentiableAt
      (gohKing_differentiableAt_phiInv k hβTilde)
      hAunit
      (gohKing_K_isUnit hk hβTilde)
      (gohKing_B2 hk hβTilde)
      rfl rfl
  exact ⟨hUnrest, hConstr, hVal, hInv⟩

end GohKing

/-! ### Section 5: Gregory–Veall (1985) counterexample to Assumption B2 -/

section GregoryVeall

/-- First Gregory–Veall null hypothesis `g(θ₁, θ₂) = θ₁ - 1/θ₂` (`BF_invariance.tex:434`). -/
@[nolint defsWithUnderscore]
noncomputable def gregoryVeallG (θ : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ θ 0 - (θ 1)⁻¹

/-- Definitional unfolding of `gregoryVeallG`. -/
theorem gregoryVeallG_def (θ : Fin 2 → ℝ) :
    gregoryVeallG θ = fun _ ↦ θ 0 - (θ 1)⁻¹ := by rfl

/-- Second Gregory–Veall null hypothesis `g_*(θ_{*1}, θ_{*2}) = θ_{*1} θ_{*2} - 1`
(`BF_invariance.tex:436`). -/
@[nolint defsWithUnderscore]
def gregoryVeallGStar (θs : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ θs 0 * θs 1 - 1

/-- Definitional unfolding of `gregoryVeallGStar`. -/
theorem gregoryVeallGStar_def (θs : Fin 2 → ℝ) :
    gregoryVeallGStar θs = fun _ ↦ θs 0 * θs 1 - 1 := by rfl

/-- Gregory–Veall inverse reparameterization `φ⁻¹(θ_{*1}, θ_{*2}) =
((θ_{*1} + 1) θ_{*2} - 1, 1/θ_{*2})` (`BF_invariance.tex:440`). -/
@[nolint defsWithUnderscore]
noncomputable def gregoryVeallPhiInv (θs : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(θs 0 + 1) * θs 1 - 1, (θs 1)⁻¹]

/-- Definitional unfolding of `gregoryVeallPhiInv`. -/
theorem gregoryVeallPhiInv_def (θs : Fin 2 → ℝ) :
    gregoryVeallPhiInv θs = ![(θs 0 + 1) * θs 1 - 1, (θs 1)⁻¹] := by rfl

/-- `gregoryVeallPhiInv` is an involution on `{θ : θ 1 ≠ 0}`, so it defines a bijection
`{θ : θ 1 ≠ 0} → {θ_* : θ_* 1 ≠ 0}`. -/
theorem gregoryVeall_phiInv_involutive {θ : Fin 2 → ℝ} (h2 : θ 1 ≠ 0) :
    gregoryVeallPhiInv (gregoryVeallPhiInv θ) = θ := by
  ext i
  fin_cases i
  · change ((θ 0 + 1) * θ 1 - 1 + 1) * (θ 1)⁻¹ - 1 = θ 0
    field_simp
    ring
  · simp [gregoryVeallPhiInv_def]

/-- Verification of Equation (3.1) / Condition B6 for Gregory–Veall (`BF_invariance.tex:442`):
for all `θ_*` with `θ_{*2} ≠ 0`, `φ⁻¹(θ_*)` lies in `{θ₂ ≠ 0}` and `g_*(θ_*) = g(φ⁻¹(θ_*))`. -/
theorem gregoryVeall_B6 {θs : Fin 2 → ℝ} (h2 : θs 1 ≠ 0) :
    (gregoryVeallPhiInv θs) 1 ≠ 0 ∧
      gregoryVeallGStar θs = gregoryVeallG (gregoryVeallPhiInv θs) := by
  refine ⟨by simp [gregoryVeallPhiInv_def, h2], ?_⟩
  ext i
  change θs 0 * θs 1 - 1 = ((θs 0 + 1) * θs 1 - 1) - ((θs 1)⁻¹)⁻¹
  rw [inv_inv]
  ring

private lemma gregoryVeall_hasFDerivAt_g {θ : Fin 2 → ℝ} (h2 : θ 1 ≠ 0) :
    HasFDerivAt gregoryVeallG
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (((θ 1) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) θ := by
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((θ 1) ^ 2)⁻¹) (θ 1) := hasDerivAt_inv h2
  have h1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (v 1)⁻¹)
      ((-((θ 1) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) θ :=
    HasDerivAt.comp_hasFDerivAt θ hinv (hasFDerivAt_proj2 1 θ)
  have hsub := (hasFDerivAt_proj2 0 θ).sub h1
  have hL : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
        (-((θ 1) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (((θ 1) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
    ext v; simp [sub_eq_add_neg]
  rw [hL] at hsub
  have heq : gregoryVeallG = fun v (_ : Fin 1) ↦ v 0 - (v 1)⁻¹ := by funext v i; rfl
  rw [heq]
  exact hasFDerivAt_fin1 hsub

/-- Exact Jacobian of `gregoryVeallG`: `G(θ) = [1, 1/θ₂²]`. -/
theorem gregoryVeall_jacobian_g {θ : Fin 2 → ℝ} (h2 : θ 1 ≠ 0) :
    jacobian gregoryVeallG θ = Matrix.of ![![1, ((θ 1) ^ 2)⁻¹]] := by
  have hfd := (gregoryVeall_hasFDerivAt_g h2).fderiv
  ext i j
  fin_cases i; fin_cases j <;> simp [jacobian_apply, hfd]

private lemma gregoryVeall_hasFDerivAt_phiInv {θs : Fin 2 → ℝ} (h2 : θs 1 ≠ 0) :
    HasFDerivAt gregoryVeallPhiInv
      (ContinuousLinearMap.pi
        ![θs 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            (θs 0 + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1,
          (-((θs 1) ^ 2)⁻¹) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]) θs := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hadd : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 + 1) p0 θs := by
    have ha := (hasFDerivAt_proj2 0 θs).add (hasFDerivAt_const (1 : ℝ) θs)
    rw [add_zero] at ha
    exact ha
  have hmul := (hadd.mul (hasFDerivAt_proj2 1 θs)).sub (hasFDerivAt_const (1 : ℝ) θs)
  have hL0 : ((θs 0 + 1) • p1 + θs 1 • p0) - 0 = θs 1 • p0 + (θs 0 + 1) • p1 := by
    ext v; simp; ring
  rw [hL0] at hmul
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((θs 1) ^ 2)⁻¹) (θs 1) := hasDerivAt_inv h2
  have h1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (v 1)⁻¹) ((-((θs 1) ^ 2)⁻¹) • p1) θs :=
    HasDerivAt.comp_hasFDerivAt θs hinv (hasFDerivAt_proj2 1 θs)
  have heq : gregoryVeallPhiInv = fun v ↦ ![(v 0 + 1) * v 1 - 1, (v 1)⁻¹] := by funext v; rfl
  rw [heq]
  exact hasFDerivAt_fin2_pair hmul h1

/-- Exact Jacobian of `gregoryVeallPhiInv`:
`K(θ_*) = [[θ_{*2}, θ_{*1} + 1], [0, -1/θ_{*2}²]]`. -/
theorem gregoryVeall_jacobian_phiInv {θs : Fin 2 → ℝ} (h2 : θs 1 ≠ 0) :
    jacobian gregoryVeallPhiInv θs =
      Matrix.of ![![θs 1, θs 0 + 1], ![0, -((θs 1) ^ 2)⁻¹]] := by
  have hfd := (gregoryVeall_hasFDerivAt_phiInv h2).fderiv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian_apply, hfd]

/-- Exact Jacobian of `gregoryVeallGStar`: `G_*(θ_*) = [θ_{*2}, θ_{*1}]`. -/
theorem gregoryVeall_jacobian_gStar (θs : Fin 2 → ℝ) :
    jacobian gregoryVeallGStar θs = Matrix.of ![![θs 1, θs 0]] := by
  have h0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 * v 1 - 1)
      (θs 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        θs 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) θs := by
    have hmul := ((hasFDerivAt_proj2 0 θs).mul (hasFDerivAt_proj2 1 θs)).sub
      (hasFDerivAt_const (1 : ℝ) θs)
    have hL : (θs 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
          θs 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) - 0 =
        θs 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          θs 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
      ext v; simp; ring
    rwa [hL] at hmul
  have heq : gregoryVeallGStar = fun v (_ : Fin 1) ↦ v 0 * v 1 - 1 := by funext v i; rfl
  have hfd := (hasFDerivAt_fin1 h0).fderiv
  ext i j
  fin_cases i; fin_cases j <;> simp [jacobian_apply, heq, hfd]

/-- Invertibility of `K(θ_*)` for Gregory–Veall whenever `θ_{*2} ≠ 0`. -/
theorem gregoryVeall_K_isUnit {θs : Fin 2 → ℝ} (h2 : θs 1 ≠ 0) :
    IsUnit (jacobian gregoryVeallPhiInv θs) := by
  rw [gregoryVeall_jacobian_phiInv h2, Matrix.isUnit_iff_isUnit_det]
  have hdet : (Matrix.of ![![θs 1, θs 0 + 1], ![0, -((θs 1) ^ 2)⁻¹]] :
      Matrix (Fin 2) (Fin 2) ℝ).det = -(θs 1)⁻¹ := by
    simp [Matrix.det_fin_two]
    field_simp
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero h2))

/-- Condition B1 holds for Gregory–Veall whenever `θ_{*2} ≠ 0`. -/
theorem gregoryVeall_B1 {θs : Fin 2 → ℝ} (h2 : θs 1 ≠ 0) :
    jacobian gregoryVeallGStar θs =
      jacobian gregoryVeallG (gregoryVeallPhiInv θs) * jacobian gregoryVeallPhiInv θs := by
  have h2' : (gregoryVeallPhiInv θs) 1 ≠ 0 := by
    simp [gregoryVeallPhiInv_def, h2]
  rw [gregoryVeall_jacobian_gStar, gregoryVeall_jacobian_g h2', gregoryVeall_jacobian_phiInv h2]
  ext i j
  fin_cases i; fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, gregoryVeallPhiInv_def]
    field_simp
    ring

/-- **Section 5 counterexample (`BF_invariance.tex:432-443`)**: at `θ_* = (1, 1) ∈ H_0^*` (where
`φ⁻¹(1, 1) = (1, 1) ∈ H_0`), the Gregory–Veall reparameterization satisfies Equation (3.1) / B6
and Condition B1 with invertible `K`, yet **fails Assumption B2**. -/
theorem gregoryVeall_not_B2 :
    let θs : Fin 2 → ℝ := ![1, 1]
    gregoryVeallGStar θs = 0 ∧
      gregoryVeallGStar θs = gregoryVeallG (gregoryVeallPhiInv θs) ∧
      (jacobian gregoryVeallG (gregoryVeallPhiInv θs) *
          jacobian gregoryVeallPhiInv θs).pinv ≠
        (jacobian gregoryVeallPhiInv θs).pinv *
          (jacobian gregoryVeallG (gregoryVeallPhiInv θs)).pinv := by
  intro θs
  have h2 : θs 1 ≠ 0 := by norm_num [θs]
  have hPhi : gregoryVeallPhiInv θs = ![1, 1] := by
    ext i; fin_cases i <;> norm_num [gregoryVeallPhiInv_def, θs]
  refine ⟨by ext i; norm_num [gregoryVeallGStar_def, θs], (gregoryVeall_B6 h2).2, ?_⟩
  rw [ne_eq, greville_cond_iff_B2 _ (gregoryVeall_K_isUnit h2)]
  have hG : jacobian gregoryVeallG (gregoryVeallPhiInv θs) = Matrix.of ![![1, 1]] := by
    rw [hPhi, gregoryVeall_jacobian_g (by norm_num)]
    ext i j; fin_cases i; fin_cases j <;> norm_num
  have hGpinv : (jacobian gregoryVeallG (gregoryVeallPhiInv θs)).pinv =
      Matrix.of ![![(1 / 2 : ℝ)], ![(1 / 2 : ℝ)]] := by
    rw [hG, pinv_row_fin1_fin2 1 1 (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hK : jacobian gregoryVeallPhiInv θs = Matrix.of ![![1, 2], ![0, -1]] := by
    rw [gregoryVeall_jacobian_phiInv h2]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [θs]
  have hKT : (Matrix.of ![![1, 2], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      Matrix.of ![![1, 0], ![2, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hGpinv, hG, hK, hKT]
  intro hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hcomm
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Necessity of Assumption B2: on the Gregory–Veall matrices at `θ_* = (1, 1)` with `A = -I₂`,
`B = I₂`, `gradQ = (1, 0)ᵀ`, and `gVal = (1)`, all of B1, B3, B4, B5, and B6 hold, yet
`BF_1(g_*) = 3/2 ≠ 1/2 = BF_1(g)`. -/
theorem gregoryVeall_bfStat_not_invariant :
    let θs : Fin 2 → ℝ := ![1, 1]
    let G := jacobian gregoryVeallG (gregoryVeallPhiInv θs)
    let K := jacobian gregoryVeallPhiInv θs
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let gradQ : Fin 2 → ℝ := ![1, 0]
    let gVal : Fin 1 → ℝ := ![1]
    bfStat 1 (Kᵀ *ᵥ gradQ) (G * K) (Kᵀ * A * K) (Kᵀ * B * K) gVal ≠
      bfStat 1 gradQ G A B gVal := by
  intro θs G K A B gradQ gVal
  have h2 : θs 1 ≠ 0 := by norm_num [θs]
  have hPhi : gregoryVeallPhiInv θs = ![1, 1] := by
    ext i; fin_cases i <;> norm_num [gregoryVeallPhiInv_def, θs]
  have hG : G = Matrix.of ![![1, 1]] := by
    change jacobian gregoryVeallG (gregoryVeallPhiInv θs) = _
    rw [hPhi, gregoryVeall_jacobian_g (by norm_num)]
    ext i j; fin_cases i; fin_cases j <;> norm_num
  have hK : K = Matrix.of ![![1, 2], ![0, -1]] := by
    change jacobian gregoryVeallPhiInv θs = _
    rw [gregoryVeall_jacobian_phiInv h2]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [θs]
  have hGK : G * K = Matrix.of ![![1, 1]] := by
    rw [hG, hK]
    ext i j; fin_cases i; fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hpinv : (Matrix.of ![![1, 1]] : Matrix (Fin 1) (Fin 2) ℝ).pinv =
      Matrix.of ![![(1 / 2 : ℝ)], ![(1 / 2 : ℝ)]] := by
    rw [pinv_row_fin1_fin2 1 1 (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hAunit : IsUnit A := by
    change IsUnit (-1 : Matrix (Fin 2) (Fin 2) ℝ)
    exact isUnit_one.neg
  have hKunit : IsUnit K := gregoryVeall_K_isUnit h2
  have hS : bfMatrixS G A = Matrix.of ![![2]] := by
    rw [bfMatrixS_def, hG]
    have hneg : (-A)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h1 : -A = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [A]
      rw [h1]
      exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [hneg, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hSunit : IsUnit (bfMatrixS G A) := by
    rw [hS, Matrix.isUnit_iff_isUnit_det]
    norm_num [Matrix.det_fin_one]
  have hSstar : bfMatrixS (G * K) (Kᵀ * A * K) = bfMatrixS G A :=
    bfMatrixS_invariant hAunit hKunit rfl rfl
  have hOmstar : bfMatrixOmega (G * K) (Kᵀ * A * K) (Kᵀ * B * K) = bfMatrixOmega G A B :=
    bfMatrixOmega_invariant hAunit hKunit rfl rfl rfl
  have hBA : B = -A := by simp [A, B]
  have hOm : bfMatrixOmega G A B = bfMatrixS G A := by
    rw [hBA, bfMatrixOmega_eq_bfMatrixS_of_eq_neg G hAunit]
  have hCancel : bfMatrixS G A * (bfMatrixOmega G A B)⁻¹ = 1 := by
    rw [hOm]
    exact (bfMatrixS G A).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hSunit)
  have hKT : (Matrix.of ![![1, 2], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      Matrix.of ![![1, 0], ![2, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [bfStat_def, bfStat_def, hSstar, hOmstar, Matrix.mul_assoc, Matrix.mul_assoc, hCancel,
    Matrix.mul_one, Matrix.mul_one, hGK, hG, hpinv, hK, hKT]
  norm_num [gradQ, gVal, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

end GregoryVeall

end Papers.arxiv_2602_05592
