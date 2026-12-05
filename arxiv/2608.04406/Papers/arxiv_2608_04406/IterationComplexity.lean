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

public import Papers.arxiv_2608_04406.Convergence

/-!
# Broad-Basin Iteration Complexity of GRASSIA (`cor:broad-complexity`)

Formalization of Corollary `\label{cor:broad-complexity}` from Section 3.4 of
`grassia-arxiv.tex` (`arXiv:2608.04406`).

## Main declarations

* `broad_basin_iteration_complexity`: explicit iteration bound
  `t ≥ (1 / (δ cos^2(α) η)) log(C_0 / ε)` ensuring `dist_Gr^2(W^t, W*) ≤ ε`.
* `broad_basin_largest_stepsize_scaling`: asymptotic scaling of `1 / (δ cos^2(α) η_max)`
  as `𝒪(δ⁻¹)` (`τ = 0`) and `𝒪(τ δ^{-3/2})` (`τ ≥ 1`) with constants depending only on
  `(ζ, α, k, ν, ν_avg)`.
* `broad_basin_largest_stepsize_complexity`: end-to-end `𝒪(δ⁻¹ log(1/(δε)))` (`τ = 0`) and
  `𝒪(τ δ^{-3/2} log(1/(δε)))` (`τ ≥ 1`) complexity bound for `η = η_max`.

## Source correspondence

Corresponds to `grassia-arxiv.tex`, Section 3.4.

## Formalization Notes

None.
-/

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

public section

section BroadBasinComplexity

/-- **Broad-basin iteration complexity**:
given initial value `C_0 = α^2 (F(W^0) - F*) / (δ sin^2 α) > 0` and target squared geodesic
distance accuracy `ε ∈ (0, C_0)`, any `t` with
`t ≥ (1 / (δ cos^2(α) η)) log(C_0 / ε)` achieves `dist_Gr^2(W^t, W*) ≤ ε`; under the largest
admissible stepsize in Theorem `\label{thm}`, the prefactor `1 / (δ cos^2(α) η)` scales as
`𝒪(δ⁻¹)` when `τ = 0` and `𝒪(τ δ^{-3/2})` when `τ ≥ 1`. -/
theorem broad_basin_iteration_complexity {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    {ζ α η ε : ℝ} (hζ_nn : 0 ≤ ζ) (hζ_lt : ζ < α) (hα_lt : α < Real.pi / 2)
    (hη_pos : 0 < η)
    (hη_zero : η ≤ etaZero (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp) k)
    (hη_cpo : η ≤ 1 / (4 * avgSpectralSpread (by omega) hA_comp * cPo k * Real.sqrt k))
    (hη_tau : η ≤ 1 / (24 * avgSpectralSpread (by omega) hA_comp * ((τ : ℝ) + 1)))
    (hη_pl : η ≤ 1 / (4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) *
      Real.cos α ^ 2 * ((τ : ℝ) + 1)))
    (hη_comp : AdmissibleEtaComp (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp)
      (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ ζ α η)
    (traj : GrassiaTrajectory d k n A_comp η τ)
    (hinit : Matrix.grassmannGeodesicDist (traj.W 0) W_star ≤ ζ)
    (hε_pos : 0 < ε) :
    let hA := isHermitian_avgMatrix hA_comp
    let δ := eigengap k hk1 hkd hA
    let C₀ := α ^ 2 * (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA) /
      (δ * Real.sin α ^ 2)
    ∀ t : ℕ, 0 < C₀ →
      (1 / (δ * Real.cos α ^ 2 * η)) * Real.log (C₀ / ε) ≤ (t : ℝ) →
      Matrix.grassmannGeodesicDistSq (traj.W t) W_star ≤ ε := by
  intro hA δ C₀ t hC₀_pos ht_ge
  have hα_pos : 0 < α := lt_of_le_of_lt hζ_nn hζ_lt
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_pos, Real.pi_pos], hα_lt⟩
  let q := δ * Real.cos α ^ 2 * η
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hconv := broad_basin_linear_convergence hk1 hkd hA_comp hδ hW_star hmin
    hζ_nn hζ_lt hα_lt hη_pos hη_zero hη_cpo hη_tau hη_pl hη_comp traj hinit t
  have h4r_pos : 0 < 4 * (δ * Real.cos α ^ 2) * ((τ : ℝ) + 1) := by positivity
  have hq_le1 : q ≤ 1 := by
    have h4eq : 4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) * Real.cos α ^ 2 *
        ((τ : ℝ) + 1) = 4 * (δ * Real.cos α ^ 2) * ((τ : ℝ) + 1) := by dsimp only [δ, hA]; ring
    have hη_pl' : η ≤ 1 / (4 * (δ * Real.cos α ^ 2) * ((τ : ℝ) + 1)) := by rwa [h4eq] at hη_pl
    have h := (le_div_iff₀ h4r_pos).mp hη_pl'
    have h1 : 1 ≤ 4 * ((τ : ℝ) + 1) := by have : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ; linarith
    have h2 : q ≤ q * (4 * ((τ : ℝ) + 1)) := le_mul_of_one_le_right hq_pos.le h1
    dsimp only [q] at h2 ⊢; linarith
  have hexp_le : (1 - q) ^ t ≤ Real.exp (-q * (t : ℝ)) := by
    calc
      (1 - q) ^ t ≤ Real.exp (-q) ^ t :=
            pow_le_pow_left₀ (sub_nonneg.mpr hq_le1) (by linarith [Real.add_one_le_exp (-q)]) t
      _ = Real.exp (-q * (t : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hqt_ge : Real.log (C₀ / ε) ≤ q * (t : ℝ) := by
    have h := mul_le_mul_of_nonneg_left ht_ge hq_pos.le
    have hq_ne : q ≠ 0 := hq_pos.ne'
    calc
      Real.log (C₀ / ε) = q * ((1 / q) * Real.log (C₀ / ε)) := by field_simp [hq_ne]
      _ ≤ q * (t : ℝ) := h
  have hexp_bound : Real.exp (-q * (t : ℝ)) ≤ ε / C₀ := by
    calc
      Real.exp (-q * (t : ℝ)) ≤ Real.exp (-Real.log (C₀ / ε)) :=
            Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (C₀ / ε)))⁻¹ := Real.exp_neg _
      _ = (C₀ / ε)⁻¹ := by rw [Real.exp_log (div_pos hC₀_pos hε_pos)]
      _ = ε / C₀ := inv_div C₀ ε
  calc
    Matrix.grassmannGeodesicDistSq (traj.W t) W_star
        ≤ (1 - q) ^ t * C₀ := hconv
    _ ≤ Real.exp (-q * (t : ℝ)) * C₀ := mul_le_mul_of_nonneg_right hexp_le hC₀_pos.le
    _ ≤ (ε / C₀) * C₀ := mul_le_mul_of_nonneg_right hexp_bound hC₀_pos.le
    _ = ε := div_mul_cancel₀ ε hC₀_pos.ne'

/-- **Largest-stepsize asymptotic scaling for Corollary `\label{cor:broad-complexity}`**:
when `η` is chosen equal to the largest admissible stepsize in Theorem `\label{thm}` (for positive
initial radius `0 < ζ < α < π / 2`), the complexity prefactor `1 / (δ cos^2(α) η)` is bounded by
`M_0 / δ` when `τ = 0` (`𝒪(δ⁻¹)`) and `M_1 τ / δ^(3/2)` when `τ ≥ 1` (assuming `δ ≤ ν`, noting
`δ ≤ ν` always holds by `eigengap_le_spectralSpread`), where `M_0, M_1` depend only on
`(ζ, α, k, ν, ν_avg)`. -/
theorem broad_basin_largest_stepsize_scaling {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {ζ α : ℝ} (hζ_pos : 0 < ζ) (hζ_lt : ζ < α) (hα_lt : α < Real.pi / 2) :
    let hA := isHermitian_avgMatrix hA_comp
    let δ := eigengap k hk1 hkd hA
    let ν := spectralSpread (by omega) hA
    let ν_avg := avgSpectralSpread (by omega) hA_comp
    let η_max := min (etaZero ν ν_avg k) (min (1 / (4 * ν_avg * cPo k * Real.sqrt k))
      (min (1 / (24 * ν_avg * ((τ : ℝ) + 1)))
        (min (1 / (4 * δ * Real.cos α ^ 2 * ((τ : ℝ) + 1)))
          (etaCompPos ν ν_avg δ k τ ζ α))))
    0 < η_max ∧
      (τ = 0 →
        1 / (δ * Real.cos α ^ 2 * η_max) ≤
          max (max (2 * ν_avg) (8 * ν * (cPo k * Real.sqrt k + 4)))
            (max (4 * ν_avg * cPo k * Real.sqrt k)
              (max (24 * ν_avg) (max (4 * ν * Real.cos α ^ 2)
                (4 * basinB k α / basinR ν ζ α)))) /
            (Real.cos α ^ 2 * δ)) ∧
      (0 < τ →
        1 / (δ * Real.cos α ^ 2 * η_max) ≤
          max (max (2 * ν_avg * Real.sqrt ν)
              (8 * ν * Real.sqrt ν * (cPo k * Real.sqrt k + 4)))
            (max (4 * ν_avg * cPo k * Real.sqrt k * Real.sqrt ν)
              (max (48 * ν_avg * Real.sqrt ν)
                (max (8 * ν * Real.sqrt ν * Real.cos α ^ 2)
                  (max (4 * basinB k α * Real.sqrt ν / basinR ν ζ α)
                    (ν_avg * Real.sqrt ((4 * (9 * Real.pi ^ 2 * Real.tan α / α) +
                      576 * ν * basinR ν ζ α) / basinR ν ζ α)))))) *
            ((τ : ℝ) / (Real.cos α ^ 2 * (δ * Real.sqrt δ)))) := by
  intro hA δ ν ν_avg η_max
  have hd : 0 < d := by omega
  have hα_pos : 0 < α := hζ_pos.trans hζ_lt
  have hδ_le_ν : δ ≤ ν := eigengap_le_spectralSpread k hk1 hkd hA
  have hν_pos : 0 < ν := lt_of_lt_of_le hδ hδ_le_ν
  have hν_avg_pos : 0 < ν_avg := avgSpectralSpread_pos_of_eigengap_pos hk1 hkd hA_comp hδ
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_pos, Real.pi_pos], hα_lt⟩
  have hcpo_pos : 0 < cPo k := (two_le_cPo k).trans_lt' zero_lt_two
  have hsqrtk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hB_pos : 0 < basinB k α := by rw [basinB_def]; positivity
  have hR_pos : 0 < basinR ν ζ α := by
    rw [basinR_def]
    have hsq : ζ ^ 2 < α ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hζ_pos, abs_of_pos hα_pos]; exact hζ_lt)
    exact div_pos (sub_pos.mpr hsq) (mul_pos hν_pos (sq_pos_of_pos hζ_pos))
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have hA_pos : 0 < basinA δ α := by rw [basinA_def]; have := Real.pi_pos; positivity
  have hη0_pos : 0 < etaZero ν ν_avg k := by rw [etaZero_def]; positivity
  have hη_comp_pos : 0 < etaCompPos ν ν_avg δ k τ ζ α := by
    rw [etaCompPos_def]; split_ifs with hτ
    · positivity
    · have : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hτ)
      positivity
  have hη_max_pos : 0 < η_max := by dsimp only [η_max]; positivity
  refine ⟨hη_max_pos, fun hτ0 ↦ ?_, fun hτ_pos ↦ ?_⟩
  · subst hτ0
    let M0 := max (max (2 * ν_avg) (8 * ν * (cPo k * Real.sqrt k + 4)))
      (max (4 * ν_avg * cPo k * Real.sqrt k)
        (max (24 * ν_avg) (max (4 * ν * Real.cos α ^ 2)
          (4 * basinB k α / basinR ν ζ α))))
    have hM0_pos : 0 < M0 := lt_of_lt_of_le (by positivity) (le_max_of_le_left (le_max_left _ _))
    have hinv_le : 1 / M0 ≤ η_max := by
      have hdiv_mono : ∀ x y : ℝ, 0 < x → x ≤ y → 1 / y ≤ 1 / x := fun x y hx hxy ↦
        one_div_le_one_div_of_le hx hxy
      have hm1 : 2 * ν_avg ≤ M0 := le_max_of_le_left (le_max_left _ _)
      have hm2 : 8 * ν * (cPo k * Real.sqrt k + 4) ≤ M0 :=
        le_max_of_le_left (le_max_right _ _)
      have hm3 : 4 * ν_avg * cPo k * Real.sqrt k ≤ M0 :=
        le_max_of_le_right (le_max_left _ _)
      have hm4 : 24 * ν_avg ≤ M0 :=
        le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      have hm5 : 4 * δ * Real.cos α ^ 2 ≤ M0 := by
        have hδM : 4 * δ * Real.cos α ^ 2 ≤ 4 * ν * Real.cos α ^ 2 := by
          gcongr
        exact hδM.trans
          (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      have hm6 : 4 * basinB k α / basinR ν ζ α ≤ M0 :=
        le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
      dsimp only [η_max]
      rw [etaZero_def, etaCompPos_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [CharP.cast_eq_zero, zero_add, mul_one]
      refine le_min (le_min (hdiv_mono _ _ (by positivity) hm1)
          (hdiv_mono _ _ (by positivity) hm2))
        (le_min (hdiv_mono _ _ (by positivity) hm3)
          (le_min (hdiv_mono _ _ (by positivity) hm4)
            (le_min (hdiv_mono _ _ (by positivity) hm5) ?_)))
      rw [div_le_div_iff₀ hM0_pos (by positivity)]
      have hdiv := (div_le_iff₀ hR_pos).mp hm6
      calc
        1 * (4 * basinB k α) = 4 * basinB k α := one_mul _
        _ ≤ M0 * basinR ν ζ α := hdiv
        _ = basinR ν ζ α * M0 := mul_comm _ _
    have h1_le_M0 : 1 / η_max ≤ M0 := by
      have h := one_div_le_one_div_of_le (by positivity) hinv_le
      simpa only [one_div_one_div] using h
    calc
      1 / (δ * Real.cos α ^ 2 * η_max)
          = (1 / η_max) / (Real.cos α ^ 2 * δ) := by ring
      _ ≤ M0 / (Real.cos α ^ 2 * δ) :=
            div_le_div_of_nonneg_right h1_le_M0 (by positivity)
  · have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ_pos
    have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
    have hτ1_le : (τ : ℝ) + 1 ≤ 2 * (τ : ℝ) := by linarith
    have hsqrtδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hsqrt_le : Real.sqrt δ ≤ Real.sqrt ν := Real.sqrt_le_sqrt hδ_le_ν
    let M1 := max (max (2 * ν_avg * Real.sqrt ν)
        (8 * ν * Real.sqrt ν * (cPo k * Real.sqrt k + 4)))
      (max (4 * ν_avg * cPo k * Real.sqrt k * Real.sqrt ν)
        (max (48 * ν_avg * Real.sqrt ν)
          (max (8 * ν * Real.sqrt ν * Real.cos α ^ 2)
            (max (4 * basinB k α * Real.sqrt ν / basinR ν ζ α)
              (ν_avg * Real.sqrt ((4 * (9 * Real.pi ^ 2 * Real.tan α / α) +
                576 * ν * basinR ν ζ α) / basinR ν ζ α))))))
    have hM1_pos : 0 < M1 :=
      lt_of_lt_of_le (by positivity) (le_max_of_le_left (le_max_left _ _))
    have hinv_le : Real.sqrt δ / (M1 * (τ : ℝ)) ≤ η_max := by
      have hm1 : 2 * ν_avg * Real.sqrt δ ≤ M1 * (τ : ℝ) := by
        calc
          2 * ν_avg * Real.sqrt δ ≤ 2 * ν_avg * Real.sqrt ν := by gcongr
          _ ≤ M1 := le_max_of_le_left (le_max_left _ _)
          _ ≤ M1 * (τ : ℝ) := le_mul_of_one_le_right hM1_pos.le h1_le_τ
      have hm2 : 8 * ν * (cPo k * Real.sqrt k + 4) * Real.sqrt δ ≤ M1 * (τ : ℝ) := by
        calc
          8 * ν * (cPo k * Real.sqrt k + 4) * Real.sqrt δ
              ≤ 8 * ν * Real.sqrt ν * (cPo k * Real.sqrt k + 4) := by
                have : Real.sqrt δ ≤ Real.sqrt ν := hsqrt_le
                nlinarith [show 0 ≤ 8 * ν * (cPo k * Real.sqrt k + 4) by positivity]
          _ ≤ M1 := le_max_of_le_left (le_max_right _ _)
          _ ≤ M1 * (τ : ℝ) := le_mul_of_one_le_right hM1_pos.le h1_le_τ
      have hm3 : 4 * ν_avg * cPo k * Real.sqrt k * Real.sqrt δ ≤ M1 * (τ : ℝ) := by
        calc
          4 * ν_avg * cPo k * Real.sqrt k * Real.sqrt δ
              ≤ 4 * ν_avg * cPo k * Real.sqrt k * Real.sqrt ν := by gcongr
          _ ≤ M1 := le_max_of_le_right (le_max_left _ _)
          _ ≤ M1 * (τ : ℝ) := le_mul_of_one_le_right hM1_pos.le h1_le_τ
      have hm4 : 24 * ν_avg * ((τ : ℝ) + 1) * Real.sqrt δ ≤ M1 * (τ : ℝ) := by
        calc
          24 * ν_avg * ((τ : ℝ) + 1) * Real.sqrt δ
              ≤ 24 * ν_avg * (2 * (τ : ℝ)) * Real.sqrt ν := by gcongr
          _ = (48 * ν_avg * Real.sqrt ν) * (τ : ℝ) := by ring
          _ ≤ M1 * (τ : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hτ_real_pos.le
      have hm5 : 4 * δ * Real.cos α ^ 2 * ((τ : ℝ) + 1) * Real.sqrt δ ≤ M1 * (τ : ℝ) := by
        calc
          4 * δ * Real.cos α ^ 2 * ((τ : ℝ) + 1) * Real.sqrt δ
              ≤ 4 * ν * Real.cos α ^ 2 * (2 * (τ : ℝ)) * Real.sqrt ν := by gcongr
          _ = (8 * ν * Real.sqrt ν * Real.cos α ^ 2) * (τ : ℝ) := by ring
          _ ≤ M1 * (τ : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
                  hτ_real_pos.le
      have hm6 : (4 * basinB k α / basinR ν ζ α) * Real.sqrt δ ≤ M1 * (τ : ℝ) := by
        calc
          (4 * basinB k α / basinR ν ζ α) * Real.sqrt δ
              ≤ 4 * basinB k α * Real.sqrt ν / basinR ν ζ α := by
                rw [div_mul_eq_mul_div]; gcongr
          _ ≤ M1 :=
                le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
                  (le_max_of_le_right (le_max_left _ _))))
          _ ≤ M1 * (τ : ℝ) := le_mul_of_one_le_right hM1_pos.le h1_le_τ
      have hm7 :
          ν_avg * (τ : ℝ) *
              Real.sqrt ((4 * basinA δ α + 576 * basinR ν ζ α) * δ / basinR ν ζ α) ≤
            M1 * (τ : ℝ) := by
        have hid : (4 * basinA δ α + 576 * basinR ν ζ α) * δ =
            4 * (9 * Real.pi ^ 2 * Real.tan α / α) + 576 * δ * basinR ν ζ α := by
          rw [basinA_def]
          calc
            (4 * (9 * Real.pi ^ 2 * Real.tan α / (δ * α)) + 576 * basinR ν ζ α) * δ
                = 4 * (9 * Real.pi ^ 2 * Real.tan α / α) * (δ / δ) +
                    576 * δ * basinR ν ζ α := by ring
            _ = 4 * (9 * Real.pi ^ 2 * Real.tan α / α) + 576 * δ * basinR ν ζ α := by
                  rw [div_self hδ.ne', mul_one]
        have hrad_le :
            (4 * basinA δ α + 576 * basinR ν ζ α) * δ / basinR ν ζ α ≤
              (4 * (9 * Real.pi ^ 2 * Real.tan α / α) + 576 * ν * basinR ν ζ α) /
                basinR ν ζ α := by
          rw [hid]; gcongr
        calc
          ν_avg * (τ : ℝ) *
              Real.sqrt ((4 * basinA δ α + 576 * basinR ν ζ α) * δ / basinR ν ζ α)
              ≤ ν_avg * (τ : ℝ) *
                  Real.sqrt ((4 * (9 * Real.pi ^ 2 * Real.tan α / α) +
                    576 * ν * basinR ν ζ α) / basinR ν ζ α) := by gcongr
          _ = (ν_avg * Real.sqrt ((4 * (9 * Real.pi ^ 2 * Real.tan α / α) +
                  576 * ν * basinR ν ζ α) / basinR ν ζ α)) * (τ : ℝ) := by ring
          _ ≤ M1 * (τ : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
                    (le_max_of_le_right (le_max_right _ _))))) hτ_real_pos.le
      have hdiv_bnd : ∀ d_val : ℝ, 0 < d_val → d_val * Real.sqrt δ ≤ M1 * (τ : ℝ) →
          Real.sqrt δ / (M1 * (τ : ℝ)) ≤ 1 / d_val := fun d_val hd_pos hle ↦ by
        rw [div_le_div_iff₀ (by positivity) hd_pos]; linarith
      dsimp only [η_max]
      rw [etaZero_def, etaCompPos_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hτ_pos.ne')]
      refine le_min (le_min (hdiv_bnd _ (by positivity) hm1)
          (hdiv_bnd _ (by positivity) hm2))
        (le_min (hdiv_bnd _ (by positivity) hm3)
          (le_min (hdiv_bnd _ (by positivity) hm4)
            (le_min (hdiv_bnd _ (by positivity) hm5) (le_min ?_ ?_))))
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h := (div_le_iff₀ hR_pos).mp
          ((div_mul_eq_mul_div (4 * basinB k α) (basinR ν ζ α) (Real.sqrt δ)) ▸ hm6)
        linarith
      · have hmul_sqrt :
            Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)) *
              Real.sqrt ((4 * basinA δ α + 576 * basinR ν ζ α) * δ / basinR ν ζ α) =
              Real.sqrt δ := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          have hne : 4 * basinA δ α + 576 * basinR ν ζ α ≠ 0 := by positivity
          field_simp [hne, hR_pos.ne']
        have h1 : Real.sqrt δ * (ν_avg * (τ : ℝ)) ≤
            Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)) *
              (M1 * (τ : ℝ)) := by
          have hprod := mul_le_mul_of_nonneg_right hm7
            (Real.sqrt_nonneg (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)))
          calc
            Real.sqrt δ * (ν_avg * (τ : ℝ))
                = ν_avg * (τ : ℝ) * Real.sqrt δ := by ring
            _ = ν_avg * (τ : ℝ) *
                  (Real.sqrt ((4 * basinA δ α + 576 * basinR ν ζ α) * δ / basinR ν ζ α) *
                    Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α))) := by
                  rw [mul_comm (Real.sqrt ((4 * basinA δ α + 576 * basinR ν ζ α) * δ /
                    basinR ν ζ α)), hmul_sqrt]
            _ = (ν_avg * (τ : ℝ) *
                    Real.sqrt ((4 * basinA δ α + 576 * basinR ν ζ α) * δ / basinR ν ζ α)) *
                    Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)) := by ring
            _ ≤ (M1 * (τ : ℝ)) *
                  Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)) := hprod
            _ = Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)) *
                  (M1 * (τ : ℝ)) := by ring
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        exact h1
    have h1_le : 1 / η_max ≤ (M1 * (τ : ℝ)) / Real.sqrt δ := by
      rw [div_le_div_iff₀ hη_max_pos hsqrtδ_pos]
      have h := (div_le_iff₀ (by positivity : 0 < M1 * (τ : ℝ))).mp hinv_le
      linarith
    calc
      1 / (δ * Real.cos α ^ 2 * η_max)
          = (1 / η_max) / (Real.cos α ^ 2 * δ) := by ring
      _ ≤ ((M1 * (τ : ℝ)) / Real.sqrt δ) / (Real.cos α ^ 2 * δ) :=
            div_le_div_of_nonneg_right h1_le (by positivity)
      _ = M1 * ((τ : ℝ) / (Real.cos α ^ 2 * (δ * Real.sqrt δ))) := by ring

/-- **End-to-end broad-basin iteration complexity under the largest admissible stepsize**: for
`0 < ζ < α < π / 2` and `η = η_max`, using `C_0 ≤
(ν ζ^2 α^2 / sin^2 α) / δ`, `dist_Gr^2(W^t, W*) ≤ ε` holds for every `t` obeying
`t ≥ (M_0 / (cos^2 α · δ)) log((ν ζ^2 α^2 / sin^2 α) / (δ ε))` (`τ = 0`) or
`t ≥ (M_1 τ / (cos^2 α · δ^(3/2))) log((ν ζ^2 α^2 / sin^2 α) / (δ ε))` (`τ ≥ 1`),
yielding explicit `𝒪(δ⁻¹ log(1 / (δ ε)))` and `𝒪(τ δ^{-3/2} log(1 / (δ ε)))` guarantees with
constants depending only on `(ζ, α, k, ν, ν_avg)`. -/
theorem broad_basin_largest_stepsize_complexity {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    {ζ α ε : ℝ} (hζ_pos : 0 < ζ) (hζ_lt : ζ < α) (hα_lt : α < Real.pi / 2)
    (hε_pos : 0 < ε)
    (traj : GrassiaTrajectory d k n A_comp
      (min (etaZero (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
          (avgSpectralSpread (by omega) hA_comp) k)
        (min (1 / (4 * avgSpectralSpread (by omega) hA_comp * cPo k * Real.sqrt k))
          (min (1 / (24 * avgSpectralSpread (by omega) hA_comp * ((τ : ℝ) + 1)))
            (min (1 / (4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) *
                Real.cos α ^ 2 * ((τ : ℝ) + 1)))
              (etaCompPos (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
                (avgSpectralSpread (by omega) hA_comp)
                (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ ζ α))))) τ)
    (hinit : Matrix.grassmannGeodesicDist (traj.W 0) W_star ≤ ζ) :
    let hA := isHermitian_avgMatrix hA_comp
    let δ := eigengap k hk1 hkd hA
    let ν := spectralSpread (by omega) hA
    let ν_avg := avgSpectralSpread (by omega) hA_comp
    let M₀ := max (max (2 * ν_avg) (8 * ν * (cPo k * Real.sqrt k + 4)))
      (max (4 * ν_avg * cPo k * Real.sqrt k)
        (max (24 * ν_avg) (max (4 * ν * Real.cos α ^ 2) (4 * basinB k α / basinR ν ζ α))))
    let M₁ := max (max (2 * ν_avg * Real.sqrt ν)
        (8 * ν * Real.sqrt ν * (cPo k * Real.sqrt k + 4)))
      (max (4 * ν_avg * cPo k * Real.sqrt k * Real.sqrt ν)
        (max (48 * ν_avg * Real.sqrt ν)
          (max (8 * ν * Real.sqrt ν * Real.cos α ^ 2)
            (max (4 * basinB k α * Real.sqrt ν / basinR ν ζ α)
              (ν_avg * Real.sqrt ((4 * (9 * Real.pi ^ 2 * Real.tan α / α) +
                576 * ν * basinR ν ζ α) / basinR ν ζ α))))))
    let K_init := ν * ζ ^ 2 * α ^ 2 / Real.sin α ^ 2
    ∀ t : ℕ,
      (τ = 0 → (M₀ / (Real.cos α ^ 2 * δ)) * Real.log (K_init / (δ * ε)) ≤ (t : ℝ)) →
      (0 < τ → (M₁ * ((τ : ℝ) / (Real.cos α ^ 2 * (δ * Real.sqrt δ)))) *
        Real.log (K_init / (δ * ε)) ≤ (t : ℝ)) →
      Matrix.grassmannGeodesicDistSq (traj.W t) W_star ≤ ε := by
  intro hA δ ν ν_avg M₀ M₁ K_init t ht0 ht_pos
  have hd : 0 < d := by omega
  let η_max := min (etaZero ν ν_avg k) (min (1 / (4 * ν_avg * cPo k * Real.sqrt k))
    (min (1 / (24 * ν_avg * ((τ : ℝ) + 1)))
      (min (1 / (4 * δ * Real.cos α ^ 2 * ((τ : ℝ) + 1)))
        (etaCompPos ν ν_avg δ k τ ζ α))))
  obtain ⟨hη_pos, hscale0, hscale_pos⟩ :=
    broad_basin_largest_stepsize_scaling hk1 hkd hA_comp hδ hζ_pos hζ_lt hα_lt
  have hη_zero : η_max ≤ etaZero ν ν_avg k := min_le_left _ _
  have hη_cpo : η_max ≤ 1 / (4 * ν_avg * cPo k * Real.sqrt k) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hη_tau : η_max ≤ 1 / (24 * ν_avg * ((τ : ℝ) + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_pl : η_max ≤ 1 / (4 * δ * Real.cos α ^ 2 * ((τ : ℝ) + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hη_comp : AdmissibleEtaComp ν ν_avg δ k τ ζ α η_max :=
    Or.inr ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  have hη_half : η_max ≤ 1 / (2 * ν_avg) :=
    hη_zero.trans (by rw [etaZero_def]; exact min_le_left _ _)
  obtain ⟨_, hη_lt⟩ := eta_half_lt_inv hη_pos hη_half
  have hα_pos : 0 < α := hζ_pos.trans hζ_lt
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_mem_Ioo ⟨hα_pos, by linarith [hα_lt, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_pos, Real.pi_pos], hα_lt⟩
  let C₀ := α ^ 2 * (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA) /
    (δ * Real.sin α ^ 2)
  have hW0 := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt 0
  have hgap0_nn : 0 ≤ totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA :=
    totalObj_sub_optObjValue_nonneg hk1 hkd hA hW0
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  by_cases hC₀_le : C₀ ≤ ε
  · have hconv := broad_basin_linear_convergence hk1 hkd hA_comp hδ hW_star hmin
      hζ_pos.le hζ_lt hα_lt hη_pos hη_zero hη_cpo hη_tau hη_pl hη_comp traj hinit t
    have h4r_pos : 0 < 4 * (δ * Real.cos α ^ 2) * ((τ : ℝ) + 1) := by positivity
    have hq_pos : 0 < δ * Real.cos α ^ 2 * η_max := by positivity
    have hq_le1 : δ * Real.cos α ^ 2 * η_max ≤ 1 := by
      have hη_pl' : η_max ≤ 1 / (4 * (δ * Real.cos α ^ 2) * ((τ : ℝ) + 1)) := by
        convert hη_pl using 2; ring
      have h := (le_div_iff₀ h4r_pos).mp hη_pl'
      have h1 : 1 ≤ 4 * ((τ : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ; linarith
      have h2 := le_mul_of_one_le_right hq_pos.le h1
      linarith
    have hpow_le : (1 - δ * Real.cos α ^ 2 * η_max) ^ t ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    calc
      Matrix.grassmannGeodesicDistSq (traj.W t) W_star
          ≤ (1 - δ * Real.cos α ^ 2 * η_max) ^ t * C₀ := hconv
      _ ≤ 1 * C₀ := mul_le_mul_of_nonneg_right hpow_le hC₀_nn
      _ = C₀ := one_mul _
      _ ≤ ε := hC₀_le
  · have hε_lt_C₀ : ε < C₀ := lt_of_not_ge hC₀_le
    have hC₀_pos : 0 < C₀ := hε_pos.trans hε_lt_C₀
    obtain ⟨_, hgap0_hi⟩ :=
      totalObj_sub_optObjValue_geodesic_bounds_of_isMin hk1 hkd hA hδ hW_star hmin hW0
    have hdist0_sq : Matrix.grassmannGeodesicDistSq (traj.W 0) W_star ≤ ζ ^ 2 := by
      rw [← Matrix.sq_grassmannGeodesicDist]
      exact pow_le_pow_left₀ (Matrix.grassmannGeodesicDist_nonneg _ _) hinit 2
    have hν_nn : 0 ≤ ν := spectralSpread_nonneg hd hA
    have hgap0_le : totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA ≤ ν * ζ ^ 2 :=
      hgap0_hi.trans (mul_le_mul_of_nonneg_left hdist0_sq hν_nn)
    have hC₀_le_K : C₀ ≤ K_init / δ := by
      dsimp only [C₀, K_init]
      calc
        α ^ 2 * (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA) /
            (δ * Real.sin α ^ 2)
            ≤ α ^ 2 * (ν * ζ ^ 2) / (δ * Real.sin α ^ 2) := by gcongr
        _ = (ν * ζ ^ 2 * α ^ 2 / Real.sin α ^ 2) / δ := by ring
    have hratio_le : C₀ / ε ≤ K_init / (δ * ε) := by
      calc
        C₀ / ε ≤ (K_init / δ) / ε := div_le_div_of_nonneg_right hC₀_le_K hε_pos.le
        _ = K_init / (δ * ε) := by ring
    have hlog_pos : 0 < Real.log (C₀ / ε) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt_C₀)
    have hlog_le : Real.log (C₀ / ε) ≤ Real.log (K_init / (δ * ε)) :=
      Real.log_le_log (div_pos hC₀_pos hε_pos) hratio_le
    have ht_need : (1 / (δ * Real.cos α ^ 2 * η_max)) * Real.log (C₀ / ε) ≤ (t : ℝ) := by
      rcases Nat.eq_zero_or_pos τ with rfl | hτ_pos
      · have hs := hscale0 rfl
        have h1 : (1 / (δ * Real.cos α ^ 2 * η_max)) * Real.log (C₀ / ε) ≤
            (M₀ / (Real.cos α ^ 2 * δ)) * Real.log (K_init / (δ * ε)) :=
          mul_le_mul hs hlog_le hlog_pos.le (by positivity)
        exact h1.trans (ht0 rfl)
      · have hs := hscale_pos hτ_pos
        have h1 : (1 / (δ * Real.cos α ^ 2 * η_max)) * Real.log (C₀ / ε) ≤
            (M₁ * ((τ : ℝ) / (Real.cos α ^ 2 * (δ * Real.sqrt δ)))) *
              Real.log (K_init / (δ * ε)) :=
          mul_le_mul hs hlog_le hlog_pos.le (by positivity)
        exact h1.trans (ht_pos hτ_pos)
    exact broad_basin_iteration_complexity hk1 hkd hA_comp hδ hW_star hmin hζ_pos.le hζ_lt
      hα_lt hη_pos hη_zero hη_cpo hη_tau hη_pl hη_comp traj hinit hε_pos t hC₀_pos ht_need

end BroadBasinComplexity

end

end Papers.arxiv_2608_04406
