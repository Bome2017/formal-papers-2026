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
# Sharper Local Linear Convergence and Complexity of GRASSIA

Formalization of Section 3.4 and Appendix D.2 of
`grassia-arxiv.tex` (`arXiv:2608.04406`).

## Main declarations

* `sharper_local_linear_convergence`: Theorem `\label{thm:strong-init}` establishing invariance
  in `𝒱_{π/3}` and sharper linear
  convergence under `F(W^0) - F* ≤ 4 δ / 9` and `η ≤ η_loc`.
* `asymptotic_iteration_complexity`: Corollary `\label{cor:local-complexity}` giving the
  explicit `t ≥ (4 / (δ η_loc)) log(C_loc / ε)` local convergence threshold.
* `local_largest_stepsize_scaling`, `local_largest_stepsize_complexity`: scaling bound
  `4 / (δ η_loc) ≤ M_loc (τ + 1) / δ` with `(k, ν, ν_avg)`-only constant and `C_loc ≤ π^2 / 9`,
  yielding `𝒪((τ + 1) δ⁻¹ log(1/ε))`.

## Source correspondence

Corresponds to `grassia-arxiv.tex`, Section 3.4 and Appendix D.2.

## Formalization Notes

None.
-/

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

public section

/-! ### 3. Sharper Local Linear Convergence
(`thm:strong-init`, `cor:local-complexity`) -/

section SharperLocalConvergence

private lemma mem_angularNeighborhood_pi_div_three_of_obj_gap {d k n : ℕ}
    (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd hA)
    {W_star W : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) hA)
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hgap : totalObj A_comp W - optObjValue k (le_of_lt hkd) hA ≤
      4 * eigengap k hk1 hkd hA / 9) :
    W ∈ angularNeighborhood W_star (Real.pi / 3) := by
  let δ := eigengap k hk1 hkd hA
  obtain ⟨hgap_lo, _⟩ :=
    totalObj_sub_optObjValue_geodesic_bounds_of_isMin hk1 hkd hA hδ hW_star hmin hW
  have hdist_sq : Matrix.grassmannGeodesicDistSq W W_star ≤ (Real.pi / 3) ^ 2 := by
    have h1 : (4 * δ / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq W W_star ≤ 4 * δ / 9 :=
      hgap_lo.trans hgap
    have hmul := mul_le_mul_of_nonneg_left h1
      (by have := Real.pi_pos; positivity : 0 ≤ Real.pi ^ 2 / (4 * δ))
    have hne : 4 * δ * Real.pi ^ 2 ≠ 0 := by positivity
    have hleft :
        (Real.pi ^ 2 / (4 * δ)) *
          ((4 * δ / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq W W_star) =
        Matrix.grassmannGeodesicDistSq W W_star := by
      calc
        (Real.pi ^ 2 / (4 * δ)) *
          ((4 * δ / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq W W_star)
            = ((4 * δ * Real.pi ^ 2) / (4 * δ * Real.pi ^ 2)) *
                Matrix.grassmannGeodesicDistSq W W_star := by ring
        _ = 1 * Matrix.grassmannGeodesicDistSq W W_star := by rw [div_self hne]
        _ = Matrix.grassmannGeodesicDistSq W W_star := one_mul _
    have hright : (Real.pi ^ 2 / (4 * δ)) * (4 * δ / 9) = (Real.pi / 3) ^ 2 := by
      calc
        (Real.pi ^ 2 / (4 * δ)) * (4 * δ / 9)
            = ((4 * δ) / (4 * δ)) * (Real.pi ^ 2 / 9) := by ring
        _ = 1 * (Real.pi ^ 2 / 9) := by rw [div_self (by positivity)]
        _ = (Real.pi / 3) ^ 2 := by ring
    linarith
  rw [mem_angularNeighborhood_iff]
  refine ⟨hW, ?_⟩
  let idx : Fin (Fintype.card (Fin k)) := ⟨k - 1, by rw [Fintype.card_fin]; omega⟩
  have hidx_val : (idx : ℕ) = k - 1 := rfl
  rw [← hidx_val]
  have hpa_nn : 0 ≤ Matrix.principalAngle W W_star idx := Matrix.principalAngle_nonneg _ _ _
  have hpa_sq : Matrix.principalAngle W W_star idx ^ 2 ≤ (Real.pi / 3) ^ 2 := by
    calc
      Matrix.principalAngle W W_star idx ^ 2
          ≤ ∑ j : Fin (Fintype.card (Fin k)), Matrix.principalAngle W W_star j ^ 2 :=
            Finset.single_le_sum
              (f := fun j : Fin (Fintype.card (Fin k)) ↦
                Matrix.principalAngle W W_star j.1 ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ idx)
      _ = Matrix.grassmannGeodesicDistSq W W_star :=
            (Matrix.grassmannGeodesicDistSq_def _ _).symm
      _ ≤ (Real.pi / 3) ^ 2 := hdist_sq
  have hpi_nn : 0 ≤ Real.pi / 3 := by have := Real.pi_pos; positivity
  exact (sq_le_sq₀ hpa_nn hpi_nn).mp hpa_sq

/-- **Sharper local linear convergence**:
under `δ > 0`, bounded staleness `τ`, stronger objective-gap initialization
`F(W^0) - F* ≤ 4 δ / 9`, and local stepsize `0 < η ≤ η_loc`, every iterate `W^t` stays in
`𝒱_{π/3}` and satisfies
`dist_Gr^2(W^t, W*) ≤ (1 - δ η / 4)^t (π^2 (F(W^0) - F*) / (4 δ))` for all `t ≥ 0`. -/
theorem sharper_local_linear_convergence {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_loc : η ≤ etaLoc (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp)
      (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ)
    (traj : GrassiaTrajectory d k n A_comp η τ)
    (hinit : totalObj A_comp (traj.W 0) -
      optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp) ≤
      4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) / 9) :
    let hA := isHermitian_avgMatrix hA_comp
    let δ := eigengap k hk1 hkd hA
    (∀ t : ℕ, traj.W t ∈ angularNeighborhood W_star (Real.pi / 3)) ∧
    (∀ t : ℕ,
      totalObj A_comp (traj.W t) - optObjValue k (le_of_lt hkd) hA ≤
        (1 - δ * η / 4) ^ t *
          (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA)) ∧
    (∀ t : ℕ,
      Matrix.grassmannGeodesicDistSq (traj.W t) W_star ≤
        (1 - δ * η / 4) ^ t *
          (Real.pi ^ 2 *
            (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA) / (4 * δ))) := by
  intro hA δ
  have hd : 0 < d := by omega
  let ν := spectralSpread hd hA
  let ν_avg := avgSpectralSpread hd hA_comp
  have hη_zero : η ≤ etaZero ν ν_avg k := hη_loc.trans (by rw [etaLoc_def]; exact min_le_left _ _)
  have hη_tau : η ≤ 1 / (24 * ν_avg * ((τ : ℝ) + 1)) :=
    hη_loc.trans (by rw [etaLoc_def]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hη_delta : η ≤ 1 / (δ * ((τ : ℝ) + 1)) :=
    hη_loc.trans (by rw [etaLoc_def]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hη_half : η ≤ 1 / (2 * ν_avg) :=
    hη_zero.trans (by rw [etaZero_def]; exact min_le_left _ _)
  obtain ⟨_, hη_lt⟩ := eta_half_lt_inv hη_pos hη_half
  have hη_r : η ≤ 1 / (4 * (δ / 4) * ((τ : ℝ) + 1)) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hη_delta
  obtain ⟨ha_pos, ha_lt, hcond⟩ :=
    recurrence_condition_of_stepsize τ (by positivity : 0 < δ / 4)
      (avgSpectralSpread_nonneg hd hA_comp) hη_pos hη_r hη_tau
  let Δ : ℕ → ℝ := fun t ↦ totalObj A_comp (traj.W t) - optObjValue k (le_of_lt hkd) hA
  have hΔ_nn : ∀ t : ℕ, 0 ≤ Δ t := fun t ↦
    totalObj_sub_optObjValue_nonneg hk1 hkd hA (traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt t)
  have hmem_of_gap : ∀ t : ℕ, Δ t ≤ 4 * δ / 9 →
      traj.W t ∈ angularNeighborhood W_star (Real.pi / 3) := fun t ht_gap ↦
    mem_angularNeighborhood_pi_div_three_of_obj_gap hk1 hkd hA hδ hW_star hmin
      (traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt t) ht_gap
  have hind : ∀ T : ℕ, ∀ t ≤ T,
      traj.W t ∈ angularNeighborhood W_star (Real.pi / 3) ∧ Δ t ≤ (1 - δ * η / 4) ^ t * Δ 0 := by
    intro T
    induction T with
    | zero =>
      intro t ht
      obtain rfl : t = 0 := Nat.le_zero.mp ht
      exact ⟨hmem_of_gap 0 hinit, by simp⟩
    | succ T ih =>
      intro t ht
      rcases Nat.of_le_succ ht with hle | rfl
      · exact ih t hle
      · let V' : ℕ → ℝ := fun s ↦ if s ≤ T + 1 then Δ s else 0
        let W' : ℕ → ℝ := fun s ↦ if s ≤ T then ‖traj.G s‖ ^ 2 else 0
        have ha_eq : 1 - (δ / 4) * η = 1 - δ * η / 4 := by ring
        have hrec' : ∀ s : ℕ,
            V' (s + 1) ≤ (1 - (δ / 4) * η) * V' s - (1 / 2 : ℝ) * η * W' s +
              (144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3) * ∑ u ∈ Finset.Icc (s - τ) s, W' u := by
          intro s
          by_cases hsT : s ≤ T
          · have hs1 : s + 1 ≤ T + 1 := Nat.succ_le_succ hsT
            have hs_le_T1 : s ≤ T + 1 := Nat.le_succ_of_le hsT
            simp only [V', W', hs1, hsT, ↓reduceIte]
            split_ifs
            have hsum_eq :
                ∑ u ∈ Finset.Icc (s - τ) s, (if u ≤ T then ‖traj.G u‖ ^ 2 else 0) =
                  ∑ u ∈ Finset.Icc (s - τ) s, ‖traj.G u‖ ^ 2 := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hu_le : u ≤ T := (Finset.mem_Icc.mp hu).2.trans hsT
              simp [hu_le]
            rw [hsum_eq]
            have hWs := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt s
            have hpl := angle_dependent_gradient_dominance_of_isMin hk1 hkd hA hδ hW_star hmin hWs
            have hcos_le :
                (1 / 2 : ℝ) ≤ Real.cos (Matrix.principalAngle (traj.W s) W_star (k - 1)) := by
              rw [← Real.cos_pi_div_three]
              exact Real.cos_le_cos_of_nonneg_of_le_pi (Matrix.principalAngle_nonneg _ _ _)
                (by linarith [Real.pi_pos]) (mem_angularNeighborhood_iff.mp (ih s hsT).1).2
            have hcos_sq :
                (1 / 4 : ℝ) ≤ Real.cos (Matrix.principalAngle (traj.W s) W_star (k - 1)) ^ 2 := by
              nlinarith
            have hgrad_lb : δ * Δ s ≤ ‖totalRiemGrad A_comp (traj.W s)‖ ^ 2 := by
              have h1 : (δ / 4) * Δ s ≤
                  δ * Real.cos (Matrix.principalAngle (traj.W s) W_star (k - 1)) ^ 2 * Δ s := by
                have h := mul_le_mul_of_nonneg_left hcos_sq hδ.le
                have h2 := mul_le_mul_of_nonneg_right h (hΔ_nn s)
                linarith
              dsimp only [Δ] at h1 ⊢
              linarith
            have hdesc := traj.one_step_descent hd hA_comp hη_pos hη_zero s
            have hIco_le_Icc :
                ∑ u ∈ Finset.Ico (s - τ) s, ‖traj.G u‖ ^ 2 ≤
                  ∑ u ∈ Finset.Icc (s - τ) s, ‖traj.G u‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
                (fun _ _ _ ↦ sq_nonneg _)
            have hdelay_le :
                (144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3) * ∑ u ∈ Finset.Ico (s - τ) s, ‖traj.G u‖ ^ 2 ≤
                  (144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3) *
                    ∑ u ∈ Finset.Icc (s - τ) s, ‖traj.G u‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hIco_le_Icc (by positivity)
            dsimp only [ν_avg] at hdelay_le ⊢
            dsimp only [Δ] at hdesc ⊢
            nlinarith
          · have hs1 : ¬ s + 1 ≤ T + 1 := by omega
            simp only [V', W', hs1, hsT, ↓reduceIte, mul_zero, sub_zero]
            have hV'nn : 0 ≤ if s ≤ T + 1 then Δ s else 0 := by
              split_ifs
              · exact hΔ_nn s
              · exact le_rfl
            have hW'nn : 0 ≤ ∑ u ∈ Finset.Icc (s - τ) s, (if u ≤ T then ‖traj.G u‖ ^ 2 else 0) := by
              refine Finset.sum_nonneg fun u _ ↦ ?_
              split_ifs
              · exact sq_nonneg _
              · exact le_rfl
            have h1 : 0 ≤ (1 - (δ / 4) * η) * (if s ≤ T + 1 then Δ s else 0) :=
              mul_nonneg ha_pos.le hV'nn
            have h2 : 0 ≤ (144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3) *
                ∑ u ∈ Finset.Icc (s - τ) s, (if u ≤ T then ‖traj.G u‖ ^ 2 else 0) :=
              mul_nonneg (by positivity) hW'nn
            linarith
        have hV'_nn : ∀ s : ℕ, 0 ≤ V' s := fun s ↦ by
          dsimp only [V']; split_ifs
          · exact hΔ_nn s
          · exact le_rfl
        have hW'_nn : ∀ s : ℕ, 0 ≤ W' s := fun s ↦ by
          dsimp only [W']; split_ifs
          · exact sq_nonneg _
          · exact le_rfl
        have hbound := delayed_sequence_recurrence hV'_nn hW'_nn ha_pos ha_lt
          (by positivity) (by positivity) τ hrec' hcond (T + 1)
        have hV'_T1 : V' (T + 1) = Δ (T + 1) := by simp [V']
        have hV'_0 : V' 0 = Δ 0 := by simp [V']
        rw [hV'_T1, hV'_0, ha_eq] at hbound
        have hΔ_T1 : Δ (T + 1) ≤ 4 * δ / 9 := by
          have hpow_le : (1 - δ * η / 4) ^ (T + 1) ≤ 1 :=
            pow_le_one₀ (by linarith) (by linarith)
          calc
            Δ (T + 1) ≤ (1 - δ * η / 4) ^ (T + 1) * Δ 0 := hbound
            _ ≤ 1 * Δ 0 := mul_le_mul_of_nonneg_right hpow_le (hΔ_nn 0)
            _ = Δ 0 := one_mul _
            _ ≤ 4 * δ / 9 := hinit
        exact ⟨hmem_of_gap (T + 1) hΔ_T1, hbound⟩
  refine ⟨fun t ↦ (hind t t le_rfl).1, fun t ↦ (hind t t le_rfl).2, fun t ↦ ?_⟩
  have hWt := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt t
  obtain ⟨hgap_lo, _⟩ :=
    totalObj_sub_optObjValue_geodesic_bounds_of_isMin hk1 hkd hA hδ hW_star hmin hWt
  have hobj_t := (hind t t le_rfl).2
  have hdist_le :
      Matrix.grassmannGeodesicDistSq (traj.W t) W_star ≤
        Real.pi ^ 2 * Δ t / (4 * δ) := by
    have hmul := mul_le_mul_of_nonneg_left hgap_lo
      (by have := Real.pi_pos; positivity : 0 ≤ Real.pi ^ 2 / (4 * δ))
    have hne : 4 * δ * Real.pi ^ 2 ≠ 0 := by positivity
    have hleft :
        (Real.pi ^ 2 / (4 * δ)) *
          ((4 * δ / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq (traj.W t) W_star) =
        Matrix.grassmannGeodesicDistSq (traj.W t) W_star := by
      calc
        (Real.pi ^ 2 / (4 * δ)) *
          ((4 * δ / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq (traj.W t) W_star)
            = ((4 * δ * Real.pi ^ 2) / (4 * δ * Real.pi ^ 2)) *
                Matrix.grassmannGeodesicDistSq (traj.W t) W_star := by ring
        _ = 1 * Matrix.grassmannGeodesicDistSq (traj.W t) W_star := by rw [div_self hne]
        _ = Matrix.grassmannGeodesicDistSq (traj.W t) W_star := one_mul _
    have hright : (Real.pi ^ 2 / (4 * δ)) * Δ t = Real.pi ^ 2 * Δ t / (4 * δ) := by ring
    linarith
  have hbase_nn : 0 ≤ (1 - δ * η / 4) ^ t := pow_nonneg (by linarith) t
  calc
    Matrix.grassmannGeodesicDistSq (traj.W t) W_star
        ≤ Real.pi ^ 2 * Δ t / (4 * δ) := hdist_le
    _ ≤ Real.pi ^ 2 * ((1 - δ * η / 4) ^ t * Δ 0) / (4 * δ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hobj_t (sq_nonneg Real.pi)) (by positivity)
    _ = (1 - δ * η / 4) ^ t * (Real.pi ^ 2 * Δ 0 / (4 * δ)) := by ring

/-- **Asymptotic local iteration complexity**:
under Theorem `\label{thm:strong-init}` with `η = η_loc`, any `t` with
`t ≥ (4 / (δ η_loc)) log(C_loc / ε)` achieves `dist_Gr^2(W^t, W*) ≤ ε`, where
`4 / (δ η_loc) = 𝒪((τ + 1) δ⁻¹)`. -/
theorem asymptotic_iteration_complexity {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    (hη_pos : 0 < etaLoc (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp)
      (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ)
    (traj : GrassiaTrajectory d k n A_comp
      (etaLoc (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
        (avgSpectralSpread (by omega) hA_comp)
        (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ) τ)
    (hinit : totalObj A_comp (traj.W 0) -
      optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp) ≤
      4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) / 9)
    {ε : ℝ} (hε_pos : 0 < ε) :
    let hA := isHermitian_avgMatrix hA_comp
    let δ := eigengap k hk1 hkd hA
    let η := etaLoc (spectralSpread (by omega) hA) (avgSpectralSpread (by omega) hA_comp) δ k τ
    let C_loc := Real.pi ^ 2 *
      (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA) / (4 * δ)
    ∀ t : ℕ, 0 < C_loc →
      (4 / (δ * η)) * Real.log (C_loc / ε) ≤ (t : ℝ) →
      Matrix.grassmannGeodesicDistSq (traj.W t) W_star ≤ ε := by
  intro hA δ η C_loc t hC_pos ht_ge
  let q := δ * η / 4
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hconv := (sharper_local_linear_convergence hk1 hkd hA_comp hδ hW_star hmin
    hη_pos le_rfl traj hinit).2.2 t
  have hη_delta : η ≤ 1 / (δ * ((τ : ℝ) + 1)) := by
    dsimp only [η]; rw [etaLoc_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hq_le1 : q ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < δ * ((τ : ℝ) + 1))).mp hη_delta
    dsimp only [q]; nlinarith [show (0 : ℝ) ≤ τ by positivity]
  have hexp_le : (1 - q) ^ t ≤ Real.exp (-q * (t : ℝ)) := by
    calc
      (1 - q) ^ t ≤ Real.exp (-q) ^ t :=
            pow_le_pow_left₀ (sub_nonneg.mpr hq_le1) (by linarith [Real.add_one_le_exp (-q)]) t
      _ = Real.exp (-q * (t : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hqt_ge : Real.log (C_loc / ε) ≤ q * (t : ℝ) := by
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hinv : 1 / q = 4 / (δ * η) := by dsimp only [q]; ring
    rw [← hinv] at ht_ge
    calc
      Real.log (C_loc / ε) = q * ((1 / q) * Real.log (C_loc / ε)) := by field_simp [hq_ne]
      _ ≤ q * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge hq_pos.le
  have hexp_bound : Real.exp (-q * (t : ℝ)) ≤ ε / C_loc := by
    calc
      Real.exp (-q * (t : ℝ)) ≤ Real.exp (-Real.log (C_loc / ε)) :=
            Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (C_loc / ε)))⁻¹ := Real.exp_neg _
      _ = (C_loc / ε)⁻¹ := by rw [Real.exp_log (div_pos hC_pos hε_pos)]
      _ = ε / C_loc := inv_div C_loc ε
  calc
    Matrix.grassmannGeodesicDistSq (traj.W t) W_star
        ≤ (1 - q) ^ t * C_loc := hconv
    _ ≤ Real.exp (-q * (t : ℝ)) * C_loc := mul_le_mul_of_nonneg_right hexp_le hC_pos.le
    _ ≤ (ε / C_loc) * C_loc := mul_le_mul_of_nonneg_right hexp_bound hC_pos.le
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- **Largest-stepsize asymptotic scaling for Corollary `\label{cor:local-complexity}`**:
when `η = η_loc`, `0 < η_loc` and the complexity prefactor `4 / (δ η_loc)` satisfies
`4 / (δ η_loc) ≤ M_loc (τ + 1) / δ`, where `M_loc` depends only on `(k, ν, ν_avg)`. -/
theorem local_largest_stepsize_scaling {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) :
    let hA := isHermitian_avgMatrix hA_comp
    let δ := eigengap k hk1 hkd hA
    let ν := spectralSpread (by omega) hA
    let ν_avg := avgSpectralSpread (by omega) hA_comp
    let η_loc := etaLoc ν ν_avg δ k τ
    let M_loc := 4 * max (max (2 * ν_avg) (8 * ν * (cPo k * Real.sqrt k + 4)))
      (max (24 * ν_avg) ν)
    0 < η_loc ∧ 4 / (δ * η_loc) ≤ M_loc * (((τ : ℝ) + 1) / δ) := by
  intro hA δ ν ν_avg η_loc M_loc
  have hd : 0 < d := by omega
  have hδ_le_ν : δ ≤ ν := eigengap_le_spectralSpread k hk1 hkd hA
  have hν_pos : 0 < ν := lt_of_lt_of_le hδ hδ_le_ν
  have hν_avg_pos : 0 < ν_avg := avgSpectralSpread_pos_of_eigengap_pos hk1 hkd hA_comp hδ
  have hcpo_pos : 0 < cPo k := (two_le_cPo k).trans_lt' zero_lt_two
  have hsqrtk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hη_loc_pos : 0 < η_loc := by
    dsimp only [η_loc]; rw [etaLoc_def, etaZero_def]; positivity
  let M₀ := max (max (2 * ν_avg) (8 * ν * (cPo k * Real.sqrt k + 4))) (max (24 * ν_avg) ν)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_of_le_left (le_max_left _ _))
  have h1_le_τ1 : (1 : ℝ) ≤ (τ : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg τ : (0 : ℝ) ≤ (τ : ℝ))]
  have hm1 : 2 * ν_avg ≤ M₀ * ((τ : ℝ) + 1) :=
    (le_max_of_le_left (le_max_left _ _)).trans (le_mul_of_one_le_right hM₀_pos.le h1_le_τ1)
  have hm2 : 8 * ν * (cPo k * Real.sqrt k + 4) ≤ M₀ * ((τ : ℝ) + 1) :=
    (le_max_of_le_left (le_max_right _ _)).trans (le_mul_of_one_le_right hM₀_pos.le h1_le_τ1)
  have hm3 : 24 * ν_avg * ((τ : ℝ) + 1) ≤ M₀ * ((τ : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (by positivity)
  have hm4 : δ * ((τ : ℝ) + 1) ≤ M₀ * ((τ : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (hδ_le_ν.trans (le_max_of_le_right (le_max_right _ _)))
      (by positivity)
  have hdiv_mono : ∀ x y : ℝ, 0 < x → x ≤ y → 1 / y ≤ 1 / x :=
    fun x y hx hxy ↦ one_div_le_one_div_of_le hx hxy
  have hinv_le : 1 / (M₀ * ((τ : ℝ) + 1)) ≤ η_loc := by
    dsimp only [η_loc]; rw [etaLoc_def, etaZero_def]
    exact le_min (le_min (hdiv_mono _ _ (by positivity) hm1) (hdiv_mono _ _ (by positivity) hm2))
      (le_min (hdiv_mono _ _ (by positivity) hm3) (hdiv_mono _ _ (by positivity) hm4))
  have h1_le : 1 / η_loc ≤ M₀ * ((τ : ℝ) + 1) := by
    have h := one_div_le_one_div_of_le (by positivity) hinv_le
    simpa only [one_div_one_div] using h
  refine ⟨hη_loc_pos, ?_⟩
  have hM_eq : M_loc = 4 * M₀ := rfl
  calc
    4 / (δ * η_loc) = 4 * (1 / η_loc) / δ := by ring
    _ ≤ 4 * (M₀ * ((τ : ℝ) + 1)) / δ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le zero_le_four) hδ.le
    _ = M_loc * (((τ : ℝ) + 1) / δ) := by rw [hM_eq]; ring

/-- **End-to-end asymptotic local iteration complexity under `η = η_loc`**: under `F(W^0) - F* ≤
4 δ / 9`, we have `C_loc ≤ π^2 / 9`, and
every `t` obeying `t ≥ M_loc ((τ + 1) / δ) log((π^2 / 9) / ε)` achieves
`dist_Gr^2(W^t, W*) ≤ ε`, yielding an explicit `𝒪((τ + 1) δ⁻¹ log(1 / ε))` bound with `(k, ν,
ν_avg)`-only constant `M_loc`. -/
theorem local_largest_stepsize_complexity {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    (traj : GrassiaTrajectory d k n A_comp
      (etaLoc (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
        (avgSpectralSpread (by omega) hA_comp)
        (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ) τ)
    (hinit : totalObj A_comp (traj.W 0) -
      optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp) ≤
      4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) / 9)
    {ε : ℝ} (hε_pos : 0 < ε) :
    let hA := isHermitian_avgMatrix hA_comp
    let δ := eigengap k hk1 hkd hA
    let ν := spectralSpread (by omega) hA
    let ν_avg := avgSpectralSpread (by omega) hA_comp
    let C_loc := Real.pi ^ 2 *
      (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA) / (4 * δ)
    let M_loc := 4 * max (max (2 * ν_avg) (8 * ν * (cPo k * Real.sqrt k + 4)))
      (max (24 * ν_avg) ν)
    C_loc ≤ Real.pi ^ 2 / 9 ∧
      ∀ t : ℕ, M_loc * (((τ : ℝ) + 1) / δ) * Real.log ((Real.pi ^ 2 / 9) / ε) ≤ (t : ℝ) →
        Matrix.grassmannGeodesicDistSq (traj.W t) W_star ≤ ε := by
  intro hA δ ν ν_avg C_loc M_loc
  have hd : 0 < d := by omega
  obtain ⟨hη_pos, hscale⟩ := local_largest_stepsize_scaling hk1 hkd hA_comp hδ
  have hC_le : C_loc ≤ Real.pi ^ 2 / 9 := by
    dsimp only [C_loc]
    calc
      Real.pi ^ 2 * (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA) / (4 * δ)
          ≤ Real.pi ^ 2 * (4 * δ / 9) / (4 * δ) := by gcongr
      _ = (Real.pi ^ 2 / 9) * (δ / δ) := by ring
      _ = Real.pi ^ 2 / 9 := by rw [div_self hδ.ne', mul_one]
  refine ⟨hC_le, fun t ht_ge ↦ ?_⟩
  let η := etaLoc ν ν_avg δ k τ
  have hη_half : η ≤ 1 / (2 * ν_avg) :=
    (min_le_left _ _).trans (by rw [etaZero_def]; exact min_le_left _ _)
  obtain ⟨_, hη_lt⟩ := eta_half_lt_inv hη_pos hη_half
  have hW0 := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt 0
  have hgap0_nn : 0 ≤ totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA :=
    totalObj_sub_optObjValue_nonneg hk1 hkd hA hW0
  have hC_nn : 0 ≤ C_loc := by dsimp only [C_loc]; positivity
  by_cases hC_le_ε : C_loc ≤ ε
  · have hconv := (sharper_local_linear_convergence hk1 hkd hA_comp hδ hW_star hmin
      hη_pos le_rfl traj hinit).2.2 t
    have hη_delta : η ≤ 1 / (δ * ((τ : ℝ) + 1)) := by
      dsimp only [η]; rw [etaLoc_def]; exact (min_le_right _ _).trans (min_le_right _ _)
    have hq_pos : 0 < δ * η / 4 := by positivity
    have hq_le1 : δ * η / 4 ≤ 1 := by
      have h := (le_div_iff₀ (by positivity : 0 < δ * ((τ : ℝ) + 1))).mp hη_delta
      nlinarith [show (0 : ℝ) ≤ τ by positivity]
    have hpow_le : (1 - δ * η / 4) ^ t ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hq_le1) (sub_le_self 1 hq_pos.le)
    calc
      Matrix.grassmannGeodesicDistSq (traj.W t) W_star
          ≤ (1 - δ * η / 4) ^ t * C_loc := hconv
      _ ≤ 1 * C_loc := mul_le_mul_of_nonneg_right hpow_le hC_nn
      _ = C_loc := one_mul _
      _ ≤ ε := hC_le_ε
  · have hε_lt_C : ε < C_loc := lt_of_not_ge hC_le_ε
    have hC_pos : 0 < C_loc := hε_pos.trans hε_lt_C
    have hlog_pos : 0 < Real.log (C_loc / ε) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt_C)
    have hlog_le : Real.log (C_loc / ε) ≤ Real.log ((Real.pi ^ 2 / 9) / ε) :=
      Real.log_le_log (div_pos hC_pos hε_pos) (div_le_div_of_nonneg_right hC_le hε_pos.le)
    have ht_need : (4 / (δ * η)) * Real.log (C_loc / ε) ≤ (t : ℝ) := by
      have h1 : (4 / (δ * η)) * Real.log (C_loc / ε) ≤
          (M_loc * (((τ : ℝ) + 1) / δ)) * Real.log ((Real.pi ^ 2 / 9) / ε) :=
        mul_le_mul hscale hlog_le hlog_pos.le (by positivity)
      exact h1.trans ht_ge
    exact asymptotic_iteration_complexity hk1 hkd hA_comp hδ hW_star hmin hη_pos traj hinit
      hε_pos t hC_pos ht_need

end SharperLocalConvergence

end

end Papers.arxiv_2608_04406
