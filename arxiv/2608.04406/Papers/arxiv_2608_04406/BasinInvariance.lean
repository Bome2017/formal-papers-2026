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

public import Papers.arxiv_2608_04406.OneStepAnalysis
public import Papers.arxiv_2608_04406.GrassmannWeakConvexity
public import Papers.arxiv_2608_04406.GrassmannCosineLaw

/-!
# Basin Invariance of GRASSIA Iterates on `Gr(d, k)`

Formalization of Section 3.3 and Appendix C.1 (`\label{prop:max-angle}`, `\eqref{eq:eta-comp}`,
`\eqref{eq:init-zeta}`) of `grassia-arxiv.tex` (`arXiv:2608.04406`).

## Main declarations

* `lyapunovGamma`: Lyapunov objective weight `γ_{α, η}` balancing objective decrease against
  Grassmannian geodesic distance drift.
* `lyapunovVal`: Lyapunov function `ℒ^t = γ_{α, η} (F(W^t) - F*) + dist_Gr^2(W^t, W*)`.
* `lyapunov_basin_invariance`: Proposition `\label{prop:max-angle}` establishing
  `dist_Gr(W^t, W*) ≤ α` for all `t ≥ 0` under bounded staleness `τ` and stepsize compatibility
  `AdmissibleEtaComp`.
* `mem_angularNeighborhood_of_basin_invariance`: immediate consequence `W^t ∈ 𝒱_α`.

## Source correspondence

Corresponds to `grassia-arxiv.tex`, Section 3.3
(`\label{prop:max-angle}`, `\eqref{eq:eta-comp}`, `\eqref{eq:init-zeta}`) and Appendix C.1.

## Formalization Notes

None.
-/

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

public section

/-! ### 1. Lyapunov Function and Auxiliary Counting / Positivity Lemmas -/

section LyapunovDefinitions

/-- Lyapunov objective-gap multiplier `γ_{α, η}` from Appendix C.1:
`γ_{α, η} = 4 B_{k, α} η` for `τ = 0`, and
`γ_{α, η} = max { 4 B_{k, α} η, 4 A_{δ, α} ν_avg^2 τ^2 η^2 / (1 - 576 ν_avg^2 τ^2 η^2) }`
for `τ ≥ 1`. -/
@[expose] noncomputable def lyapunovGamma (ν_avg δ : ℝ) (k τ : ℕ) (α η : ℝ) : ℝ :=
  if τ = 0 then
    4 * basinB k α * η
  else
    max (4 * basinB k α * η)
      ((4 * basinA δ α * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) /
        (1 - 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2))

/-- Definitional expansion of `lyapunovGamma`. -/
theorem lyapunovGamma_def (ν_avg δ : ℝ) (k τ : ℕ) (α η : ℝ) :
    lyapunovGamma ν_avg δ k τ α η =
      if τ = 0 then
        4 * basinB k α * η
      else
        max (4 * basinB k α * η)
          ((4 * basinA δ α * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) /
            (1 - 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2)) := rfl

/-- Lyapunov function `ℒ^t = γ_{α, η} (F(W^t) - F*) + dist_Gr^2(W^t, W*)` at time `t`. -/
@[expose] noncomputable def lyapunovVal {d k n : ℕ} (hkd : k ≤ d)
    (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : (avgMatrix A_comp).IsHermitian)
    (W_star W : Matrix (Fin d) (Fin k) ℝ) (γ : ℝ) : ℝ :=
  γ * (totalObj A_comp W - optObjValue k hkd hA) + Matrix.grassmannGeodesicDistSq W W_star

/-- Definitional expansion of `lyapunovVal`. -/
theorem lyapunovVal_def {d k n : ℕ} (hkd : k ≤ d)
    (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : (avgMatrix A_comp).IsHermitian)
    (W_star W : Matrix (Fin d) (Fin k) ℝ) (γ : ℝ) :
    lyapunovVal hkd A_comp hA W_star W γ =
      γ * (totalObj A_comp W - optObjValue k hkd hA) + Matrix.grassmannGeodesicDistSq W W_star :=
  rfl

private lemma eta_half_lt_inv {η ν_avg : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * ν_avg)) :
    0 < ν_avg ∧ η < 1 / ν_avg := by
  have hν_pos : 0 < ν_avg := by
    by_contra hle
    push Not at hle
    have h1 : 1 / (2 * ν_avg) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
    linarith
  have hmul : η * (2 * ν_avg) ≤ 1 := (le_div_iff₀ (by positivity)).mp hη_le
  refine ⟨hν_pos, ?_⟩
  rw [lt_div_iff₀ hν_pos]
  nlinarith

private lemma frobenius_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private theorem basinB_pos (k : ℕ) {α : ℝ} (hα : 0 < α) : 0 < basinB k α := by
  rw [basinB_def]
  have hc := two_le_cPo k
  positivity

private theorem basinA_pos {δ α : ℝ} (hδ : 0 < δ) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2) :
    0 < basinA δ α := by
  rw [basinA_def]
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have hpi := Real.pi_pos
  positivity

private theorem basinR_pos {ν ζ α : ℝ} (hν : 0 < ν) (hζ_pos : 0 < ζ) (hζ_lt : ζ < α) :
    0 < basinR ν ζ α := by
  rw [basinR_def]
  have hsq : ζ ^ 2 < α ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hζ_pos, abs_of_pos (hζ_pos.trans hζ_lt)]; exact hζ_lt)
  exact div_pos (sub_pos.mpr hsq) (mul_pos hν (sq_pos_of_pos hζ_pos))

private theorem principalAngle_le_grassmannGeodesicDist {d k : ℕ}
    (W W' : Matrix (Fin d) (Fin k) ℝ) (i : Fin k) :
    Matrix.principalAngle W W' i ≤ Matrix.grassmannGeodesicDist W W' := by
  have hnn : 0 ≤ Matrix.principalAngle W W' i := Matrix.principalAngle_nonneg W W' i
  have hsum :
      ∑ j : Fin (Fintype.card (Fin k)), Matrix.principalAngle W W' j ^ 2 =
        ∑ j : Fin k, Matrix.principalAngle W W' j ^ 2 :=
    Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun _ ↦ rfl
  have hsq : Matrix.principalAngle W W' i ^ 2 ≤ Matrix.grassmannGeodesicDist W W' ^ 2 := by
    rw [Matrix.sq_grassmannGeodesicDist, Matrix.grassmannGeodesicDistSq_def, hsum]
    exact Finset.single_le_sum
      (f := fun j : Fin k ↦ Matrix.principalAngle W W' j ^ 2)
      (fun j _ ↦ sq_nonneg (Matrix.principalAngle W W' j))
      (Finset.mem_univ i)
  have habs : |Matrix.principalAngle W W' i| ≤ |Matrix.grassmannGeodesicDist W W'| :=
    sq_le_sq.mp hsq
  rwa [abs_of_nonneg hnn, abs_of_nonneg (Matrix.grassmannGeodesicDist_nonneg W W')] at habs

private theorem sum_Ico_delay_le (T τ : ℕ) (f : ℕ → ℝ) (hf : ∀ s : ℕ, 0 ≤ f s) :
    ∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t, f s ≤
      (τ : ℝ) * ∑ s ∈ Finset.range T, f s := by
  have hrewrite :
      ∑ t ∈ Finset.range T, ∑ s ∈ Finset.Ico (t - τ) t, f s =
        ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range T,
          (if s ∈ Finset.Ico (t - τ) t then f s else 0) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have htT : t < T := Finset.mem_range.mp ht
    omega
  rw [hrewrite, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hfilter :
      ∑ t ∈ Finset.range T, (if s ∈ Finset.Ico (t - τ) t then f s else 0) =
        ((Finset.filter (fun t ↦ s ∈ Finset.Ico (t - τ) t) (Finset.range T)).card : ℝ) * f s := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hfilter]
  refine mul_le_mul_of_nonneg_right ?_ (hf s)
  have hsub :
      Finset.filter (fun t ↦ s ∈ Finset.Ico (t - τ) t) (Finset.range T) ⊆
        Finset.Ioc s (s + τ) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht
    simp only [Finset.mem_Ioc]
    exact ⟨ht.2.2, by omega⟩
  have hcard : (Finset.filter (fun t ↦ s ∈ Finset.Ico (t - τ) t) (Finset.range T)).card ≤ τ := by
    calc
      (Finset.filter (fun t ↦ s ∈ Finset.Ico (t - τ) t) (Finset.range T)).card
          ≤ (Finset.Ioc s (s + τ)).card := Finset.card_le_card hsub
      _ = τ := by simp
  exact Nat.cast_le.mpr hcard

private theorem four_B_le_lyapunovGamma {ν_avg δ : ℝ} {k τ : ℕ} {α η : ℝ} :
    4 * basinB k α * η ≤ lyapunovGamma ν_avg δ k τ α η := by
  rw [lyapunovGamma_def]
  split_ifs with hτ
  · exact le_rfl
  · exact le_max_left _ _

private theorem lyapunovGamma_nonneg {ν_avg δ : ℝ} {k τ : ℕ} {α η : ℝ}
    (hB_nn : 0 ≤ basinB k α) (hη_nn : 0 ≤ η) :
    0 ≤ lyapunovGamma ν_avg δ k τ α η := by
  have h4B : 0 ≤ 4 * basinB k α * η := by positivity
  exact h4B.trans four_B_le_lyapunovGamma

private theorem lyapunovGamma_le_basinR {ν ν_avg δ : ℝ} {k τ : ℕ} {ζ α η : ℝ}
    (hν : 0 < ν) (hB : 0 < basinB k α) (hA : 0 < basinA δ α)
    (hζ_pos : 0 < ζ) (hζ_lt : ζ < α) (hη_pos : 0 < η)
    (hη_comp : AdmissibleEtaComp ν ν_avg δ k τ ζ α η) :
    lyapunovGamma ν_avg δ k τ α η ≤ basinR ν ζ α := by
  rcases hη_comp with rfl | hη_le
  · linarith
  have hR : 0 < basinR ν ζ α := basinR_pos hν hζ_pos hζ_lt
  rw [lyapunovGamma_def]
  rw [etaCompPos_def] at hη_le
  split_ifs at hη_le ⊢ with hτ
  · have hmul := (le_div_iff₀ (by positivity)).mp hη_le
    linarith
  · have hη1 : η ≤ basinR ν ζ α / (4 * basinB k α) := hη_le.trans (min_le_left _ _)
    have hη2 : η ≤ (1 / (ν_avg * (τ : ℝ))) *
        Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)) :=
      hη_le.trans (min_le_right _ _)
    have hmul1 : 4 * basinB k α * η ≤ basinR ν ζ α := by
      have h := (le_div_iff₀ (by positivity)).mp hη1
      linarith
    refine max_le hmul1 ?_
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hτ)
    have hν_avg_pos : 0 < ν_avg := by
      by_contra hle
      push Not at hle
      have h0 : ν_avg * (τ : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hτ_pos.le
      have hdiv0 : 1 / (ν_avg * (τ : ℝ)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one h0
      have hrhs0 : (1 / (ν_avg * (τ : ℝ))) *
          Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hdiv0 (Real.sqrt_nonneg _)
      linarith
    have hprod_le : ν_avg * (τ : ℝ) * η ≤
        Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)) := by
      have h := mul_le_mul_of_nonneg_left hη2 (mul_pos hν_avg_pos hτ_pos).le
      have hne : ν_avg * (τ : ℝ) ≠ 0 := (mul_pos hν_avg_pos hτ_pos).ne'
      calc
        ν_avg * (τ : ℝ) * η
            ≤ ν_avg * (τ : ℝ) * ((1 / (ν_avg * (τ : ℝ))) *
                Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α))) := h
        _ = Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)) := by
              field_simp [hne]
    have hq_nn : 0 ≤ basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α) := by positivity
    have hsq_le : ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 ≤
        basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α) := by
      calc
        ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 = (ν_avg * (τ : ℝ) * η) ^ 2 := by ring
        _ ≤ (Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hprod_le 2
        _ = basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α) := Real.sq_sqrt hq_nn
    have hD_pos : 0 < 4 * basinA δ α + 576 * basinR ν ζ α := by positivity
    have hcross0 := (le_div_iff₀ hD_pos).mp hsq_le
    have hcross : (4 * basinA δ α + 576 * basinR ν ζ α) * (ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) ≤
        basinR ν ζ α := by linarith
    have hden_pos : 0 < 1 - 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 := by nlinarith
    rw [div_le_iff₀ hden_pos]
    nlinarith

end LyapunovDefinitions

/-! ### 2. Basin Invariance of GRASSIA Iterates -/

section BasinInvarianceTheorem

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
    simpa only [sub_sub_cancel_left, norm_neg] using
      norm_sub_le_norm_sub_add_norm_sub
        (traj.W (s + 1)) (traj.W s - η • traj.G s) (traj.W s)
  have hsub_id : ‖(traj.W s - η • traj.G s) - traj.W s‖ = η * ‖traj.G s‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
  linarith

private theorem lyapunov_one_step_bound {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    {α η γ : ℝ} (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (hη_pos : 0 < η)
    (hη_zero : η ≤ etaZero (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp) k)
    (hη_cpo : η ≤ 1 / (4 * avgSpectralSpread (by omega) hA_comp * cPo k * Real.sqrt k))
    (hγ_nn : 0 ≤ γ) (h4B_le_γ : 4 * basinB k α * η ≤ γ)
    (traj : GrassiaTrajectory d k n A_comp η τ)
    (t : ℕ) (ht_le : Matrix.grassmannGeodesicDist (traj.W t) W_star ≤ α) :
    let hA := isHermitian_avgMatrix hA_comp
    let δ := eigengap k hk1 hkd hA
    let ν_avg := avgSpectralSpread (by omega) hA_comp
    lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W (t + 1)) γ -
      lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W t) γ ≤
      -(γ / 4) * η * ‖traj.G t‖ ^ 2 +
        (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
          ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
  intro hA δ ν_avg
  have hd : 0 < d := by omega
  have hη_half : η ≤ 1 / (2 * ν_avg) :=
    hη_zero.trans (by rw [etaZero_def]; exact min_le_left _ _)
  obtain ⟨hν_avg_pos, hη_lt⟩ := eta_half_lt_inv hη_pos hη_half
  have hWt := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt t
  have hWt1 := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt (t + 1)
  have hangles_step := (traj.polar_step_injective hd hA_comp hη_pos hη_lt t).2.2.2
  have hangles_star : ∀ i : Fin k, Matrix.principalAngle (traj.W t) W_star i < Real.pi / 2 :=
    fun i ↦ lt_of_le_of_lt
      ((principalAngle_le_grassmannGeodesicDist (traj.W t) W_star i).trans ht_le) hα_lt
  have hθ_max_le : Matrix.principalAngle (traj.W t) W_star (k - 1) ≤ α :=
    (principalAngle_le_grassmannGeodesicDist (traj.W t) W_star ⟨k - 1, by omega⟩).trans ht_le
  obtain ⟨E, hlog_eq, hE_norm⟩ := traj.grassmannLog_decomp hd hA_comp hη_pos hη_half t
  have hG_norm := traj.G_norm_le hd hA_comp hη_pos hη_lt t
  have hcos := grassmann_cosine_law hWt hWt1 hW_star hangles_step hangles_star
  rw [Matrix.grassmannGeodesicDistSq_comm W_star (traj.W (t + 1))] at hcos
  have hlog_star_props := grassmannLog_properties_of_lt_pi_div_two hWt hW_star hangles_star
  have hlog_star_norm :
      ‖grassmannLog (traj.W t) W_star‖ = Matrix.grassmannGeodesicDist (traj.W t) W_star :=
    hlog_star_props.2.2
  have hlog_star_sq : ‖grassmannLog (traj.W t) W_star‖ ^ 2 =
      Matrix.grassmannGeodesicDistSq (traj.W t) W_star :=
    hlog_star_props.2.1
  have hlog_step_sq :
      ‖grassmannLog (traj.W t) (traj.W (t + 1))‖ ^ 2 ≤
        2 * η ^ 2 * ‖traj.G t‖ ^ 2 + 2 * ‖E‖ ^ 2 := by
    have hproj_le : ‖grassmannTangentProj (traj.W t) (traj.G t)‖ ≤ ‖traj.G t‖ :=
      frobenius_norm_grassmannTangentProj_le hWt (traj.G t)
    have htri : ‖grassmannLog (traj.W t) (traj.W (t + 1))‖ ≤
        η * ‖traj.G t‖ + ‖E‖ := by
      rw [hlog_eq]
      calc
        ‖-(η • grassmannTangentProj (traj.W t) (traj.G t)) + E‖
            ≤ ‖-(η • grassmannTangentProj (traj.W t) (traj.G t))‖ + ‖E‖ := norm_add_le _ _
        _ = η * ‖grassmannTangentProj (traj.W t) (traj.G t)‖ + ‖E‖ := by
              rw [norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
        _ ≤ η * ‖traj.G t‖ + ‖E‖ := by nlinarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (η * ‖traj.G t‖ - ‖E‖)]
  have hlog_ip :
      -2 * ⟪grassmannLog (traj.W t) W_star, grassmannLog (traj.W t) (traj.W (t + 1))⟫_ℝ ≤
        2 * η * ⟪traj.G t, grassmannLog (traj.W t) W_star⟫_ℝ +
          2 * ‖E‖ * ‖grassmannLog (traj.W t) W_star‖ := by
    rw [hlog_eq, real_inner_comm]
    have hsplit :
        ⟪-(η • grassmannTangentProj (traj.W t) (traj.G t)) + E,
          grassmannLog (traj.W t) W_star⟫_ℝ =
        -η * ⟪grassmannTangentProj (traj.W t) (traj.G t), grassmannLog (traj.W t) W_star⟫_ℝ +
          ⟪E, grassmannLog (traj.W t) W_star⟫_ℝ := by
      rw [inner_add_left, inner_neg_left, Matrix.frobenius_inner_smul_left,
        starRingEnd_apply, star_trivial]
      ring
    have hdrop :
        ⟪grassmannTangentProj (traj.W t) (traj.G t), grassmannLog (traj.W t) W_star⟫_ℝ =
          ⟪traj.G t, grassmannLog (traj.W t) W_star⟫_ℝ := by
      have horth : (traj.W t)ᵀ * grassmannLog (traj.W t) W_star = 0 := hlog_star_props.1
      rw [frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul,
        grassmannTangentProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.transpose_sub,
        Matrix.sub_mul]
      congr 2
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, horth,
        Matrix.mul_zero, sub_zero]
    have hE_ip : -2 * ⟪E, grassmannLog (traj.W t) W_star⟫_ℝ ≤
        2 * ‖E‖ * ‖grassmannLog (traj.W t) W_star‖ := by
      have h1 : |⟪E, grassmannLog (traj.W t) W_star⟫_ℝ| ≤
          ‖E‖ * ‖grassmannLog (traj.W t) W_star‖ := abs_real_inner_le_norm _ _
      have h2 := neg_le_abs (⟪E, grassmannLog (traj.W t) W_star⟫_ℝ)
      linarith
    rw [hsplit, hdrop]
    linarith
  have hE_lin : ‖E‖ ≤ (η / 4) * ‖traj.G t‖ := by
    have hcpo_pos : 0 < 4 * ν_avg * cPo k * Real.sqrt k := by
      have h2 := two_le_cPo k
      have hsqrt : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      positivity
    have hcpo_mul : 4 * ν_avg * cPo k * Real.sqrt k * η ≤ 1 := by
      have h := (le_div_iff₀ hcpo_pos).mp hη_cpo
      linarith
    calc
      ‖E‖ ≤ cPo k * η ^ 2 * ‖traj.G t‖ ^ 2 := hE_norm
      _ = (cPo k * η * ‖traj.G t‖) * (η * ‖traj.G t‖) := by ring
      _ ≤ (cPo k * η * (Real.sqrt k * ν_avg)) * (η * ‖traj.G t‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hG_norm (by have := two_le_cPo k; positivity))
              (by positivity)
      _ = (ν_avg * cPo k * Real.sqrt k * η) * (η * ‖traj.G t‖) := by ring
      _ ≤ (1 / 4 : ℝ) * (η * ‖traj.G t‖) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (η / 4) * ‖traj.G t‖ := by ring
  have h2E_sq : 2 * ‖E‖ ^ 2 ≤ (1 / 8 : ℝ) * η ^ 2 * ‖traj.G t‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg E) hE_lin 2
    nlinarith
  have h2E_log : 2 * ‖E‖ * ‖grassmannLog (traj.W t) W_star‖ ≤
      2 * cPo k * Real.sqrt k * α * η ^ 2 * ‖traj.G t‖ ^ 2 := by
    have hlog_le : ‖grassmannLog (traj.W t) W_star‖ ≤ Real.sqrt k * α := by
      rw [hlog_star_norm]
      have hsum :
          ∑ i : Fin (Fintype.card (Fin k)), Matrix.principalAngle (traj.W t) W_star i ^ 2 =
            ∑ i : Fin k, Matrix.principalAngle (traj.W t) W_star i ^ 2 :=
        Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun _ ↦ rfl
      have hsq : Matrix.grassmannGeodesicDist (traj.W t) W_star ^ 2 ≤
          (Real.sqrt k * α) ^ 2 := by
        rw [Matrix.sq_grassmannGeodesicDist, Matrix.grassmannGeodesicDistSq_def, hsum]
        calc
          ∑ i : Fin k, Matrix.principalAngle (traj.W t) W_star i ^ 2
              ≤ ∑ _ : Fin k, α ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact pow_le_pow_left₀ (Matrix.principalAngle_nonneg _ _ i)
                  ((principalAngle_le_grassmannGeodesicDist (traj.W t) W_star i).trans ht_le) 2
          _ = (k : ℝ) * α ^ 2 := by simp
          _ = (Real.sqrt k * α) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      have habs : |Matrix.grassmannGeodesicDist (traj.W t) W_star| ≤ |Real.sqrt k * α| :=
        sq_le_sq.mp hsq
      rwa [abs_of_nonneg (Matrix.grassmannGeodesicDist_nonneg _ _),
        abs_of_nonneg (by positivity)] at habs
    calc
      2 * ‖E‖ * ‖grassmannLog (traj.W t) W_star‖
          ≤ 2 * (cPo k * η ^ 2 * ‖traj.G t‖ ^ 2) * (Real.sqrt k * α) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE_norm zero_le_two) hlog_le
              (norm_nonneg _) (by have := two_le_cPo k; positivity)
      _ = 2 * cPo k * Real.sqrt k * α * η ^ 2 * ‖traj.G t‖ ^ 2 := by ring
  let ΔG := traj.G t - totalRiemGrad A_comp (traj.W t)
  have hΔG_sq : ‖ΔG‖ ^ 2 ≤
      144 * ν_avg ^ 2 * η ^ 2 * (τ : ℝ) * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
    have hlag : ∀ i : Fin n,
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
      calc
        ‖∑ s ∈ Finset.Ico (t - traj.staleness t i) t, (traj.W (s + 1) - traj.W s)‖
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
                  (Finset.Ico_subset_Ico_left
                    (Nat.sub_le_sub_left (traj.staleness_le_tau t i) t))
                  fun _ _ _ ↦ norm_nonneg _)
                (by positivity)
    have hΔG_norm : ‖ΔG‖ ≤ 12 * ν_avg * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ := by
      have hΔG_eq : ΔG = ((n : ℝ)⁻¹) • ∑ i : Fin n,
          (compRiemGrad (A_comp i) (traj.W (t - traj.staleness t i)) -
            compRiemGrad (A_comp i) (traj.W t)) := by
        dsimp only [ΔG]
        rw [traj.agg_eq t, totalRiemGrad_eq_avg, ← smul_sub, ← Finset.sum_sub_distrib]
        simp_rw [traj.cache_eq t]
      rw [hΔG_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        (n : ℝ)⁻¹ * ‖∑ i : Fin n,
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
              have hWi :=
                traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt (t - traj.staleness t i)
              exact (compRiemGrad_lipschitz hd (hA_comp i) hWi hWt).trans
                (mul_le_mul_of_nonneg_left (hlag i)
                  (mul_nonneg (by norm_num) (spectralSpread_nonneg hd (hA_comp i))))
        _ = 12 * ν_avg * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ := by
              have hterm : ∀ i : Fin n,
                  6 * spectralSpread hd (hA_comp i) *
                    (2 * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) =
                  spectralSpread hd (hA_comp i) *
                    (12 * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) := fun i ↦ by ring
              simp_rw [hterm, ← Finset.sum_mul]
              dsimp only [ν_avg]; rw [avgSpectralSpread_def]; ring
    have hcs : (∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) ^ 2 ≤
        ((Finset.Ico (t - τ) t).card : ℝ) * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (t - τ) t)
        (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖traj.G s‖)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
    have hcard_le : ((Finset.Ico (t - τ) t).card : ℝ) ≤ (τ : ℝ) := by
      rw [Nat.card_Ico]; exact Nat.cast_le.mpr (by omega)
    calc
      ‖ΔG‖ ^ 2 ≤ (12 * ν_avg * η * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg ΔG) hΔG_norm 2
      _ = 144 * ν_avg ^ 2 * η ^ 2 * (∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖) ^ 2 := by ring
      _ ≤ 144 * ν_avg ^ 2 * η ^ 2 *
            ((τ : ℝ) * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hcard_le
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (by positivity)
      _ = 144 * ν_avg ^ 2 * η ^ 2 * (τ : ℝ) * ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 :=
            by ring
  have hwqc := totalObj_uniform_weak_quasi_convex hk1 hkd hA hW_star hmin hα_pos.le hα_lt
    hWt hθ_max_le
  obtain ⟨hgap_lo, _⟩ :=
    totalObj_sub_optObjValue_geodesic_bounds_of_isMin hk1 hkd hA hδ hW_star hmin hWt
  have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have h2η_ip :
      2 * η * ⟪traj.G t, grassmannLog (traj.W t) W_star⟫_ℝ ≤
        basinA δ α * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
          ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
    have hG_split : traj.G t = totalRiemGrad A_comp (traj.W t) + ΔG := by
      dsimp only [ΔG]; abel
    have hip_split :
        ⟪traj.G t, grassmannLog (traj.W t) W_star⟫_ℝ =
          ⟪totalRiemGrad A_comp (traj.W t), grassmannLog (traj.W t) W_star⟫_ℝ +
            ⟪ΔG, grassmannLog (traj.W t) W_star⟫_ℝ := by
      rw [hG_split, inner_add_left]
    have hgrad_term :
        ⟪totalRiemGrad A_comp (traj.W t), grassmannLog (traj.W t) W_star⟫_ℝ ≤
          -(8 * δ * α / (Real.pi ^ 2 * Real.tan α)) *
            Matrix.grassmannGeodesicDistSq (traj.W t) W_star := by
      have h1 :
          -(2 * α / Real.tan α) * (totalObj A_comp (traj.W t) - optObjValue k (le_of_lt hkd) hA) ≤
            -(2 * α / Real.tan α) *
              ((4 * δ / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq (traj.W t) W_star) :=
        mul_le_mul_of_nonpos_left hgap_lo (neg_nonpos.mpr (by positivity))
      have h2 :
          -(2 * α / Real.tan α) *
            ((4 * δ / Real.pi ^ 2) * Matrix.grassmannGeodesicDistSq (traj.W t) W_star) =
            -(8 * δ * α / (Real.pi ^ 2 * Real.tan α)) *
              Matrix.grassmannGeodesicDistSq (traj.W t) W_star := by ring
      linarith
    let β := 16 * δ * α / (Real.pi ^ 2 * Real.tan α)
    have hβ_pos : 0 < β := by dsimp only [β]; have := Real.pi_pos; positivity
    have hyoung :
        2 * ⟪ΔG, grassmannLog (traj.W t) W_star⟫_ℝ ≤
          (1 / β) * ‖ΔG‖ ^ 2 + β * Matrix.grassmannGeodesicDistSq (traj.W t) W_star := by
      have hcs := real_inner_le_norm ΔG (grassmannLog (traj.W t) W_star)
      have hsq_young :
          2 * (‖ΔG‖ * ‖grassmannLog (traj.W t) W_star‖) ≤
            (1 / β) * ‖ΔG‖ ^ 2 + β * ‖grassmannLog (traj.W t) W_star‖ ^ 2 := by
        have h := sq_nonneg (‖ΔG‖ / Real.sqrt β - Real.sqrt β * ‖grassmannLog (traj.W t) W_star‖)
        have hsqrt_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ_pos).ne'
        have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ_pos.le
        have hid :
            (‖ΔG‖ / Real.sqrt β - Real.sqrt β * ‖grassmannLog (traj.W t) W_star‖) ^ 2 =
              (1 / β) * ‖ΔG‖ ^ 2 + β * ‖grassmannLog (traj.W t) W_star‖ ^ 2 -
                2 * (‖ΔG‖ * ‖grassmannLog (traj.W t) W_star‖) := by
          calc
            (‖ΔG‖ / Real.sqrt β - Real.sqrt β * ‖grassmannLog (traj.W t) W_star‖) ^ 2
                = ‖ΔG‖ ^ 2 / Real.sqrt β ^ 2 +
                    Real.sqrt β ^ 2 * ‖grassmannLog (traj.W t) W_star‖ ^ 2 -
                    2 * (‖ΔG‖ * ‖grassmannLog (traj.W t) W_star‖) *
                      (Real.sqrt β / Real.sqrt β) := by
                  ring
            _ = (1 / β) * ‖ΔG‖ ^ 2 + β * ‖grassmannLog (traj.W t) W_star‖ ^ 2 -
                  2 * (‖ΔG‖ * ‖grassmannLog (traj.W t) W_star‖) := by
                rw [hsqβ, div_self hsqrt_ne]; ring
        linarith
      rw [hlog_star_sq] at hsq_young
      linarith
    have hcomb_ip :
        2 * ⟪traj.G t, grassmannLog (traj.W t) W_star⟫_ℝ ≤ (1 / β) * ‖ΔG‖ ^ 2 := by
      have hβ_eq : β = 2 * (8 * δ * α / (Real.pi ^ 2 * Real.tan α)) := by dsimp only [β]; ring
      have hcancel :
          2 * (-(8 * δ * α / (Real.pi ^ 2 * Real.tan α)) *
              Matrix.grassmannGeodesicDistSq (traj.W t) W_star) +
            β * Matrix.grassmannGeodesicDistSq (traj.W t) W_star = 0 := by
        rw [hβ_eq]; ring
      linarith
    have hmul_η := mul_le_mul_of_nonneg_left hcomb_ip hη_pos.le
    have h1β_eq :
        η * ((1 / β) * (144 * ν_avg ^ 2 * η ^ 2 * (τ : ℝ) *
          ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2)) =
        basinA δ α * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
          ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
      dsimp only [β]; rw [basinA_def]
      have hne1 : 16 * δ * α ≠ 0 := by positivity
      have hne2 : Real.pi ^ 2 * Real.tan α ≠ 0 := by have := Real.pi_pos; positivity
      have hne3 : δ * α ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      ring
    calc
      2 * η * ⟪traj.G t, grassmannLog (traj.W t) W_star⟫_ℝ
          = η * (2 * ⟪traj.G t, grassmannLog (traj.W t) W_star⟫_ℝ) := by ring
      _ ≤ η * ((1 / β) * ‖ΔG‖ ^ 2) := hmul_η
      _ ≤ η * ((1 / β) * (144 * ν_avg ^ 2 * η ^ 2 * (τ : ℝ) *
            ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hΔG_sq (by positivity)) hη_pos.le
      _ = basinA δ α * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
            ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := h1β_eq
  have hdist_diff :
      Matrix.grassmannGeodesicDistSq (traj.W (t + 1)) W_star -
        Matrix.grassmannGeodesicDistSq (traj.W t) W_star ≤
        basinB k α * η ^ 2 * ‖traj.G t‖ ^ 2 +
          basinA δ α * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
            ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
    have hB_eq :
        2 * η ^ 2 * ‖traj.G t‖ ^ 2 + (1 / 8 : ℝ) * η ^ 2 * ‖traj.G t‖ ^ 2 +
          2 * cPo k * Real.sqrt k * α * η ^ 2 * ‖traj.G t‖ ^ 2 =
        basinB k α * η ^ 2 * ‖traj.G t‖ ^ 2 := by
      rw [basinB_def]; ring
    linarith
  have hobj_diff :
      totalObj A_comp (traj.W (t + 1)) - totalObj A_comp (traj.W t) ≤
        -(1 / 2 : ℝ) * η * ‖traj.G t‖ ^ 2 +
          144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
            ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by
    have hdesc := traj.one_step_descent hd hA_comp hη_pos hη_zero t
    have hgrad_nn : 0 ≤ (1 / 4 : ℝ) * η * ‖totalRiemGrad A_comp (traj.W t)‖ ^ 2 := by positivity
    linarith
  rw [lyapunovVal_def, lyapunovVal_def]
  have hlyap_expand :
      (γ * (totalObj A_comp (traj.W (t + 1)) - optObjValue k (le_of_lt hkd) hA) +
          Matrix.grassmannGeodesicDistSq (traj.W (t + 1)) W_star) -
        (γ * (totalObj A_comp (traj.W t) - optObjValue k (le_of_lt hkd) hA) +
          Matrix.grassmannGeodesicDistSq (traj.W t) W_star) =
      γ * (totalObj A_comp (traj.W (t + 1)) - totalObj A_comp (traj.W t)) +
        (Matrix.grassmannGeodesicDistSq (traj.W (t + 1)) W_star -
          Matrix.grassmannGeodesicDistSq (traj.W t) W_star) := by ring
  rw [hlyap_expand]
  have h1 := mul_le_mul_of_nonneg_left hobj_diff hγ_nn
  have h2 :
      γ * (-(1 / 2 : ℝ) * η * ‖traj.G t‖ ^ 2) + basinB k α * η ^ 2 * ‖traj.G t‖ ^ 2 ≤
        -(γ / 4) * η * ‖traj.G t‖ ^ 2 := by
    have hmulB : basinB k α * η ^ 2 * ‖traj.G t‖ ^ 2 ≤ (γ / 4) * η * ‖traj.G t‖ ^ 2 := by
      have h : 4 * basinB k α * η * (η * ‖traj.G t‖ ^ 2) ≤ γ * (η * ‖traj.G t‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h4B_le_γ (by positivity)
      linarith
    linarith
  have h3 :
      γ * (144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
          ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2) +
        basinA δ α * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
          ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 =
      (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
        ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2 := by ring
  linarith

/-- **Basin invariance of GRASSIA iterates on `Gr(d, k)`** (`\label{prop:max-angle}`,
`\eqref{eq:eta-comp}`, `\eqref{eq:init-zeta}`): for `1 ≤ k < d`, positive eigengap `δ > 0`,
initial radius `0 ≤ ζ < α < π / 2`, bounded staleness `τ`, and stepsize `η > 0` satisfying
`η ≤ min { η_0, 1 / (4 ν_avg C_po √k), 1 / (24 ν_avg (τ + 1)), η_comp(ζ, α) }`, if
`dist_Gr(W^0, W*) ≤ ζ` then `dist_Gr(W^t, W*) ≤ α` for every `t ≥ 0`. -/
theorem lyapunov_basin_invariance {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    {ζ α η : ℝ} (hζ_nn : 0 ≤ ζ) (hζ_lt : ζ < α) (hα_lt : α < Real.pi / 2)
    (hη_pos : 0 < η)
    (hη_zero : η ≤ etaZero (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp) k)
    (hη_cpo : η ≤ 1 / (4 * avgSpectralSpread (by omega) hA_comp * cPo k * Real.sqrt k))
    (hη_tau : η ≤ 1 / (24 * avgSpectralSpread (by omega) hA_comp * ((τ : ℝ) + 1)))
    (hη_comp : AdmissibleEtaComp (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp)
      (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ ζ α η)
    (traj : GrassiaTrajectory d k n A_comp η τ)
    (hinit : Matrix.grassmannGeodesicDist (traj.W 0) W_star ≤ ζ) :
    ∀ t : ℕ, Matrix.grassmannGeodesicDist (traj.W t) W_star ≤ α := by
  have hd : 0 < d := by omega
  let hA := isHermitian_avgMatrix hA_comp
  let δ := eigengap k hk1 hkd hA
  let ν := spectralSpread hd hA
  let ν_avg := avgSpectralSpread hd hA_comp
  have hα_pos : 0 < α := lt_of_le_of_lt hζ_nn hζ_lt
  have hν_pos : 0 < ν := lt_of_lt_of_le hδ (eigengap_le_spectralSpread k hk1 hkd hA)
  have hB_pos : 0 < basinB k α := basinB_pos k hα_pos
  have hA_pos : 0 < basinA δ α := basinA_pos hδ hα_pos hα_lt
  have hη_half : η ≤ 1 / (2 * ν_avg) :=
    hη_zero.trans (by rw [etaZero_def]; exact min_le_left _ _)
  obtain ⟨hν_avg_pos, hη_lt⟩ := eta_half_lt_inv hη_pos hη_half
  have h24_pos : 0 < 24 * ν_avg * ((τ : ℝ) + 1) := by positivity
  have h24_bound : 24 * ν_avg * ((τ : ℝ) + 1) * η ≤ 1 := by
    have h := (le_div_iff₀ h24_pos).mp hη_tau
    linarith
  have hντη_lt : ν_avg * (τ : ℝ) * η < 1 / 24 := by
    have h1 : ν_avg * (τ : ℝ) * η < ν_avg * ((τ : ℝ) + 1) * η := by nlinarith
    linarith
  have hden_pos : 0 < 1 - 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 := by
    have hsq : ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 < (1 / 24 : ℝ) ^ 2 := by
      calc
        ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 = (ν_avg * (τ : ℝ) * η) ^ 2 := by ring
        _ < (1 / 24 : ℝ) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (by positivity), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)]
          exact hντη_lt)
    have h576 : 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 < 576 * (1 / 24 : ℝ) ^ 2 := by
      have h := mul_lt_mul_of_pos_left hsq (by norm_num : (0 : ℝ) < 576)
      linarith [show 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 =
        576 * (ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) by ring]
    norm_num at h576
    linarith
  let γ := lyapunovGamma ν_avg δ k τ α η
  have hγ_nn : 0 ≤ γ := lyapunovGamma_nonneg hB_pos.le hη_pos.le
  have h4B_le_γ : 4 * basinB k α * η ≤ γ := four_B_le_lyapunovGamma
  have hγ_delay :
      γ * (1 / 4 - 144 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) ≥
        basinA δ α * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 := by
    dsimp only [γ]
    rw [lyapunovGamma_def]
    split_ifs with hτ
    · rw [hτ, Nat.cast_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        sub_zero, ge_iff_le]
      positivity
    · have hq_le :
          (4 * basinA δ α * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) /
            (1 - 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) ≤
            max (4 * basinB k α * η)
              ((4 * basinA δ α * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) /
                (1 - 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2)) := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hq_le
        (by linarith : 0 ≤ 1 / 4 - 144 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2)
      have hcancel :
          ((4 * basinA δ α * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) /
            (1 - 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2)) *
            (1 / 4 - 144 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) =
          basinA δ α * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 := by
        have hne : 1 - 576 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2 ≠ 0 := hden_pos.ne'
        rw [div_mul_eq_mul_div, div_eq_iff hne]
        ring
      linarith
  have hcompat : (1 + ν * γ) * ζ ^ 2 ≤ α ^ 2 := by
    rcases eq_or_lt_of_le hζ_nn with rfl | hζ_pos
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact sq_nonneg α
    · have hγ_le_R : γ ≤ basinR ν ζ α :=
        lyapunovGamma_le_basinR hν_pos hB_pos hA_pos hζ_pos hζ_lt hη_pos hη_comp
      have hνγ : ν * γ ≤ (α ^ 2 - ζ ^ 2) / ζ ^ 2 := by
        have h1 : ν * γ ≤ ν * basinR ν ζ α := mul_le_mul_of_nonneg_left hγ_le_R hν_pos.le
        rw [basinR_def] at h1
        have hν_ne : ν ≠ 0 := hν_pos.ne'
        have h2 : ν * ((α ^ 2 - ζ ^ 2) / (ν * ζ ^ 2)) = (α ^ 2 - ζ ^ 2) / ζ ^ 2 := by
          field_simp [hν_ne]
        linarith
      have hζ2_pos : 0 < ζ ^ 2 := sq_pos_of_pos hζ_pos
      have hmul := mul_le_mul_of_nonneg_right hνγ hζ2_pos.le
      have hζ2_ne : ζ ^ 2 ≠ 0 := hζ2_pos.ne'
      have hcancel : ((α ^ 2 - ζ ^ 2) / ζ ^ 2) * ζ ^ 2 = α ^ 2 - ζ ^ 2 := by
        field_simp [hζ2_ne]
      nlinarith
  have hstep_lyap := lyapunov_one_step_bound hk1 hkd hA_comp hδ hW_star hmin hα_pos hα_lt
    hη_pos hη_zero hη_cpo hγ_nn h4B_le_γ traj
  have hstrong : ∀ T : ℕ, ∀ t ≤ T, Matrix.grassmannGeodesicDist (traj.W t) W_star ≤ α := by
    intro T
    induction T with
    | zero =>
      intro t ht
      obtain rfl : t = 0 := Nat.le_zero.mp ht
      exact hinit.trans hζ_lt.le
    | succ T ih =>
      intro t ht
      rcases Nat.of_le_succ ht with hle | rfl
      · exact ih t hle
      · have htele_lyap :
            lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W (T + 1)) γ -
              lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W 0) γ =
              ∑ t ∈ Finset.range (T + 1),
                (lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W (t + 1)) γ -
                  lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W t) γ) := by
          induction (T + 1) with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, ← ihm]; ring
        have hsum_step :
            lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W (T + 1)) γ -
              lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W 0) γ ≤
              ∑ t ∈ Finset.range (T + 1),
                (-(γ / 4) * η * ‖traj.G t‖ ^ 2 +
                  (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
                    ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2) := by
          rw [htele_lyap]
          exact Finset.sum_le_sum fun t ht_mem ↦
            hstep_lyap t (ih t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)))
        have hcount := sum_Ico_delay_le (T + 1) τ (fun s ↦ ‖traj.G s‖ ^ 2)
          (fun _ ↦ sq_nonneg _)
        have hcoeff_nn : 0 ≤ (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 := by positivity
        have hsum_bound :
            ∑ t ∈ Finset.range (T + 1),
              (-(γ / 4) * η * ‖traj.G t‖ ^ 2 +
                (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
                  ∑ s ∈ Finset.Ico (t - τ) t, ‖traj.G s‖ ^ 2) ≤
            -(γ / 4 * η - (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 3) *
              ∑ t ∈ Finset.range (T + 1), ‖traj.G t‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have h1 := mul_le_mul_of_nonpos_left hcount (neg_nonpos.mpr hcoeff_nn)
          have h2 := mul_le_mul_of_nonneg_left hcount hcoeff_nn
          have hlin :
              -(γ / 4) * η * ∑ t ∈ Finset.range (T + 1), ‖traj.G t‖ ^ 2 +
                (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) * η ^ 3 *
                  ((τ : ℝ) * ∑ t ∈ Finset.range (T + 1), ‖traj.G t‖ ^ 2) =
              -(γ / 4 * η - (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 3) *
                ∑ t ∈ Finset.range (T + 1), ‖traj.G t‖ ^ 2 := by ring
          linarith
        have hnet_nn :
            0 ≤ γ / 4 * η - (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 3 := by
          have hid :
              γ / 4 * η - (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 3 =
                η * (γ * (1 / 4 - 144 * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) -
                  basinA δ α * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 2) := by ring
          rw [hid]
          exact mul_nonneg hη_pos.le (sub_nonneg.mpr hγ_delay)
        have hlyap_mono :
            lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W (T + 1)) γ ≤
              lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W 0) γ := by
          have hrhs_le :
              -(γ / 4 * η - (144 * γ + basinA δ α) * ν_avg ^ 2 * (τ : ℝ) ^ 2 * η ^ 3) *
                ∑ t ∈ Finset.range (T + 1), ‖traj.G t‖ ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnet_nn)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          linarith
        have hW0 := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt 0
        have hWT1 := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt (T + 1)
        have hgap0_nn := totalObj_sub_optObjValue_nonneg hk1 hkd hA hW0
        have hgapT1_nn := totalObj_sub_optObjValue_nonneg hk1 hkd hA hWT1
        obtain ⟨_, hgap0_hi⟩ :=
          totalObj_sub_optObjValue_geodesic_bounds_of_isMin hk1 hkd hA hδ hW_star hmin hW0
        have hdist_sq_T1 :
            Matrix.grassmannGeodesicDistSq (traj.W (T + 1)) W_star ≤
              (1 + ν * γ) * Matrix.grassmannGeodesicDistSq (traj.W 0) W_star := by
          have h1 :
              Matrix.grassmannGeodesicDistSq (traj.W (T + 1)) W_star ≤
                lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W (T + 1)) γ := by
            rw [lyapunovVal_def]
            linarith [mul_nonneg hγ_nn hgapT1_nn]
          have h2 :
              lyapunovVal (le_of_lt hkd) A_comp hA W_star (traj.W 0) γ ≤
                (1 + ν * γ) * Matrix.grassmannGeodesicDistSq (traj.W 0) W_star := by
            rw [lyapunovVal_def]
            have h3 := mul_le_mul_of_nonneg_left hgap0_hi hγ_nn
            linarith
          linarith
        have hinit_sq : Matrix.grassmannGeodesicDistSq (traj.W 0) W_star ≤ ζ ^ 2 := by
          rw [← Matrix.sq_grassmannGeodesicDist]
          exact pow_le_pow_left₀ (Matrix.grassmannGeodesicDist_nonneg _ _) hinit 2
        have hT1_sq : Matrix.grassmannGeodesicDist (traj.W (T + 1)) W_star ^ 2 ≤ α ^ 2 := by
          rw [Matrix.sq_grassmannGeodesicDist]
          calc
            Matrix.grassmannGeodesicDistSq (traj.W (T + 1)) W_star
                ≤ (1 + ν * γ) * Matrix.grassmannGeodesicDistSq (traj.W 0) W_star := hdist_sq_T1
            _ ≤ (1 + ν * γ) * ζ ^ 2 := mul_le_mul_of_nonneg_left hinit_sq (by positivity)
            _ ≤ α ^ 2 := hcompat
        have habs : |Matrix.grassmannGeodesicDist (traj.W (T + 1)) W_star| ≤ |α| :=
          sq_le_sq.mp hT1_sq
        rwa [abs_of_nonneg (Matrix.grassmannGeodesicDist_nonneg _ _),
          abs_of_pos hα_pos] at habs
  exact fun t ↦ hstrong t t le_rfl

/-- Under the hypotheses of `lyapunov_basin_invariance`, every iterate `W^t` lies in the
angular neighborhood `𝒱_α = { W ∈ St(d, k) : θ_k(W, W*) ≤ α }`. -/
theorem mem_angularNeighborhood_of_basin_invariance {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    {ζ α η : ℝ} (hζ_nn : 0 ≤ ζ) (hζ_lt : ζ < α) (hα_lt : α < Real.pi / 2)
    (hη_pos : 0 < η)
    (hη_zero : η ≤ etaZero (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp) k)
    (hη_cpo : η ≤ 1 / (4 * avgSpectralSpread (by omega) hA_comp * cPo k * Real.sqrt k))
    (hη_tau : η ≤ 1 / (24 * avgSpectralSpread (by omega) hA_comp * ((τ : ℝ) + 1)))
    (hη_comp : AdmissibleEtaComp (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp)
      (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ ζ α η)
    (traj : GrassiaTrajectory d k n A_comp η τ)
    (hinit : Matrix.grassmannGeodesicDist (traj.W 0) W_star ≤ ζ) (t : ℕ) :
    traj.W t ∈ angularNeighborhood W_star α := by
  have hd : 0 < d := by omega
  have hη_half : η ≤ 1 / (2 * avgSpectralSpread hd hA_comp) :=
    hη_zero.trans (by rw [etaZero_def]; exact min_le_left _ _)
  obtain ⟨_, hη_lt⟩ := eta_half_lt_inv hη_pos hη_half
  have hWt := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt t
  have hdist := lyapunov_basin_invariance hk1 hkd hA_comp hδ hW_star hmin hζ_nn hζ_lt hα_lt
    hη_pos hη_zero hη_cpo hη_tau hη_comp traj hinit t
  rw [mem_angularNeighborhood_iff]
  refine ⟨hWt, ?_⟩
  exact (principalAngle_le_grassmannGeodesicDist (traj.W t) W_star ⟨k - 1, by omega⟩).trans hdist

end BasinInvarianceTheorem

end

end Papers.arxiv_2608_04406
