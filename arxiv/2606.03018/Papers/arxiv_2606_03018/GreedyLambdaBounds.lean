module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongju Park, Zhenyao Ye, Shuo Chen, "A Fast
   Screening Approach for High-dimensional Outcomes and High-dimensional Predictors",
   arXiv:2606.03018 (v1), https://arxiv.org/abs/2606.03018. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03018.GreedyAlgorithm
public import Papers.arxiv_2606_03018.BipartiteDensity

import Mathlib.Tactic

/-!
# Deterministic Anti-Concentration, Exact Signal Recovery, and $\lambda$-Density Bounds

Formalizes Sections 6.10–6.11 of Park, Ye, and Chen (`arXiv:2606.03018v1`) in standard Lean
axioms: deterministic anti-concentration for hard-thresholded correlations with
$0 < \varepsilon \le \frac{\eta - 1}{\eta} \rho_0$, deterministic preservation and exact recovery
of latent signal sets along greedy exclusion trajectories, $\lambda$-density superset and subset
threshold comparisons, threshold monotonicity on $(1, \infty)$, and the Section 6.11 errata
counterexamples.
-/

public section

open scoped BigOperators
namespace Papers.arxiv_2606_03018
noncomputable section

/-! ### Section 6.10: Deterministic Anti-Concentration and Exact Signal-Set Recovery -/

theorem truncCorr_gt_of_signal {ρ₀ η ε r r' : ℝ}
    (hη : 0 < η) (hε : ε ≤ (η - 1) / η * ρ₀) (hr : ρ₀ ≤ |r|) (hconc : |r' - r| < ρ₀ / η) :
    (η - 1) / η * ρ₀ < truncCorr ε r' := by
  have htri : |r| - |r' - r| ≤ |r'| := by
    have := abs_sub_abs_le_abs_sub r r'; linarith [abs_sub_comm r' r]
  have hid : (η - 1) / η * ρ₀ = ρ₀ - ρ₀ / η := by have : η ≠ 0 := hη.ne'; field_simp
  have hgt : (η - 1) / η * ρ₀ < |r'| := by linarith
  rw [truncCorr_of_gt (lt_of_le_of_lt hε hgt)]; exact hgt

theorem truncCorr_lt_of_noise {ρ₀ η ε r r' : ℝ}
    (hρ₀ : 0 < ρ₀) (hη : 0 < η) (hr : r = 0) (hconc : |r' - r| < ρ₀ / η) :
    truncCorr ε r' < 1 / η * ρ₀ := by
  rw [hr, sub_zero] at hconc
  have h1 : |r'| < 1 / η * ρ₀ := by linarith [show 1 / η * ρ₀ = ρ₀ / η by ring]
  exact (truncCorr_le_abs ε r').trans_lt (by have := mul_pos hρ₀ hη; exact h1)

theorem truncCorr_eq_zero_of_noise_le_eps {ρ₀ η ε r r' : ℝ}
    (hr : r = 0) (hconc : |r' - r| < ρ₀ / η) (hε : ρ₀ / η ≤ ε) : truncCorr ε r' = 0 := by
  rw [hr, sub_zero] at hconc; exact truncCorr_of_le (le_of_lt (hconc.trans_le hε))

theorem signal_row_sum_sub_gt {p q q₀ : ℕ} {ρ₀ η ε : ℝ}
    {R ρ : Fin p → Fin q → ℝ} {I_X : Finset (Fin p)} {I_Y : Finset (Fin q)}
    (hq₀ : I_Y.card = q₀) (hq₀_pos : 0 < q₀) (hη : 0 < η) (hε : ε ≤ (η - 1) / η * ρ₀)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0)
    (h_conc : ∀ i j, |R i j - ρ i j| < ρ₀ / η) {i₁ i₂ : Fin p} (hi₁ : i₁ ∈ I_X) (hi₂ : i₂ ∉ I_X) :
    (q₀ : ℝ) * ((η - 2) / η * ρ₀) < ∑ j ∈ I_Y, (truncCorr ε (R i₁ j) - truncCorr ε (R i₂ j)) := by
  obtain ⟨j₀, _⟩ := Finset.card_pos.mp (hq₀ ▸ hq₀_pos)
  have hρ₀ : 0 < ρ₀ :=
    ((div_pos_iff.mp (lt_of_le_of_lt (abs_nonneg _) (h_conc i₁ j₀))).resolve_right
      (fun h ↦ by linarith)).1
  refine (?_ : (q₀ : ℝ) * ((η - 2) / η * ρ₀) = ∑ _j ∈ I_Y, ((η - 2) / η * ρ₀)).trans_lt
    (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hq₀ ▸ hq₀_pos)) (fun j hj ↦ ?_))
  · rw [Finset.sum_const, hq₀, nsmul_eq_mul]
  · have h1 := truncCorr_gt_of_signal hη hε (h_sig i₁ hi₁ j hj) (h_conc i₁ j)
    have h2 := truncCorr_lt_of_noise (ε := ε) hρ₀ hη (h_noise i₂ j (Or.inl hi₂)) (h_conc i₂ j)
    have hdiff : (η - 2) / η * ρ₀ = (η - 1) / η * ρ₀ - 1 / η * ρ₀ := by
      have : η ≠ 0 := hη.ne'; field_simp; ring
    linarith

theorem signal_col_sum_sub_gt {p q p₀ : ℕ} {ρ₀ η ε : ℝ}
    {R ρ : Fin p → Fin q → ℝ} {I_X : Finset (Fin p)} {I_Y : Finset (Fin q)}
    (hp₀ : I_X.card = p₀) (hp₀_pos : 0 < p₀) (hη : 0 < η) (hε : ε ≤ (η - 1) / η * ρ₀)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0)
    (h_conc : ∀ i j, |R i j - ρ i j| < ρ₀ / η) {j₁ j₂ : Fin q} (hj₁ : j₁ ∈ I_Y) (hj₂ : j₂ ∉ I_Y) :
    (p₀ : ℝ) * ((η - 2) / η * ρ₀) < ∑ i ∈ I_X, (truncCorr ε (R i j₁) - truncCorr ε (R i j₂)) := by
  obtain ⟨i₀, _⟩ := Finset.card_pos.mp (hp₀ ▸ hp₀_pos)
  have hρ₀ : 0 < ρ₀ :=
    ((div_pos_iff.mp (lt_of_le_of_lt (abs_nonneg _) (h_conc i₀ j₁))).resolve_right
      (fun h ↦ by linarith)).1
  refine (?_ : (p₀ : ℝ) * ((η - 2) / η * ρ₀) = ∑ _i ∈ I_X, ((η - 2) / η * ρ₀)).trans_lt
    (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hp₀ ▸ hp₀_pos)) (fun i hi ↦ ?_))
  · rw [Finset.sum_const, hp₀, nsmul_eq_mul]
  · have h1 := truncCorr_gt_of_signal hη hε (h_sig i hi j₁ hj₁) (h_conc i j₁)
    have h2 := truncCorr_lt_of_noise (ε := ε) hρ₀ hη (h_noise i j₂ (Or.inr hj₂)) (h_conc i j₂)
    have hdiff : (η - 2) / η * ρ₀ = (η - 1) / η * ρ₀ - 1 / η * ρ₀ := by
      have : η ≠ 0 := hη.ne'; field_simp; ring
    linarith

theorem activeRowSum_noise_lt_signal {U V : Type*} [DecidableEq V] (W : U → V → ℝ)
    (I_Y V_t : Finset V) (hIY : I_Y ⊆ V_t) {B : ℝ} {i₁ i₂ : U}
    (h_sig : B < ∑ j ∈ I_Y, (W i₁ j - W i₂ j))
    (h_noise : |∑ j ∈ V_t \ I_Y, (W i₁ j - W i₂ j)| ≤ B) :
    activeRowSum W V_t i₂ < activeRowSum W V_t i₁ := by
  have hdecomp := activeRowSum_sub_decomp W V_t I_Y i₁ i₂
  rw [Finset.inter_eq_right.mpr hIY] at hdecomp; linarith [(abs_le.mp h_noise).1]

theorem activeColSum_noise_lt_signal {U V : Type*} [DecidableEq U] (W : U → V → ℝ)
    (I_X U_t : Finset U) (hIX : I_X ⊆ U_t) {B : ℝ} {j₁ j₂ : V}
    (h_sig : B < ∑ i ∈ I_X, (W i j₁ - W i j₂))
    (h_noise : |∑ i ∈ U_t \ I_X, (W i j₁ - W i j₂)| ≤ B) :
    activeColSum W U_t j₂ < activeColSum W U_t j₁ := by
  have hdecomp := activeColSum_sub_decomp W U_t I_X j₁ j₂
  rw [Finset.inter_eq_right.mpr hIX] at hdecomp; linarith [(abs_le.mp h_noise).1]

theorem greedy_trajectory_preserves_signal_sets {p q p₀ q₀ p_target q_target T : ℕ}
    (W : Fin p → Fin q → ℝ) (I_X U_init : Finset (Fin p)) (I_Y V_init : Finset (Fin q))
    (traj : GreedyExclusionTrajectory W U_init V_init p_target q_target T)
    (hp₀ : I_X.card = p₀) (hq₀ : I_Y.card = q₀)
    (hp_target : p₀ ≤ p_target) (hq_target : q₀ ≤ q_target)
    (hIX : I_X ⊆ U_init) (hIY : I_Y ⊆ V_init)
    (h_row_sig : ∀ i₁ ∈ I_X, ∀ i₂ ∉ I_X, (q₀ : ℝ) < ∑ j ∈ I_Y, (W i₁ j - W i₂ j))
    (h_col_sig : ∀ j₁ ∈ I_Y, ∀ j₂ ∉ I_Y, (p₀ : ℝ) < ∑ i ∈ I_X, (W i j₁ - W i j₂))
    (h_row_diff : ∀ (t : Fin (T + 1)) (i₁ i₂ : Fin p),
      |∑ j ∈ traj.V t \ I_Y, (W i₁ j - W i₂ j)| ≤ (q₀ : ℝ))
    (h_col_diff : ∀ (t : Fin (T + 1)) (j₁ j₂ : Fin q),
      |∑ i ∈ traj.U t \ I_X, (W i j₁ - W i j₂)| ≤ (p₀ : ℝ))
    (t : Fin (T + 1)) : I_X ⊆ traj.U t ∧ I_Y ⊆ traj.V t := by
  induction t using Fin.induction with
  | zero => rw [traj.init_U, traj.init_V]; exact ⟨hIX, hIY⟩
  | succ k ih =>
    obtain ⟨hIX_k, hIY_k⟩ := ih
    rcases (isGreedyExclusionStep_iff W p_target q_target (traj.U k.castSucc) (traj.V k.castSucc)
        (traj.U k.succ) (traj.V k.succ)).mp (traj.step k) with
      ⟨hU_gt, u_t, hu_min, _, hU_next, hV_next⟩ | ⟨hV_gt, v_t, hv_min, _, hU_next, hV_next⟩
    · rw [hU_next, hV_next]
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hIX_k, hp₀]; omega)
      rw [Finset.mem_sdiff] at hi₂
      have hu_not : u_t ∉ I_X := fun hu_in ↦ by
        have hlt := activeRowSum_noise_lt_signal W I_Y (traj.V k.castSucc) hIY_k
          (h_row_sig u_t hu_in i₂ hi₂.2) (h_row_diff k.castSucc u_t i₂)
        linarith [hu_min.le i₂ hi₂.1]
      exact ⟨fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦ hu_not (h ▸ hi), hIX_k hi⟩, hIY_k⟩
    · rw [hU_next, hV_next]
      obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hIY_k, hq₀]; omega)
      rw [Finset.mem_sdiff] at hj₂
      have hv_not : v_t ∉ I_Y := fun hv_in ↦ by
        have hlt := activeColSum_noise_lt_signal W I_X (traj.U k.castSucc) hIX_k
          (h_col_sig v_t hv_in j₂ hj₂.2) (h_col_diff k.castSucc v_t j₂)
        linarith [hv_min.le j₂ hj₂.1]
      exact ⟨hIX_k, fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv_not (h ▸ hj), hIY_k hj⟩⟩

private theorem col_norm_lt_row_norm_when_U_eq_signal {p q p₀ q₀ : ℕ} {ρ₀ η : ℝ}
    (W : Fin p → Fin q → ℝ) (I_X : Finset (Fin p)) (I_Y V_k : Finset (Fin q))
    (hp₀ : I_X.card = p₀) (hp₀_pos : 1 ≤ p₀) (hq₀ : I_Y.card = q₀) (hq₀_pos : 1 ≤ q₀)
    (hIY : I_Y ⊆ V_k) (hV_gt : q₀ < V_k.card) (hρ₀ : 0 < ρ₀) (hη : 3 < η)
    (h_sig_entry : ∀ i ∈ I_X, ∀ j ∈ I_Y, (η - 1) / η * ρ₀ < W i j)
    (h_noise_entry : ∀ i ∈ I_X, ∀ j ∉ I_Y, W i j < 1 / η * ρ₀)
    (h_row_diff : ∀ i₁ i₂ : Fin p, |∑ j ∈ V_k \ I_Y, (W i₁ j - W i₂ j)| ≤
      (q₀ : ℝ) * ((η - 2) / η * ρ₀))
    {u_t : Fin p} (hu_mem : u_t ∈ I_X) {v_t : Fin q} (hv_min : IsGreedyColMinimizer W I_X V_k v_t) :
    activeColSum W I_X v_t / (I_X.card : ℝ) < activeRowSum W V_k u_t / (V_k.card : ℝ) := by
  let d : ℕ := V_k.card - q₀
  have hd_pos : 0 < d := by omega
  have hd_cast_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hp₀_cast_pos : (0 : ℝ) < (p₀ : ℝ) := Nat.cast_pos.mpr hp₀_pos
  have hq₀_cast_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
  have hV_eq : (V_k.card : ℝ) = (q₀ : ℝ) + (d : ℝ) := by
    exact_mod_cast (by omega : V_k.card = q₀ + d)
  have hV_pos : (0 : ℝ) < (V_k.card : ℝ) := by linarith
  have hη_ne : η ≠ 0 := by linarith
  let S_noise : ℝ := ∑ i ∈ I_X, ∑ v ∈ V_k \ I_Y, W i v
  have h_sdiff_card : (V_k \ I_Y).card = d := by rw [Finset.card_sdiff_of_subset hIY, hq₀]
  have h_col_avg : (d : ℝ) * activeColSum W I_X v_t ≤ S_noise := by
    have h1 : (d : ℝ) * activeColSum W I_X v_t ≤ ∑ v ∈ V_k \ I_Y, activeColSum W I_X v := by
      rw [← h_sdiff_card, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun v hv ↦ hv_min.le v (Finset.mem_sdiff.mp hv).1)
    have h2 : ∑ v ∈ V_k \ I_Y, activeColSum W I_X v = S_noise := by
      simp only [activeColSum_def, S_noise]; exact Finset.sum_comm
    linarith
  have hS_noise_lt : S_noise < (p₀ : ℝ) * (d : ℝ) * (ρ₀ / η) := by
    refine (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hp₀ ▸ hp₀_pos))
      (g := fun _ ↦ (d : ℝ) * (ρ₀ / η)) (fun i hi ↦ ?_)).trans_eq ?_
    · refine (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (h_sdiff_card ▸ hd_pos))
        (g := fun _ ↦ ρ₀ / η) (fun v hv ↦ ?_)).trans_eq ?_
      · have := h_noise_entry i hi v (Finset.mem_sdiff.mp hv).2
        linarith [show 1 / η * ρ₀ = ρ₀ / η by ring]
      · rw [Finset.sum_const, h_sdiff_card, nsmul_eq_mul]
    · rw [Finset.sum_const, hp₀, nsmul_eq_mul]; ring
  let A : ℝ := ∑ v ∈ V_k \ I_Y, W u_t v
  have hS_noise_le_A : S_noise ≤ (p₀ : ℝ) * (A + (q₀ : ℝ) * ((η - 2) / η * ρ₀)) := by
    refine (Finset.sum_le_sum (g :=
      fun _ ↦ A + (q₀ : ℝ) * ((η - 2) / η * ρ₀)) (fun i _ ↦ ?_)).trans_eq ?_
    · have := (abs_le.mp (h_row_diff i u_t)).2; rw [Finset.sum_sub_distrib] at this; linarith
    · rw [Finset.sum_const, hp₀, nsmul_eq_mul]
  have h_row_gt : (q₀ : ℝ) * ((η - 1) / η * ρ₀) + A < activeRowSum W V_k u_t := by
    have hsplit : activeRowSum W V_k u_t = (∑ j ∈ I_Y, W u_t j) + A := by
      simp only [activeRowSum_def, A]; linarith [Finset.sum_sdiff hIY (f := fun j ↦ W u_t j)]
    have hsig_sum : (q₀ : ℝ) * ((η - 1) / η * ρ₀) < ∑ j ∈ I_Y, W u_t j := by
      refine (?_ : (q₀ : ℝ) * ((η - 1) / η * ρ₀) = ∑ _j ∈ I_Y, ((η - 1) / η * ρ₀)).trans_lt
        (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hq₀ ▸ hq₀_pos))
          (fun j hj ↦ h_sig_entry u_t hu_mem j hj))
      rw [Finset.sum_const, hq₀, nsmul_eq_mul]
    linarith
  rw [hp₀]
  by_cases hA_case : ((d : ℝ) - (q₀ : ℝ) * (η - 2)) * (ρ₀ / η) ≤ A
  · have hcol_lt_rho : activeColSum W I_X v_t / (p₀ : ℝ) < ρ₀ / η := by
      rw [div_lt_iff₀ hp₀_cast_pos]; exact lt_of_mul_lt_mul_left (by linarith) hd_cast_pos.le
    have h_row_ge : ρ₀ / η < activeRowSum W V_k u_t / (V_k.card : ℝ) := by
      rw [lt_div_iff₀ hV_pos, hV_eq]
      have hid : (q₀ : ℝ) * ((η - 1) / η * ρ₀) + ((d : ℝ) - (q₀ : ℝ) * (η - 2)) * (ρ₀ / η) =
          ρ₀ / η * ((q₀ : ℝ) + (d : ℝ)) := by field_simp; ring
      linarith
    exact hcol_lt_rho.trans h_row_ge
  · push Not at hA_case
    have hcol_le : activeColSum W I_X v_t / (p₀ : ℝ) ≤
        (A + (q₀ : ℝ) * ((η - 2) / η * ρ₀)) / (d : ℝ) := by
      rw [div_le_div_iff₀ hp₀_cast_pos hd_cast_pos]; nlinarith
    have h_cross : (A + (q₀ : ℝ) * ((η - 2) / η * ρ₀)) / (d : ℝ) <
        ((q₀ : ℝ) * ((η - 1) / η * ρ₀) + A) / (V_k.card : ℝ) := by
      rw [div_lt_div_iff₀ hd_cast_pos hV_pos, hV_eq]
      have hmul := mul_lt_mul_of_pos_left hA_case hq₀_cast_pos
      have hid : (q₀ : ℝ) * (((d : ℝ) - (q₀ : ℝ) * (η - 2)) * (ρ₀ / η)) +
          (q₀ : ℝ) * ((η - 2) / η * ρ₀) * ((q₀ : ℝ) + (d : ℝ)) =
          (q₀ : ℝ) * ((η - 1) / η * ρ₀) * (d : ℝ) := by field_simp; ring
      nlinarith
    exact hcol_le.trans_lt (h_cross.trans ((div_lt_div_iff_of_pos_right hV_pos).mpr h_row_gt))

theorem greedy_trajectory_reaches_exact_signal_sets {p q p₀ q₀ T : ℕ} {ρ₀ η ε : ℝ}
    (R ρ : Fin p → Fin q → ℝ) (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j)) Finset.univ Finset.univ 1 1 T)
    (hp₀ : I_X.card = p₀) (hp₀_pos : 1 ≤ p₀) (hp : p₀ ≤ p)
    (hq₀ : I_Y.card = q₀) (hq₀_pos : 1 ≤ q₀) (hq : q₀ ≤ q) (hT : T = (p - 1) + (q - 1))
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hε : ε ≤ (η - 1) / η * ρ₀)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0)
    (h_conc : ∀ i j, |R i j - ρ i j| < ρ₀ / η)
    (h_col_diff : ∀ (t : Fin (T + 1)) (j₁ j₂ : Fin q),
      |∑ i ∈ traj.U t \ I_X, (truncCorr ε (R i j₁) - truncCorr ε (R i j₂))| ≤
        (p₀ : ℝ) * ((η - 2) / η * ρ₀))
    (h_row_diff : ∀ (t : Fin (T + 1)) (i₁ i₂ : Fin p),
      |∑ j ∈ traj.V t \ I_Y, (truncCorr ε (R i₁ j) - truncCorr ε (R i₂ j))| ≤
        (q₀ : ℝ) * ((η - 2) / η * ρ₀)) :
    (∀ t : Fin (T + 1), (t : ℕ) ≤ (p - p₀) + (q - q₀) → I_X ⊆ traj.U t ∧ I_Y ⊆ traj.V t) ∧
    traj.U ⟨(p - p₀) + (q - q₀), by omega⟩ = I_X ∧
      traj.V ⟨(p - p₀) + (q - q₀), by omega⟩ = I_Y := by
  let W : Fin p → Fin q → ℝ := fun i j ↦ truncCorr ε (R i j)
  have hη_pos : 0 < η := by linarith
  have h_sup : ∀ t : Fin (T + 1), (t : ℕ) ≤ (p - p₀) + (q - q₀) →
      I_X ⊆ traj.U t ∧ I_Y ⊆ traj.V t := by
    intro t
    induction t using Fin.induction with
    | zero =>
      intro _; rw [traj.init_U, traj.init_V]
      exact ⟨Finset.subset_univ I_X, Finset.subset_univ I_Y⟩
    | succ k ih =>
      intro h_le
      have hk_lt : k.1 < (p - p₀) + (q - q₀) := Nat.lt_of_succ_le (by simpa using h_le)
      obtain ⟨hIX_k, hIY_k⟩ := ih (le_of_lt hk_lt)
      have hcard_k := traj.card_add_at k.castSucc
      simp only [Finset.card_univ, Fintype.card_fin, Fin.val_castSucc] at hcard_k
      have hU_ge : p₀ ≤ (traj.U k.castSucc).card := hp₀ ▸ Finset.card_le_card hIX_k
      have hV_ge : q₀ ≤ (traj.V k.castSucc).card := hq₀ ▸ Finset.card_le_card hIY_k
      rcases (isGreedyExclusionStep_iff W 1 1 (traj.U k.castSucc) (traj.V k.castSucc)
          (traj.U k.succ) (traj.V k.succ)).mp (traj.step k) with
        ⟨_, u_t, hu_min_pair, h_cond, hU_next, hV_next⟩ |
        ⟨_, v_t, hv_min_pair, h_cond, hU_next, hV_next⟩
      · rw [hU_next, hV_next]
        have hU_gt : p₀ < (traj.U k.castSucc).card := by
          by_contra hU_not
          have hU_eq : traj.U k.castSucc = I_X :=
            (Finset.eq_of_subset_of_card_le hIX_k (by omega)).symm
          rcases h_cond with hV_le_1 | ⟨v_t, hv_min, h_avg_le⟩
          · omega
          · have hV_gt : q₀ < (traj.V k.castSucc).card := by omega
            have hlt := col_norm_lt_row_norm_when_U_eq_signal W I_X I_Y (traj.V k.castSucc)
              hp₀ hp₀_pos hq₀ hq₀_pos hIY_k hV_gt hρ₀ hη
              (fun i hi j hj ↦ truncCorr_gt_of_signal hη_pos hε (h_sig i hi j hj) (h_conc i j))
              (fun i _ j hj ↦ truncCorr_lt_of_noise hρ₀ hη_pos (h_noise i j (Or.inr hj))
                (h_conc i j))
              (h_row_diff k.castSucc) (hU_eq ▸ hu_min_pair.mem) (by simpa [hU_eq] using hv_min)
            rw [hU_eq] at h_avg_le; linarith
        obtain ⟨i₂, hi₂⟩ :=
          Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hIX_k, hp₀]; omega)
        rw [Finset.mem_sdiff] at hi₂
        have hu_not : u_t ∉ I_X := fun hu_in ↦ by
          have hlt := activeRowSum_noise_lt_signal W I_Y (traj.V k.castSucc) hIY_k
            (signal_row_sum_sub_gt hq₀ hq₀_pos hη_pos hε h_sig h_noise h_conc hu_in hi₂.2)
            (h_row_diff k.castSucc u_t i₂)
          linarith [hu_min_pair.le i₂ hi₂.1]
        exact ⟨fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦ hu_not (h ▸ hi), hIX_k hi⟩, hIY_k⟩
      · rw [hU_next, hV_next]
        have hV_gt : q₀ < (traj.V k.castSucc).card := by
          by_contra hV_not
          have hV_eq : traj.V k.castSucc = I_Y :=
            (Finset.eq_of_subset_of_card_le hIY_k (by omega)).symm
          rcases h_cond with hU_le_1 | ⟨u_t, hu_min, h_avg_le⟩
          · omega
          · have hU_gt : p₀ < (traj.U k.castSucc).card := by omega
            have hu_min' : IsGreedyColMinimizer (fun j i ↦ W i j) I_Y (traj.U k.castSucc) u_t := by
              simpa [isGreedyColMinimizer_iff, isGreedyRowMinimizer_iff, activeColSum_def,
                activeRowSum_def, hV_eq] using hu_min
            have hlt := col_norm_lt_row_norm_when_U_eq_signal (fun j i ↦ W i j) I_Y I_X
              (traj.U k.castSucc) hq₀ hq₀_pos hp₀ hp₀_pos hIX_k hU_gt hρ₀ hη
              (fun j hj i hi ↦ truncCorr_gt_of_signal hη_pos hε (h_sig i hi j hj) (h_conc i j))
              (fun j _ i hi ↦ truncCorr_lt_of_noise hρ₀ hη_pos (h_noise i j (Or.inl hi))
                (h_conc i j))
              (h_col_diff k.castSucc) (hV_eq ▸ hv_min_pair.mem) hu_min'
            rw [hV_eq] at h_avg_le
            simp only [activeColSum_def, activeRowSum_def] at hlt h_avg_le
            linarith
        obtain ⟨j₂, hj₂⟩ :=
          Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hIY_k, hq₀]; omega)
        rw [Finset.mem_sdiff] at hj₂
        have hv_not : v_t ∉ I_Y := fun hv_in ↦ by
          have hlt := activeColSum_noise_lt_signal W I_X (traj.U k.castSucc) hIX_k
            (signal_col_sum_sub_gt hp₀ hp₀_pos hη_pos hε h_sig h_noise h_conc hv_in hj₂.2)
            (h_col_diff k.castSucc v_t j₂)
          linarith [hv_min_pair.le j₂ hj₂.1]
        exact ⟨hIX_k, fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv_not (h ▸ hj), hIY_k hj⟩⟩
  let t_star : Fin (T + 1) := ⟨(p - p₀) + (q - q₀), by omega⟩
  obtain ⟨hIX_star, hIY_star⟩ := h_sup t_star le_rfl
  have hcard_star := traj.card_add_at t_star
  simp only [Finset.card_univ, Fintype.card_fin] at hcard_star
  have h_sum_eq : (traj.U t_star).card + (traj.V t_star).card = p₀ + q₀ := by
    change (traj.U t_star).card + (traj.V t_star).card + ((p - p₀) + (q - q₀)) =
      p + q at hcard_star; omega
  have hU_card_ge : p₀ ≤ (traj.U t_star).card := hp₀ ▸ Finset.card_le_card hIX_star
  have hV_card_ge : q₀ ≤ (traj.V t_star).card := hq₀ ▸ Finset.card_le_card hIY_star
  exact ⟨h_sup, (Finset.eq_of_subset_of_card_le hIX_star (by omega)).symm,
    (Finset.eq_of_subset_of_card_le hIY_star (by omega)).symm⟩

/-! ### Section 6.11: $\lambda$-Density Bounds, Threshold Monotonicity,
  and Errata Counterexamples -/

theorem lambdaDensity_superset_lt_of_lambda_gt
    {p q p₀ q₀ : ℕ} {ρ₀ η lam : ℝ} (W : Fin p → Fin q → ℝ)
    (I_X U_t : Finset (Fin p)) (I_Y V_t : Finset (Fin q))
    (hp₀ : I_X.card = p₀) (hp₀_pos : 0 < p₀) (hq₀ : I_Y.card = q₀) (hq₀_pos : 0 < q₀)
    (hIX : I_X ⊆ U_t) (hIY : I_Y ⊆ V_t) (h_card_gt : p₀ * q₀ < U_t.card * V_t.card)
    (hρ₀ : 0 < ρ₀) (hη : 3 < η)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, (η - 1) / η * ρ₀ < W i j)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → W i j < 1 / η * ρ₀)
    (hlam : Real.log ((η - 2) / (η - 1) +
          1 / (η - 1) * (((U_t.card * V_t.card : ℕ) : ℝ) / ((p₀ * q₀ : ℕ) : ℝ))) /
        Real.log (((U_t.card * V_t.card : ℕ) : ℝ) / ((p₀ * q₀ : ℕ) : ℝ)) < lam) :
    lambdaDensity W lam U_t V_t < lambdaDensity W lam I_X I_Y := by
  let S₁ : ℝ := ∑ x ∈ I_X ×ˢ I_Y, W x.1 x.2
  let S₂ : ℝ := ∑ x ∈ (U_t ×ˢ V_t) \ (I_X ×ˢ I_Y), W x.1 x.2
  let M₀ : ℝ := ((p₀ * q₀ : ℕ) : ℝ)
  let M_t : ℝ := ((U_t.card * V_t.card : ℕ) : ℝ)
  have hM₀_pos : 0 < M₀ := Nat.cast_pos.mpr (Nat.mul_pos hp₀_pos hq₀_pos)
  have hM_lt : M₀ < M_t := Nat.cast_lt.mpr h_card_gt
  have hM_t_pos : 0 < M_t := hM₀_pos.trans hM_lt
  have hη2 : 0 < η - 2 := by linarith
  have hη1 : 0 < η - 1 := by linarith
  have h_log_pos : 0 < Real.log (M_t / M₀) := Real.log_pos ((one_lt_div hM₀_pos).mpr hM_lt)
  have h_prod_sub : I_X ×ˢ I_Y ⊆ U_t ×ˢ V_t := Finset.product_subset_product hIX hIY
  have h_card_I : (I_X ×ˢ I_Y).card = p₀ * q₀ := by rw [Finset.card_product, hp₀, hq₀]
  have hS₁_gt : M₀ * ((η - 1) / η * ρ₀) < S₁ := by
    have hne : (I_X ×ˢ I_Y).Nonempty :=
      Finset.card_pos.mp (by rw [h_card_I]; exact Nat.mul_pos hp₀_pos hq₀_pos)
    refine (?_ : M₀ * ((η - 1) / η * ρ₀) = ∑ _x ∈ I_X ×ˢ I_Y, ((η - 1) / η * ρ₀)).trans_lt
      (Finset.sum_lt_sum_of_nonempty hne
        (fun x hx ↦ by rw [Finset.mem_product] at hx; exact h_sig x.1 hx.1 x.2 hx.2))
    rw [Finset.sum_const, h_card_I, nsmul_eq_mul]
  have hS₁_pos : 0 < S₁ := (mul_pos hM₀_pos (mul_pos (div_pos hη1 (by linarith)) hρ₀)).trans hS₁_gt
  have hS₂_lt : S₂ < (M_t - M₀) * (1 / η * ρ₀) := by
    have h_sdiff_card : ((U_t ×ˢ V_t) \ (I_X ×ˢ I_Y)).card = U_t.card * V_t.card - p₀ * q₀ := by
      rw [Finset.card_sdiff_of_subset h_prod_sub, Finset.card_product, h_card_I]
    refine (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by rw [h_sdiff_card]; omega))
      (g := fun _ ↦ 1 / η * ρ₀) (fun x hx ↦ by
        rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product, not_and_or] at hx
        exact h_noise x.1 x.2 hx.2)).trans_eq ?_
    rw [Finset.sum_const, h_sdiff_card, nsmul_eq_mul, Nat.cast_sub (le_of_lt h_card_gt)]
  have h_sum_ratio : (S₁ + S₂) / S₁ < (η - 2) / (η - 1) + 1 / (η - 1) * (M_t / M₀) := by
    have h_eq1 : (S₁ + S₂) / S₁ = 1 + S₂ / S₁ := by rw [add_div, div_self hS₁_pos.ne']
    have h_eq2 : (η - 2) / (η - 1) + 1 / (η - 1) * (M_t / M₀) =
        1 + ((M_t - M₀) * (1 / η * ρ₀)) / (M₀ * ((η - 1) / η * ρ₀)) := by
      have h1 : η ≠ 0 := by linarith
      have h2 : η - 1 ≠ 0 := hη1.ne'
      have h3 : ρ₀ ≠ 0 := hρ₀.ne'
      have h4 : M₀ ≠ 0 := hM₀_pos.ne'
      field_simp; ring
    rw [h_eq1, h_eq2]
    have h_num_pos : 0 < (M_t - M₀) * (1 / η * ρ₀) :=
      mul_pos (sub_pos.mpr hM_lt) (mul_pos (div_pos one_pos (by linarith)) hρ₀)
    have h_den_pos : 0 < M₀ * ((η - 1) / η * ρ₀) :=
      mul_pos hM₀_pos (mul_pos (div_pos hη1 (by linarith)) hρ₀)
    linarith [(div_lt_div_of_pos_right hS₂_lt hS₁_pos).trans
      (div_lt_div_of_pos_left h_num_pos h_den_pos hS₁_gt)]
  have h_rhs_pos : 0 < (η - 2) / (η - 1) + 1 / (η - 1) * (M_t / M₀) :=
    add_pos (div_pos hη2 hη1) (mul_pos (div_pos one_pos hη1) (div_pos hM_t_pos hM₀_pos))
  have h_rpow_gt : (η - 2) / (η - 1) + 1 / (η - 1) * (M_t / M₀) < (M_t / M₀) ^ lam := by
    rw [← Real.exp_log h_rhs_pos, Real.rpow_def_of_pos (div_pos hM_t_pos hM₀_pos),
      mul_comm (Real.log (M_t / M₀)) lam]
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ h_log_pos).mp hlam)
  have h_tot_lt : (S₁ + S₂) / S₁ < M_t ^ lam / M₀ ^ lam := by
    rw [← Real.div_rpow hM_t_pos.le hM₀_pos.le]; exact h_sum_ratio.trans h_rpow_gt
  have hM_t_pow_pos : 0 < M_t ^ lam := Real.rpow_pos_of_pos hM_t_pos lam
  have hM₀_pow_pos : 0 < M₀ ^ lam := Real.rpow_pos_of_pos hM₀_pos lam
  have h_sum_split : rectWeight W U_t V_t = S₁ + S₂ := by
    rw [rectWeight_def, ← Finset.sum_product']
    linarith [Finset.sum_sdiff h_prod_sub (f := fun x : Fin p × Fin q ↦ W x.1 x.2)]
  have h_sum_I : rectWeight W I_X I_Y = S₁ := by rw [rectWeight_def, ← Finset.sum_product']
  rw [lambdaDensity_def, lambdaDensity_def, rectArea_def, rectArea_def,
    h_sum_split, h_sum_I, hp₀, hq₀]
  change (S₁ + S₂) / M_t ^ lam < S₁ / M₀ ^ lam
  rw [div_lt_div_iff₀ hM_t_pow_pos hM₀_pow_pos]
  linarith [(div_lt_div_iff₀ hS₁_pos hM₀_pow_pos).mp h_tot_lt]

theorem lambdaDensity_superset_lt_of_noise_zero
    {p q p₀ q₀ : ℕ} {lam : ℝ} (W : Fin p → Fin q → ℝ)
    (I_X U_t : Finset (Fin p)) (I_Y V_t : Finset (Fin q))
    (hp₀ : I_X.card = p₀) (hp₀_pos : 0 < p₀) (hq₀ : I_Y.card = q₀) (hq₀_pos : 0 < q₀)
    (hIX : I_X ⊆ U_t) (hIY : I_Y ⊆ V_t) (h_card_gt : p₀ * q₀ < U_t.card * V_t.card)
    (h_sig_pos : 0 < rectWeight W I_X I_Y)
    (h_noise_zero : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → W i j = 0)
    (hlam : 0 < lam) : lambdaDensity W lam U_t V_t < lambdaDensity W lam I_X I_Y := by
  have h_prod_sub : I_X ×ˢ I_Y ⊆ U_t ×ˢ V_t := Finset.product_subset_product hIX hIY
  have h_sdiff_zero : ∑ x ∈ (U_t ×ˢ V_t) \ (I_X ×ˢ I_Y), W x.1 x.2 = 0 := by
    refine Finset.sum_eq_zero (fun x hx ↦ ?_)
    rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product, not_and_or] at hx
    exact h_noise_zero x.1 x.2 hx.2
  have h_sum_eq : rectWeight W U_t V_t = rectWeight W I_X I_Y := by
    rw [rectWeight_def, rectWeight_def, ← Finset.sum_product', ← Finset.sum_product']
    linarith [Finset.sum_sdiff h_prod_sub (f := fun x : Fin p × Fin q ↦ W x.1 x.2)]
  rw [lambdaDensity_def, lambdaDensity_def, rectArea_def, rectArea_def, h_sum_eq, hp₀, hq₀]
  have hM₀_pos : (0 : ℝ) < ((p₀ * q₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp₀_pos hq₀_pos)
  exact div_lt_div_of_pos_left h_sig_pos (Real.rpow_pos_of_pos hM₀_pos lam)
    (Real.rpow_lt_rpow hM₀_pos.le (Nat.cast_lt.mpr h_card_gt) hlam)

theorem lambdaDensity_subset_lt_of_lambda_lt
    {p q p₀ q₀ : ℕ} {ρ₀ η w lam : ℝ} (W : Fin p → Fin q → ℝ)
    (I_X J_X : Finset (Fin p)) (I_Y J_Y : Finset (Fin q))
    (hp₀ : I_X.card = p₀) (hq₀ : I_Y.card = q₀) (hJX : J_X ⊆ I_X) (hJY : J_Y ⊆ I_Y)
    (hJX_pos : 0 < J_X.card) (hJY_pos : 0 < J_Y.card) (h_card_lt : J_X.card * J_Y.card < p₀ * q₀)
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hw : 1 ≤ w)
    (h_sig_lower : ∀ i ∈ I_X, ∀ j ∈ I_Y, (η - 1) / η * ρ₀ ≤ W i j)
    (h_sig_upper : ∀ i ∈ J_X, ∀ j ∈ J_Y, W i j ≤ (η + w) / η * ρ₀)
    (hlam : lam < Real.log ((w + 1) / (η + w) +
        (η - 1) / (η + w) * (((p₀ * q₀ : ℕ) : ℝ) / ((J_X.card * J_Y.card : ℕ) : ℝ))) /
      Real.log (((p₀ * q₀ : ℕ) : ℝ) / ((J_X.card * J_Y.card : ℕ) : ℝ))) :
    lambdaDensity W lam J_X J_Y < lambdaDensity W lam I_X I_Y := by
  let S₃ : ℝ := ∑ x ∈ J_X ×ˢ J_Y, W x.1 x.2
  let S_rem : ℝ := ∑ x ∈ (I_X ×ˢ I_Y) \ (J_X ×ˢ J_Y), W x.1 x.2
  let M₀ : ℝ := ((p₀ * q₀ : ℕ) : ℝ)
  let M' : ℝ := ((J_X.card * J_Y.card : ℕ) : ℝ)
  have hM'_pos : 0 < M' := Nat.cast_pos.mpr (Nat.mul_pos hJX_pos hJY_pos)
  have hM_lt : M' < M₀ := Nat.cast_lt.mpr h_card_lt
  have hM₀_pos : 0 < M₀ := hM'_pos.trans hM_lt
  have hη1 : 0 < η - 1 := by linarith
  have hηw : 0 < η + w := by linarith
  have hw1 : 0 < w + 1 := by linarith
  have h_log_pos : 0 < Real.log (M₀ / M') := Real.log_pos ((one_lt_div hM'_pos).mpr hM_lt)
  have h_prod_sub : J_X ×ˢ J_Y ⊆ I_X ×ˢ I_Y := Finset.product_subset_product hJX hJY
  have h_card_I : (I_X ×ˢ I_Y).card = p₀ * q₀ := by rw [Finset.card_product, hp₀, hq₀]
  have h_card_J : (J_X ×ˢ J_Y).card = J_X.card * J_Y.card := Finset.card_product J_X J_Y
  have hS₃_pos : 0 < S₃ := by
    have h_low : M' * ((η - 1) / η * ρ₀) ≤ S₃ := by
      refine (?_ : M' * ((η - 1) / η * ρ₀) = ∑ _x ∈ J_X ×ˢ J_Y, ((η - 1) / η * ρ₀)).trans_le
        (Finset.sum_le_sum (fun x hx ↦ by
          rw [Finset.mem_product] at hx; exact h_sig_lower x.1 (hJX hx.1) x.2 (hJY hx.2)))
      rw [Finset.sum_const, h_card_J, nsmul_eq_mul]
    exact (mul_pos hM'_pos (mul_pos (div_pos hη1 (by linarith)) hρ₀)).trans_le h_low
  have hS₃_le : S₃ ≤ M' * ((η + w) / η * ρ₀) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (η + w) / η * ρ₀) (fun x hx ↦ by
      rw [Finset.mem_product] at hx; exact h_sig_upper x.1 hx.1 x.2 hx.2)).trans_eq ?_
    rw [Finset.sum_const, h_card_J, nsmul_eq_mul]
  have hS_rem_ge : (M₀ - M') * ((η - 1) / η * ρ₀) ≤ S_rem := by
    have h_sdiff_card : ((I_X ×ˢ I_Y) \ (J_X ×ˢ J_Y)).card = p₀ * q₀ - J_X.card * J_Y.card := by
      rw [Finset.card_sdiff_of_subset h_prod_sub, h_card_I, h_card_J]
    refine (?_ : (M₀ - M') * ((η - 1) / η * ρ₀) =
      ∑ _x ∈ (I_X ×ˢ I_Y) \ (J_X ×ˢ J_Y), ((η - 1) / η * ρ₀)).trans_le
        (Finset.sum_le_sum (fun x hx ↦ by
          rw [Finset.mem_sdiff, Finset.mem_product] at hx; exact h_sig_lower x.1 hx.1.1 x.2 hx.1.2))
    rw [Finset.sum_const, h_sdiff_card, nsmul_eq_mul, Nat.cast_sub (le_of_lt h_card_lt)]
  have h_sum_ratio : (w + 1) / (η + w) + (η - 1) / (η + w) * (M₀ / M') ≤ (S₃ + S_rem) / S₃ := by
    have h_eq1 : (S₃ + S_rem) / S₃ = 1 + S_rem / S₃ := by rw [add_div, div_self hS₃_pos.ne']
    have h_eq2 : (w + 1) / (η + w) + (η - 1) / (η + w) * (M₀ / M') =
        1 + ((M₀ - M') * ((η - 1) / η * ρ₀)) / (M' * ((η + w) / η * ρ₀)) := by
      have h1 : η ≠ 0 := by linarith
      have h2 : η + w ≠ 0 := hηw.ne'
      have h3 : ρ₀ ≠ 0 := hρ₀.ne'
      have h4 : M' ≠ 0 := hM'_pos.ne'
      field_simp; ring
    rw [h_eq1, h_eq2]
    have h_num_pos : 0 < (M₀ - M') * ((η - 1) / η * ρ₀) :=
      mul_pos (sub_pos.mpr hM_lt) (mul_pos (div_pos hη1 (by linarith)) hρ₀)
    linarith [(div_le_div_of_nonneg_left h_num_pos.le hS₃_pos hS₃_le).trans
      (div_le_div_of_nonneg_right hS_rem_ge hS₃_pos.le)]
  have h_rhs_pos : 0 < (w + 1) / (η + w) + (η - 1) / (η + w) * (M₀ / M') :=
    add_pos (div_pos hw1 hηw) (mul_pos (div_pos hη1 hηw) (div_pos hM₀_pos hM'_pos))
  have h_rpow_lt : (M₀ / M') ^ lam < (w + 1) / (η + w) + (η - 1) / (η + w) * (M₀ / M') := by
    rw [← Real.exp_log h_rhs_pos, Real.rpow_def_of_pos (div_pos hM₀_pos hM'_pos),
      mul_comm (Real.log (M₀ / M')) lam]
    exact Real.exp_lt_exp.mpr ((lt_div_iff₀ h_log_pos).mp hlam)
  have h_tot_lt : M₀ ^ lam / M' ^ lam < (S₃ + S_rem) / S₃ := by
    rw [← Real.div_rpow hM₀_pos.le hM'_pos.le]; exact h_rpow_lt.trans_le h_sum_ratio
  have hM₀_pow_pos : 0 < M₀ ^ lam := Real.rpow_pos_of_pos hM₀_pos lam
  have hM'_pow_pos : 0 < M' ^ lam := Real.rpow_pos_of_pos hM'_pos lam
  have h_sum_split : rectWeight W I_X I_Y = S₃ + S_rem := by
    rw [rectWeight_def, ← Finset.sum_product']
    linarith [Finset.sum_sdiff h_prod_sub (f := fun x : Fin p × Fin q ↦ W x.1 x.2)]
  have h_sum_J : rectWeight W J_X J_Y = S₃ := by rw [rectWeight_def, ← Finset.sum_product']
  rw [lambdaDensity_def, lambdaDensity_def, rectArea_def, rectArea_def,
    h_sum_J, h_sum_split, hp₀, hq₀]
  change S₃ / M' ^ lam < (S₃ + S_rem) / M₀ ^ lam
  rw [div_lt_div_iff₀ hM'_pow_pos hM₀_pow_pos]
  linarith [(div_lt_div_iff₀ hM'_pow_pos hS₃_pos).mp h_tot_lt]

theorem quadratic_eta_threshold_iff {η w a₁ : ℝ} (hη : 1 < η) (hw : 1 ≤ w) (ha₁ : 1 < a₁) :
    ((η - 2) / (η - 1) + 1 / (η - 1) * a₁ < (w + 1) / (η + w) + (η - 1) / (η + w) * a₁ ↔
      0 < η ^ 2 - 3 * η + (1 - w)) ∧
    ((3 + Real.sqrt (9 + 4 * (w - 1))) / 2 < η →
      3 ≤ (3 + Real.sqrt (9 + 4 * (w - 1))) / 2 ∧ 0 < η ^ 2 - 3 * η + (1 - w)) := by
  have hη1_pos : 0 < η - 1 := by linarith
  have hηw_pos : 0 < η + w := by linarith
  have ha1_pos : 0 < a₁ - 1 := by linarith
  refine ⟨?_, ?_⟩
  · have h_lhs : (η - 2) / (η - 1) + 1 / (η - 1) * a₁ = 1 + (a₁ - 1) / (η - 1) := by
      have : η - 1 ≠ 0 := hη1_pos.ne'; field_simp; ring
    have h_rhs : (w + 1) / (η + w) + (η - 1) / (η + w) * a₁ = 1 + (a₁ - 1) * (η - 1) / (η + w) := by
      have : η + w ≠ 0 := hηw_pos.ne'; field_simp; ring
    rw [h_lhs, h_rhs, add_lt_add_iff_left, div_lt_div_iff₀ hη1_pos hηw_pos]
    refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith⟩
    have h2 : η + w < (η - 1) * (η - 1) := lt_of_mul_lt_mul_left (by linarith) ha1_pos.le
    linarith
  · intro h_root
    have h_sqrt_ge : 3 ≤ Real.sqrt (9 + 4 * (w - 1)) := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    refine ⟨by linarith, ?_⟩
    have h_sq : (Real.sqrt (9 + 4 * (w - 1))) ^ 2 < (2 * η - 3) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by linarith)]; linarith)
    rw [Real.sq_sqrt (by linarith)] at h_sq; linarith

theorem subset_lambda_threshold_in_unit_interval
    {η w r : ℝ} (hη : 3 < η) (hw : 1 ≤ w) (hr : 1 < r) :
    0 < Real.log ((w + 1) / (η + w) + (η - 1) / (η + w) * r) / Real.log r ∧
    Real.log ((w + 1) / (η + w) + (η - 1) / (η + w) * r) / Real.log r < 1 := by
  have h_log_r : 0 < Real.log r := Real.log_pos hr
  have hηw_pos : 0 < η + w := by linarith
  have h_arg_gt_one : 1 < (w + 1) / (η + w) + (η - 1) / (η + w) * r := by
    have h_one : (w + 1) / (η + w) + (η - 1) / (η + w) * 1 = 1 := by
      have : η + w ≠ 0 := hηw_pos.ne'; field_simp; ring
    have := mul_lt_mul_of_pos_left hr (div_pos (by linarith : 0 < η - 1) hηw_pos)
    linarith
  have h_arg_lt_r : (w + 1) / (η + w) + (η - 1) / (η + w) * r < r := by
    have h_r : (w + 1) / (η + w) * r + (η - 1) / (η + w) * r = r := by
      have : η + w ≠ 0 := hηw_pos.ne'; field_simp; ring
    have := mul_lt_mul_of_pos_left hr (div_pos (by linarith : 0 < w + 1) hηw_pos)
    linarith
  refine ⟨div_pos (Real.log_pos h_arg_gt_one) h_log_r, ?_⟩
  rw [div_lt_one h_log_r]; exact Real.log_lt_log (by linarith) h_arg_lt_r

/-- Lower threshold $\lambda_{\mathrm{low}}$ separating strict supersets of $I_X \times I_Y$. -/
def supersetLambdaLow (p q p₀ q₀ : ℕ) (η : ℝ) : ℝ :=
  if h : (Finset.Icc (p₀ * q₀ + 1) (p * q)).Nonempty then
    ((Finset.Icc (p₀ * q₀ + 1) (p * q)).image (fun m_t : ℕ ↦
      Real.log ((η - 2) / (η - 1) + 1 / (η - 1) * ((m_t : ℝ) / ((p₀ * q₀ : ℕ) : ℝ))) /
      Real.log ((m_t : ℝ) / ((p₀ * q₀ : ℕ) : ℝ)))).max' (h.image _)
  else 0

/-- Upper threshold $\lambda_{\mathrm{high}}$ separating strict subsets of $I_X \times I_Y$. -/
def subsetLambdaHigh (p₀ q₀ : ℕ) (η w_eff : ℝ) : ℝ :=
  if h : (Finset.Ico 1 (p₀ * q₀)).Nonempty then
    ((Finset.Ico 1 (p₀ * q₀)).image (fun m' : ℕ ↦
      Real.log ((w_eff + 1) / (η + w_eff) + (η - 1) / (η + w_eff) *
        (((p₀ * q₀ : ℕ) : ℝ) / (m' : ℝ))) /
      Real.log (((p₀ * q₀ : ℕ) : ℝ) / (m' : ℝ)))).min' (h.image _)
  else 1

theorem lambdaThreshold_strictMonoOn {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    StrictMonoOn (fun a : ℝ ↦ Real.log (1 + β * (a - 1)) / Real.log a) (Set.Ioi 1) := by
  let u : ℝ → ℝ := fun x ↦ 1 + β * (x - 1)
  have hu_gt_one : ∀ x ∈ Set.Ioi (1 : ℝ), 1 < u x := fun x hx ↦ by
    have : 0 < β * (x - 1) := mul_pos hβ₀ (sub_pos.mpr hx); dsimp [u]; linarith
  have h_cont : ContinuousOn (fun a : ℝ ↦ Real.log (u a) / Real.log a) (Set.Ioi 1) := by
    refine ContinuousOn.div ?_ ?_ (fun x hx ↦ (Real.log_pos hx).ne')
    · exact ContinuousOn.log (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
        (fun x hx ↦ (zero_lt_one.trans (hu_gt_one x hx)).ne')
    · exact ContinuousOn.log continuousOn_id (fun x hx ↦ (zero_lt_one.trans hx).ne')
  refine strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ)) h_cont (fun a ha ↦ ?_)
  rw [isOpen_Ioi.interior_eq] at ha
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hu_a_gt1 : 1 < u a := hu_gt_one a ha
  have hu_a_pos : 0 < u a := zero_lt_one.trans hu_a_gt1
  have hlog_a_pos : 0 < Real.log a := Real.log_pos ha
  have hdu : HasDerivAt u β a := by
    simpa [u] using ((hasDerivAt_id a).sub_const (1 : ℝ)).const_mul β |>.const_add (1 : ℝ)
  have hderiv : deriv (fun x ↦ Real.log (u x) / Real.log x) a =
      ((β / u a) * Real.log a - Real.log (u a) * a⁻¹) / (Real.log a) ^ 2 :=
    ((hdu.log hu_a_pos.ne').div (Real.hasDerivAt_log ha_pos.ne') hlog_a_pos.ne').deriv
  rw [hderiv]; refine div_pos ?_ (sq_pos_of_pos hlog_a_pos)
  have hlog_u_lt : Real.log (u a) < β * (a - 1) := by
    have := Real.log_lt_sub_one_of_pos hu_a_pos hu_a_gt1.ne'; dsimp [u] at this ⊢; linarith
  have hlog_div : Real.log (u a / a) ≤ u a / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu_a_pos ha_pos)
  rw [Real.log_div hu_a_pos.ne' ha_pos.ne'] at hlog_div
  have h1 : β * (1 - β) * (a - 1) ≤ β * a * (Real.log a - Real.log (u a)) := by
    have h_alg : a * (1 - u a / a) = (1 - β) * (a - 1) := by dsimp [u]; field_simp; ring
    have := mul_le_mul_of_nonneg_left (by linarith : 1 - u a / a ≤ Real.log a - Real.log (u a))
      (mul_nonneg hβ₀.le ha_pos.le)
    nlinarith
  have h2 : (1 - β) * Real.log (u a) < β * (1 - β) * (a - 1) := by
    have := mul_lt_mul_of_pos_left hlog_u_lt (sub_pos.mpr hβ₁); linarith
  have h_num : 0 < β * a * Real.log a - u a * Real.log (u a) := by
    have hid : β * a * Real.log a - u a * Real.log (u a) =
        β * a * (Real.log a - Real.log (u a)) - (1 - β) * Real.log (u a) := by dsimp [u]; ring
    linarith
  have h_eq : (β / u a) * Real.log a - Real.log (u a) * a⁻¹ =
      (β * a * Real.log a - u a * Real.log (u a)) / (a * u a) := by field_simp
  rw [h_eq]; exact div_pos h_num (mul_pos ha_pos hu_a_pos)

theorem exists_eta_superset_lt_subset {p q p₀ q₀ : ℕ} {w : ℝ}
    (hp₀ : 1 ≤ p₀) (hp : p₀ ≤ p) (hq₀ : 1 ≤ q₀) (hq : q₀ ≤ q) (hpq₀ : 1 < p₀ * q₀) (hw : 1 ≤ w) :
    ∃ η : ℝ, 3 < η ∧
      supersetLambdaLow p q p₀ q₀ η < subsetLambdaHigh p₀ q₀ η (1 + (w - 1) * η) := by
  let M₀ : ℝ := ((p₀ * q₀ : ℕ) : ℝ)
  have hM₀_pos : 0 < M₀ := Nat.cast_pos.mpr (Nat.mul_pos hp₀ hq₀)
  let R_min : ℝ := M₀ / (((p₀ * q₀ - 1 : ℕ) : ℝ))
  have hR_min_gt : 1 < R_min :=
    (one_lt_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))
  have h_sub_ge : ∀ η : ℝ, 4 ≤ η →
      Real.log (1 + (3 / (4 * (w + 1))) * (R_min - 1)) / Real.log R_min ≤
        subsetLambdaHigh p₀ q₀ η (1 + (w - 1) * η) := by
    intro η hη
    let w_eff : ℝ := 1 + (w - 1) * η
    have hw_eff : 1 ≤ w_eff := by nlinarith
    have hne : (Finset.Ico 1 (p₀ * q₀)).Nonempty := Finset.nonempty_Ico.mpr hpq₀
    simp only [subsetLambdaHigh, hne, ↓reduceDIte, Finset.le_min'_iff]
    rintro _ hy; rcases Finset.mem_image.mp hy with ⟨m', hm', rfl⟩; rw [Finset.mem_Ico] at hm'
    have hr_gt : 1 < M₀ / (m' : ℝ) :=
      (one_lt_div (Nat.cast_pos.mpr hm'.1)).mpr (Nat.cast_lt.mpr hm'.2)
    have hr_ge : R_min ≤ M₀ / (m' : ℝ) :=
      div_le_div_of_nonneg_left hM₀_pos.le (Nat.cast_pos.mpr hm'.1) (Nat.cast_le.mpr (by omega))
    let β : ℝ := (η - 1) / (η + w_eff)
    have hβ₀ : 0 < β := div_pos (by linarith) (by linarith)
    have hβ₁ : β < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h_rew : ∀ a : ℝ, (w_eff + 1) / (η + w_eff) + (η - 1) / (η + w_eff) * a =
        1 + β * (a - 1) := by
      intro a; have hne_w : η + w_eff ≠ 0 := by linarith
      dsimp [β]; field_simp; ring
    rw [h_rew]
    refine le_trans ?_ ((lambdaThreshold_strictMonoOn hβ₀ hβ₁).monotoneOn hR_min_gt hr_gt hr_ge)
    refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (Real.log_pos hR_min_gt).le
    · have : 0 < (3 / (4 * (w + 1))) * (R_min - 1) :=
        mul_pos (div_pos (by norm_num) (by linarith)) (sub_pos.mpr hR_min_gt)
      linarith
    · have hβ_low : 3 / (4 * (w + 1)) ≤ β := by
        dsimp [β, w_eff]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      nlinarith [sub_pos.mpr hR_min_gt]
  let c_low : ℝ := Real.log (1 + (3 / (4 * (w + 1))) * (R_min - 1)) / Real.log R_min
  have hc_low_pos : 0 < c_low := div_pos (Real.log_pos (by
    have : 0 < (3 / (4 * (w + 1))) * (R_min - 1) :=
      mul_pos (div_pos (by norm_num) (by linarith)) (sub_pos.mpr hR_min_gt)
    linarith)) (Real.log_pos hR_min_gt)
  by_cases h_eq : p * q ≤ p₀ * q₀
  · refine ⟨4, by norm_num, ?_⟩
    have hempty : ¬ (Finset.Icc (p₀ * q₀ + 1) (p * q)).Nonempty := by
      rw [Finset.nonempty_Icc]; omega
    simp only [supersetLambdaLow, hempty, ↓reduceDIte]
    exact hc_low_pos.trans_le (h_sub_ge 4 le_rfl)
  · push Not at h_eq
    have hpq_le : p₀ * q₀ ≤ p * q := Nat.mul_le_mul hp hq
    let R_max : ℝ := ((p * q : ℕ) : ℝ) / M₀
    have hR_max_gt : 1 < R_max := (one_lt_div hM₀_pos).mpr (Nat.cast_lt.mpr (by omega))
    have hlog_R_max : 0 < Real.log R_max := Real.log_pos hR_max_gt
    let δ : ℝ := Real.exp (c_low * Real.log R_max) - 1
    have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc_low_pos hlog_R_max))
    let η : ℝ := max 4 (2 + (R_max - 1) / δ)
    refine ⟨η, by have := le_max_left (4 : ℝ) (2 + (R_max - 1) / δ); linarith,
      lt_of_lt_of_le ?_ (h_sub_ge η (le_max_left _ _))⟩
    have hne : (Finset.Icc (p₀ * q₀ + 1) (p * q)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
    simp only [supersetLambdaLow, hne, ↓reduceDIte, Finset.max'_lt_iff]
    rintro _ hy; rcases Finset.mem_image.mp hy with ⟨m_t, hm_t, rfl⟩; rw [Finset.mem_Icc] at hm_t
    have hr_gt : 1 < (m_t : ℝ) / M₀ := (one_lt_div hM₀_pos).mpr (Nat.cast_lt.mpr (by omega))
    have hr_le : (m_t : ℝ) / M₀ ≤ R_max :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hm_t.2) hM₀_pos.le
    let γ : ℝ := 1 / (η - 1)
    have hη_ge4 : 4 ≤ η := le_max_left _ _
    have hγ₀ : 0 < γ := div_pos one_pos (by linarith)
    have hγ₁ : γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h_rew : ∀ a : ℝ, (η - 2) / (η - 1) + 1 / (η - 1) * a = 1 + γ * (a - 1) := by
      intro a; have hne_1 : η - 1 ≠ 0 := by linarith
      dsimp [γ]; field_simp; ring
    rw [h_rew]
    refine ((lambdaThreshold_strictMonoOn hγ₀ hγ₁).monotoneOn hr_gt hR_max_gt hr_le).trans_lt ?_
    rw [div_lt_iff₀ hlog_R_max]
    have h_arg_lt : 1 + γ * (R_max - 1) < Real.exp (c_low * Real.log R_max) := by
      have hη_gt : (R_max - 1) / δ < η - 1 := by
        have := le_max_right (4 : ℝ) (2 + (R_max - 1) / δ); dsimp [η]; linarith
      have hmul_lt : R_max - 1 < δ * (η - 1) := by
        have := (div_lt_iff₀ hδ_pos).mp hη_gt; linarith [mul_comm (η - 1) δ]
      have h_div : (R_max - 1) / (η - 1) < δ := (div_lt_iff₀ (by linarith)).mpr hmul_lt
      dsimp [γ, δ] at h_div
      linarith [show 1 / (η - 1) * (R_max - 1) = (R_max - 1) / (η - 1) by ring]
    exact (Real.log_lt_iff_lt_exp (by
      have : 0 < γ * (R_max - 1) := mul_pos hγ₀ (sub_pos.mpr hR_max_gt); linarith)).mpr h_arg_lt

theorem lambda2_upper_bound_erratum_counterexample :
    ∃ (ρ R : Fin 2 → Fin 2 → ℝ) (I_X J_X : Finset (Fin 2)) (I_Y J_Y : Finset (Fin 2))
      (ρ₀ η w ε lam : ℝ),
      0 < ρ₀ ∧ 3 < η ∧ 1 ≤ w ∧ 0 < ε ∧ ε ≤ (η - 1) / η * ρ₀ ∧
      J_X ⊆ I_X ∧ J_Y ⊆ I_Y ∧ 0 < J_X.card ∧ 0 < J_Y.card ∧
        J_X.card * J_Y.card < I_X.card * I_Y.card ∧
      (∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j| ∧ |ρ i j| ≤ w * ρ₀) ∧
      (∀ i j, |R i j - ρ i j| < ρ₀ / η) ∧
      0 < lam ∧ lam < Real.log ((w + 1) / (η + w) + (η - 1) / (η + w) *
            (((I_X.card * I_Y.card : ℕ) : ℝ) / ((J_X.card * J_Y.card : ℕ) : ℝ))) /
        Real.log (((I_X.card * I_Y.card : ℕ) : ℝ) / ((J_X.card * J_Y.card : ℕ) : ℝ)) ∧
      (η + w) / η * ρ₀ < truncCorr ε (R 0 0) ∧
      lambdaDensity (fun i j ↦ truncCorr ε (R i j)) lam I_X I_Y <
        lambdaDensity (fun i j ↦ truncCorr ε (R i j)) lam J_X J_Y := by
  let ρ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 3 / 5 else 1 / 5
  let R : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 16 / 25 else 1 / 5
  let I_X : Finset (Fin 2) := Finset.univ
  let I_Y : Finset (Fin 2) := Finset.univ
  let J_X : Finset (Fin 2) := {0}
  let J_Y : Finset (Fin 2) := {0}
  refine ⟨ρ, R, I_X, J_X, I_Y, J_Y, 1 / 5, 4, 3, 1 / 10, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Finset.subset_univ _, Finset.subset_univ _, by simp [J_X], by simp [J_Y],
    by simp [I_X, I_Y, J_X, J_Y], fun i _ j _ ↦ ?_, fun i j ↦ ?_, by norm_num, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ρ]; norm_num
  · fin_cases i <;> fin_cases j <;> simp [R, ρ]; norm_num
  · simp only [I_X, I_Y, J_X, J_Y, Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]; norm_num
    have h2 : (1 / 2 : ℝ) * Real.log 4 = Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [lt_div_iff₀ (Real.log_pos (by norm_num)), h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · have hR00 : R 0 0 = 16 / 25 := by simp [R]
    rw [hR00, truncCorr_of_gt (by norm_num)]; norm_num
  · have hW00 : truncCorr (1 / 10) (R 0 0) = 16 / 25 := by
      have hR00 : R 0 0 = 16 / 25 := by simp [R]
      rw [hR00, truncCorr_of_gt (by norm_num)]; norm_num
    have hW01 : truncCorr (1 / 10) (R 0 1) = 1 / 5 := by
      have hR01 : R 0 1 = 1 / 5 := by simp [R]
      rw [hR01, truncCorr_of_gt (by norm_num)]; norm_num
    have hW10 : truncCorr (1 / 10) (R 1 0) = 1 / 5 := by
      have hR10 : R 1 0 = 1 / 5 := by simp [R]
      rw [hR10, truncCorr_of_gt (by norm_num)]; norm_num
    have hW11 : truncCorr (1 / 10) (R 1 1) = 1 / 5 := by
      have hR11 : R 1 1 = 1 / 5 := by simp [R]
      rw [hR11, truncCorr_of_gt (by norm_num)]; norm_num
    have h4 : ((4 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [lambdaDensity_def, lambdaDensity_def, rectWeight_def, rectWeight_def,
      rectArea_def, rectArea_def]
    simp only [I_X, I_Y, J_X, J_Y, Fin.sum_univ_two, Finset.sum_singleton, Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton, Nat.mul_one, Nat.cast_one, Real.one_rpow, div_one,
      hW00, hW01, hW10, hW11, h4]
    norm_num

theorem eta_quadratic_threshold_superset_counterexample :
    ∃ (p q p₀ q₀ : ℕ) (w η : ℝ), 1 ≤ p₀ ∧ p₀ ≤ p ∧ 1 ≤ q₀ ∧ q₀ ≤ q ∧ 1 < p₀ * q₀ ∧
      1 ≤ w ∧ 3 < η ∧ (3 + Real.sqrt (9 + 4 * (w - 1))) / 2 < η ∧
      subsetLambdaHigh p₀ q₀ η 1 < supersetLambdaLow p q p₀ q₀ η := by
  refine ⟨20, 20, 2, 2, 1, 31 / 10, by omega, by omega, by omega, by omega, by omega, le_rfl,
    by norm_num, ?_, ?_⟩
  · have h9 : Real.sqrt (9 + 4 * ((1 : ℝ) - 1)) = 3 := by
      rw [show (9 : ℝ) + 4 * (1 - 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · have h_sub_le : subsetLambdaHigh 2 2 (31 / 10) 1 ≤ Real.log (48 / 41) / Real.log (4 / 3) := by
      have hne : (Finset.Ico 1 (2 * 2)).Nonempty := Finset.nonempty_Ico.mpr (by omega)
      simp only [subsetLambdaHigh, hne, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨3, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by norm_num⟩)
    have h_sup_ge : Real.log (337 / 7) / Real.log 100 ≤ supersetLambdaLow 20 20 2 2 (31 / 10) := by
      have hne : (Finset.Icc (2 * 2 + 1) (20 * 20)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
      simp only [supersetLambdaLow, hne, ↓reduceDIte]
      exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨400, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by norm_num⟩)
    have h1 : Real.log (48 / 41) / Real.log (4 / 3) < 3 / 5 := by
      rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num),
        show Real.log (48 / 41) * 5 = Real.log ((48 / 41 : ℝ) ^ 5) by rw [Real.log_pow]; ring,
        show (3 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ 3) by rw [Real.log_pow]; ring]
      exact Real.log_lt_log (by positivity) (by norm_num)
    have h2 : (3 / 5 : ℝ) < Real.log (337 / 7) / Real.log 100 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.log_pos (by norm_num)),
        show (3 : ℝ) * Real.log 100 = Real.log ((100 : ℝ) ^ 3) by rw [Real.log_pow]; ring,
        show Real.log (337 / 7) * 5 = Real.log ((337 / 7 : ℝ) ^ 5) by rw [Real.log_pow]; ring]
      exact Real.log_lt_log (by positivity) (by norm_num)
    linarith

theorem line1670_rhs_not_mono_counterexample :
    let w : ℝ := 2
    let η : ℝ := 4
    let f : ℝ → ℝ := fun a ↦ Real.log ((w + 1) / (η + 1) + (η - 1) / (η + w) * a) / Real.log a
    f 3 < f 2 := by
  dsimp only
  have h1 : Real.log ((2 + 1) / (4 + 1) + (4 - 1) / (4 + 2) * 3) / Real.log 3 < 25 / 37 := by
    rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num),
      show Real.log ((2 + 1) / (4 + 1) + (4 - 1) / (4 + 2) * 3) * 37 =
        Real.log (((2 + 1) / (4 + 1) + (4 - 1) / (4 + 2) * 3 : ℝ) ^ 37) by rw [Real.log_pow]; ring,
      show (25 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 25) by rw [Real.log_pow]; ring]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have h2 : (25 / 37 : ℝ) < Real.log ((2 + 1) / (4 + 1) + (4 - 1) / (4 + 2) * 2) / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.log_pos (by norm_num)),
      show (25 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 25) by rw [Real.log_pow]; ring,
      show Real.log ((2 + 1) / (4 + 1) + (4 - 1) / (4 + 2) * 2) * 37 =
        Real.log (((2 + 1) / (4 + 1) + (4 - 1) / (4 + 2) * 2 : ℝ) ^ 37) by rw [Real.log_pow]; ring]
    exact Real.log_lt_log (by positivity) (by norm_num)
  linarith

end
end Papers.arxiv_2606_03018
