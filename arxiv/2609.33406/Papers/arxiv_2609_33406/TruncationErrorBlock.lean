module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.TruncationErrorRightHalf

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Block, Multi-Singularity, and Pointwise L1 Caputo Truncation Error Bounds

Assembles the full single-block (`block_err_sum_le_of_le_two`, `block_err_sum_le`),
multi-singularity (`norm_l1CaputoError_symGraded_le_multi`,
`norm_l1CaputoError_symGraded_le_multi_of_first_le_two`,
`norm_l1CaputoError_symGraded_le_multi_delay`), and pointwise
(`norm_l1CaputoError_symGraded_le_pointwise`, `norm_l1CaputoError_symGraded_le_pointwise_uniform`,
`norm_l1CaputoError_symGraded_le_pointwise_linear`) L1 Caputo truncation error bounds on
`symGradedNode τ γ N`.

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 3.1, Lemma `lem-r`, L656–668;
  Section 4.2, L1350–1357).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33406

/-! ### 1. Full Single-Block Truncation Error Bounds -/

section BlockBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Full single-block truncation error sum bound for `σ ≤ 2`. -/
lemma block_err_sum_le_of_le_two {τ γ β C σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∃ K > 0, ∀ {K_blk N p ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ p → p ≤ ℓ → ℓ ≤ K_blk →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      BlockReg C σ (((p : ℝ) - 1) * τ) ((p : ℝ) * τ) w →
      ∑ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        stepErrInt (symGradedNode τ γ N) β n j w ≤
        K * (max 1 (K_blk : ℝ)) ^ (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) +
            min (σ + 1) ((2 - β) / γ)) *
          (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨K_d, hKd, hdiag⟩ := diag_step_le_of_le_two (E := E) hτ hγ hβ0 hβ1 hC hσ0 hσ2
  obtain ⟨K_f, hKf, hfirst⟩ := first_step_lt_end_le_of_le_two (E := E) hτ hγ hβ0 hβ1 hC hσ0 hσ2
  obtain ⟨K_l1, hKl1, hlfar⟩ := left_half_far_sum_le_of_le_two (E := E) hτ hγ hβ0 hβ1 hC hσ0 hσ2
  obtain ⟨K_l2, hKl2, hlclose⟩ := left_half_close_sum_le_of_le_two (E := E) hτ hγ hβ0 hβ1 hC hσ2
  obtain ⟨K_r1, hKr1, hrclose⟩ :=
    active_right_half_close_sum_le_of_le_two (E := E) hτ hγ hβ0 hβ1 hC hσ0 hσ2
  obtain ⟨K_r2, hKr2, hrfar⟩ :=
    active_right_half_far_sum_le_of_le_two (E := E) hτ hγ hβ0 hβ1 hC hσ0 hσ2
  obtain ⟨K_pe, hKpe, hpend⟩ :=
    prev_block_end_step_le_of_le_two (E := E) hτ hγ hβ0 hβ1 hC hσ0 hσ2
  obtain ⟨K_pi, hKpi, hpint⟩ :=
    prev_block_right_half_interior_sum_le_of_le_two (E := E) hτ hγ hβ0 hβ1 hC hσ0 hσ2
  let K := max K_d (K_f + K_l1 + K_l2 + max (K_r1 + K_r2 + K_d) (K_pe + K_pi)) + 1
  refine ⟨K, by positivity, fun {K_blk N p ℓ n w} hN hp hpℓ hℓK hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N; let a := ((p : ℝ) - 1) * τ
  let η := min (σ + 1) ((2 - β) / γ)
  let Mfac := (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η)
  let base := (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η
  have hη_nn : 0 ≤ η := le_min (by linarith) (div_nonneg (by linarith) hγ0.le)
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hT_pos : 0 < t n - a :=
    hρ_pos.trans_le (symGradedRho_le_node_sub_block hτ hγ hN (by nlinarith))
  have hMfac_ge1 : 1 ≤ Mfac :=
    Real.one_le_rpow (le_max_left _ _) (add_nonneg (le_max_left _ _) hη_nn)
  have hbase_nn : 0 ≤ base := by dsimp [base]; positivity
  have h_lift : ∀ {c : ℝ}, 0 ≤ c →
      c * (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) ≤ c * Mfac * base := fun {c} hc ↦ by
    change c * (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η ≤ c * Mfac * base
    rw [mul_assoc c]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc hMfac_ge1) hbase_nn
  have h_fin : ∀ {Ksum : ℝ}, Ksum ≤ K →
      Ksum * Mfac * base ≤
        K * (max 1 (K_blk : ℝ)) ^ (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) +
            min (σ + 1) ((2 - β) / γ)) *
          (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) :=
    fun {Ksum} hKsum ↦ by
      dsimp [Mfac, base, t, ρ, a, η]
      calc Ksum * _ * (_ * _) ≤ K * _ * (_ * _) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKsum (by positivity))
              (by positivity)
        _ = _ := by ring
  rcases eq_or_lt_of_le hpℓ with rfl | hp_lt
  · rw [min_eq_left hn2]
    rcases eq_or_lt_of_le hn1 with hn_eq | hn_ge2
    · have h0 := ((hdiag hN hp hn1 hn2 hw).trans (h_lift hKd.le)).trans
        (h_fin (le_trans (le_max_left _ _) (by dsimp [K]; linarith)))
      rw [← hn_eq, Finset.Icc_self, Finset.sum_singleton]
      rw [← hn_eq] at h0
      exact h0
    · have h2N_n : 2 * p * N + 2 ≤ n := hn_ge2
      have h0n : 0 < n := by omega
      have hfirst_bd := (hfirst hN hp le_rfl (by omega) hn2 h2N_n hw).trans (h_lift hKf.le)
      have hdiag_bd := (hdiag hN hp (by omega) hn2 hw).trans (h_lift hKd.le)
      have hlfar_bd := hlfar (K_blk := K_blk) hN hp le_rfl hℓK (by omega) hn2 hw
      have hlclose_bd := (hlclose hN hp le_rfl (by omega) hn2 hw).trans (h_lift hKl2.le)
      have hleft_sum :
          ∑ j ∈ Finset.Icc (2 * p * N + 2) (min (n - 1) (2 * p * N + N)),
            stepErrInt t β n j w ≤ (K_l1 + K_l2) * Mfac * base := by
        rw [← Finset.sum_filter_add_sum_filter_not _
          (fun j ↦ symGradedNode τ γ N j - ((p : ℝ) - 1) * τ ≤
            (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) / 2)]
        exact (add_le_add hlfar_bd hlclose_bd).trans_eq (by dsimp [Mfac, base, t, ρ, a, η]; ring)
      have hK_bd : K_f + (K_l1 + K_l2) + (K_r1 + K_r2) + K_d ≤ K := by
        have := le_max_left (K_r1 + K_r2 + K_d) (K_pe + K_pi)
        have := le_max_right K_d (K_f + K_l1 + K_l2 + max (K_r1 + K_r2 + K_d) (K_pe + K_pi))
        dsimp [K]; linarith
      rw [show Finset.Icc (2 * p * N + 1) n =
          insert (2 * p * N + 1) (Finset.Icc (2 * p * N + 2) n) from by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show Finset.Icc (2 * p * N + 2) n = insert n (Finset.Icc (2 * p * N + 2) (n - 1)) from by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      rcases le_or_gt n (2 * p * N + N) with hn_left | hn_right
      · rw [show min (n - 1) (2 * p * N + N) = n - 1 by omega] at hleft_sum
        exact (add_le_add hfirst_bd (add_le_add hdiag_bd hleft_sum)).trans
          ((le_of_eq (by ring) : _ ≤ (K_f + (K_l1 + K_l2) + K_d) * Mfac * base).trans
            (h_fin (by linarith [hKr1, hKr2])))
      · rw [show min (n - 1) (2 * p * N + N) = 2 * p * N + N by omega] at hleft_sum
        have hrclose_bd := (hrclose hN hp (by omega) hn2 hw).trans (h_lift hKr1.le)
        have hrfar_bd := (hrfar hN hp (by omega) hn2 hw).trans (h_lift hKr2.le)
        have hright_sum :
            ∑ j ∈ Finset.Icc (2 * p * N + N + 1) (n - 1), stepErrInt t β n j w ≤
              (K_r1 + K_r2) * Mfac * base := by
          rw [← Finset.sum_filter_add_sum_filter_not _
            (fun j ↦ 2 * (p + 1) * N - j < 2 * (2 * (p + 1) * N - n + 1))]
          exact (add_le_add hrclose_bd hrfar_bd).trans_eq (by ring)
        have hpart : Finset.Icc (2 * p * N + 2) (n - 1) =
            Finset.Icc (2 * p * N + 2) (2 * p * N + N) ∪
              Finset.Icc (2 * p * N + N + 1) (n - 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc (2 * p * N + 2) (2 * p * N + N))
            (Finset.Icc (2 * p * N + N + 1) (n - 1)) := by
          rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
        exact (add_le_add hfirst_bd (add_le_add hdiag_bd
          (add_le_add hleft_sum hright_sum))).trans
          ((le_of_eq (by ring) :
            _ ≤ (K_f + (K_l1 + K_l2) + (K_r1 + K_r2) + K_d) * Mfac * base).trans (h_fin hK_bd))
  · have h2p_eq : 2 * (p + 1) * N = 2 * p * N + 2 * N := by ring
    have h2p_le : 2 * (p + 1) * N ≤ n := by have : p + 1 ≤ ℓ := hp_lt; nlinarith
    have h2N_ge : 2 ≤ 2 * N := by omega
    have hpn2 : 2 * p * N + 2 ≤ n := by omega
    have hmin_n1 : min (n - 1) (2 * p * N + N) = 2 * p * N + N := by omega
    have hfirst_bd := (hfirst hN hp hpℓ hn1 hn2 hpn2 hw).trans (h_lift hKf.le)
    have hlfar_bd := hlfar (K_blk := K_blk) hN hp hpℓ hℓK hn1 hn2 hw
    have hlclose_bd := (hlclose hN hp hpℓ hn1 hn2 hw).trans (h_lift hKl2.le)
    have hleft_sum :
        ∑ j ∈ Finset.Icc (2 * p * N + 2) (2 * p * N + N), stepErrInt t β n j w ≤
          (K_l1 + K_l2) * Mfac * base := by
      rw [← hmin_n1, ← Finset.sum_filter_add_sum_filter_not _
        (fun j ↦ symGradedNode τ γ N j - ((p : ℝ) - 1) * τ ≤
          (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) / 2)]
      exact (add_le_add hlfar_bd hlclose_bd).trans_eq (by dsimp [Mfac, base, t, ρ, a, η]; ring)
    have hpend_bd := hpend (K_blk := K_blk) hN hp hp_lt hℓK hn1 hn2 hw
    have hpint_bd := hpint (K_blk := K_blk) hN hp hp_lt hℓK hn1 hn2 hw
    have hK_bd : K_f + (K_l1 + K_l2) + K_pe + K_pi ≤ K := by
      have := le_max_right (K_r1 + K_r2 + K_d) (K_pe + K_pi)
      have := le_max_right K_d (K_f + K_l1 + K_l2 + max (K_r1 + K_r2 + K_d) (K_pe + K_pi))
      dsimp [K]; linarith
    have hpart : Finset.Icc (2 * p * N + 2) (2 * (p + 1) * N - 1) =
        Finset.Icc (2 * p * N + 2) (2 * p * N + N) ∪
          Finset.Icc (2 * p * N + N + 1) (2 * (p + 1) * N - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (2 * p * N + 2) (2 * p * N + N))
        (Finset.Icc (2 * p * N + N + 1) (2 * (p + 1) * N - 1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [min_eq_right h2p_le,
      show Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N) =
          insert (2 * p * N + 1) (Finset.Icc (2 * p * N + 2) (2 * (p + 1) * N)) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show Finset.Icc (2 * p * N + 2) (2 * (p + 1) * N) =
          insert (2 * (p + 1) * N) (Finset.Icc (2 * p * N + 2) (2 * (p + 1) * N - 1)) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hpart, Finset.sum_union hdisj]
    exact (add_le_add hfirst_bd (add_le_add hpend_bd (add_le_add hleft_sum hpint_bd))).trans
      ((le_of_eq (by dsimp [Mfac, base, t, ρ, a, η]; ring) :
        _ ≤ (K_f + (K_l1 + K_l2) + K_pe + K_pi) * Mfac * base).trans (h_fin hK_bd))

/-- Full single-block truncation error sum bound for arbitrary `σ > 0` (reducing `σ > 2` via
`blockReg_to_le_two`). -/
lemma block_err_sum_le {τ γ β C σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ0 : 0 < σ) :
    ∃ K > 0, ∀ {K_blk N p ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ p → p ≤ ℓ → ℓ ≤ K_blk →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      BlockReg C σ (((p : ℝ) - 1) * τ) ((p : ℝ) * τ) w →
      ∑ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        stepErrInt (symGradedNode τ γ N) β n j w ≤
        K * (max 1 (K_blk : ℝ)) ^ (max 0 (min (σ + 1) ((2 - β) / γ) + β - min σ 2) +
            min (σ + 1) ((2 - β) / γ)) *
          (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (min σ 2 - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  let C' := C * (1 + τ ^ max 0 (σ - 2) + τ ^ max 0 (σ - 1))
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  obtain ⟨K, hK, hbd⟩ := block_err_sum_le_of_le_two (E := E) hτ hγ hβ0 hβ1 hC'
    (lt_min hσ0 two_pos) (min_le_right σ 2)
  have hmin_eq : min (min σ 2 + 1) ((2 - β) / γ) = min (σ + 1) ((2 - β) / γ) := by
    rcases le_or_gt σ 2 with hσ2 | hσ2
    · rw [min_eq_left hσ2]
    · rw [min_eq_right hσ2.le]
      have h2b : (2 - β) / γ ≤ 2 := div_le_of_le_mul₀ hγ0.le zero_le_two (by nlinarith)
      rw [min_eq_right (by linarith), min_eq_right (by linarith)]
  refine ⟨K, hK, fun {K_blk N p ℓ n w} hN hp hpℓ hℓK hn1 hn2 hw ↦ ?_⟩
  have h_ab : ((p : ℝ) - 1) * τ + τ = (p : ℝ) * τ := by ring
  have hw' := blockReg_to_le_two hτ hC (by rwa [h_ab] : BlockReg C σ (((p : ℝ) - 1) * τ)
    ((((p : ℝ) - 1) * τ) + τ) w)
  rw [h_ab] at hw'
  simpa [hmin_eq] using hbd (K_blk := K_blk) hN hp hpℓ hℓK hn1 hn2 hw'

end BlockBounds

/-! ### 2. Multi-Singularity and Pointwise Truncation Error Bounds -/

section MultiAndPointwise

/-- Bounds `x ^ r` by `(max 1 M) ^ R` whenever `0 < x ≤ M` and `0 ≤ r ≤ R`. -/
lemma rpow_le_max_one_rpow {x M r R : ℝ} (hx0 : 0 < x) (hxM : x ≤ M)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    x ^ r ≤ max 1 M ^ R := by
  have h1 : x ^ r ≤ max 1 M ^ r :=
    Real.rpow_le_rpow hx0.le (hxM.trans (le_max_right 1 M)) hr0
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 M) hrR)

/-- Multi-singularity L1 Caputo truncation error bound on `symGradedNode τ γ N` for general
blockwise singularity exponents `σ l > 0`, with constant `C_multi` independent of `N` and `n`. -/
theorem norm_l1CaputoError_symGraded_le_multi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ γ β C : ℝ} {K : ℕ} {σ : ℕ → ℝ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hσ : ∀ l ∈ Finset.Icc 1 K, 0 < σ l) :
    ∃ C_multi > 0, ∀ {N ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C (σ l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ‖l1CaputoError τ γ β N n w‖ ≤
        C_multi * ∑ l ∈ Finset.Icc 1 ℓ,
          (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (min (σ l) 2 - β) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
              min (σ l + 1) ((2 - β) / γ) := by
  classical
  have hγ0 : 0 < γ := by linarith
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  let C_blk : ℕ → ℝ := fun l ↦
    if h : l ∈ Finset.Icc 1 K then
      Classical.choose (block_err_sum_le (E := E) hτ hγ hβ0 hβ1 hC (hσ l h)) *
        (max 1 (K : ℝ)) ^
          (max 0 (min (σ l + 1) ((2 - β) / γ) + β - min (σ l) 2) +
            min (σ l + 1) ((2 - β) / γ))
    else 0
  have hC_blk_pos : ∀ l ∈ Finset.Icc 1 K, 0 < C_blk l := fun l hl ↦ by
    have hK_pos := (Classical.choose_spec
      (block_err_sum_le (E := E) hτ hγ hβ0 hβ1 hC (hσ l hl))).1
    simp only [C_blk, hl, ↓reduceDIte]; positivity
  let hK_ne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  let C_max := (Finset.Icc 1 K).sup' hK_ne C_blk
  have hC_max_pos : 0 < C_max :=
    (hC_blk_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)).trans_le
      (Finset.le_sup' C_blk (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩))
  let C_multi := (Real.Gamma (1 - β))⁻¹ * C_max
  refine ⟨C_multi, by positivity, fun {N ℓ n w} hN hℓ hℓK hn1 hn2 hw ↦ ?_⟩
  have hblocks := norm_l1CaputoError_le_sum_blocks hτ hγ0 hβ1 hN hC hℓ hℓK hn1 hn2 hσ
    (fun l hl ↦ (hw l hl).2.1) (fun l hl ↦ (hw l hl).2.2.1)
  have hterm : ∀ p ∈ Finset.Icc 1 ℓ,
      ∑ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        stepErrInt (symGradedNode τ γ N) β n j w ≤
        C_max * ((symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (min (σ p) 2 - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ p + 1) ((2 - β) / γ)) := fun p hp ↦ by
    have hpm := Finset.mem_Icc.mp hp
    have hpK : p ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hpm.1, hpm.2.trans hℓK⟩
    obtain ⟨_, hspec⟩ :=
      Classical.choose_spec (block_err_sum_le (E := E) hτ hγ hβ0 hβ1 hC (hσ p hpK))
    have hbd := hspec (K_blk := K) (p := p) (ℓ := ℓ) (n := n) (w := w)
      hN hpm.1 hpm.2 hℓK hn1 hn2 (hw p hpK)
    have hCp : C_blk p ≤ C_max := Finset.le_sup' C_blk hpK
    have hCp_eq : C_blk p =
        Classical.choose (block_err_sum_le (E := E) hτ hγ hβ0 hβ1 hC (hσ p hpK)) *
          (max 1 (K : ℝ)) ^
            (max 0 (min (σ p + 1) ((2 - β) / γ) + β - min (σ p) 2) +
              min (σ p + 1) ((2 - β) / γ)) := by
      simp only [C_blk, hpK, ↓reduceDIte]
    have hT_pos : 0 < symGradedNode τ γ N n - ((p : ℝ) - 1) * τ :=
      (symGradedRho_pos hτ hN).trans_le
        (symGradedRho_le_node_sub_block hτ hγ hN (by nlinarith))
    have hnn : 0 ≤ (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (min (σ p) 2 - β) *
        (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
          min (σ p + 1) ((2 - β) / γ) :=
      mul_nonneg (Real.rpow_nonneg hT_pos.le _)
        (Real.rpow_nonneg (div_pos (symGradedRho_pos hτ hN) hT_pos).le _)
    calc ∑ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
          stepErrInt (symGradedNode τ γ N) β n j w
        ≤ C_blk p * ((symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (min (σ p) 2 - β) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
              min (σ p + 1) ((2 - β) / γ)) :=
          hbd.trans_eq (by rw [hCp_eq]; ring)
      _ ≤ C_max * _ := mul_le_mul_of_nonneg_right hCp hnn
  calc ‖l1CaputoError τ γ β N n w‖
      ≤ (Real.Gamma (1 - β))⁻¹ *
          ∑ p ∈ Finset.Icc 1 ℓ,
            ∑ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
              stepErrInt (symGradedNode τ γ N) β n j w := hblocks
    _ ≤ (Real.Gamma (1 - β))⁻¹ *
          ∑ p ∈ Finset.Icc 1 ℓ, C_max *
            ((symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (min (σ p) 2 - β) *
              (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
                min (σ p + 1) ((2 - β) / γ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hG1.le)
    _ = C_multi * ∑ l ∈ Finset.Icc 1 ℓ,
          (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (min (σ l) 2 - β) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
              min (σ l + 1) ((2 - β) / γ) := by
        rw [← Finset.mul_sum]; dsimp [C_multi]; ring

/-- Multi-singularity truncation error bound with exact exponents `σ l - β` under the first-block
assumption `σ 1 ≤ 2`. -/
theorem norm_l1CaputoError_symGraded_le_multi_of_first_le_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ γ β C : ℝ} {K : ℕ} {σ : ℕ → ℝ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hσ : ∀ l ∈ Finset.Icc 1 K, 0 < σ l) (hσ1 : σ 1 ≤ 2) :
    ∃ C_multi > 0, ∀ {N ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C (σ l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ‖l1CaputoError τ γ β N n w‖ ≤
        C_multi * ∑ l ∈ Finset.Icc 1 ℓ,
          (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (σ l - β) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
              min (σ l + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_m, hCm, hm⟩ := norm_l1CaputoError_symGraded_le_multi (E := E) hτ hγ hβ0 hβ1 hC hK hσ
  have h1K : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  obtain ⟨C_conv, hCconv, hconv⟩ := rpow_tau_to_prev_block_le hτ hγ hβ0 hβ1 (hσ 1 h1K)
  let hK_ne : (Finset.Icc 1 K).Nonempty := ⟨1, h1K⟩
  let M_τ := (Finset.Icc 1 K).sup' hK_ne (fun j ↦ max 1 (τ ^ (2 - σ j)))
  have hM_ge1 : 1 ≤ M_τ :=
    (le_max_left 1 (τ ^ (2 - σ 1))).trans (Finset.le_sup' (fun j ↦ max 1 (τ ^ (2 - σ j))) h1K)
  let η₁ := min (σ 1 + 1) ((2 - β) / γ)
  let C_abs := τ ^ (2 - β) * C_conv *
    (max 1 (K : ℝ)) ^ (max 0 (η₁ + β - σ 1) + η₁)
  refine ⟨C_m * (M_τ + C_abs), by positivity, fun {N ℓ n w} hN hℓ hℓK hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let term_min : ℕ → ℝ := fun l ↦
    (t n - ((l : ℝ) - 1) * τ) ^ (min (σ l) 2 - β) *
      (ρ / (t n - ((l : ℝ) - 1) * τ)) ^ min (σ l + 1) ((2 - β) / γ)
  let term_ex : ℕ → ℝ := fun l ↦
    (t n - ((l : ℝ) - 1) * τ) ^ (σ l - β) *
      (ρ / (t n - ((l : ℝ) - 1) * τ)) ^ min (σ l + 1) ((2 - β) / γ)
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have h_ex_nn : ∀ l ∈ Finset.Icc 1 ℓ, 0 ≤ term_ex l := fun l hl ↦ by
    have hT : 0 < t n - ((l : ℝ) - 1) * τ := hρ_pos.trans_le
      (symGradedRho_le_node_sub_block hτ hγ hN (by have := (Finset.mem_Icc.mp hl).2; nlinarith))
    dsimp [term_ex]; positivity
  have h_lt : ∀ l ∈ Finset.Icc 1 (ℓ - 1), term_min l ≤ M_τ * term_ex l := fun l hl ↦ by
    have hlm := Finset.mem_Icc.mp hl
    have hlK : l ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hlm.1, by omega⟩
    have hl_le_ℓ : l ≤ ℓ := by omega
    have hT_pos : 0 < t n - ((l : ℝ) - 1) * τ :=
      hρ_pos.trans_le (symGradedRho_le_node_sub_block hτ hγ hN (by nlinarith))
    rcases le_or_gt (σ l) 2 with hσl2 | hσl2
    · have heq : term_min l = term_ex l := by dsimp [term_min, term_ex]; rw [min_eq_left hσl2]
      rw [heq]
      exact le_mul_of_one_le_left (h_ex_nn l (Finset.mem_Icc.mpr ⟨hlm.1, hl_le_ℓ⟩)) hM_ge1
    · have hl1_le : 2 * (l + 1) * N ≤ n := by have : l + 1 ≤ ℓ := (by omega); nlinarith
      have hT_ge_τ : τ ≤ t n - ((l : ℝ) - 1) * τ := by
        have hm := (strictMono_symGradedNode hτ hγ0 hN).monotone hl1_le
        rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (l + 1)] at hm
        push_cast at hm; linarith
      have hpow_le : (t n - ((l : ℝ) - 1) * τ) ^ (2 - σ l) ≤ τ ^ (2 - σ l) :=
        Real.rpow_le_rpow_of_nonpos hτ hT_ge_τ (by linarith)
      have hτ_le : τ ^ (2 - σ l) ≤ M_τ :=
        (le_max_right 1 _).trans (Finset.le_sup' (fun j ↦ max 1 (τ ^ (2 - σ j))) hlK)
      have hT_eq : (t n - ((l : ℝ) - 1) * τ) ^ (min (σ l) 2 - β) =
          (t n - ((l : ℝ) - 1) * τ) ^ (2 - σ l) * (t n - ((l : ℝ) - 1) * τ) ^ (σ l - β) := by
        rw [min_eq_right hσl2.le, ← Real.rpow_add hT_pos]; congr 1; ring
      dsimp [term_min, term_ex]
      rw [hT_eq, mul_assoc ((t n - ((l : ℝ) - 1) * τ) ^ (2 - σ l))]
      exact mul_le_mul_of_nonneg_right (hpow_le.trans hτ_le) (by positivity)
  have h_top : term_min ℓ ≤ M_τ * term_ex ℓ + C_abs * ∑ j ∈ Finset.Icc 1 ℓ, term_ex j := by
    have hℓ_mem : ℓ ∈ Finset.Icc 1 ℓ := Finset.mem_Icc.mpr ⟨hℓ, le_rfl⟩
    rcases le_or_gt (σ ℓ) 2 with hσℓ2 | hσℓ2
    · have heq : term_min ℓ = term_ex ℓ := by dsimp [term_min, term_ex]; rw [min_eq_left hσℓ2]
      rw [heq]
      have h1 : term_ex ℓ ≤ M_τ * term_ex ℓ := le_mul_of_one_le_left (h_ex_nn ℓ hℓ_mem) hM_ge1
      have h2 : 0 ≤ C_abs * ∑ j ∈ Finset.Icc 1 ℓ, term_ex j :=
        mul_nonneg (by dsimp [C_abs]; positivity) (Finset.sum_nonneg h_ex_nn)
      linarith
    · have h1_lt_ℓ : 1 < ℓ := by
        by_contra hle
        have hℓ1 : ℓ = 1 := by omega
        rw [hℓ1] at hσℓ2; linarith
      have hT_ge : ρ ≤ t n - ((ℓ : ℝ) - 1) * τ := symGradedRho_le_node_sub_block hτ hγ hN hn1
      have hT_pos : 0 < t n - ((ℓ : ℝ) - 1) * τ := hρ_pos.trans_le hT_ge
      have hT_le : t n - ((ℓ : ℝ) - 1) * τ ≤ τ := node_sub_block_le_tau hτ hγ hN hn2
      have hη_eq : min (σ ℓ + 1) ((2 - β) / γ) = (2 - β) / γ := by
        have h2b : (2 - β) / γ ≤ 2 := div_le_of_le_mul₀ hγ0.le zero_le_two (by nlinarith)
        exact min_eq_right (by linarith)
      have hrewrite : (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 - β) *
            (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ ((2 - β) / γ) =
          (t n - ((ℓ : ℝ) - 1) * τ) ^ ((2 - β) * (1 - 1 / γ)) * ρ ^ ((2 - β) / γ) := by
        rw [Real.div_rpow hρ_pos.le hT_pos.le, div_eq_mul_inv, ← Real.rpow_neg hT_pos.le,
          mul_comm (ρ ^ _), ← mul_assoc, ← Real.rpow_add hT_pos]
        congr 2; ring
      have hτ_rewrite : τ ^ (2 - β) * (ρ / τ) ^ ((2 - β) / γ) =
          τ ^ ((2 - β) * (1 - 1 / γ)) * ρ ^ ((2 - β) / γ) := by
        rw [Real.div_rpow hρ_pos.le hτ.le, div_eq_mul_inv, ← Real.rpow_neg hτ.le,
          mul_comm (ρ ^ _), ← mul_assoc, ← Real.rpow_add hτ]
        congr 2; ring
      have hT_pow : (t n - ((ℓ : ℝ) - 1) * τ) ^ ((2 - β) * (1 - 1 / γ)) ≤
          τ ^ ((2 - β) * (1 - 1 / γ)) :=
        Real.rpow_le_rpow hT_pos.le hT_le
          (mul_nonneg (by linarith) (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ)))
      have hconv_bd := hconv (K_blk := K) hN le_rfl h1_lt_ℓ hℓK hn1 hn2
      have h1_mem : 1 ∈ Finset.Icc 1 ℓ := Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩
      have h1_le_sum : term_ex 1 ≤ ∑ j ∈ Finset.Icc 1 ℓ, term_ex j :=
        Finset.single_le_sum h_ex_nn h1_mem
      have hterm_le : term_min ℓ ≤ C_abs * ∑ j ∈ Finset.Icc 1 ℓ, term_ex j := by
        calc term_min ℓ
            = (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 - β) *
                (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ ((2 - β) / γ) := by
              dsimp [term_min]; rw [min_eq_right hσℓ2.le, hη_eq]
          _ = (t n - ((ℓ : ℝ) - 1) * τ) ^ ((2 - β) * (1 - 1 / γ)) * ρ ^ ((2 - β) / γ) := hrewrite
          _ ≤ τ ^ ((2 - β) * (1 - 1 / γ)) * ρ ^ ((2 - β) / γ) := by gcongr
          _ = τ ^ (2 - β) * (ρ / τ) ^ ((2 - β) / γ) := hτ_rewrite.symm
          _ ≤ τ ^ (2 - β) * (C_conv * (max 1 (K : ℝ)) ^ (max 0 (η₁ + β - σ 1) + η₁) *
                term_ex 1) := by
              refine mul_le_mul_of_nonneg_left (hconv_bd.trans_eq (by dsimp [term_ex, η₁]; ring))
                (by positivity)
          _ = C_abs * term_ex 1 := by dsimp [C_abs]; ring
          _ ≤ C_abs * ∑ j ∈ Finset.Icc 1 ℓ, term_ex j :=
              mul_le_mul_of_nonneg_left h1_le_sum (by dsimp [C_abs]; positivity)
      linarith [mul_nonneg (zero_le_one.trans hM_ge1) (h_ex_nn ℓ hℓ_mem)]
  have hIcc : Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_le : ∑ l ∈ Finset.Icc 1 ℓ, term_min l ≤
      (M_τ + C_abs) * ∑ l ∈ Finset.Icc 1 ℓ, term_ex l := by
    calc ∑ l ∈ Finset.Icc 1 ℓ, term_min l
        = term_min ℓ + ∑ l ∈ Finset.Icc 1 (ℓ - 1), term_min l := by
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      _ ≤ (M_τ * term_ex ℓ + C_abs * ∑ j ∈ Finset.Icc 1 ℓ, term_ex j) +
            ∑ l ∈ Finset.Icc 1 (ℓ - 1), M_τ * term_ex l :=
          add_le_add h_top (Finset.sum_le_sum h_lt)
      _ = M_τ * (term_ex ℓ + ∑ l ∈ Finset.Icc 1 (ℓ - 1), term_ex l) +
            C_abs * ∑ j ∈ Finset.Icc 1 ℓ, term_ex j := by rw [← Finset.mul_sum]; ring
      _ = (M_τ + C_abs) * ∑ l ∈ Finset.Icc 1 ℓ, term_ex l := by
          rw [← Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← hIcc]; ring
  calc ‖l1CaputoError τ γ β N n w‖
      ≤ C_m * ∑ l ∈ Finset.Icc 1 ℓ, term_min l := hm hN hℓ hℓK hn1 hn2 hw
    _ ≤ C_m * ((M_τ + C_abs) * ∑ l ∈ Finset.Icc 1 ℓ, term_ex l) :=
        mul_le_mul_of_nonneg_left hsum_le hCm.le
    _ = (C_m * (M_τ + C_abs)) * ∑ l ∈ Finset.Icc 1 ℓ, term_ex l := by ring

/-- Multi-singularity error bound for linearly increasing regularity `σ l = l * α` with
`β ≤ α ≤ 2`, matching Eqs. `(regularity)` and `(regularity_v)` and Section 4.2 (`L1353–1355`). -/
theorem norm_l1CaputoError_symGraded_le_multi_delay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ γ β α C : ℝ} {K : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hα_lo : β ≤ α) (hα_hi : α ≤ 2) :
    ∃ C_delay > 0, ∀ {N ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ‖l1CaputoError τ γ β N n w‖ ≤
        C_delay * ∑ l ∈ Finset.Icc 1 ℓ,
          (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
              min ((l : ℝ) * α + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  have hα0 : 0 < α := hβ0.trans_le hα_lo
  have hσ : ∀ l ∈ Finset.Icc 1 K, 0 < (l : ℝ) * α := fun l hl ↦
    mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hl).1) hα0
  obtain ⟨C_m, hCm, hm⟩ := norm_l1CaputoError_symGraded_le_multi_of_first_le_two (E := E)
    hτ hγ hβ0 hβ1 hC hK hσ (by simpa using hα_hi)
  let M := max 1 ((K : ℝ) * τ) ^ (α - β)
  refine ⟨C_m * M, by positivity, fun {N ℓ n w} hN hℓ hℓK hn1 hn2 hw ↦ ?_⟩
  have hterm : ∀ l ∈ Finset.Icc 1 ℓ,
      (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
            min ((l : ℝ) * α + 1) ((2 - β) / γ) ≤
        M * ((symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
            min ((l : ℝ) * α + 1) ((2 - β) / γ)) := fun l hl ↦ by
    have hlm := Finset.mem_Icc.mp hl
    have hρ_pos := symGradedRho_pos hτ (γ := γ) hN
    have hT_pos : 0 < symGradedNode τ γ N n - ((l : ℝ) - 1) * τ :=
      hρ_pos.trans_le (symGradedRho_le_node_sub_block hτ hγ hN (by nlinarith))
    have htn_le : symGradedNode τ γ N n ≤ (K : ℝ) * τ := by
      have hm_le := (strictMono_symGradedNode hτ hγ0 hN).monotone
        (hn2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hℓK 1))))
      rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1)] at hm_le
      push_cast at hm_le; linarith
    have hT_le : symGradedNode τ γ N n - ((l : ℝ) - 1) * τ ≤ (K : ℝ) * τ := by
      have hnn : 0 ≤ ((l : ℝ) - 1) * τ :=
        mul_nonneg (by linarith [show (1 : ℝ) ≤ l by exact_mod_cast hlm.1]) hτ.le
      linarith
    have hpow : (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (α - β) ≤ M :=
      rpow_le_max_one_rpow hT_pos hT_le (by linarith) le_rfl
    have hexp : (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - β) =
        (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (α - β) *
          (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hnn : 0 ≤ (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
        (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
          min ((l : ℝ) * α + 1) ((2 - β) / γ) :=
      mul_nonneg (Real.rpow_nonneg hT_pos.le _)
        (Real.rpow_nonneg (div_pos hρ_pos hT_pos).le _)
    rw [hexp, mul_assoc ((symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (α - β))]
    exact mul_le_mul_of_nonneg_right hpow hnn
  calc ‖l1CaputoError τ γ β N n w‖
      ≤ C_m * ∑ l ∈ Finset.Icc 1 ℓ,
          (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - β) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
              min ((l : ℝ) * α + 1) ((2 - β) / γ) := hm hN hℓ hℓK hn1 hn2 hw
    _ ≤ C_m * ∑ l ∈ Finset.Icc 1 ℓ,
          M * ((symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
              min ((l : ℝ) * α + 1) ((2 - β) / γ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hCm.le
    _ = (C_m * M) * _ := by rw [← Finset.mul_sum]; ring

/-- Pointwise single-exponent truncation error bound (`Lemma lem-r`, L658–659) whenever block
exponents satisfy `σ ≤ σ_blk l` and `β ≤ σ_blk l`. -/
theorem norm_l1CaputoError_symGraded_le_pointwise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ γ β C σ : ℝ} {K : ℕ} {σ_blk : ℕ → ℝ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hσ0 : 0 < σ) (hσ_le : ∀ l ∈ Finset.Icc 1 K, σ ≤ σ_blk l)
    (hβ_le : ∀ l ∈ Finset.Icc 1 K, β ≤ σ_blk l) :
    ∃ C_pt > 0, ∀ {N ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C (σ_blk l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ‖l1CaputoError τ γ β N n w‖ ≤
        C_pt * (symGradedRho τ γ N / (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ)) ^
          min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  have hσ_pos : ∀ l ∈ Finset.Icc 1 K, 0 < σ_blk l := fun l hl ↦ hσ0.trans_le (hσ_le l hl)
  obtain ⟨C_m, hCm, hm⟩ :=
    norm_l1CaputoError_symGraded_le_multi (E := E) hτ hγ hβ0 hβ1 hC hK hσ_pos
  let η := min (σ + 1) ((2 - β) / γ)
  let M_T := max 1 ((K : ℝ) * τ) ^ (2 : ℝ)
  refine ⟨C_m * (K : ℝ) * M_T, by positivity, fun {N ℓ n w} hN hℓ hℓK hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hTℓ_ge : ρ ≤ t n - ((ℓ : ℝ) - 1) * τ := symGradedRho_le_node_sub_block hτ hγ hN hn1
  have hTℓ_pos : 0 < t n - ((ℓ : ℝ) - 1) * τ := hρ_pos.trans_le hTℓ_ge
  have hη_nn : 0 ≤ η := le_min (by linarith) (div_nonneg (by linarith) hγ0.le)
  have hterm : ∀ l ∈ Finset.Icc 1 ℓ,
      (t n - ((l : ℝ) - 1) * τ) ^ (min (σ_blk l) 2 - β) *
          (ρ / (t n - ((l : ℝ) - 1) * τ)) ^ min (σ_blk l + 1) ((2 - β) / γ) ≤
        M_T * (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ η := fun l hl ↦ by
    have hlm := Finset.mem_Icc.mp hl
    have hlK : l ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hlm.1, hlm.2.trans hℓK⟩
    have hTℓ_le_Tl : t n - ((ℓ : ℝ) - 1) * τ ≤ t n - ((l : ℝ) - 1) * τ := by
      have : (l : ℝ) ≤ ℓ := by exact_mod_cast hlm.2
      nlinarith
    have hTl_ge : ρ ≤ t n - ((l : ℝ) - 1) * τ := hTℓ_ge.trans hTℓ_le_Tl
    have hTl_pos : 0 < t n - ((l : ℝ) - 1) * τ := hρ_pos.trans_le hTl_ge
    have htn_le : t n ≤ (K : ℝ) * τ := by
      have hm_le := (strictMono_symGradedNode hτ hγ0 hN).monotone
        (hn2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hℓK 1))))
      rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1)] at hm_le
      push_cast at hm_le; linarith
    have hTl_le : t n - ((l : ℝ) - 1) * τ ≤ (K : ℝ) * τ := by
      have hnn : 0 ≤ ((l : ℝ) - 1) * τ :=
        mul_nonneg (by linarith [show (1 : ℝ) ≤ l by exact_mod_cast hlm.1]) hτ.le
      linarith
    have hpow1 : (t n - ((l : ℝ) - 1) * τ) ^ (min (σ_blk l) 2 - β) ≤ M_T :=
      rpow_le_max_one_rpow hTl_pos hTl_le
        (sub_nonneg.mpr (le_min (hβ_le l hlK) (by linarith)))
        (by linarith [min_le_right (σ_blk l) 2])
    have hη_le : η ≤ min (σ_blk l + 1) ((2 - β) / γ) :=
      min_le_min (by linarith [hσ_le l hlK]) le_rfl
    have hpow2 : (ρ / (t n - ((l : ℝ) - 1) * τ)) ^ min (σ_blk l + 1) ((2 - β) / γ) ≤
        (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ η :=
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hρ_pos hTl_pos)
        ((div_le_one hTl_pos).mpr hTl_ge) hη_le).trans
        (Real.rpow_le_rpow (div_pos hρ_pos hTl_pos).le
          (div_le_div_of_nonneg_left hρ_pos.le hTℓ_pos hTℓ_le_Tl) hη_nn)
    exact mul_le_mul hpow1 hpow2 (by positivity) (by dsimp [M_T]; positivity)
  have hsum_le : ∑ l ∈ Finset.Icc 1 ℓ,
      (t n - ((l : ℝ) - 1) * τ) ^ (min (σ_blk l) 2 - β) *
        (ρ / (t n - ((l : ℝ) - 1) * τ)) ^ min (σ_blk l + 1) ((2 - β) / γ) ≤
      (K : ℝ) * M_T * (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ η := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, show ℓ + 1 - 1 = ℓ by omega, nsmul_eq_mul]
    have hℓK' : (ℓ : ℝ) ≤ K := by exact_mod_cast hℓK
    have hnn : 0 ≤ M_T * (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ η := by dsimp [M_T]; positivity
    calc (ℓ : ℝ) * (M_T * (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ η)
        ≤ (K : ℝ) * (M_T * (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ η) :=
          mul_le_mul_of_nonneg_right hℓK' hnn
      _ = _ := by ring
  calc ‖l1CaputoError τ γ β N n w‖
      ≤ C_m * ∑ l ∈ Finset.Icc 1 ℓ,
          (t n - ((l : ℝ) - 1) * τ) ^ (min (σ_blk l) 2 - β) *
            (ρ / (t n - ((l : ℝ) - 1) * τ)) ^ min (σ_blk l + 1) ((2 - β) / γ) :=
        hm hN hℓ hℓK hn1 hn2 hw
    _ ≤ C_m * ((K : ℝ) * M_T * (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ η) :=
        mul_le_mul_of_nonneg_left hsum_le hCm.le
    _ = (C_m * (K : ℝ) * M_T) * (ρ / (t n - ((ℓ : ℝ) - 1) * τ)) ^ η := by ring

/-- Pointwise single-exponent truncation error bound for uniform blockwise regularity `σ ≥ β`. -/
theorem norm_l1CaputoError_symGraded_le_pointwise_uniform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ γ β C σ : ℝ} {K : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hσ : β ≤ σ) :
    ∃ C_pt > 0, ∀ {N ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C σ (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ‖l1CaputoError τ γ β N n w‖ ≤
        C_pt * (symGradedRho τ γ N / (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ)) ^
          min (σ + 1) ((2 - β) / γ) :=
  norm_l1CaputoError_symGraded_le_pointwise hτ hγ hβ0 hβ1 hC hK (hβ0.trans_le hσ)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ hσ)

/-- Pointwise truncation error bound (`Lemma lem-r`, L658–659) for linearly increasing regularity
`σ_blk l = l * σ` with `β ≤ σ` (covering both `σ = α` for `u` and `σ = β` for `v`). -/
theorem norm_l1CaputoError_symGraded_le_pointwise_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ γ β C σ : ℝ} {K : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hσ : β ≤ σ) :
    ∃ C_pt > 0, ∀ {N ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C ((l : ℝ) * σ) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ‖l1CaputoError τ γ β N n w‖ ≤
        C_pt * (symGradedRho τ γ N / (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ)) ^
          min (σ + 1) ((2 - β) / γ) :=
  norm_l1CaputoError_symGraded_le_pointwise hτ hγ hβ0 hβ1 hC hK (hβ0.trans_le hσ)
    (fun l hl ↦ le_mul_of_one_le_left (hβ0.trans_le hσ).le
      (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
    (fun l hl ↦ hσ.trans (le_mul_of_one_le_left (hβ0.trans_le hσ).le
      (by exact_mod_cast (Finset.mem_Icc.mp hl).1)))

end MultiAndPointwise

end Papers.arxiv_2609_33406
