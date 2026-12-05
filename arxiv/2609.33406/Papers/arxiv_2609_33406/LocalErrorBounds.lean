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

public import Papers.arxiv_2609_33406.LocalError

import Papers.arxiv_2609_33406.SingularQuadrature
import Papers.arxiv_2609_33406.TruncationError

/-!
# Inhomogeneous and Delay-Block Barrier Estimates for `Theorem thm-error`

Proves the inhomogeneous (`localKernelB`) and delay-block (`B_err`) localized comparison bounds
across all four `γ` regimes for Section 4.2 of Dakang Cen, Caixia Ou, Seakweng Vong, and Zhibo
Wang, *Some new numerical schemes for delay sub-diffusion equations via the idea of symmetry*,
`arXiv:2609.33406v1`.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Inhomogeneous and Delay-Block Comparison Bounds (`L1358–1428`) -/

section Bounds

private lemma localError_inhomog_one_two_three {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hγ1 : 1 ≤ γ) (hγ_le : γ ≤ (2 - β) / β) {K : ℕ} (hK : 1 ≤ K) :
    let η : ℕ → ℝ := fun l ↦ min ((l : ℝ) * β + 1) ((2 - β) / γ) - 1
    ∃ C > 0, ∀ {N ℓ n : ℕ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      localKernelB τ γ β N η n ≤ C * localErrorMRepaired τ γ β N ℓ n := by
  intro η
  have hβ1 : β < 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  have hη : (∀ l ∈ Finset.Icc 1 K, 0 < η l) ∨ (∀ l ∈ Finset.Icc 1 K, η l = 0) ∨
      ((∀ l ∈ Finset.Icc 1 K, β - 1 ≤ η l ∧ η l < 0) ∧ (∀ l ∈ Finset.Icc 1 K, η l = η 1)) := by
    rcases lt_trichotomy γ (2 - β) with h1 | rfl | h1
    · refine Or.inl fun l hl ↦ ?_
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hq : 1 < (2 - β) / γ := (one_lt_div hγ0).mpr h1
      have hlβ : 1 < (l : ℝ) * β + 1 := by nlinarith
      dsimp [η]; linarith [lt_min hlβ hq]
    · refine Or.inr (Or.inl fun l hl ↦ ?_)
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hq : (2 - β) / (2 - β) = 1 := div_self (by linarith)
      have hlβ : 1 ≤ (l : ℝ) * β + 1 := by nlinarith
      dsimp [η]; rw [hq, min_eq_right hlβ, sub_self]
    · refine Or.inr (Or.inr ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩)
      · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
        have hq_lt : (2 - β) / γ < 1 := (div_lt_one hγ0).mpr h1
        have hq_ge : β ≤ (2 - β) / γ := (le_div_iff₀ hγ0).mpr
          (mul_comm β γ ▸ (le_div_iff₀ hβ0).mp hγ_le)
        have hlβ : 1 ≤ (l : ℝ) * β + 1 := by nlinarith
        dsimp [η]; rw [min_eq_right (hq_lt.le.trans hlβ)]; exact ⟨by linarith, by linarith⟩
      · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
        have hq_lt : (2 - β) / γ < 1 := (div_lt_one hγ0).mpr h1
        have hlβ : 1 ≤ (l : ℝ) * β + 1 := by nlinarith
        have h1β : 1 ≤ ((1 : ℕ) : ℝ) * β + 1 := by simp; linarith
        dsimp [η]; rw [min_eq_right (hq_lt.le.trans hlβ), min_eq_right (hq_lt.le.trans h1β)]
  have hη4 : (∀ l ∈ Finset.Icc 1 K, 0 < η l) ∨ (∀ l ∈ Finset.Icc 1 K, η l = 0) ∨
      ((∀ l ∈ Finset.Icc 1 K, β - 1 ≤ η l ∧ η l < 0) ∧ (∀ l ∈ Finset.Icc 1 K, η l = η 1)) ∨
      (∀ l ∈ Finset.Icc 1 K, η l ≤ β - 1) := by
    rcases hη with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  obtain ⟨C_bm, hC_bm, hBM⟩ := localKernelB_le_localBarrierM hτ hβ0 hβ1 hγ1 hγ_le hK hη4
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hη with h_pos | h_eq | ⟨h_neg, h_const⟩
  · refine ⟨C_bm * (K : ℝ) * (τ / 2), by positivity, fun {N ℓ n} hN hℓ1 hℓK hn1 hn2 ↦ ?_⟩
    have hlt : γ < 2 - β := by
      have hm1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
      have h := h_pos 1 hm1; dsimp [η] at h
      exact (one_lt_div hγ0).mp (lt_of_lt_of_le (by linarith) (min_le_right _ _))
    have hB := hBM hN hℓ1 hℓK hn1 hn2
    rw [localBarrierM_of_pos τ γ β N ℓ n fun l hl ↦ h_pos l (Finset.Icc_subset_Icc_right hℓK hl)]
      at hB
    have hρ := symGradedRho_pos (γ := γ) hτ hN
    have hsn := symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩) hn1
    have hsn_pos : 0 < symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ := hρ.trans_le hsn
    have hsum_le : ∑ l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N *
          (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - 1) ≤
        (K : ℝ) * (symGradedRho τ γ N *
          (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - 1)) := by
      refine (Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hsn_pos (by
          have hlp : (l : ℝ) ≤ ℓ := by exact_mod_cast (Finset.mem_Icc.mp hl).2
          linarith [show ((l : ℝ) - 1) * τ ≤ ((ℓ : ℝ) - 1) * τ by nlinarith only [hlp, hτ]])
          (by linarith)) hρ.le).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      gcongr
    rw [localErrorMRepaired_of_lt τ γ β N ℓ n hlt]
    calc localKernelB τ γ β N η n
        ≤ C_bm * ((K : ℝ) * (symGradedRho τ γ N *
            (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - 1))) :=
          hB.trans (mul_le_mul_of_nonneg_left hsum_le hC_bm.le)
      _ = _ := by rw [symGradedRho_def]; ring
  · refine ⟨C_bm * (K : ℝ) * (τ / 2), by positivity, fun {N ℓ n} hN hℓ1 hℓK hn1 hn2 ↦ ?_⟩
    have heq : γ = 2 - β := by
      have hm1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
      have h := h_eq 1 hm1; dsimp [η] at h
      have h1_lt : 1 < ((1 : ℕ) : ℝ) * β + 1 := by rw [Nat.cast_one, one_mul]; linarith
      have hmin : min (((1 : ℕ) : ℝ) * β + 1) ((2 - β) / γ) = 1 := by linarith
      have hdiv : (2 - β) / γ = 1 := by
        rcases min_cases (((1 : ℕ) : ℝ) * β + 1) ((2 - β) / γ) with ⟨hmin1, _⟩ | ⟨hmin2, _⟩
        · linarith
        · linarith
      exact ((div_eq_one_iff_eq hγ0.ne').mp hdiv).symm
    have hB := hBM hN hℓ1 hℓK hn1 hn2
    rw [localBarrierM_of_eq_zero τ γ β N hℓ1 n fun l hl ↦
      h_eq l (Finset.Icc_subset_Icc_right hℓK hl)] at hB
    have hρ := symGradedRho_pos (γ := γ) hτ hN
    have hsn := symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩) hn1
    have hsn_pos : 0 < symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ := hρ.trans_le hsn
    have hlog_nn : 0 ≤ 1 + Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) /
        symGradedRho τ γ N) := by linarith [Real.log_nonneg ((one_le_div hρ).mpr hsn)]
    have hsum_le : ∑ l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N *
          (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - 1) *
          (1 + Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) / symGradedRho τ γ N)) ≤
        (K : ℝ) * (symGradedRho τ γ N * (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - 1) *
          (1 + Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) / symGradedRho τ γ N))) := by
      refine (Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hsn_pos (by
          have hlp : (l : ℝ) ≤ ℓ := by exact_mod_cast (Finset.mem_Icc.mp hl).2
          linarith [show ((l : ℝ) - 1) * τ ≤ ((ℓ : ℝ) - 1) * τ by nlinarith only [hlp, hτ]])
          (by linarith)) hρ.le) hlog_nn).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      gcongr
    have hρ_eq : symGradedRho τ γ N = (τ / 2) * (N : ℝ) ^ (β - 2) := by
      rw [symGradedRho_def, heq, show -(2 - β) = β - 2 by ring]
    rw [localErrorMRepaired_of_eq τ γ β N ℓ n heq]
    calc localKernelB τ γ β N η n
        ≤ C_bm * ((K : ℝ) * (symGradedRho τ γ N *
            (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - 1) *
            (1 + Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) /
              symGradedRho τ γ N)))) :=
          hB.trans (mul_le_mul_of_nonneg_left hsum_le hC_bm.le)
      _ = _ := by rw [hρ_eq]; ring
  · refine ⟨C_bm * (K : ℝ) * (τ / 2) ^ ((2 - β) / γ) * (Real.log 2)⁻¹, by positivity,
        fun {N ℓ n} hN hℓ1 hℓK hn1 hn2 ↦ ?_⟩
    have hm1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
    have hgt : 2 - β < γ := by
      have h := (h_neg 1 hm1).2; dsimp [η] at h
      have h1_lt : 1 < ((1 : ℕ) : ℝ) * β + 1 := by rw [Nat.cast_one, one_mul]; linarith
      exact (div_lt_one hγ0).mp (by
        rcases min_cases (((1 : ℕ) : ℝ) * β + 1) ((2 - β) / γ) with ⟨hmin1, _⟩ | ⟨hmin2, _⟩
        · linarith
        · linarith)
    have hη_eq : η 1 = (2 - β) / γ - 1 := by
      dsimp [η]
      have h1_lt : 1 < ((1 : ℕ) : ℝ) * β + 1 := by rw [Nat.cast_one, one_mul]; linarith
      have hq_lt : (2 - β) / γ < 1 := (div_lt_one hγ0).mpr hgt
      rw [min_eq_right (hq_lt.le.trans h1_lt.le)]
    have hB := hBM hN hℓ1 hℓK hn1 hn2
    rw [localBarrierM_of_mem_Ico τ γ β N hℓ1 n
      (fun l hl ↦ h_neg l (Finset.Icc_subset_Icc_right hℓK hl))
      (fun l hl ↦ h_const l (Finset.Icc_subset_Icc_right hℓK hl))] at hB
    have hρ := symGradedRho_pos (γ := γ) hτ hN
    have hsn := symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩) hn1
    have hsn_pos : 0 < symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ := hρ.trans_le hsn
    have hsum_eq : ∑ l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ (η l + 1) *
          (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - η l - 1) =
        (ℓ : ℝ) * (symGradedRho τ γ N ^ ((2 - β) / γ) *
          (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - (2 - β) / γ)) := by
      have hcon : ∀ l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ (η l + 1) *
            (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - η l - 1) =
          symGradedRho τ γ N ^ ((2 - β) / γ) *
            (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) := fun l hl ↦ by
        rw [h_const l (Finset.Icc_subset_Icc_right hℓK hl), hη_eq]; ring_nf
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
        nsmul_eq_mul]
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hρ_pow : symGradedRho τ γ N ^ ((2 - β) / γ) =
        (τ / 2) ^ ((2 - β) / γ) * (N : ℝ) ^ (β - 2) := by
      rw [symGradedRho_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le,
        show -γ * ((2 - β) / γ) = β - 2 by field_simp [hγ0.ne']; ring]
    have hlog1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * (N : ℝ)) := by
      rw [← one_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2, one_mul]
      exact Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ 2 * N))
    have hℓK_r : (ℓ : ℝ) ≤ K := by exact_mod_cast hℓK
    have hterm_nn : 0 ≤ (N : ℝ) ^ (β - 2) *
        (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) :=
      mul_nonneg (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hsn_pos.le _)
    rw [localErrorMRepaired_of_Ioc τ γ β N ℓ n hgt hγ_le]
    calc localKernelB τ γ β N η n
        ≤ C_bm * ((K : ℝ) * ((τ / 2) ^ ((2 - β) / γ) * ((N : ℝ) ^ (β - 2) *
            (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - (2 - β) / γ)))) := by
          rw [hsum_eq, hρ_pow] at hB
          refine hB.trans (mul_le_mul_of_nonneg_left ?_ hC_bm.le)
          nlinarith [mul_nonneg (Real.rpow_nonneg (half_pos hτ).le ((2 - β) / γ)) hterm_nn]
      _ = C_bm * (K : ℝ) * (τ / 2) ^ ((2 - β) / γ) * 1 * ((N : ℝ) ^ (β - 2) *
            (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - (2 - β) / γ)) := by ring
      _ ≤ C_bm * (K : ℝ) * (τ / 2) ^ ((2 - β) / γ) * ((Real.log 2)⁻¹ * Real.log (2 * (N : ℝ))) *
            ((N : ℝ) ^ (β - 2) *
              (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - (2 - β) / γ)) := by gcongr
      _ = _ := by ring

private lemma localError_inhomog_four {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ_gt : (2 - β) / β < γ) {K : ℕ} (_hK : 1 ≤ K) :
    let η : ℕ → ℝ := fun l ↦ min ((l : ℝ) * β + 1) ((2 - β) / γ) - 1
    ∃ C > 0, ∀ {N ℓ n : ℕ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      localKernelB τ γ β N η n ≤ C * localErrorMRepaired τ γ β N ℓ n := by
  intro η
  have hγ0 : 0 < γ := lt_trans (div_pos (by linarith) hβ0) hγ_gt
  have hlt1 : 2 - β < γ := by
    have : 2 - β < (2 - β) / β := lt_div_iff₀ hβ0 |>.mpr (by nlinarith)
    linarith
  have hq_lt_β : (2 - β) / γ < β := (div_lt_iff₀ hγ0).mpr (by
    have := (div_lt_iff₀ hβ0).mp hγ_gt; linarith)
  have hη_eq : ∀ l ∈ Finset.Icc 1 K, η l = (2 - β) / γ - 1 := fun l hl ↦ by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
    have hlβ : β ≤ (l : ℝ) * β + 1 := by nlinarith
    dsimp [η]; rw [min_eq_right (hq_lt_β.le.trans hlβ)]
  let C_m := Real.Gamma (1 - β) * max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * β)
  have hCm_pos : 0 < C_m := mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hβ1))
    (Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _)
  refine ⟨C_m * (τ / 2) ^ ((2 - β) / γ), by positivity, fun {N ℓ n} hN hℓ1 hℓK hn1 hn2 ↦ ?_⟩
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := theorem_M_case_le_beta_sub_one (η := η) hτ hρ hβ0 hβ1 zero_le_one hN hℓ1 hℓK hn1 hn2
    (strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N))
    (fun l _ ↦ symGradedNode_two_mul_mul τ hN hγ0.ne' l)
    (fun l hl ↦ by rw [hη_eq l (Finset.Icc_subset_Icc_right hℓK hl)]; linarith)
    (localKernelB_two_mul τ γ β N η) (fun p hp j hj ↦ by
      have hjm := Finset.mem_Icc.mp hj
      rw [localKernelB_caputoDiff hτ hγ0 hβ1 hN (Finset.mem_Icc.mp hp).1 hjm.1
        (hjm.2.trans (min_le_right _ _)), one_mul])
  rw [localErrorMRepaired_of_gt τ γ β N ℓ n hlt1 hγ_gt]
  refine hm.trans_eq ?_
  rw [mul_one, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hη_eq l (Finset.Icc_subset_Icc_right hℓK hl),
    show (2 - β) / γ - 1 + 1 = (2 - β) / γ by ring,
    show β - ((2 - β) / γ - 1) - 1 = β - (2 - β) / γ by ring,
    symGradedRho_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
    ← Real.rpow_mul hN_pos.le,
    show -γ * ((2 - β) / γ) = β - 2 by field_simp [hγ0.ne']; ring]
  dsimp [C_m]; ring

private lemma localError_delay_one_two_three {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hγ1 : 1 ≤ γ) (hγ_le : γ ≤ (2 - β) / β) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ {N ℓ n : ℕ} {B : ℕ → ℝ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → B (2 * N) = 0 → (∀ r, 0 ≤ B r) →
      (∀ j ∈ Finset.Icc (2 * N + 1) n,
        l1CaputoDiff (symGradedNode τ γ N) β (2 * N) B j =
          if j ≤ 4 * N then 0
          else localErrorMRepaired τ γ β N ((j - 1) / (2 * N) - 1) (j - 2 * N)) →
      B n ≤ C * localErrorMRepaired τ γ β N ℓ n := by
  have hβ1 : β < 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  have hneg_β_lo : β - 1 ≤ -β := by linarith
  have hneg_β_lt : -β < 0 := by linarith
  obtain ⟨C_neg, hC_neg, hM_neg⟩ :=
    theorem_M_case_four_neg hτ hβ0 hβ1 hγ1 hγ_le hneg_β_lo hneg_β_lt zero_le_one hK
  rcases lt_trichotomy γ (2 - β) with h1 | rfl | h1
  · refine ⟨C_neg * (K : ℝ) * τ ^ β, by positivity,
        fun {N ℓ n B} hN hℓ1 hℓK hn1 hn2 hB0 hB_nn hB_diff ↦ ?_⟩
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
    have hρ := symGradedRho_pos (γ := γ) hτ hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    let s_N : ℝ := (N : ℝ) ^ (-γ) * ρ ^ β
    have hsN_pos : 0 < s_N := mul_pos (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos hρ _)
    let V : ℕ → ℝ := (s_N⁻¹) • B
    have hV_diff : ∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        l1CaputoDiff t β (2 * N) (fun k ↦ |V k|) j ≤
          1 * ∑ _l ∈ Finset.Icc 1 p, ρ ^ (-β) * (t j - ((p : ℝ) - 1) * τ) ^ (-(-β) - 1) := by
      intro p hp j hj
      have hpm := Finset.mem_Icc.mp hp; have hjm := Finset.mem_Icc.mp hj
      have hV_abs : (fun k ↦ |V k|) = V := funext fun k ↦
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hsN_pos.le) (hB_nn k))
      have hj_n : j ∈ Finset.Icc (2 * N + 1) n :=
        Finset.mem_Icc.mpr ⟨by nlinarith [hpm.1], hjm.2.trans (min_le_left _ _)⟩
      rw [hV_abs, l1CaputoDiff_smul, smul_eq_mul, hB_diff j hj_n]
      have hsum_nn : 0 ≤ ∑ _l ∈ Finset.Icc 1 p,
          ρ ^ (-β) * (t j - ((p : ℝ) - 1) * τ) ^ (-(-β) - 1) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN
            (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩) hjm.1)) _)
      split_ifs with hj4
      · rw [mul_zero, one_mul]; exact hsum_nn
      · push Not at hj4
        have hdiv := div_two_mul_eq_block hN hjm.1 (hjm.2.trans (min_le_right _ _))
        have hp2 : 2 ≤ p :=
          hdiv ▸ (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
        rw [hdiv, localErrorMRepaired_of_lt τ γ β N (p - 1) (j - 2 * N) h1]
        have hsub_eq : t (j - 2 * N) - (((p - 1 : ℕ) : ℝ) - 1) * τ = t j - ((p : ℝ) - 1) * τ := by
          dsimp [t]; rw [symGradedNode_sub_two_mul τ hN hγ0.ne' (by omega),
            Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
        rw [hsub_eq, one_mul]
        have hsingle : s_N⁻¹ * ((N : ℝ) ^ (-γ) * (t j - ((p : ℝ) - 1) * τ) ^ (β - 1)) =
            ρ ^ (-β) * (t j - ((p : ℝ) - 1) * τ) ^ (-(-β) - 1) := by
          dsimp [s_N, ρ]
          rw [show -(-β) - 1 = β - 1 by ring, Real.rpow_neg (symGradedRho_pos hτ hN).le]
          field_simp [hsN_pos.ne', (Real.rpow_pos_of_pos hN_pos (-γ)).ne',
            (symGradedRho_pos (γ := γ) hτ hN).ne']
        rw [hsingle]
        exact Finset.single_le_sum (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN
            (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩) hjm.1)) _))
          (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩)
    have hV_res := hM_neg hN hℓ1 hℓK hn1 hn2 (by simp [V, hB0]) hV_diff
    have hV_nn : 0 ≤ V n := mul_nonneg (inv_nonneg.mpr hsN_pos.le) (hB_nn n)
    rw [abs_of_nonneg hV_nn, mul_one] at hV_res
    have hsn := symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩) hn1
    have hsn_pos : 0 < t n - ((ℓ : ℝ) - 1) * τ := hρ.trans_le hsn
    have hsn_le_τ : t n - ((ℓ : ℝ) - 1) * τ ≤ τ := node_sub_block_le_tau hτ hγ1 hN hn2
    have hB_le : B n ≤ C_neg * (K : ℝ) * (N : ℝ) ^ (-γ) *
        (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1) := by
      have hsum_eq : ∑ _l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ (-β) *
            (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - (-β) - 1) =
          (ℓ : ℝ) * (ρ ^ (-β) * (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1)) := by
        rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
          show β - (-β) - 1 = 2 * β - 1 by ring]
      have hV_mul : B n ≤ C_neg * (ℓ : ℝ) *
          (s_N * (ρ ^ (-β) * (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1))) := by
        calc B n = s_N * V n := by dsimp [V]; simp [hsN_pos.ne']
          _ ≤ _ := (mul_le_mul_of_nonneg_left hV_res hsN_pos.le).trans_eq (by rw [hsum_eq]; ring)
      have hρ_canc : s_N * (ρ ^ (-β) * (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1)) =
          (N : ℝ) ^ (-γ) * (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1) := by
        dsimp [s_N, ρ]; rw [Real.rpow_neg (symGradedRho_pos hτ hN).le]
        field_simp [(symGradedRho_pos (γ := γ) hτ hN).ne']
      calc B n ≤ C_neg * (ℓ : ℝ) * (s_N * (ρ ^ (-β) * (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1))) :=
            hV_mul
        _ = C_neg * (ℓ : ℝ) * ((N : ℝ) ^ (-γ) * (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1)) := by
            rw [hρ_canc]
        _ ≤ C_neg * (K : ℝ) * (N : ℝ) ^ (-γ) * (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1) := by
            have hℓK_r : (ℓ : ℝ) ≤ K := by exact_mod_cast hℓK
            nlinarith [mul_pos hC_neg (mul_pos (Real.rpow_pos_of_pos hN_pos (-γ))
              (Real.rpow_pos_of_pos hsn_pos (2 * β - 1)))]
    have hpow_fac : (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1) ≤
        τ ^ β * (t n - ((ℓ : ℝ) - 1) * τ) ^ (β - 1) := by
      have hsp : (t n - ((ℓ : ℝ) - 1) * τ) ^ (2 * β - 1) =
          (t n - ((ℓ : ℝ) - 1) * τ) ^ β * (t n - ((ℓ : ℝ) - 1) * τ) ^ (β - 1) := by
        rw [← Real.rpow_add hsn_pos]; congr 1; ring
      rw [hsp]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hsn_pos.le hsn_le_τ hβ0.le)
        (Real.rpow_nonneg hsn_pos.le _)
    rw [localErrorMRepaired_of_lt τ γ β N ℓ n h1]
    calc B n ≤ C_neg * (K : ℝ) * (N : ℝ) ^ (-γ) *
            (τ ^ β * (t n - ((ℓ : ℝ) - 1) * τ) ^ (β - 1)) :=
          hB_le.trans (mul_le_mul_of_nonneg_left hpow_fac (by positivity))
      _ = _ := by ring
  · refine ⟨C_neg * (K : ℝ) * τ ^ β * (1 + β⁻¹), by positivity,
        fun {N ℓ n B} hN hℓ1 hℓK hn1 hn2 hB0 hB_nn hB_diff ↦ ?_⟩
    let t := symGradedNode τ (2 - β) N; let ρ := symGradedRho τ (2 - β) N
    have hρ := symGradedRho_pos (γ := 2 - β) hτ hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hρ_le_τ : ρ ≤ τ := (symGradedRho_le_half_tau hτ hγ1 hN).trans (by linarith)
    have hlog_τ_nn : 0 ≤ Real.log (τ / ρ) := Real.log_nonneg ((one_le_div hρ).mpr hρ_le_τ)
    let L_τ := 1 + Real.log (τ / ρ)
    have hL_pos : 0 < L_τ := by dsimp [L_τ]; linarith
    let s_N : ℝ := (N : ℝ) ^ (β - 2) * L_τ * ρ ^ β
    have hsN_pos : 0 < s_N := mul_pos (mul_pos (Real.rpow_pos_of_pos hN_pos _) hL_pos)
      (Real.rpow_pos_of_pos hρ _)
    let V : ℕ → ℝ := (s_N⁻¹) • B
    have hV_diff : ∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        l1CaputoDiff t β (2 * N) (fun k ↦ |V k|) j ≤
          1 * ∑ _l ∈ Finset.Icc 1 p, ρ ^ (-β) * (t j - ((p : ℝ) - 1) * τ) ^ (-(-β) - 1) := by
      intro p hp j hj
      have hpm := Finset.mem_Icc.mp hp; have hjm := Finset.mem_Icc.mp hj
      have hV_abs : (fun k ↦ |V k|) = V := funext fun k ↦
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hsN_pos.le) (hB_nn k))
      have hj_n : j ∈ Finset.Icc (2 * N + 1) n :=
        Finset.mem_Icc.mpr ⟨by nlinarith [hpm.1], hjm.2.trans (min_le_left _ _)⟩
      rw [hV_abs, l1CaputoDiff_smul, smul_eq_mul, hB_diff j hj_n]
      have hsum_nn : 0 ≤ ∑ _l ∈ Finset.Icc 1 p,
          ρ ^ (-β) * (t j - ((p : ℝ) - 1) * τ) ^ (-(-β) - 1) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN
            (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩) hjm.1)) _)
      split_ifs with hj4
      · rw [mul_zero, one_mul]; exact hsum_nn
      · push Not at hj4
        have hdiv := div_two_mul_eq_block hN hjm.1 (hjm.2.trans (min_le_right _ _))
        have hp2 : 2 ≤ p :=
          hdiv ▸ (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
        rw [hdiv, localErrorMRepaired_of_eq τ (2 - β) β N (p - 1) (j - 2 * N) rfl]
        have hsub_eq : t (j - 2 * N) - (((p - 1 : ℕ) : ℝ) - 1) * τ = t j - ((p : ℝ) - 1) * τ := by
          dsimp [t]; rw [symGradedNode_sub_two_mul τ hN hγ0.ne' (by omega),
            Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
        rw [hsub_eq, one_mul]
        have hsub_le_τ : t j - ((p : ℝ) - 1) * τ ≤ τ :=
          node_sub_block_le_tau hτ hγ1 hN (hjm.2.trans (min_le_right _ _))
        have hsub_pos : 0 < t j - ((p : ℝ) - 1) * τ :=
          hρ.trans_le (symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN
            (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩) hjm.1)
        have hlog_le : 1 + Real.log ((t j - ((p : ℝ) - 1) * τ) / ρ) ≤ L_τ := by
          dsimp [L_τ]; gcongr
        have hbound : s_N⁻¹ * ((N : ℝ) ^ (β - 2) * (t j - ((p : ℝ) - 1) * τ) ^ (β - 1) *
              (1 + Real.log ((t j - ((p : ℝ) - 1) * τ) / ρ))) ≤
            ρ ^ (-β) * (t j - ((p : ℝ) - 1) * τ) ^ (-(-β) - 1) := by
          have hmul := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (inv_nonneg.mpr hsN_pos.le)
            (mul_nonneg (Real.rpow_nonneg hN_pos.le (β - 2))
              (Real.rpow_nonneg hsub_pos.le (β - 1))))
          refine (hmul.trans_eq' (by ring)).trans_eq ?_
          dsimp [s_N, ρ]
          rw [show -(-β) - 1 = β - 1 by ring, Real.rpow_neg (symGradedRho_pos hτ hN).le]
          field_simp [hL_pos.ne', (Real.rpow_pos_of_pos hN_pos (β - 2)).ne',
            (symGradedRho_pos (γ := 2 - β) hτ hN).ne']
        exact hbound.trans (Finset.single_le_sum (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg hsub_pos.le _)) (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩))
    have hV_res := hM_neg hN hℓ1 hℓK hn1 hn2 (by simp [V, hB0]) hV_diff
    have hV_nn : 0 ≤ V n := mul_nonneg (inv_nonneg.mpr hsN_pos.le) (hB_nn n)
    rw [abs_of_nonneg hV_nn, mul_one] at hV_res
    let s_n := t n - ((ℓ : ℝ) - 1) * τ
    have hsn_ge : ρ ≤ s_n :=
      symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩) hn1
    have hsn_pos : 0 < s_n := hρ.trans_le hsn_ge
    have hsn_le_τ : s_n ≤ τ := node_sub_block_le_tau hτ hγ1 hN hn2
    have hB_le : B n ≤ C_neg * (K : ℝ) * (N : ℝ) ^ (β - 2) * L_τ * s_n ^ (2 * β - 1) := by
      have hsum_eq : ∑ _l ∈ Finset.Icc 1 ℓ, symGradedRho τ (2 - β) N ^ (-β) *
            (symGradedNode τ (2 - β) N n - ((ℓ : ℝ) - 1) * τ) ^ (β - (-β) - 1) =
          (ℓ : ℝ) * (ρ ^ (-β) * s_n ^ (2 * β - 1)) := by
        rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
          show β - (-β) - 1 = 2 * β - 1 by ring]
      have hV_mul : B n ≤ C_neg * (ℓ : ℝ) * (s_N * (ρ ^ (-β) * s_n ^ (2 * β - 1))) := by
        calc B n = s_N * V n := by dsimp [V]; simp [hsN_pos.ne']
          _ ≤ _ := (mul_le_mul_of_nonneg_left hV_res hsN_pos.le).trans_eq (by rw [hsum_eq]; ring)
      have hρ_canc : s_N * (ρ ^ (-β) * s_n ^ (2 * β - 1)) =
          (N : ℝ) ^ (β - 2) * L_τ * s_n ^ (2 * β - 1) := by
        dsimp [s_N, ρ]; rw [Real.rpow_neg (symGradedRho_pos hτ hN).le]
        field_simp [(symGradedRho_pos (γ := 2 - β) hτ hN).ne']
      calc B n ≤ C_neg * (ℓ : ℝ) * (s_N * (ρ ^ (-β) * s_n ^ (2 * β - 1))) := hV_mul
        _ = C_neg * (ℓ : ℝ) * ((N : ℝ) ^ (β - 2) * L_τ * s_n ^ (2 * β - 1)) := by rw [hρ_canc]
        _ ≤ C_neg * (K : ℝ) * (N : ℝ) ^ (β - 2) * L_τ * s_n ^ (2 * β - 1) := by
            have hℓK_r : (ℓ : ℝ) ≤ K := by exact_mod_cast hℓK
            nlinarith [mul_pos hC_neg (mul_pos (Real.rpow_pos_of_pos hN_pos (β - 2))
              (mul_pos hL_pos (Real.rpow_pos_of_pos hsn_pos (2 * β - 1))))]
    have hlog_split : L_τ * s_n ^ β ≤ τ ^ β * (1 + β⁻¹) * (1 + Real.log (s_n / ρ)) := by
      have hlog_eq : Real.log (τ / ρ) = Real.log (τ / s_n) + Real.log (s_n / ρ) := by
        rw [← Real.log_mul (div_pos hτ hsn_pos).ne' (div_pos hsn_pos hρ).ne']
        dsimp [ρ]; congr 1; field_simp [hsn_pos.ne', hρ.ne']
      have hlog_sn : Real.log (τ / s_n) ≤ β⁻¹ * (τ / s_n) ^ β :=
        real_log_le_rpow_div hβ0 ((one_le_div hsn_pos).mpr hsn_le_τ)
      have hmul_sn : Real.log (τ / s_n) * s_n ^ β ≤ β⁻¹ * τ ^ β := by
        refine (mul_le_mul_of_nonneg_right hlog_sn (Real.rpow_nonneg hsn_pos.le _)).trans_eq ?_
        rw [Real.div_rpow hτ.le hsn_pos.le]
        field_simp [(Real.rpow_pos_of_pos hsn_pos β).ne']
      have hsn_β : s_n ^ β ≤ τ ^ β := Real.rpow_le_rpow hsn_pos.le hsn_le_τ hβ0.le
      have hlog_sn_nn : 0 ≤ Real.log (s_n / ρ) := Real.log_nonneg ((one_le_div hρ).mpr hsn_ge)
      calc L_τ * s_n ^ β = (1 + Real.log (s_n / ρ)) * s_n ^ β + Real.log (τ / s_n) * s_n ^ β := by
            dsimp [L_τ]; rw [hlog_eq]; ring
        _ ≤ (1 + Real.log (s_n / ρ)) * τ ^ β + β⁻¹ * τ ^ β :=
            add_le_add (mul_le_mul_of_nonneg_left hsn_β (by linarith)) hmul_sn
        _ ≤ τ ^ β * (1 + β⁻¹) * (1 + Real.log (s_n / ρ)) := by
            have : β⁻¹ * τ ^ β ≤ β⁻¹ * τ ^ β * (1 + Real.log (s_n / ρ)) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
            linarith
    have hsp : s_n ^ (2 * β - 1) = s_n ^ β * s_n ^ (β - 1) := by
      rw [← Real.rpow_add hsn_pos]; congr 1; ring
    rw [localErrorMRepaired_of_eq τ (2 - β) β N ℓ n rfl]
    calc B n ≤ C_neg * (K : ℝ) * (N : ℝ) ^ (β - 2) * (L_τ * s_n ^ β) * s_n ^ (β - 1) := by
          rw [hsp] at hB_le; linarith
      _ ≤ C_neg * (K : ℝ) * (N : ℝ) ^ (β - 2) *
            (τ ^ β * (1 + β⁻¹) * (1 + Real.log (s_n / ρ))) * s_n ^ (β - 1) := by
          gcongr
      _ = _ := by dsimp [s_n, t, ρ]; ring
  · let η₀ : ℝ := (2 - β) / γ - 1
    have hη_lo : β - 1 ≤ η₀ := by
      have : β ≤ (2 - β) / γ := (le_div_iff₀ hγ0).mpr (mul_comm β γ ▸ (le_div_iff₀ hβ0).mp hγ_le)
      dsimp [η₀]; linarith
    have hη_hi : η₀ < 0 := by
      have : (2 - β) / γ < 1 := (div_lt_one hγ0).mpr h1
      dsimp [η₀]; linarith
    obtain ⟨C_neg3, hC_neg3, hM_neg3⟩ :=
      theorem_M_case_four_neg hτ hβ0 hβ1 hγ1 hγ_le hη_lo hη_hi zero_le_one hK
    refine ⟨C_neg3 * (K : ℝ) * τ ^ β, by positivity,
        fun {N ℓ n B} hN hℓ1 hℓK hn1 hn2 hB0 hB_nn hB_diff ↦ ?_⟩
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
    have hρ := symGradedRho_pos (γ := γ) hτ hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) :=
      (Real.log_pos one_lt_two).trans_le
        (Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ 2 * N)))
    let s_N : ℝ := (N : ℝ) ^ (β - 2) * Real.log (2 * (N : ℝ)) * τ ^ β * ρ ^ (-η₀)
    have hsN_pos : 0 < s_N := mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hN_pos _)
      hlog2N_pos) (Real.rpow_pos_of_pos hτ _)) (Real.rpow_pos_of_pos hρ _)
    let V : ℕ → ℝ := (s_N⁻¹) • B
    have hV_diff : ∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        l1CaputoDiff t β (2 * N) (fun k ↦ |V k|) j ≤
          1 * ∑ _l ∈ Finset.Icc 1 p, ρ ^ η₀ * (t j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1) := by
      intro p hp j hj
      have hpm := Finset.mem_Icc.mp hp; have hjm := Finset.mem_Icc.mp hj
      have hV_abs : (fun k ↦ |V k|) = V := funext fun k ↦
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hsN_pos.le) (hB_nn k))
      have hj_n : j ∈ Finset.Icc (2 * N + 1) n :=
        Finset.mem_Icc.mpr ⟨by nlinarith [hpm.1], hjm.2.trans (min_le_left _ _)⟩
      rw [hV_abs, l1CaputoDiff_smul, smul_eq_mul, hB_diff j hj_n]
      have hsum_nn : 0 ≤ ∑ _l ∈ Finset.Icc 1 p,
          ρ ^ η₀ * (t j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN
            (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩) hjm.1)) _)
      split_ifs with hj4
      · rw [mul_zero, one_mul]; exact hsum_nn
      · push Not at hj4
        have hdiv := div_two_mul_eq_block hN hjm.1 (hjm.2.trans (min_le_right _ _))
        have hp2 : 2 ≤ p :=
          hdiv ▸ (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
        rw [hdiv, localErrorMRepaired_of_Ioc τ γ β N (p - 1) (j - 2 * N) h1 hγ_le]
        have hsub_eq : t (j - 2 * N) - (((p - 1 : ℕ) : ℝ) - 1) * τ = t j - ((p : ℝ) - 1) * τ := by
          dsimp [t]; rw [symGradedNode_sub_two_mul τ hN hγ0.ne' (by omega),
            Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
        rw [hsub_eq, one_mul]
        have hsub_ge : ρ ≤ t j - ((p : ℝ) - 1) * τ :=
          symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩) hjm.1
        have hsub_pos : 0 < t j - ((p : ℝ) - 1) * τ := hρ.trans_le hsub_ge
        have hsub_le : t j - ((p : ℝ) - 1) * τ ≤ τ :=
          node_sub_block_le_tau hτ hγ1 hN (hjm.2.trans (min_le_right _ _))
        have hsub_split : (t j - ((p : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) ≤
            τ ^ β * (t j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1) := by
          have hsp : (t j - ((p : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) =
              (t j - ((p : ℝ) - 1) * τ) ^ β * (t j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1) := by
            rw [← Real.rpow_add hsub_pos]; congr 1; dsimp [η₀]; ring
          rw [hsp]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hsub_pos.le hsub_le hβ0.le)
            (Real.rpow_nonneg hsub_pos.le _)
        have hsingle : s_N⁻¹ * ((N : ℝ) ^ (β - 2) * (t j - ((p : ℝ) - 1) * τ) ^
              (β - (2 - β) / γ) * Real.log (2 * (N : ℝ))) ≤
            ρ ^ η₀ * (t j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1) := by
          have hmul := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsub_split hlog2N_pos.le)
            (mul_nonneg (inv_nonneg.mpr hsN_pos.le) (Real.rpow_nonneg hN_pos.le (β - 2)))
          refine (hmul.trans_eq' (by ring)).trans_eq ?_
          dsimp [s_N, ρ]
          rw [Real.rpow_neg (symGradedRho_pos hτ hN).le]
          field_simp [hlog2N_pos.ne', (Real.rpow_pos_of_pos hN_pos (β - 2)).ne',
            (Real.rpow_pos_of_pos hτ β).ne', (symGradedRho_pos (γ := γ) hτ hN).ne']
        exact hsingle.trans (Finset.single_le_sum (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg hsub_pos.le _)) (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩))
    have hV_res := hM_neg3 hN hℓ1 hℓK hn1 hn2 (by simp [V, hB0]) hV_diff
    have hV_nn : 0 ≤ V n := mul_nonneg (inv_nonneg.mpr hsN_pos.le) (hB_nn n)
    rw [abs_of_nonneg hV_nn, mul_one] at hV_res
    let s_n := t n - ((ℓ : ℝ) - 1) * τ
    have hsn_pos : 0 < s_n :=
      hρ.trans_le (symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN
        (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩) hn1)
    have hsum_eq : ∑ _l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ η₀ *
          (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - η₀ - 1) =
        (ℓ : ℝ) * (ρ ^ η₀ * s_n ^ (β - (2 - β) / γ)) := by
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      dsimp [ρ, s_n, t, η₀]; congr 2; ring
    have hV_mul : B n ≤ C_neg3 * (ℓ : ℝ) * (s_N * (ρ ^ η₀ * s_n ^ (β - (2 - β) / γ))) := by
      calc B n = s_N * V n := by dsimp [V]; simp [hsN_pos.ne']
        _ ≤ _ := (mul_le_mul_of_nonneg_left hV_res hsN_pos.le).trans_eq (by rw [hsum_eq]; ring)
    have hρ_canc : s_N * (ρ ^ η₀ * s_n ^ (β - (2 - β) / γ)) =
        τ ^ β * ((N : ℝ) ^ (β - 2) * s_n ^ (β - (2 - β) / γ) * Real.log (2 * (N : ℝ))) := by
      dsimp [s_N, ρ]; rw [Real.rpow_neg (symGradedRho_pos hτ hN).le]
      field_simp [(symGradedRho_pos (γ := γ) hτ hN).ne']
    rw [localErrorMRepaired_of_Ioc τ γ β N ℓ n h1 hγ_le]
    calc B n ≤ C_neg3 * (ℓ : ℝ) * (s_N * (ρ ^ η₀ * s_n ^ (β - (2 - β) / γ))) := hV_mul
      _ = C_neg3 * (ℓ : ℝ) * (τ ^ β * ((N : ℝ) ^ (β - 2) * s_n ^ (β - (2 - β) / γ) *
            Real.log (2 * (N : ℝ)))) := by rw [hρ_canc]
      _ ≤ (C_neg3 * (K : ℝ) * τ ^ β) *
            ((N : ℝ) ^ (β - 2) * s_n ^ (β - (2 - β) / γ) * Real.log (2 * (N : ℝ))) := by
          have hℓK_r : (ℓ : ℝ) ≤ K := by exact_mod_cast hℓK
          have hnn : 0 ≤ τ ^ β * ((N : ℝ) ^ (β - 2) * s_n ^ (β - (2 - β) / γ) *
              Real.log (2 * (N : ℝ))) := by positivity
          calc C_neg3 * (ℓ : ℝ) * (τ ^ β * ((N : ℝ) ^ (β - 2) * s_n ^ (β - (2 - β) / γ) *
                Real.log (2 * (N : ℝ))))
              ≤ C_neg3 * (K : ℝ) * (τ ^ β * ((N : ℝ) ^ (β - 2) * s_n ^ (β - (2 - β) / γ) *
                  Real.log (2 * (N : ℝ)))) := by gcongr
            _ = _ := by ring
      _ = _ := by dsimp [s_n, t]

private lemma localError_delay_four {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ_gt : (2 - β) / β < γ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ {N ℓ n : ℕ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (let t := symGradedNode τ γ N
      let g_err : ℕ → ℝ := fun j ↦
        if j ≤ 4 * N then 0 else localErrorMRepaired τ γ β N ((j - 1) / (2 * N) - 1) (j - 2 * N)
      Real.Gamma (2 - β) * l1Step t n ^ β *
          ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * g_err j ≤
        C * localErrorMRepaired τ γ β N ℓ n) := by
  have hγ0 : 0 < γ := lt_trans (div_pos (by linarith) hβ0) hγ_gt
  have h1 : 2 - β < γ := by
    have : 2 - β < (2 - β) / β := (lt_div_iff₀ hβ0).mpr (by nlinarith)
    linarith
  have hexp_pos : 0 < β - (2 - β) / γ := sub_pos.mpr ((div_lt_iff₀ hγ0).mpr (by
    have := (div_lt_iff₀ hβ0).mp hγ_gt; linarith))
  have hG1_pos : 0 < Real.Gamma (1 + β) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨((K : ℝ) * τ) ^ β / Real.Gamma (1 + β), by positivity,
      fun {N ℓ n} hN hℓ1 hℓK hn1 hn2 ↦ ?_⟩
  intro t g_err
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  have ht_Ici := strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N)
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2N1_n : 2 * N + 1 ≤ n := by nlinarith [hℓ1]
  have hn_K : n ≤ 2 * (K + 1) * N := hn2.trans (by nlinarith [hℓK])
  have htn_nn : 0 ≤ t n :=
    (symGradedNode_two_mul τ hN hγ0.ne').symm.trans_le (ht_mono.monotone (by omega))
  have htn_K : t n ≤ (K : ℝ) * τ := by
    have htK : t (2 * (K + 1) * N) = (K : ℝ) * τ := by
      simpa using symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1)
    exact htK ▸ ht_mono.monotone hn_K
  have hG_nn : ∀ j, 0 ≤ l1CompKernelG t β (2 * N) n j := fun j ↦
    symGraded_l1CompKernelG_nonneg hτ hγ0 hβ0.le hβ1 hN
  have hstep_nn : 0 ≤ Real.Gamma (2 - β) * l1Step t n ^ β :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.rpow_nonneg (l1Step_pos ht_Ici (by omega)).le _)
  have hg_le : ∀ j ∈ Finset.Icc (2 * N + 1) n, g_err j ≤ localErrorMRepaired τ γ β N ℓ n := by
    intro j hj
    have hjm := Finset.mem_Icc.mp hj
    dsimp [g_err]; split_ifs with hj4
    · exact localErrorMRepaired_nonneg hτ hγ0 hN hℓ1 hn1
    · push Not at hj4
      obtain ⟨hp1, hpℓ, _, hp_lo, hp_hi, _⟩ := block_of_mem_Icc hN hℓK hn2 hj
      let p := (j - 1) / (2 * N)
      have hp2 : 2 ≤ p := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
      rw [localErrorMRepaired_of_gt τ γ β N (p - 1) (j - 2 * N) h1 hγ_gt,
        localErrorMRepaired_of_gt τ γ β N ℓ n h1 hγ_gt]
      have hterm_le : ∀ l ∈ Finset.Icc 1 (p - 1),
          (N : ℝ) ^ (β - 2) * (t (j - 2 * N) - ((l : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) ≤
          (N : ℝ) ^ (β - 2) * (t n - (((l + 1 : ℕ) : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) := by
        intro l hl
        have hlm := Finset.mem_Icc.mp hl
        have hsub_ge : symGradedRho τ γ N ≤ t (j - 2 * N) - ((l : ℝ) - 1) * τ := by
          have hj_sub : 2 * l * N + 1 ≤ j - 2 * N := by
            have : 2 * l * N + 2 * N ≤ 2 * p * N := by
              have : l + 1 ≤ p := by omega
              nlinarith
            change 2 * p * N + 1 ≤ j at hp_lo; omega
          exact symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN
            (Finset.mem_Icc.mpr ⟨hlm.1, le_rfl⟩) hj_sub
        have hsub_le : t (j - 2 * N) - ((l : ℝ) - 1) * τ ≤ t n - (((l + 1 : ℕ) : ℝ) - 1) * τ := by
          have hsub2N : t (j - 2 * N) = t j - τ := symGradedNode_sub_two_mul τ hN hγ0.ne'
            (by omega)
          have htjn := ht_mono.monotone hjm.2
          rw [hsub2N, Nat.cast_add, Nat.cast_one]; linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hρ.le.trans hsub_ge) hsub_le hexp_pos.le)
          (Real.rpow_nonneg hN_pos.le _)
      have hshift : ∑ l ∈ Finset.Icc 1 (p - 1),
            (N : ℝ) ^ (β - 2) * (t n - (((l + 1 : ℕ) : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) =
          ∑ l' ∈ Finset.Icc 2 p,
            (N : ℝ) ^ (β - 2) * (t n - ((l' : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) := by
        refine Finset.sum_nbij (· + 1) (fun l hl ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun l' hl' ↦ ⟨l' - 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_Icc] at hl ⊢; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at hl' ⊢; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at hl'; dsimp only; omega
      refine ((Finset.sum_le_sum hterm_le).trans_eq hshift).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc (by omega) hpℓ) fun l' hl' _ ↦
        mul_nonneg (Real.rpow_nonneg hN_pos.le _)
          (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN hl' hn1)) _)
  have hsumG := sum_l1CompKernelG_symGraded_le hτ hγ0 hβ0 hβ1 hN h2N1_n
  calc Real.Gamma (2 - β) * l1Step t n ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * g_err j
      ≤ Real.Gamma (2 - β) * l1Step t n ^ β *
          ∑ j ∈ Finset.Icc (2 * N + 1) n,
            l1CompKernelG t β (2 * N) n j * localErrorMRepaired τ γ β N ℓ n :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hg_le j hj) (hG_nn j)) hstep_nn
    _ = (Real.Gamma (2 - β) * l1Step t n ^ β *
          ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j) *
          localErrorMRepaired τ γ β N ℓ n := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (t n ^ β / Real.Gamma (1 + β)) * localErrorMRepaired τ γ β N ℓ n :=
        mul_le_mul_of_nonneg_right hsumG (localErrorMRepaired_nonneg hτ hγ0 hN hℓ1 hn1)
    _ ≤ (((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) * localErrorMRepaired τ γ β N ℓ n := by
        gcongr; exact localErrorMRepaired_nonneg hτ hγ0 hN hℓ1 hn1

/-- Unified inhomogeneous and delay-block bounds for all `1 ≤ γ` and `0 < β < 1/2`. -/
theorem localError_inhomog_and_delay {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hγ1 : 1 ≤ γ) {K : ℕ} (hK : 1 ≤ K) :
    let η : ℕ → ℝ := fun l ↦ min ((l : ℝ) * β + 1) ((2 - β) / γ) - 1
    (∃ C_inh > 0, ∀ {N ℓ n : ℕ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      localKernelB τ γ β N η n ≤ C_inh * localErrorMRepaired τ γ β N ℓ n) ∧
    (∃ C_del > 0, ∀ {N ℓ n : ℕ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (let t := symGradedNode τ γ N
      let g_err : ℕ → ℝ := fun j ↦
        if j ≤ 4 * N then 0 else localErrorMRepaired τ γ β N ((j - 1) / (2 * N) - 1) (j - 2 * N)
      let B_err : ℕ → ℝ := fun r ↦
        if r ≤ 2 * N then 0 else Real.Gamma (2 - β) * l1Step t r ^ β *
          ∑ j ∈ Finset.Icc (2 * N + 1) r, l1CompKernelG t β (2 * N) r j * g_err j
      B_err n ≤ C_del * localErrorMRepaired τ γ β N ℓ n)) := by
  intro η
  have hβ1 : β < 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  rcases le_or_gt γ ((2 - β) / β) with hγ_le | hγ_gt
  · obtain ⟨C_inh, hC_inh, hInh⟩ :=
      localError_inhomog_one_two_three hτ hβ0 hβ_half hγ1 hγ_le hK
    obtain ⟨C_del, hC_del, hDel⟩ :=
      localError_delay_one_two_three hτ hβ0 hβ_half hγ1 hγ_le hK
    refine ⟨⟨C_inh, hC_inh, hInh⟩, ⟨C_del, hC_del, fun {N ℓ n} hN hℓ1 hℓK hn1 hn2 ↦ ?_⟩⟩
    let t := symGradedNode τ γ N
    let g_err : ℕ → ℝ := fun j ↦
      if j ≤ 4 * N then 0 else localErrorMRepaired τ γ β N ((j - 1) / (2 * N) - 1) (j - 2 * N)
    let B_err : ℕ → ℝ := fun r ↦
      if r ≤ 2 * N then 0 else Real.Gamma (2 - β) * l1Step t r ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) r, l1CompKernelG t β (2 * N) r j * g_err j
    have ht_Ici := strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N)
    have hB0 : B_err (2 * N) = 0 := by simp [B_err]
    have hB_nn : ∀ r, 0 ≤ B_err r := fun r ↦ by
      dsimp [B_err]; split_ifs with hr
      · exact le_rfl
      · push Not at hr
        have hstep := l1Step_pos ht_Ici (by omega : 2 * N < r)
        refine mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.rpow_nonneg hstep.le _)) (Finset.sum_nonneg fun j hj ↦ ?_)
        have hG := symGraded_l1CompKernelG_nonneg hτ hγ0 hβ0.le hβ1 hN (n := r) (j := j)
        refine mul_nonneg hG ?_
        dsimp [g_err]; split_ifs with hj4
        · exact le_rfl
        · push Not at hj4
          let p := (j - 1) / (2 * N)
          have hp2 : 2 ≤ p := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
          obtain ⟨hp_lo, _⟩ := div_two_mul_bounds (r := j) hN
            (by have := (Finset.mem_Icc.mp hj).1; omega)
          have hj_lo : 2 * (p - 1) * N + 1 ≤ j - 2 * N := by
            have : 2 * (p - 1) * N + 2 * N = 2 * p * N := by
              have : p = p - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm; nlinarith
            change 2 * p * N + 1 ≤ j at hp_lo; omega
          exact localErrorMRepaired_nonneg hτ hγ0 hN (by omega) hj_lo
    have hB_diff : ∀ j ∈ Finset.Icc (2 * N + 1) n, l1CaputoDiff t β (2 * N) B_err j = g_err j :=
      fun j hj ↦ l1CaputoDiff_sum_l1CompKernelG_symGraded hτ hγ0 hβ1 hN
        (Finset.mem_Icc.mp hj).1 hB0 fun m hm ↦ by
        dsimp [B_err]; rw [ite_eq_right (by have := (Finset.mem_Icc.mp hm).1; omega)]
    exact hDel hN hℓ1 hℓK hn1 hn2 hB0 hB_nn hB_diff
  · obtain ⟨C_inh, hC_inh, hInh⟩ := localError_inhomog_four hτ hβ0 hβ1 hγ_gt hK
    obtain ⟨C_del, hC_del, hDel⟩ := localError_delay_four hτ hβ0 hβ1 hγ_gt hK
    refine ⟨⟨C_inh, hC_inh, hInh⟩, ⟨C_del, hC_del, fun {N ℓ n} hN hℓ1 hℓK hn1 hn2 ↦ ?_⟩⟩
    dsimp only; rw [ite_eq_right (by nlinarith : ¬ n ≤ 2 * N)]
    exact hDel hN hℓ1 hℓK hn1 hn2

end Bounds

end Papers.arxiv_2609_33406
