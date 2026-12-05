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

public import Papers.arxiv_2609_33406.TruncationErrorBlock

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Papers.arxiv_2609_33406.SingularQuadrature

/-!
# Complementary-Kernel-Weighted L1 Caputo Truncation Error Bounds and Power Witness

Proves the complementary-kernel-weighted (`P_{k-j}^{(k)}`) L1 Caputo truncation error sum
bounds (`sum_l1CompKernelP_mul_l1CaputoError_le_of_pos`, `sum_l1CompKernelP_mul_l1CaputoError_le`,
`sum_l1CompKernelP_mul_l1CaputoError_le_uniform`) and the non-degenerate power-function witness
`l1CaputoError_symGraded_power_witness` on $w(t) = t^{1/2}$, re-exporting
`Papers.«arxiv-2609.33406».TruncationErrorBlock` (and hence `TruncationErrorRightHalf` and
`TruncationError`).

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 3.1, Lemma `lem-r`, L656–668).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33406

/-! ### 1. Complementary-Kernel-Weighted Truncation Error Sums (`Lemma lem-r`, L661–666) -/

section KernelWeightedSums

private lemma sum_l1CompKernelP_mul_l1CaputoError_of_multi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ γ β σ C_m : ℝ} {K N k : ℕ} {σ_blk : ℕ → ℝ} {w : ℝ → E}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 1 ≤ K) (hσ0 : 0 < σ)
    (hσ_le : ∀ l ∈ Finset.Icc 1 K, σ ≤ σ_blk l) (hCm : 0 < C_m) (hN : 1 ≤ N)
    (_hk1 : 2 * N + 1 ≤ k) (hk2 : k ≤ 2 * (K + 1) * N)
    (hm : ∀ {p j : ℕ}, 1 ≤ p → p ≤ K → 2 * p * N + 1 ≤ j → j ≤ 2 * (p + 1) * N →
      ‖l1CaputoError τ γ β N j w‖ ≤ C_m * ∑ l ∈ Finset.Icc 1 p,
        (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (min (σ_blk l) 2 - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
            min (σ_blk l + 1) ((2 - β) / γ)) :
    ∑ j ∈ Finset.Icc (2 * N + 1) k,
      NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
        ‖l1CaputoError τ γ β N j w‖ ≤
      (C_m * (K : ℝ) * (max 1 (τ / 2) ^ (2 : ℝ) * max 1 ((K : ℝ) * τ) ^ (2 : ℝ)) *
          Real.Gamma (1 - β) + 1) *
        (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by
  have hγ0 : 0 < γ := by linarith
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hσ_pos : ∀ l ∈ Finset.Icc 1 K, 0 < σ_blk l := fun l hl ↦ hσ0.trans_le (hσ_le l hl)
  let M_τ := max 1 (τ / 2) ^ (2 : ℝ) * max 1 ((K : ℝ) * τ) ^ (2 : ℝ)
  let C_sum := C_m * (K : ℝ) * M_τ * Real.Gamma (1 - β) + 1
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht_mono := strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N)
  have hP_nn : ∀ j, 0 ≤ NumericalAnalysis.l1CompKernelP t β (2 * N) k j :=
    fun _ ↦ NumericalAnalysis.l1CompKernelP_nonneg hβ0.le hβ1 ht_mono
  let F : ℕ → ℕ → ℝ := fun l j ↦
    (t j - ((l : ℝ) - 1) * τ) ^ (min (σ_blk l) 2 - β) *
      (ρ / (t j - ((l : ℝ) - 1) * τ)) ^ min (σ_blk l + 1) ((2 - β) / γ)
  have hterm : ∀ j ∈ Finset.Icc (2 * N + 1) k,
      NumericalAnalysis.l1CompKernelP t β (2 * N) k j * ‖l1CaputoError τ γ β N j w‖ ≤
        C_m * ∑ l ∈ Finset.Icc 1 K,
          if 2 * l * N + 1 ≤ j then NumericalAnalysis.l1CompKernelP t β (2 * N) k j * F l j
          else 0 := fun j hj ↦ by
    have hjm := Finset.mem_Icc.mp hj
    let p_j := (j - 1) / (2 * N)
    have h2N_pos : 0 < 2 * N := by omega
    have hpj1 : 1 ≤ p_j := (Nat.le_div_iff_mul_le h2N_pos).mpr (by omega)
    have hpjK : p_j ≤ K := by
      have hlt : j - 1 < (K + 1) * (2 * N) := by
        have : j ≤ 2 * (K + 1) * N := hjm.2.trans hk2
        have : 2 * (K + 1) * N = (K + 1) * (2 * N) := by ring
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h2N_pos).mpr hlt)
    have hlo : 2 * p_j * N + 1 ≤ j := by
      have := Nat.div_mul_le_self (j - 1) (2 * N)
      have hcomm : (j - 1) / (2 * N) * (2 * N) = 2 * p_j * N := by dsimp [p_j]; ring
      omega
    have hhi : j ≤ 2 * (p_j + 1) * N := by
      have := Nat.lt_div_mul_add h2N_pos (a := j - 1)
      have hcomm : (j - 1) / (2 * N) * (2 * N) = 2 * p_j * N := by dsimp [p_j]; ring
      have hmul : 2 * (p_j + 1) * N = 2 * p_j * N + 2 * N := by ring
      omega
    have hfilt : (Finset.Icc 1 K).filter (fun l ↦ 2 * l * N + 1 ≤ j) = Finset.Icc 1 p_j := by
      ext l; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hl1, _⟩, hlj⟩ ↦ ⟨hl1, ?_⟩, fun ⟨hl1, hlp⟩ ↦ ⟨⟨hl1, hlp.trans hpjK⟩, ?_⟩⟩
      · exact (Nat.le_div_iff_mul_le h2N_pos).mpr (by
          have : l * (2 * N) = 2 * l * N := by ring
          omega)
      · have : 2 * l * N ≤ 2 * p_j * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 hlp)
        omega
    have hmj := hm hpj1 hpjK hlo hhi
    calc NumericalAnalysis.l1CompKernelP t β (2 * N) k j * ‖l1CaputoError τ γ β N j w‖
        ≤ NumericalAnalysis.l1CompKernelP t β (2 * N) k j *
            (C_m * ∑ l ∈ Finset.Icc 1 p_j, F l j) :=
          mul_le_mul_of_nonneg_left hmj (hP_nn j)
      _ = C_m * (NumericalAnalysis.l1CompKernelP t β (2 * N) k j *
            ∑ l ∈ Finset.Icc 1 p_j, F l j) := by ring
      _ = C_m * ∑ l ∈ Finset.Icc 1 p_j,
            NumericalAnalysis.l1CompKernelP t β (2 * N) k j * F l j := by rw [Finset.mul_sum]
      _ = C_m * ∑ l ∈ Finset.Icc 1 K,
            if 2 * l * N + 1 ≤ j then NumericalAnalysis.l1CompKernelP t β (2 * N) k j * F l j
            else 0 := by rw [← Finset.sum_filter, hfilt]
  have hinner : ∀ l ∈ Finset.Icc 1 K,
      ∑ j ∈ Finset.Icc (2 * N + 1) k,
        (if 2 * l * N + 1 ≤ j then NumericalAnalysis.l1CompKernelP t β (2 * N) k j * F l j
          else 0) ≤
        M_τ * Real.Gamma (1 - β) * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := fun l hl ↦ by
    have hlm := Finset.mem_Icc.mp hl
    rcases lt_or_ge k (2 * l * N + 1) with hk_lt | hk_ge
    · rw [Finset.sum_eq_zero]
      · dsimp [M_τ]; positivity
      · intro j hj
        have : ¬(2 * l * N + 1 ≤ j) := by have := (Finset.mem_Icc.mp hj).2; omega
        simp [this]
    · have hfilt : (Finset.Icc (2 * N + 1) k).filter (fun j ↦ 2 * l * N + 1 ≤ j) =
          Finset.Icc (2 * l * N + 1) k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by nlinarith, h2⟩, h1⟩⟩
      rw [← Finset.sum_filter, hfilt]
      have hF_bd : ∀ j ∈ Finset.Icc (2 * l * N + 1) k,
          F l j ≤ (M_τ * (N : ℝ) ^ (-min (γ * σ) (2 - β))) *
            (t j - ((l : ℝ) - 1) * τ) ^ (-β) := fun j hj ↦ by
        have hjm := Finset.mem_Icc.mp hj
        let s := t j - ((l : ℝ) - 1) * τ
        let σ' := min (σ_blk l) 2
        let η := min (σ_blk l + 1) ((2 - β) / γ)
        have hs_ge : ρ ≤ s := symGradedRho_le_node_sub_block hτ hγ hN hjm.1
        have hs_pos : 0 < s := hρ_pos.trans_le hs_ge
        have htj_le : t j ≤ (K : ℝ) * τ := by
          have hm_le := (strictMono_symGradedNode hτ hγ0 hN).monotone (hjm.2.trans hk2)
          rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1)] at hm_le
          push_cast at hm_le; linarith
        have hs_le : s ≤ (K : ℝ) * τ := by
          have hnn : 0 ≤ ((l : ℝ) - 1) * τ :=
            mul_nonneg (by linarith [show (1 : ℝ) ≤ l by exact_mod_cast hlm.1]) hτ.le
          linarith
        have hF_eq : F l j = (ρ ^ η * s ^ (σ' - η)) * s ^ (-β) := by
          have hs_comb : s ^ (σ' - β) * s ^ (-η) = s ^ (σ' - η) * s ^ (-β) := by
            rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]; congr 1; ring
          calc F l j = s ^ (σ' - β) * (ρ / s) ^ η := rfl
            _ = s ^ (σ' - β) * (ρ ^ η * s ^ (-η)) := by
                rw [Real.div_rpow hρ_pos.le hs_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
            _ = ρ ^ η * (s ^ (σ' - β) * s ^ (-η)) := by ring
            _ = (ρ ^ η * s ^ (σ' - η)) * s ^ (-β) := by rw [hs_comb]; ring
        have hmain : ρ ^ η * s ^ (σ' - η) ≤ M_τ * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by
          rcases le_or_gt η σ' with hη_le | hσ'_lt
          · have hη_eq : η = (2 - β) / γ := by
              have hle : η < σ_blk l + 1 := by linarith [min_le_left (σ_blk l) 2]
              rcases min_cases (σ_blk l + 1) ((2 - β) / γ) with ⟨h1, _⟩ | ⟨h1, _⟩
              · linarith
              · exact h1
            have hs_pow : s ^ (σ' - η) ≤ max 1 ((K : ℝ) * τ) ^ (2 : ℝ) :=
              rpow_le_max_one_rpow hs_pos hs_le (by linarith)
                (by linarith [min_le_right (σ_blk l) 2,
                  div_nonneg (by linarith : 0 ≤ 2 - β) hγ0.le])
            have hρ_eq : ρ ^ η = (τ / 2) ^ ((2 - β) / γ) * (N : ℝ) ^ (-(2 - β)) := by
              dsimp [ρ]
              rw [hη_eq, symGradedRho_def,
                Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
                ← Real.rpow_mul hN_pos.le,
                show -γ * ((2 - β) / γ) = -(2 - β) by field_simp [hγ0.ne']]
            have hτ2_pow : (τ / 2) ^ ((2 - β) / γ) ≤ max 1 (τ / 2) ^ (2 : ℝ) :=
              rpow_le_max_one_rpow (half_pos hτ) le_rfl (div_nonneg (by linarith) hγ0.le)
                (div_le_of_le_mul₀ hγ0.le zero_le_two (by nlinarith))
            have hN_pow : (N : ℝ) ^ (-(2 - β)) ≤ (N : ℝ) ^ (-min (γ * σ) (2 - β)) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right (γ * σ) (2 - β)])
            rw [hρ_eq]
            calc (τ / 2) ^ ((2 - β) / γ) * (N : ℝ) ^ (-(2 - β)) * s ^ (σ' - η)
                ≤ max 1 (τ / 2) ^ (2 : ℝ) * (N : ℝ) ^ (-min (γ * σ) (2 - β)) *
                    max 1 ((K : ℝ) * τ) ^ (2 : ℝ) := by gcongr
              _ = M_τ * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by dsimp [M_τ]; ring
          · have hs_pow : s ^ (σ' - η) ≤ ρ ^ (σ' - η) :=
              Real.rpow_le_rpow_of_nonpos hρ_pos hs_ge (by linarith)
            have hρ_comb : ρ ^ η * ρ ^ (σ' - η) = ρ ^ σ' := by
              rw [← Real.rpow_add hρ_pos]; congr 1; ring
            have hσ'_pos : 0 < σ' := lt_min (hσ_pos l hl) two_pos
            have hσ'_le2 : σ' ≤ 2 := min_le_right _ _
            have hρ_eq : ρ ^ σ' = (τ / 2) ^ σ' * (N : ℝ) ^ (-γ * σ') := by
              dsimp [ρ]
              rw [symGradedRho_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
                ← Real.rpow_mul hN_pos.le]
            have hτ2_pow : (τ / 2) ^ σ' ≤ max 1 (τ / 2) ^ (2 : ℝ) :=
              rpow_le_max_one_rpow (half_pos hτ) le_rfl hσ'_pos.le hσ'_le2
            have hK_ge1 : (1 : ℝ) ≤ max 1 ((K : ℝ) * τ) ^ (2 : ℝ) :=
              Real.one_le_rpow (le_max_left _ _) zero_le_two
            have hmin_le : min (γ * σ) (2 - β) ≤ γ * σ' := by
              rcases le_or_gt (σ_blk l) 2 with h2 | h2
              · exact (min_le_left _ _).trans (by
                  dsimp [σ']; rw [min_eq_left h2]
                  exact mul_le_mul_of_nonneg_left (hσ_le l hl) hγ0.le)
              · exact (min_le_right _ _).trans (by
                  dsimp [σ']; rw [min_eq_right h2.le]; nlinarith)
            have hN_pow : (N : ℝ) ^ (-γ * σ') ≤ (N : ℝ) ^ (-min (γ * σ) (2 - β)) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
            calc ρ ^ η * s ^ (σ' - η) ≤ ρ ^ η * ρ ^ (σ' - η) := by gcongr
              _ = (τ / 2) ^ σ' * (N : ℝ) ^ (-γ * σ') := by rw [hρ_comb, hρ_eq]
              _ ≤ max 1 (τ / 2) ^ (2 : ℝ) * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by gcongr
              _ ≤ (max 1 (τ / 2) ^ (2 : ℝ) * (N : ℝ) ^ (-min (γ * σ) (2 - β))) *
                    max 1 ((K : ℝ) * τ) ^ (2 : ℝ) := le_mul_of_one_le_right (by positivity) hK_ge1
              _ = M_τ * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by dsimp [M_τ]; ring
        rw [hF_eq]
        exact mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hs_pos.le _)
      calc ∑ j ∈ Finset.Icc (2 * l * N + 1) k,
            NumericalAnalysis.l1CompKernelP t β (2 * N) k j * F l j
          ≤ ∑ j ∈ Finset.Icc (2 * l * N + 1) k,
              NumericalAnalysis.l1CompKernelP t β (2 * N) k j *
                ((M_τ * (N : ℝ) ^ (-min (γ * σ) (2 - β))) *
                  (t j - ((l : ℝ) - 1) * τ) ^ (-β)) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hF_bd j hj) (hP_nn j)
        _ = (M_τ * (N : ℝ) ^ (-min (γ * σ) (2 - β))) *
              ∑ j ∈ Finset.Icc (2 * l * N + 1) k,
                NumericalAnalysis.l1CompKernelP t β (2 * N) k j *
                  (t j - ((l : ℝ) - 1) * τ) ^ (-β) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (M_τ * (N : ℝ) ^ (-min (γ * σ) (2 - β))) * Real.Gamma (1 - β) :=
            mul_le_mul_of_nonneg_left
              (sum_l1CompKernelP_mul_symGraded_block_rpow_le hτ hγ0 hβ0.le hβ1 hN hlm.1 hk_ge)
              (by dsimp [M_τ]; positivity)
        _ = M_τ * Real.Gamma (1 - β) * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by ring
  calc ∑ j ∈ Finset.Icc (2 * N + 1) k,
        NumericalAnalysis.l1CompKernelP t β (2 * N) k j * ‖l1CaputoError τ γ β N j w‖
      ≤ ∑ j ∈ Finset.Icc (2 * N + 1) k, C_m * ∑ l ∈ Finset.Icc 1 K,
          if 2 * l * N + 1 ≤ j then NumericalAnalysis.l1CompKernelP t β (2 * N) k j * F l j
          else 0 := Finset.sum_le_sum hterm
    _ = C_m * ∑ l ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc (2 * N + 1) k,
          if 2 * l * N + 1 ≤ j then NumericalAnalysis.l1CompKernelP t β (2 * N) k j * F l j
          else 0 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ C_m * ∑ l ∈ Finset.Icc 1 K,
          (M_τ * Real.Gamma (1 - β) * (N : ℝ) ^ (-min (γ * σ) (2 - β))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hCm.le
    _ = C_m * (K : ℝ) * M_τ * Real.Gamma (1 - β) * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by
        rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]; ring
    _ ≤ C_sum * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by
        have hle : C_m * (K : ℝ) * M_τ * Real.Gamma (1 - β) ≤ C_sum := by dsimp [C_sum]; linarith
        exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hN_pos.le _)

/-- Flat complementary-kernel-weighted truncation error sum bound on `symGradedNode τ γ N` for any
block exponents `σ_blk l ≥ σ > 0` (without requiring `β ≤ σ`). -/
theorem sum_l1CompKernelP_mul_l1CaputoError_le_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ γ β C σ : ℝ} {K : ℕ} {σ_blk : ℕ → ℝ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hσ0 : 0 < σ) (hσ_le : ∀ l ∈ Finset.Icc 1 K, σ ≤ σ_blk l) :
    ∃ C_sum > 0, ∀ {N k : ℕ} {w : ℝ → E}, 1 ≤ N → 2 * N + 1 ≤ k → k ≤ 2 * (K + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C (σ_blk l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ∑ j ∈ Finset.Icc (2 * N + 1) k,
        NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
          ‖l1CaputoError τ γ β N j w‖ ≤
        C_sum * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by
  have hσ_pos : ∀ l ∈ Finset.Icc 1 K, 0 < σ_blk l := fun l hl ↦ hσ0.trans_le (hσ_le l hl)
  obtain ⟨C_m, hCm, hm⟩ :=
    norm_l1CaputoError_symGraded_le_multi (E := E) hτ hγ hβ0 hβ1 hC hK hσ_pos
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  refine ⟨_, by positivity, fun {N k w} hN hk1 hk2 hw ↦
    sum_l1CompKernelP_mul_l1CaputoError_of_multi hτ hγ hβ0 hβ1 hK hσ0 hσ_le hCm hN hk1 hk2
      (fun hp1 hpK hlo hhi ↦ hm hN hp1 hpK hlo hhi hw)⟩

/-- Block-split complementary-kernel-weighted truncation error sum bound (`Lemma lem-r`,
L661–666) for any `2 * N + 1 ≤ k ≤ n ≤ 2 * (ℓ + 1) * N` and `1 ≤ ℓ ≤ K`. -/
theorem sum_l1CompKernelP_mul_l1CaputoError_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ γ β C σ : ℝ} {K : ℕ} {σ_blk : ℕ → ℝ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hσ0 : 0 < σ) (hσ_le : ∀ l ∈ Finset.Icc 1 K, σ ≤ σ_blk l) :
    ∃ C_sum > 0, ∀ {N ℓ n k : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → 2 * N + 1 ≤ k → k ≤ n →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C (σ_blk l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      (∑ p ∈ Finset.Icc 1 (ℓ - 1), ∑ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
        NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
          ‖l1CaputoError τ γ β N j w‖) +
      (∑ j ∈ Finset.Icc (2 * ℓ * N + 1) n,
        NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
          ‖l1CaputoError τ γ β N j w‖) ≤
      C_sum * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by
  obtain ⟨C_sum, hCs, hbd⟩ :=
    sum_l1CompKernelP_mul_l1CaputoError_le_of_pos (E := E) hτ hγ hβ0 hβ1 hC hK hσ0 hσ_le
  refine ⟨C_sum, hCs, fun {N ℓ n k w} hN hℓ hℓK hn1 hn2 hk1 hkn hw ↦ ?_⟩
  let g : ℕ → ℝ := fun j ↦
    NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
      ‖l1CaputoError τ γ β N j w‖
  have hprefix : ∀ m : ℕ, 1 ≤ m →
      ∑ p ∈ Finset.Icc 1 (m - 1), ∑ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N), g j =
        ∑ j ∈ Finset.Icc (2 * N + 1) (2 * m * N), g j := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Nat.add_sub_cancel,
        show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by
          ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, add_comm]
      have hpart : Finset.Icc (2 * N + 1) (2 * (m + 1) * N) =
          Finset.Icc (2 * N + 1) (2 * m * N) ∪
            Finset.Icc (2 * m * N + 1) (2 * (m + 1) * N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases le_or_gt j (2 * m * N) with hj | hj
          · exact Or.inl ⟨h1, hj⟩
          · exact Or.inr ⟨hj, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨?_, ?_⟩ <;> nlinarith
      have hdisj : Disjoint (Finset.Icc (2 * N + 1) (2 * m * N))
          (Finset.Icc (2 * m * N + 1) (2 * (m + 1) * N)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
  have hpart_n : Finset.Icc (2 * N + 1) n =
      Finset.Icc (2 * N + 1) (2 * ℓ * N) ∪ Finset.Icc (2 * ℓ * N + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt j (2 * ℓ * N) with hj | hj
      · exact Or.inl ⟨h1, hj⟩
      · exact Or.inr ⟨hj, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨?_, ?_⟩ <;> nlinarith
  have hdisj_n : Disjoint (Finset.Icc (2 * N + 1) (2 * ℓ * N))
      (Finset.Icc (2 * ℓ * N + 1) n) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hpart_k : Finset.Icc (2 * N + 1) n =
      Finset.Icc (2 * N + 1) k ∪ Finset.Icc (k + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_k : Disjoint (Finset.Icc (2 * N + 1) k) (Finset.Icc (k + 1) n) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have htail : ∑ j ∈ Finset.Icc (k + 1) n, g j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have hk_lt : k < j := (Finset.mem_Icc.mp hj).1
    dsimp [g]; rw [NumericalAnalysis.l1CompKernelP_of_lt _ _ hk_lt, zero_mul]
  change (∑ p ∈ Finset.Icc 1 (ℓ - 1), ∑ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N), g j) +
      ∑ j ∈ Finset.Icc (2 * ℓ * N + 1) n, g j ≤ C_sum * (N : ℝ) ^ (-min (γ * σ) (2 - β))
  rw [hprefix ℓ hℓ, ← Finset.sum_union hdisj_n, ← hpart_n, hpart_k, Finset.sum_union hdisj_k,
    htail, add_zero]
  have hk_hi : k ≤ 2 * (K + 1) * N := hkn.trans (hn2.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hℓK 1))))
  exact hbd hN hk1 hk_hi hw

/-- Uniform-exponent complementary-kernel-weighted truncation error sum bound for
`BlockReg C σ`. -/
theorem sum_l1CompKernelP_mul_l1CaputoError_le_uniform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ γ β C σ : ℝ} {K : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hσ0 : 0 < σ) :
    ∃ C_sum > 0, ∀ {N k : ℕ} {w : ℝ → E}, 1 ≤ N → 2 * N + 1 ≤ k → k ≤ 2 * (K + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C σ (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ∑ j ∈ Finset.Icc (2 * N + 1) k,
        NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
          ‖l1CaputoError τ γ β N j w‖ ≤
        C_sum * (N : ℝ) ^ (-min (γ * σ) (2 - β)) :=
  sum_l1CompKernelP_mul_l1CaputoError_le_of_pos hτ hγ hβ0 hβ1 hC hK hσ0 (fun _ _ ↦ le_rfl)

end KernelWeightedSums

/-! ### 2. Non-Degenerate Power-Function Witness -/

section Witness

private lemma power_witness_blockReg :
    BlockReg 1 (1 / 2) 0 1 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) := by
  let w : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
  have hw_sub : w = fun t : ℝ ↦ (t - 0) ^ (1 / 2 : ℝ) := by ext t; simp [w]
  refine ⟨continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num), ?_, ?_, ?_⟩
  · intro r hr
    exact (hw_sub ▸ MeasureTheory.contDiffAt_sub_rpow (n := 2) (a := 0) (γ := 1 / 2)
      hr.1).contDiffWithinAt
  · intro r hr
    have hd := hw_sub ▸ MeasureTheory.iteratedDeriv_sub_rpow 1 (a := 0) (1 / 2 : ℝ) hr.1
    rw [iteratedDeriv_one, Finset.prod_range_one] at hd
    rw [hd, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    have hpow_nn : 0 ≤ r ^ ((1 / 2 : ℝ) - 1) := Real.rpow_nonneg hr.1.le _
    linarith only [hpow_nn]
  · intro r hr
    have hd := hw_sub ▸ MeasureTheory.iteratedDeriv_sub_rpow 2 (a := 0) (1 / 2 : ℝ) hr.1
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hd
    rw [hd, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    have habs : |(1 / 2 - ((0 : ℕ) : ℝ)) * (1 / 2 - ((1 : ℕ) : ℝ))| = 1 / 4 := by norm_num
    have hpow_nn : 0 ≤ r ^ ((1 / 2 : ℝ) - (2 : ℕ)) := Real.rpow_nonneg hr.1.le _
    rw [habs, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    linarith only [hpow_nn]

private lemma power_witness_err_pos :
    0 < ‖l1CaputoError 1 2 (1 / 2) 2 5 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))‖ := by
  let w : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
  let t := symGradedNode 1 2 2
  have ht4 : t 4 = 0 := by
    simpa [t] using symGradedNode_two_mul_mul 1 (by omega : 1 ≤ 2) (by norm_num) 1
  have hρ : symGradedRho 1 2 2 = 1 / 8 := by rw [symGradedRho_def]; norm_num
  have hstep5 : t 5 - t 4 = 1 / 8 := by
    have hp := symGradedStep_delay_periodic (τ := 1) (γ := 2) (by omega : 1 ≤ 2) (by norm_num) 1
    simpa [NumericalAnalysis.l1Step_def, hρ] using hp
  have ht5 : t 5 = 1 / 8 := by linarith only [ht4, hstep5]
  have hG32 : Real.Gamma (3 / 2) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hcap : MeasureTheory.caputoDeriv (1 / 2) 0 w (t 5) = √Real.pi / 2 := by
    have hw_sub : w = fun s : ℝ ↦ (s - 0) ^ (1 / 2 : ℝ) := by ext s; simp [w]
    rw [hw_sub, ht5,
      MeasureTheory.caputoDeriv_sub_rpow (by norm_num) (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
      show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, hG32, Real.Gamma_one, div_one,
      Real.rpow_zero, mul_one]
  have hl1 : NumericalAnalysis.l1CaputoDiff t (1 / 2) (2 * 2) (fun k ↦ w (t k)) 5 =
      2 / √Real.pi := by
    rw [NumericalAnalysis.l1CaputoDiff_def, show 2 * 2 + 1 = 5 by norm_num, Finset.Icc_self,
      Finset.sum_singleton, smul_eq_mul,
      NumericalAnalysis.l1MeshWeight_self (by norm_num) (by linarith only [ht4, ht5]),
      hstep5, ht5, ht4, show (2 - 1 / 2 : ℝ) = 3 / 2 by norm_num, hG32]
    simp only [w, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
    rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num),
      show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
    ring
  have herr : l1CaputoError 1 2 (1 / 2) 2 5 w = √Real.pi / 2 - 2 / √Real.pi := by
    rw [l1CaputoError_def]
    change MeasureTheory.caputoDeriv (1 / 2) 0 w (t 5) -
      NumericalAnalysis.l1CaputoDiff t (1 / 2) (2 * 2) (fun k ↦ w (t k)) 5 = _
    rw [hcap, hl1]
  have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_lt : √Real.pi < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact Real.pi_lt_four)
  have hlt1 : √Real.pi / 2 < 1 := by linarith only [hsqrt_lt]
  have h1lt : 1 < 2 / √Real.pi := (one_lt_div hsqrt_pos).mpr hsqrt_lt
  rw [herr, Real.norm_eq_abs, abs_pos]; linarith only [hlt1, h1lt]

/-- Non-degenerate witness on `w t = t ^ (1 / 2)` at `τ = 1`, `γ = 2`, `β = 1 / 2`, `N = 2`,
`K = 1`: verifies `BlockReg 1 (1 / 2) 0 1 w`, strict positivity
`0 < ‖l1CaputoError 1 2 (1 / 2) 2 5 w‖`, and both pointwise and complementary-kernel-weighted
truncation error bounds. -/
theorem l1CaputoError_symGraded_power_witness :
    let w : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    ∃ C_pt > 0, ∃ C_sum > 0,
      BlockReg 1 (1 / 2) 0 1 w ∧
      0 < ‖l1CaputoError 1 2 (1 / 2) 2 5 w‖ ∧
      ‖l1CaputoError 1 2 (1 / 2) 2 5 w‖ ≤
        C_pt * (symGradedRho 1 2 2 / (symGradedNode 1 2 2 5 - ((1 : ℝ) - 1) * 1)) ^
          min (1 / 2 + 1 : ℝ) ((2 - 1 / 2) / 2) ∧
      ∑ j ∈ Finset.Icc (2 * 2 + 1) 6,
        NumericalAnalysis.l1CompKernelP (symGradedNode 1 2 2) (1 / 2) (2 * 2) 6 j *
          ‖l1CaputoError 1 2 (1 / 2) 2 j w‖ ≤
        C_sum * (2 : ℝ) ^ (-min ((2 : ℝ) * (1 / 2)) (2 - 1 / 2)) := by
  intro w
  have hw_reg : BlockReg 1 (1 / 2) 0 1 w := power_witness_blockReg
  have hpos : 0 < ‖l1CaputoError 1 2 (1 / 2) 2 5 w‖ := power_witness_err_pos
  obtain ⟨C_pt, hCpt, hpt⟩ := norm_l1CaputoError_symGraded_le_pointwise_uniform (E := ℝ)
    (τ := 1) (γ := 2) (β := 1 / 2) (C := 1) (σ := 1 / 2) (K := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl le_rfl
  obtain ⟨C_sum, hCsum, hsum⟩ := sum_l1CompKernelP_mul_l1CaputoError_le_uniform (E := ℝ)
    (τ := 1) (γ := 2) (β := 1 / 2) (C := 1) (σ := 1 / 2) (K := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl (by norm_num)
  have hblk : ∀ l ∈ Finset.Icc (1 : ℕ) 1,
      BlockReg 1 (1 / 2) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1) w := by
    intro l hl; rw [Finset.mem_Icc] at hl; obtain rfl : l = 1 := by omega
    norm_num; exact hw_reg
  have hpt0 := hpt (N := 2) (ℓ := 1) (n := 5) (w := w)
    (by omega) le_rfl le_rfl (by omega) (by omega) hblk
  have hsum0 := hsum (N := 2) (k := 6) (w := w) (by omega) (by omega) (by omega) hblk
  simp only [Nat.cast_one] at hpt0
  simp only [Nat.cast_ofNat] at hsum0
  exact ⟨C_pt, hCpt, C_sum, hCsum, hw_reg, hpos, hpt0, hsum0⟩

end Witness

/-! ### 3. Continuous-Linear-Map Commutation and Hilbert-Space-Uniform Error Bounds -/

section CLMAndHilbertBounds

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

/-- Monotonicity of `BlockReg` in its regularity constant `C`. -/
theorem BlockReg.mono_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C₁ C₂ σ a b : ℝ} {w : ℝ → E} (hC : C₁ ≤ C₂) (hw : BlockReg C₁ σ a b w) :
    BlockReg C₂ σ a b w := by
  refine ⟨hw.1, hw.2.1, fun r hr ↦ (hw.2.2.1 r hr).trans ?_,
    fun r hr ↦ (hw.2.2.2 r hr).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hC
      (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _))
  · exact mul_le_mul_of_nonneg_right hC
      (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _))

/-- Composition of `BlockReg` with a bounded linear map `D : E₁ →L[ℝ] E₂` scales the constant
by `‖D‖`. -/
theorem BlockReg.comp_clm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (D : E₁ →L[ℝ] E₂) {C σ a b : ℝ} {w : ℝ → E₁} (hw : BlockReg C σ a b w) :
    BlockReg (‖D‖ * C) σ a b (fun r ↦ D (w r)) := by
  have hd1 : ∀ r ∈ Ioo a b, deriv (fun s ↦ D (w s)) r = D (deriv w r) := fun r hr ↦
    (D.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_of_contDiffOn_two hw.2.1 hr).1).deriv
  refine ⟨D.continuous.comp_continuousOn hw.1, D.contDiff.comp_contDiffOn hw.2.1,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [hd1 r hr]
    exact (D.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hw.2.2.1 r hr) (norm_nonneg D)).trans_eq (by ring))
  · have hev : (fun s ↦ deriv (fun x ↦ D (w x)) s) =ᶠ[𝓝 r] fun s ↦ D (deriv w s) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ hd1 s hs
    have hd2_has : HasDerivAt (fun s ↦ D (deriv w s)) (D (iteratedDeriv 2 w r)) r :=
      D.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_of_contDiffOn_two hw.2.1 hr).2
    have hd2 : iteratedDeriv 2 (fun s ↦ D (w s)) r = D (iteratedDeriv 2 w r) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd2_has.deriv]
    rw [hd2]
    exact (D.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hw.2.2.2 r hr) (norm_nonneg D)).trans_eq (by ring))

private lemma sum_intervalIntegral_Icc_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t : ℕ → ℝ} {f : ℝ → E} {n₀ n : ℕ} (hn : n₀ ≤ n)
    (hf : ∀ k ∈ Finset.Icc (n₀ + 1) n, IntervalIntegrable f volume (t (k - 1)) (t k)) :
    IntervalIntegrable f volume (t n₀) (t n) ∧
      ∑ k ∈ Finset.Icc (n₀ + 1) n, ∫ s in t (k - 1)..t k, f s = ∫ s in t n₀..t n, f s := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hf_m : ∀ k ∈ Finset.Icc (n₀ + 1) m, IntervalIntegrable f volume (t (k - 1)) (t k) :=
      fun k hk ↦ hf k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ m)⟩)
    obtain ⟨hm_int, hm_eq⟩ := ih hf_m
    have hm1_int := hf (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp only [Nat.add_sub_cancel] at hm1_int
    have hIcc : Finset.Icc (n₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (n₀ + 1) m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    refine ⟨hm_int.trans hm1_int, ?_⟩
    rw [hIcc, Finset.sum_insert (by simp), hm_eq, Nat.add_sub_cancel, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hm_int hm1_int

private lemma step_block_bounds {τ γ : ℝ} {K N k n : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hN : 1 ≤ N)
    (hk1 : 2 * N + 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ 2 * (K + 1) * N) :
    let p := (k - 1) / (2 * N)
    p ∈ Finset.Icc 1 K ∧
      ((p : ℝ) - 1) * τ ≤ symGradedNode τ γ N (k - 1) ∧
      symGradedNode τ γ N (k - 1) ≤ symGradedNode τ γ N k ∧
      symGradedNode τ γ N k ≤ (p : ℝ) * τ ∧
      symGradedNode τ γ N k ≤ symGradedNode τ γ N n := by
  intro p
  have h2N : 0 < 2 * N := by omega
  have hp1 : 1 ≤ p := (Nat.le_div_iff_mul_le h2N).mpr (by omega)
  have hdiv := Nat.div_mul_le_self (k - 1) (2 * N)
  have hlt := Nat.lt_div_mul_add h2N (a := k - 1)
  have hcomm : (k - 1) / (2 * N) * (2 * N) = 2 * p * N := by dsimp [p]; ring
  have hmul : 2 * (p + 1) * N = 2 * p * N + 2 * N := by ring
  have hplo : 2 * p * N + 1 ≤ k := by omega
  have hphi : k ≤ 2 * (p + 1) * N := by omega
  have hpK : p ≤ K := by
    by_contra hgt
    have : 2 * (K + 1) * N < 2 * p * N + 1 := by
      have : K + 1 ≤ p := by omega
      nlinarith
    omega
  have ht_mono := strictMono_symGradedNode hτ hγ hN
  refine ⟨Finset.mem_Icc.mpr ⟨hp1, hpK⟩, ?_, ht_mono.monotone (by omega), ?_,
    ht_mono.monotone hkn⟩
  · rw [← symGradedNode_two_mul_mul τ hN hγ.ne' p]
    exact ht_mono.monotone (by omega)
  · rw [show (p : ℝ) * τ = (((p + 1 : ℕ) : ℝ) - 1) * τ by push_cast; ring,
      ← symGradedNode_two_mul_mul τ hN hγ.ne' (p + 1)]
    exact ht_mono.monotone hphi

private lemma caputoDeriv_symGradedNode_eq_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ γ β C : ℝ} {K N n : ℕ} {σ : ℕ → ℝ} {w : ℝ → E}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ1 : β < 1) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hn1 : 2 * N + 1 ≤ n) (hn2 : n ≤ 2 * (K + 1) * N)
    (hσ : ∀ l ∈ Finset.Icc 1 K, 0 < σ l)
    (hw : ∀ l ∈ Finset.Icc 1 K, BlockReg C (σ l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) :
    MeasureTheory.caputoDeriv β 0 w (symGradedNode τ γ N n) =
      (Real.Gamma (1 - β))⁻¹ • ∑ k ∈ Finset.Icc (2 * N + 1) n,
        ∫ s in symGradedNode τ γ N (k - 1)..symGradedNode τ γ N k,
          (symGradedNode τ γ N n - s) ^ (-β) • deriv w s := by
  let t := symGradedNode τ γ N
  have ht_mono := strictMono_symGradedNode hτ hγ hN
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
  have h0_lt_tn : 0 < t n := ht0 ▸ ht_mono (by omega)
  have hint : ∀ k ∈ Finset.Icc (2 * N + 1) n,
      IntervalIntegrable (fun s : ℝ ↦ (t n - s) ^ (-β) • deriv w s) volume (t (k - 1)) (t k) :=
    fun k hk ↦ by
      have hkm := Finset.mem_Icc.mp hk
      obtain ⟨hp_mem, ha, hc, hd, htn⟩ := step_block_bounds hτ hγ hN hkm.1 hkm.2 hn2
      exact intervalIntegrable_rpow_smul_deriv_of_sing_bound hβ1 hC (hσ _ hp_mem) ha hc hd htn
        (hw _ hp_mem).2.1 (hw _ hp_mem).2.2.1
  obtain ⟨_, hsum⟩ := sum_intervalIntegral_Icc_bounds (Nat.le_of_lt (by omega : 2 * N < n)) hint
  rw [ht0] at hsum
  rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
    show (1 - β) - 1 = -β by ring]
  have hsmul : ∫ s in Ioo 0 (t n), ((t n - s) ^ (-β) / Real.Gamma (1 - β)) • deriv w s =
      (Real.Gamma (1 - β))⁻¹ • ∫ s in Ioo 0 (t n), (t n - s) ^ (-β) • deriv w s := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm ((t n - s) ^ (-β)), mul_smul]
  rw [hsmul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0_lt_tn.le, ← hsum]

/-- Continuous linear map commutation with `caputoDeriv` at nodes `symGradedNode τ γ N n`
(`2 * N ≤ n ≤ 2 * (K + 1) * N`) under piecewise `BlockReg` regularity. -/
theorem clm_caputoDeriv_eq_of_blockReg {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [CompleteSpace E₂] (D : E₁ →L[ℝ] E₂) {τ γ β C : ℝ} {K N n : ℕ} {σ : ℕ → ℝ} {w : ℝ → E₁}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ1 : β < 1) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hn1 : 2 * N ≤ n) (hn2 : n ≤ 2 * (K + 1) * N)
    (hσ : ∀ l ∈ Finset.Icc 1 K, 0 < σ l)
    (hw : ∀ l ∈ Finset.Icc 1 K, BlockReg C (σ l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) :
    D (MeasureTheory.caputoDeriv β 0 w (symGradedNode τ γ N n)) =
      MeasureTheory.caputoDeriv β 0 (fun r ↦ D (w r)) (symGradedNode τ γ N n) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn_gt
  · rw [symGradedNode_two_mul τ hN hγ.ne']
    simp [MeasureTheory.caputoDeriv_def]
  · let t := symGradedNode τ γ N
    have hwD : ∀ l ∈ Finset.Icc 1 K,
        BlockReg (‖D‖ * C) (σ l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun r ↦ D (w r)) :=
      fun l hl ↦ (hw l hl).comp_clm D
    rw [caputoDeriv_symGradedNode_eq_sum hτ hγ hβ1 hC hN hn_gt hn2 hσ hw,
      caputoDeriv_symGradedNode_eq_sum hτ hγ hβ1 (mul_nonneg (norm_nonneg D) hC) hN hn_gt hn2
        hσ hwD,
      map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm := Finset.mem_Icc.mp hk
    obtain ⟨hp_mem, ha, hc, hd, htn⟩ := step_block_bounds hτ hγ hN hkm.1 hkm.2 hn2
    have hint := intervalIntegrable_rpow_smul_deriv_of_sing_bound hβ1 hC (hσ _ hp_mem) ha hc hd htn
      (hw _ hp_mem).2.1 (hw _ hp_mem).2.2.1
    rw [← D.intervalIntegral_comp_comm hint, intervalIntegral.integral_of_le hc,
      intervalIntegral.integral_of_le hc, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_oo : s ∈ Ioo (((((k - 1) / (2 * N) : ℕ) : ℝ) - 1) * τ)
        ((((k - 1) / (2 * N) : ℕ) : ℝ) * τ) := ⟨ha.trans_lt hs.1, hs.2.trans_le hd⟩
    have hder : deriv (fun r ↦ D (w r)) s = D (deriv w s) :=
      (D.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_of_contDiffOn_two (hw _ hp_mem).2.1 hs_oo).1).deriv
    rw [map_smul, hder]

/-- Continuous linear map commutation with `l1CaputoError` at nodes `symGradedNode τ γ N n`
(`2 * N ≤ n ≤ 2 * (K + 1) * N`). -/
theorem clm_l1CaputoError_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (D : E₁ →L[ℝ] E₂) {τ γ β C : ℝ} {K N n : ℕ} {σ : ℕ → ℝ} {w : ℝ → E₁}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ1 : β < 1) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hn1 : 2 * N ≤ n) (hn2 : n ≤ 2 * (K + 1) * N)
    (hσ : ∀ l ∈ Finset.Icc 1 K, 0 < σ l)
    (hw : ∀ l ∈ Finset.Icc 1 K, BlockReg C (σ l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) :
    D (l1CaputoError τ γ β N n w) = l1CaputoError τ γ β N n (fun r ↦ D (w r)) := by
  rw [l1CaputoError_def, l1CaputoError_def, map_sub,
    clm_caputoDeriv_eq_of_blockReg D hτ hγ hβ1 hC hN hn1 hn2 hσ hw]
  simp only [NumericalAnalysis.l1CaputoDiff_def, map_sum, map_smul, map_sub]

private lemma norm_l1CaputoError_via_dual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ γ β C : ℝ} {K N n : ℕ} {σ : ℕ → ℝ}
    {w : ℝ → H} (hτ : 0 < τ) (hγ : 0 < γ) (hβ1 : β < 1) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hn1 : 2 * N ≤ n) (hn2 : n ≤ 2 * (K + 1) * N)
    (hσ : ∀ l ∈ Finset.Icc 1 K, 0 < σ l)
    (hw : ∀ l ∈ Finset.Icc 1 K, BlockReg C (σ l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w)
    (hz : l1CaputoError τ γ β N n w ≠ 0) :
    let u : H := ‖l1CaputoError τ γ β N n w‖⁻¹ • l1CaputoError τ γ β N n w
    let L : H →L[ℝ] ℝ := innerSL ℝ u
    ‖l1CaputoError τ γ β N n w‖ = ‖l1CaputoError τ γ β N n (fun r ↦ L (w r))‖ ∧
      ∀ l ∈ Finset.Icc 1 K,
        BlockReg C (σ l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun r ↦ L (w r)) := by
  intro u L
  have hz_pos : 0 < ‖l1CaputoError τ γ β N n w‖ := norm_pos_iff.mpr hz
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x ↦ ?_
    simpa only [L, innerSL_apply_apply, Real.norm_eq_abs, one_mul, ← hu_norm] using
      abs_real_inner_le_norm u x
  have hLz : L (l1CaputoError τ γ β N n w) = ‖l1CaputoError τ γ β N n w‖ := by
    rw [show L (l1CaputoError τ γ β N n w) = ⟪u, l1CaputoError τ γ β N n w⟫ from rfl]
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hz_pos.ne', one_mul]
  refine ⟨?_, fun l hl ↦ ((hw l hl).comp_clm L).mono_const
    ((mul_le_mul_of_nonneg_right hL_norm hC).trans_eq (one_mul C))⟩
  rw [← clm_l1CaputoError_eq L hτ hγ hβ1 hC hN hn1 hn2 hσ hw, hLz, Real.norm_of_nonneg hz_pos.le]

/-- Space-dimension-independent multi-singularity truncation error bound across all real Hilbert
spaces `H : Type u` (`C_multi` depends only on `τ, γ, β, C, K, σ`, never on `H`). -/
theorem norm_l1CaputoError_symGraded_le_multi_hilbert {τ γ β C : ℝ} {K : ℕ} {σ : ℕ → ℝ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hσ : ∀ l ∈ Finset.Icc 1 K, 0 < σ l) :
    ∃ C_multi > 0, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {N ℓ n : ℕ} {w : ℝ → H}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C (σ l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ‖l1CaputoError τ γ β N n w‖ ≤
        C_multi * ∑ l ∈ Finset.Icc 1 ℓ,
          (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (min (σ l) 2 - β) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^
              min (σ l + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_m, hCm, hm⟩ := norm_l1CaputoError_symGraded_le_multi (E := ℝ) hτ hγ hβ0 hβ1 hC hK hσ
  refine ⟨C_m, hCm, fun {H _ _ _ N ℓ n w} hN hℓ hℓK hn1 hn2 hw ↦ ?_⟩
  by_cases hz : l1CaputoError τ γ β N n w = 0
  · rw [hz, norm_zero]
    refine mul_nonneg hCm.le (Finset.sum_nonneg fun l hl ↦ ?_)
    have hln : 2 * l * N + 1 ≤ n := by have := (Finset.mem_Icc.mp hl).2; nlinarith
    have hT := (symGradedRho_pos hτ (γ := γ) hN).le.trans
      (symGradedRho_le_node_sub_block hτ hγ hN (l := l) (j := n) hln)
    exact mul_nonneg (Real.rpow_nonneg hT _)
      (Real.rpow_nonneg (div_nonneg (symGradedRho_pos hτ hN).le hT) _)
  · obtain ⟨heq, hwL⟩ := norm_l1CaputoError_via_dual hτ hγ0 hβ1 hC hN (by nlinarith)
      (hn2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hℓK 1))))
      hσ hw hz
    exact heq.trans_le (hm hN hℓ hℓK hn1 hn2 hwL)

/-- Space-dimension-independent multi-singularity delay truncation error bound for
`σ l = l * α` across all real Hilbert spaces `H : Type u` (`C_delay` independent of `H`). -/
theorem norm_l1CaputoError_symGraded_le_multi_delay_hilbert {τ γ β α C : ℝ} {K : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hα_lo : β ≤ α) (hα_hi : α ≤ 2) :
    ∃ C_delay > 0, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {N ℓ n : ℕ} {w : ℝ → H}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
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
  obtain ⟨C_d, hCd, hd⟩ :=
    norm_l1CaputoError_symGraded_le_multi_delay (E := ℝ) hτ hγ hβ0 hβ1 hC hK hα_lo hα_hi
  refine ⟨C_d, hCd, fun {H _ _ _ N ℓ n w} hN hℓ hℓK hn1 hn2 hw ↦ ?_⟩
  by_cases hz : l1CaputoError τ γ β N n w = 0
  · rw [hz, norm_zero]
    refine mul_nonneg hCd.le (Finset.sum_nonneg fun l hl ↦ ?_)
    have hln : 2 * l * N + 1 ≤ n := by have := (Finset.mem_Icc.mp hl).2; nlinarith
    have hT := (symGradedRho_pos hτ (γ := γ) hN).le.trans
      (symGradedRho_le_node_sub_block hτ hγ hN (l := l) (j := n) hln)
    exact mul_nonneg (Real.rpow_nonneg hT _)
      (Real.rpow_nonneg (div_nonneg (symGradedRho_pos hτ hN).le hT) _)
  · obtain ⟨heq, hwL⟩ := norm_l1CaputoError_via_dual hτ hγ0 hβ1 hC hN (by nlinarith)
      (hn2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hℓK 1))))
      hσ hw hz
    exact heq.trans_le (hd hN hℓ hℓK hn1 hn2 hwL)

/-- Space-dimension-independent complementary-kernel-weighted truncation error sum bound across all
real Hilbert spaces `H : Type u` (`C_sum` independent of `H`). -/
theorem sum_l1CompKernelP_mul_l1CaputoError_le_of_pos_hilbert {τ γ β C σ : ℝ} {K : ℕ}
    {σ_blk : ℕ → ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hσ0 : 0 < σ) (hσ_le : ∀ l ∈ Finset.Icc 1 K, σ ≤ σ_blk l) :
    ∃ C_sum > 0, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {N k : ℕ} {w : ℝ → H}, 1 ≤ N → 2 * N + 1 ≤ k → k ≤ 2 * (K + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg C (σ_blk l) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) w) →
      ∑ j ∈ Finset.Icc (2 * N + 1) k,
        NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
          ‖l1CaputoError τ γ β N j w‖ ≤
        C_sum * (N : ℝ) ^ (-min (γ * σ) (2 - β)) := by
  have hσ_pos : ∀ l ∈ Finset.Icc 1 K, 0 < σ_blk l := fun l hl ↦ hσ0.trans_le (hσ_le l hl)
  obtain ⟨C_m, hCm, hm⟩ := norm_l1CaputoError_symGraded_le_multi_hilbert hτ hγ hβ0 hβ1 hC hK hσ_pos
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  refine ⟨_, by positivity, fun {H _ _ _ N k w} hN hk1 hk2 hw ↦
    sum_l1CompKernelP_mul_l1CaputoError_of_multi hτ hγ hβ0 hβ1 hK hσ0 hσ_le hCm hN hk1 hk2
      (fun hp1 hpK hlo hhi ↦ hm hN hp1 hpK hlo hhi hw)⟩

end CLMAndHilbertBounds

end Papers.arxiv_2609_33406
