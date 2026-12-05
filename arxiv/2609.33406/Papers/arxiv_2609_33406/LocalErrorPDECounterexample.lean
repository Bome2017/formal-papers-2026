module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406 (v1), https://arxiv.org/abs/2609.33406. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.LocalErrorPDEModel

import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
import Papers.arxiv_2609_33406.SingularQuadrature
import Papers.arxiv_2609_33406.TruncationError

/-!
# Genuine PDE Refutation of Literal `Theorem 4` Case 4

Proves under standard Lean axioms that the literal Case-4 branch (`γ > (2 - β) / β`) of
`Theorem 4` (`2026_SFRD_Eqs.tex`, L1302–1317,
`arXiv:2609.33406v1`) is false even for genuine smooth-in-space solutions of the 1D delayed
sub-diffusion PDE discretized by `IsSymL1Scheme1D`:

1. `not_thm_error_pde_literal_case_four`: disproves the literal Case-4 local-error inequality
   (`localErrorMLiteral`) under all PDE, boundary, spatial `C^4`, and temporal `BlockReg`
   hypotheses of `symL1_1D_local_error_of_regularity` at `τ = 1`, `α = 2 / 3`, `β = 1 / 3`,
   `γ = 9 > 5 = (2 - β) / β`, and `K = 2`, using the exact single-mode PDE solution
   `u(x, t) = sin(π x / L₁) * (if t ≤ 0 then 0 else t ^ 2)`.
2. `thm_error_pde_case_four_witness`: non-vacuity witness showing this exact PDE solution jointly
   satisfies all standing hypotheses and is non-degenerate (`0 < ‖v_h‖` and `0 < ‖∇_h u_h‖` at
   `t = 2`).
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### Main Refutation Theorem and Standing-Hypothesis Witness -/

section MainResults

private lemma symGradedNode_4N_add_one_le_two {N : ℕ} (hN : 1 ≤ N) :
    symGradedNode 1 9 N (4 * N + 1) ≤ 2 := by
  have hs := symGradedNode_sub_block_eq 1 hN (γ := 9) (by norm_num) 2 (j := 1) le_rfl hN
  rw [show 2 * 2 * N + 1 = 4 * N + 1 by ring, show 2 * 2 * N = 4 * N by ring,
    symGradedNode_two_mul_mul 1 hN (by norm_num) 2] at hs
  have h41 : symGradedNode 1 9 N (4 * N + 1) = 1 + symGradedRho 1 9 N := by
    push_cast at hs; rw [Real.one_rpow, mul_one] at hs; linarith
  have hρ : symGradedRho 1 9 N ≤ 1 / 2 := by
    rw [symGradedRho_def]
    have hpow : (N : ℝ) ^ (-9 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
    linarith
  linarith

private noncomputable def sPConst : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) / Real.Gamma (4 / 3)

private lemma sPConst_pos : 0 < sPConst :=
  div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (by norm_num))

private lemma abs_sum_P_mul_le {N n : ℕ} (hN : 1 ≤ N) (hn1 : 2 * N + 1 ≤ n)
    (hn2 : n ≤ 4 * N + 1) {B : ℝ} (hB : 0 ≤ B) {f : ℕ → ℝ}
    (hf : ∀ j ∈ Finset.Icc (2 * N + 1) n, |f j| ≤ B) :
    |∑ j ∈ Finset.Icc (2 * N + 1) n,
        l1CompKernelP (symGradedNode 1 9 N) (1 / 3) (2 * N) n j * f j| ≤
      sPConst * B := by
  let t := symGradedNode 1 9 N
  have ht_Ici := strictMonoOn_symGradedNode_Ici zero_lt_one (by norm_num : (0 : ℝ) < 9) hN (2 * N)
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul 1 hN (by norm_num)
  have htn_nn : 0 ≤ t n - t (2 * N) :=
    sub_nonneg.mpr (ht_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega))
  have htn_le : t n - t (2 * N) ≤ 2 := by
    rw [ht0, sub_zero]
    exact (ht_Ici.monotoneOn (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) hn2).trans
      (symGradedNode_4N_add_one_le_two hN)
  have hsumP : ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j ≤ sPConst := by
    have hsum := NumericalAnalysis.sum_l1CompKernelP_le (β := 1 / 3) (by norm_num) (by norm_num)
      ht_Ici (by omega : 2 * N ≤ n)
    rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at hsum
    exact hsum.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow htn_nn htn_le (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num)).le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.Icc (2 * N + 1) n, |l1CompKernelP t (1 / 3) (2 * N) n j * f j|
      = ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * |f j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (l1CompKernelP_nonneg (t := t) (β := 1 / 3) (by norm_num)
          (by norm_num) ht_Ici (n := n) (j := j))]
    _ ≤ ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * B := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hf j hj)
          (l1CompKernelP_nonneg (t := t) (β := 1 / 3) (by norm_num) (by norm_num) ht_Ici
            (n := n) (j := j))
    _ = (∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j) * B :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ sPConst * B := mul_le_mul_of_nonneg_right hsumP hB

private lemma scalar_eV_lower {C_U C_V c_low L₁ Λ lam S_P R_S_bd : ℝ} {N₀ N : ℕ}
    (hN0 : N₀ ≤ N) (hN1 : 1 ≤ N) (hclow_pos : 0 < c_low)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ Λ) (hSP_pos : 0 < S_P) (hSP_eq : S_P = sPConst)
    (hΛ_nn : 0 ≤ Λ) (hG53 : 0 < Real.Gamma (5 / 3))
    (hCU_bd : ∀ {N k : ℕ} {w : ℝ → ℝ}, 1 ≤ N → 2 * N + 1 ≤ k → k ≤ 2 * (2 + 1) * N →
      (∀ l ∈ Finset.Icc (1 : ℕ) 2,
        BlockReg 4 ((l : ℝ) * (2 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1) w) →
      ∑ j ∈ Finset.Icc (2 * N + 1) k,
        l1CompKernelP (symGradedNode 1 9 N) (1 / 3) (2 * N) k j *
          ‖l1CaputoError 1 9 (1 / 3) N j w‖ ≤
        C_U * (N : ℝ) ^ (-min ((9 : ℝ) * (2 / 3)) (2 - 1 / 3)))
    (hCV_bd : ∀ {N k : ℕ} {w : ℝ → ℝ}, 1 ≤ N → 2 * N + 1 ≤ k → k ≤ 2 * (2 + 1) * N →
      (∀ l ∈ Finset.Icc (1 : ℕ) 2,
        BlockReg cVConst ((l : ℝ) * (1 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1) w) →
      ∑ j ∈ Finset.Icc (2 * N + 1) k,
        l1CompKernelP (symGradedNode 1 9 N) (1 / 3) (2 * N) k j *
          ‖l1CaputoError 1 9 (1 / 3) N j w‖ ≤
        C_V * (N : ℝ) ^ (-min ((9 : ℝ) * (1 / 3)) (2 - 1 / 3)))
    (hRv_low : ∀ {N : ℕ}, N₀ ≤ N → c_low * (N : ℝ) ^ (-5 / 3 : ℝ) ≤
      ∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
        l1CompKernelP (symGradedNode 1 9 N) (1 / 3) (2 * N) (4 * N + 1) j *
          l1CaputoError 1 9 (1 / 3) N j temporalW)
    (hΛ_eq : Λ = (Real.pi / L₁) ^ 2)
    (hN_sp : 4 * Real.Gamma (5 / 3) * S_P ≤ (N : ℝ))
    (hN_rhs : 8 * Real.Gamma (5 / 3) * (S_P * C_V + C_U) / c_low ≤ (N : ℝ))
    (hΛ_sp : Λ * S_P ^ 2 ≤ 1 / 4)
    (hΛ_rhs : Λ * S_P * (2 * (S_P * C_V + C_U)) ≤ c_low / 4)
    (hRS_bd : 4 * |lam - Λ| ≤ R_S_bd)
    (hRS_small : 2 * S_P * R_S_bd ≤ (c_low / 4) * (N : ℝ) ^ (-5 / 3 : ℝ)) :
    (c_low / 4) * (N : ℝ) ^ (-5 / 3 : ℝ) ≤
      |temporalW (symGradedNode 1 9 N (4 * N + 1)) -
        (symL1ScalarPair N L₁ lam (4 * N + 1)).2| := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hRS_nn : 0 ≤ R_S_bd := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hRS_bd
  let t := symGradedNode 1 9 N
  let eU : ℕ → ℝ := fun n ↦ temporalG (t n) - (symL1ScalarPair N L₁ lam n).1
  let eV : ℕ → ℝ := fun n ↦ temporalW (t n) - (symL1ScalarPair N L₁ lam n).2
  let Ru : ℕ → ℝ := fun n ↦ l1CaputoError 1 9 (1 / 3) N n temporalG
  let Rv : ℕ → ℝ := fun n ↦ l1CaputoError 1 9 (1 / 3) N n temporalW
  let Rs : ℕ → ℝ := fun n ↦ (lam - (Real.pi / L₁) ^ 2) * temporalG (t n)
  obtain ⟨hzero0, hker0⟩ := scalar_error_kernel_eqs hN1 (L₁ := L₁) hlam_pos
  have hzero : ∀ n ≤ 2 * N, eU n = 0 ∧ eV n = 0 := hzero0
  have hker : ∀ n ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
      eU n = ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * (eV j - Ru j) ∧
      eV n = ∑ j ∈ Finset.Icc (2 * N + 1) n,
        l1CompKernelP t (1 / 3) (2 * N) n j * (-lam * eU j - eU (j - 2 * N) - Rv j + Rs j) :=
    hker0
  have ht_mono := strictMono_symGradedNode zero_lt_one (by norm_num : (0 : ℝ) < 9) hN1
  have ht_Ici := strictMonoOn_symGradedNode_Ici zero_lt_one (by norm_num : (0 : ℝ) < 9) hN1 (2 * N)
  have ht41_le2 : t (4 * N + 1) ≤ 2 := symGradedNode_4N_add_one_le_two hN1
  let I : Finset ℕ := Finset.Icc (2 * N + 1) (4 * N + 1)
  have hI_ne : I.Nonempty := ⟨4 * N + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  let M_U : ℝ := I.sup' hI_ne fun n ↦ |eU n|
  let M_V : ℝ := I.sup' hI_ne fun n ↦ |eV n|
  have hMU_nn : 0 ≤ M_U := (abs_nonneg _).trans
    (Finset.le_sup' (fun n ↦ |eU n|) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩ : 4 * N + 1 ∈ I))
  have hMV_nn : 0 ≤ M_V := (abs_nonneg _).trans
    (Finset.le_sup' (fun n ↦ |eV n|) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩ : 4 * N + 1 ∈ I))
  let δ_N : ℝ := Real.Gamma (5 / 3) * symGradedRho 1 9 N ^ (1 / 3 : ℝ)
  have hδ_le : δ_N ≤ Real.Gamma (5 / 3) / (N : ℝ) := by
    have hrp : symGradedRho 1 9 N ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) := by
      rw [symGradedRho_def, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le, show (-9 : ℝ) * (1 / 3) = -3 by norm_num]
      have hhalf : (1 / 2 : ℝ) ^ (1 / 3 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num)).trans_eq
          (Real.one_rpow _)
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _) hhalf).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num))
    rw [Real.rpow_neg_one] at hrp
    dsimp [δ_N]; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hrp hG53.le
  have hδ_sp : δ_N * S_P ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hδ_le hSP_pos.le).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]; linarith)
  have hδ_rhs : δ_N * (2 * (S_P * C_V + C_U)) ≤ c_low / 4 := by
    have hC_nn : 0 ≤ C_U := by
      have h0 := hCU_bd hN1 (by omega : 2 * N + 1 ≤ 4 * N + 1) (by omega)
        (fun _ hl ↦ blockReg_temporalG hl)
      have hn : 0 ≤ ∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
          l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j *
            ‖l1CaputoError 1 9 (1 / 3) N j temporalG‖ :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (l1CompKernelP_nonneg (t := t) (β := 1 / 3)
          (by norm_num) (by norm_num) ht_Ici) (norm_nonneg _)
      have hmin := Real.rpow_pos_of_pos hN_pos (-min ((9 : ℝ) * (2 / 3)) (2 - 1 / 3))
      nlinarith [hn.trans h0]
    have hV_nn : 0 ≤ C_V := by
      have h0 := hCV_bd hN1 (by omega : 2 * N + 1 ≤ 4 * N + 1) (by omega)
        (fun _ hl ↦ blockReg_temporalW hl)
      have hn : 0 ≤ ∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
          l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j *
            ‖l1CaputoError 1 9 (1 / 3) N j temporalW‖ :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (l1CompKernelP_nonneg (t := t) (β := 1 / 3)
          (by norm_num) (by norm_num) ht_Ici) (norm_nonneg _)
      have hmin := Real.rpow_pos_of_pos hN_pos (-min ((9 : ℝ) * (1 / 3)) (2 - 1 / 3))
      nlinarith [hn.trans h0]
    have h2 : 8 * Real.Gamma (5 / 3) * (S_P * C_V + C_U) ≤ (N : ℝ) * c_low :=
      (div_le_iff₀ hclow_pos).mp hN_rhs
    calc δ_N * (2 * (S_P * C_V + C_U))
        ≤ (Real.Gamma (5 / 3) / (N : ℝ)) * (2 * (S_P * C_V + C_U)) :=
          mul_le_mul_of_nonneg_right hδ_le (by positivity)
      _ ≤ c_low / 4 := by rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]; linarith
  have hdelay_bd : ∀ n ∈ I,
      |∑ j ∈ Finset.Icc (2 * N + 1) n,
        l1CompKernelP t (1 / 3) (2 * N) n j * eU (j - 2 * N)| ≤ δ_N * M_U := fun n hn ↦ by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hn).2 with rfl | hlt
    · have hsum_s : ∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
          l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j * eU (j - 2 * N) =
          l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) (4 * N + 1) * eU (2 * N + 1) := by
        rw [Finset.sum_eq_single (4 * N + 1)
          (fun j hj _ ↦ by
            rw [(hzero (j - 2 * N) (by have := (Finset.mem_Icc.mp hj).2; omega)).1, mul_zero])
          (fun hm' ↦ (hm' (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim)]
        congr 2; omega
      have hρ_pos := symGradedRho_pos (τ := 1) (γ := 9) zero_lt_one hN1
      have hP_self : l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) (4 * N + 1) = δ_N := by
        rw [l1CompKernelP_self t (1 / 3) (by omega),
          l1MeshWeight_self (by norm_num) (ht_mono (by omega : 4 * N < 4 * N + 1)),
          show (2 : ℝ) - 1 / 3 = 5 / 3 by norm_num, Nat.add_sub_cancel]
        have ht4 : t (4 * N) = 1 := by
          have h := symGradedNode_two_mul_mul (1 : ℝ) (γ := 9) hN1 (by norm_num) 2
          norm_num at h; simpa [t] using h
        have h41 : t (4 * N + 1) - t (4 * N) = symGradedRho 1 9 N := by
          have hs := symGradedNode_sub_block_eq 1 hN1 (γ := 9) (by norm_num) 2 (j := 1) le_rfl hN1
          rw [show 2 * 2 * N + 1 = 4 * N + 1 by ring, show 2 * 2 * N = 4 * N by ring,
            symGradedNode_two_mul_mul 1 hN1 (by norm_num) 2] at hs
          push_cast at hs; rw [Real.one_rpow, mul_one] at hs; dsimp [t]; linarith [ht4]
        rw [h41, inv_div, Real.rpow_neg hρ_pos.le, div_inv_eq_mul]
      have hδ_nn : 0 ≤ δ_N := mul_nonneg hG53.le (Real.rpow_nonneg hρ_pos.le _)
      rw [hsum_s, hP_self, abs_mul, abs_of_nonneg hδ_nn]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun k ↦ |eU k|) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 2 * N + 1 ∈ I))
        hδ_nn
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        rw [(hzero (j - 2 * N) (by have := (Finset.mem_Icc.mp hj).2; omega)).1, mul_zero], abs_zero]
      have hρ_pos := symGradedRho_pos (τ := 1) (γ := 9) zero_lt_one hN1
      exact mul_nonneg (mul_nonneg hG53.le (Real.rpow_nonneg hρ_pos.le _)) hMU_nn
  have hRu_sum : ∀ n ∈ I, ∑ j ∈ Finset.Icc (2 * N + 1) n,
      l1CompKernelP t (1 / 3) (2 * N) n j * |Ru j| ≤ C_U * (N : ℝ) ^ (-5 / 3 : ℝ) := fun n hn ↦ by
    have h := hCU_bd hN1 (Finset.mem_Icc.mp hn).1 (by have := (Finset.mem_Icc.mp hn).2; omega)
      (fun _ hl ↦ blockReg_temporalG hl)
    rw [show -min ((9 : ℝ) * (2 / 3)) (2 - 1 / 3) = -5 / 3 by norm_num] at h
    simpa [t, Ru, Real.norm_eq_abs] using h
  have hRv_sum : ∀ n ∈ I, ∑ j ∈ Finset.Icc (2 * N + 1) n,
      l1CompKernelP t (1 / 3) (2 * N) n j * |Rv j| ≤ C_V * (N : ℝ) ^ (-5 / 3 : ℝ) := fun n hn ↦ by
    have h := hCV_bd hN1 (Finset.mem_Icc.mp hn).1 (by have := (Finset.mem_Icc.mp hn).2; omega)
      (fun _ hl ↦ blockReg_temporalW hl)
    rw [show -min ((9 : ℝ) * (1 / 3)) (2 - 1 / 3) = -5 / 3 by norm_num] at h
    simpa [t, Rv, Real.norm_eq_abs] using h
  have hlam_bd : ∀ n ∈ I, |∑ j ∈ Finset.Icc (2 * N + 1) n,
      l1CompKernelP t (1 / 3) (2 * N) n j * (lam * eU j)| ≤ Λ * S_P * M_U := fun n hn ↦ by
    have hnm := Finset.mem_Icc.mp hn
    have h := abs_sum_P_mul_le hN1 (by omega) hnm.2 (mul_nonneg hΛ_nn hMU_nn)
      (f := fun j ↦ lam * eU j) fun j hj ↦ by
        rw [abs_mul, abs_of_pos hlam_pos]
        exact mul_le_mul hlam_le (Finset.le_sup' (fun k ↦ |eU k|)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hnm.2⟩))
          (abs_nonneg _) hΛ_nn
    rw [← hSP_eq] at h; linarith
  have hRs_bd : ∀ n ∈ I, |∑ j ∈ Finset.Icc (2 * N + 1) n,
      l1CompKernelP t (1 / 3) (2 * N) n j * Rs j| ≤ S_P * R_S_bd := fun n hn ↦ by
    have hnm := Finset.mem_Icc.mp hn
    have h := abs_sum_P_mul_le hN1 (by omega) hnm.2 hRS_nn fun j hj ↦ by
      have htj2 := (ht_mono.monotone ((Finset.mem_Icc.mp hj).2.trans hnm.2)).trans ht41_le2
      change |(lam - (Real.pi / L₁) ^ 2) * temporalG (t j)| ≤ R_S_bd
      rw [← hΛ_eq, abs_mul, abs_of_nonneg (temporalG_nonneg _)]
      exact ((mul_le_mul_of_nonneg_left (temporalG_le_four htj2) (abs_nonneg _)).trans_eq
        (mul_comm _ 4)).trans hRS_bd
    rw [← hSP_eq] at h; exact h
  have hMU_le : M_U ≤ S_P * M_V + C_U * (N : ℝ) ^ (-5 / 3 : ℝ) := by
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    have hnm := Finset.mem_Icc.mp hn; rw [(hker n hn).1]
    have hsplit : ∑ j ∈ Finset.Icc (2 * N + 1) n,
          l1CompKernelP t (1 / 3) (2 * N) n j * (eV j - Ru j) =
        (∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * eV j) -
        (∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * Ru j) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    have h1 := abs_sum_P_mul_le hN1 (by omega) hnm.2 hMV_nn (f := eV) fun j hj ↦
      Finset.le_sup' (fun k ↦ |eV k|)
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hnm.2⟩)
    rw [← hSP_eq] at h1
    have h2 : |∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * Ru j| ≤
        C_U * (N : ℝ) ^ (-5 / 3 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
        have hP := l1CompKernelP_nonneg (t := t) (β := 1 / 3) (by norm_num) (by norm_num) ht_Ici
          (n := n) (j := j)
        rw [abs_mul, abs_of_nonneg hP]).trans (hRu_sum n hn))
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hMV_le : M_V ≤ (Λ * S_P + δ_N) * M_U + C_V * (N : ℝ) ^ (-5 / 3 : ℝ) + S_P * R_S_bd := by
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    rw [(hker n hn).2]
    have hdecomp : ∑ j ∈ Finset.Icc (2 * N + 1) n,
        l1CompKernelP t (1 / 3) (2 * N) n j * (-lam * eU j - eU (j - 2 * N) - Rv j + Rs j) =
        (-∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * (lam * eU j)) +
        (-∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * eU (j - 2 * N)) +
        (-∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * Rv j) +
        (∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * Rs j) := by
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdecomp]
    have h3 : |∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelP t (1 / 3) (2 * N) n j * Rv j| ≤
        C_V * (N : ℝ) ^ (-5 / 3 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
        have hP := l1CompKernelP_nonneg (t := t) (β := 1 / 3) (by norm_num) (by norm_num) ht_Ici
          (n := n) (j := j)
        rw [abs_mul, abs_of_nonneg hP]).trans (hRv_sum n hn))
    refine (abs_add_le _ _).trans ?_
    refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
    refine le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) ?_
    simp only [abs_neg]
    linarith [hlam_bd n hn, hdelay_bd n hn, hRs_bd n hn]
  have hMU_closed : M_U ≤ 2 * (S_P * C_V + C_U) * (N : ℝ) ^ (-5 / 3 : ℝ) +
      2 * S_P ^ 2 * R_S_bd := by
    have hcomb : M_U ≤ (Λ * S_P ^ 2 + δ_N * S_P) * M_U +
        (S_P * C_V + C_U) * (N : ℝ) ^ (-5 / 3 : ℝ) + S_P ^ 2 * R_S_bd := by
      nlinarith [hMU_le, hMV_le, hSP_pos]
    linarith [mul_le_mul_of_nonneg_right (by linarith [hΛ_sp, hδ_sp] :
      Λ * S_P ^ 2 + δ_N * S_P ≤ 1 / 2) hMU_nn]
  have hn41 : 4 * N + 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  change (c_low / 4) * (N : ℝ) ^ (-5 / 3 : ℝ) ≤ |eV (4 * N + 1)|
  rw [(hker (4 * N + 1) hn41).2]
  let main_t := ∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
    l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j * Rv j
  let rem_t := (-∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
      l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j * (lam * eU j)) +
    (-∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
      l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j * eU (j - 2 * N)) +
    (∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
      l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j * Rs j)
  have hsplit : ∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
      l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j *
        (-lam * eU j - eU (j - 2 * N) - Rv j + Rs j) = -main_t + rem_t := by
    dsimp [main_t, rem_t]; simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  have hrev : main_t - |rem_t| ≤ |-main_t + rem_t| := by
    have h1 := abs_sub_abs_le_abs_sub main_t rem_t
    rw [show |main_t - rem_t| = |-main_t + rem_t| by
      rw [← abs_neg (main_t - rem_t)]; congr 1; ring] at h1
    linarith [le_abs_self main_t]
  have hrem_bd : |rem_t| ≤ (Λ * S_P + δ_N) * M_U + S_P * R_S_bd := by
    dsimp only [rem_t]
    refine (abs_add_le _ _).trans ?_
    refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
    simp only [abs_neg]
    linarith [hlam_bd (4 * N + 1) hn41, hdelay_bd (4 * N + 1) hn41, hRs_bd (4 * N + 1) hn41]
  have hstep1 : (Λ * S_P + δ_N) * M_U ≤
      (Λ * S_P + δ_N) * (2 * (S_P * C_V + C_U)) * (N : ℝ) ^ (-5 / 3 : ℝ) +
        (Λ * S_P + δ_N) * (2 * S_P ^ 2 * R_S_bd) := by
    have hnn : 0 ≤ Λ * S_P + δ_N := add_nonneg (mul_nonneg hΛ_nn hSP_pos.le)
      (mul_nonneg hG53.le
        (Real.rpow_nonneg (symGradedRho_pos (τ := 1) (γ := 9) zero_lt_one hN1).le (1 / 3 : ℝ)))
    calc (Λ * S_P + δ_N) * M_U
        ≤ (Λ * S_P + δ_N) * (2 * (S_P * C_V + C_U) * (N : ℝ) ^ (-5 / 3 : ℝ) +
            2 * S_P ^ 2 * R_S_bd) := mul_le_mul_of_nonneg_left hMU_closed hnn
      _ = _ := by ring
  have hstep2 : (Λ * S_P + δ_N) * (2 * S_P ^ 2 * R_S_bd) ≤ S_P * R_S_bd := by
    have hnn : 0 ≤ S_P * R_S_bd := mul_nonneg hSP_pos.le hRS_nn
    nlinarith [hΛ_sp, hδ_sp]
  have hstep3 := mul_le_mul_of_nonneg_right
    (by linarith [hΛ_rhs, hδ_rhs] : (Λ * S_P + δ_N) * (2 * (S_P * C_V + C_U)) ≤ c_low / 2)
    (Real.rpow_nonneg hN_pos.le (-5 / 3 : ℝ))
  have hmain_ge : c_low * (N : ℝ) ^ (-5 / 3 : ℝ) ≤ main_t := hRv_low hN0
  have hrem_bound : |rem_t| ≤ (3 / 4 : ℝ) * (c_low * (N : ℝ) ^ (-5 / 3 : ℝ)) := by
    have hstep3' : (Λ * S_P + δ_N) * (2 * (S_P * C_V + C_U)) * (N : ℝ) ^ (-5 / 3 : ℝ) ≤
        (1 / 2 : ℝ) * (c_low * (N : ℝ) ^ (-5 / 3 : ℝ)) := by
      convert hstep3 using 1; ring
    have hRS_small' : 2 * (S_P * R_S_bd) ≤ (1 / 4 : ℝ) * (c_low * (N : ℝ) ^ (-5 / 3 : ℝ)) := by
      convert hRS_small using 1 <;> ring
    linarith [hrem_bd, hstep1, hstep2, hstep3', hRS_small']
  calc (c_low / 4) * (N : ℝ) ^ (-5 / 3 : ℝ)
      = (1 / 4 : ℝ) * (c_low * (N : ℝ) ^ (-5 / 3 : ℝ)) := by ring
    _ ≤ main_t - |rem_t| := by linarith [hmain_ge, hrem_bound]
    _ ≤ |-main_t + rem_t| := hrev

/-- **Genuine PDE refutation of literal `Theorem 4` Case 4 (`L1313`)**:
under all standing PDE, Dirichlet boundary, spatial `C^4`, and temporal `BlockReg` hypotheses of
`symL1_1D_local_error_of_regularity` at `τ = 1`, `α = 2 / 3`, `β = 1 / 3`,
`γ = 9 > 5 = (2 - β) / β`, and `K = 2`, the literal Case-4 bound using `localErrorMLiteral`
(which omits prior-block history contributions) is false. -/
theorem not_thm_error_pde_literal_case_four :
    ¬ (∀ {L₁ C_u C_v M₄ : ℝ}, 0 < L₁ → 0 ≤ C_u → 0 ≤ C_v → 0 ≤ M₄ →
      ∀ {u v a₀ f : ℝ → ℝ → ℝ},
        (∀ x, v x 0 = 0) →
        (∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc (-1 : ℝ) 0, u x s = a₀ x s) →
        (∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 (2 : ℝ),
          v x s = caputoDeriv (1 / 3) 0 (fun r ↦ u x r) s) →
        (∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 (2 : ℝ),
          caputoDeriv (1 / 3) 0 (fun r ↦ v x r) s +
            (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x) +
            u x (s - 1) = f x s) →
        (∀ s ∈ Icc (0 : ℝ) 2, u 0 s = 0 ∧ u L₁ s = 0) →
        (∀ s ∈ Icc (0 : ℝ) 2, ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 L₁) ∧
          ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 L₁) x| ≤ M₄) →
        (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ x ∈ Ioo 0 L₁,
          BlockReg C_v ((l : ℝ) * (1 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1)
            (fun s ↦ v x s)) →
        (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ x ∈ Ioo 0 L₁,
          BlockReg C_u ((l : ℝ) * (2 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1)
            (fun s ↦ u x s)) →
        (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ s ∈ Ioo (((l : ℝ) - 1) * 1) ((l : ℝ) * 1),
          ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
          DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
          ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
            C_u * (1 + (s - ((l : ℝ) - 1) * 1) ^ ((l : ℝ) * (2 / 3) - 1))) →
        (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ s ∈ Ioo (((l : ℝ) - 1) * 1) ((l : ℝ) * 1),
          ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
          DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
          ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
            C_u * (1 + (s - ((l : ℝ) - 1) * 1) ^ ((l : ℝ) * (2 / 3) - 2))) →
        ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
          h₁ = L₁ / ((m : ℝ) + 1) → 1 ≤ N →
          ∀ {U V : ℕ → DiscreteL2Space (Fin m) h₁},
            let t := symGradedNode 1 9 N
            let a₀_h : ℕ → DiscreteL2Space (Fin m) h₁ :=
              fun n ↦ ⟨fun i ↦ a₀ (((i : ℝ) + 1) * h₁) (t n)⟩
            let f_h : ℕ → DiscreteL2Space (Fin m) h₁ :=
              fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (t n)⟩
            IsSymL1Scheme1D m h₁ 1 9 (1 / 3) 2 N a₀_h f_h U V →
            ∀ ℓ ∈ Finset.Icc 1 2, ∀ n ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
              let u_h : DiscreteL2Space (Fin m) h₁ :=
                ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) (t n)⟩
              let v_h : DiscreteL2Space (Fin m) h₁ :=
                ⟨fun i ↦ v (((i : ℝ) + 1) * h₁) (t n)⟩
              ‖v_h - V n‖ + ‖discreteGrad1DCLM m h₁ (u_h - U n)‖ ≤
                C * (t n ^ (1 / 3 : ℝ) * h₁ ^ 2 + localErrorMLiteral 1 9 (1 / 3) N ℓ n)) := by
  intro hmain
  obtain ⟨C_U, hCU_pos, hCU_bd⟩ := sum_l1CompKernelP_mul_l1CaputoError_le_of_pos (E := ℝ)
    (τ := 1) (γ := 9) (β := 1 / 3) (C := 4) (σ := 2 / 3) (K := 2)
    (σ_blk := fun l ↦ (l : ℝ) * (2 / 3)) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (by norm_num) (fun l hl ↦
      le_mul_of_one_le_left (by norm_num) (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
  obtain ⟨C_V, hCV_pos, hCV_bd⟩ := sum_l1CompKernelP_mul_l1CaputoError_le_of_pos (E := ℝ)
    (τ := 1) (γ := 9) (β := 1 / 3) (C := cVConst) (σ := 1 / 3) (K := 2)
    (σ_blk := fun l ↦ (l : ℝ) * (1 / 3)) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    cVConst_nonneg (by omega) (by norm_num) (fun l hl ↦
      le_mul_of_one_le_left (by norm_num) (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
  obtain ⟨N₀, c_low, hN0_1, hclow_pos, hRv_low⟩ := exists_sum_P_mul_Rv_lower
  let S_P := sPConst; have hSP_pos : 0 < S_P := sPConst_pos
  let B₁ : ℝ := 8 * S_P * (S_P * C_V + C_U) / c_low
  have hB1_pos : 0 < B₁ := by dsimp [B₁]; positivity
  let L₁ : ℝ := Real.pi * (2 * S_P + Real.sqrt B₁ + 1)
  have hL₁_pos : 0 < L₁ := by
    dsimp [L₁]; nlinarith [Real.pi_pos, Real.sqrt_nonneg B₁]
  let Λ : ℝ := (Real.pi / L₁) ^ 2
  have hΛ_sp : Λ * S_P ^ 2 ≤ 1 / 4 := by
    have hrat : Real.pi / L₁ * S_P ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL₁_pos]
      dsimp [L₁]; nlinarith [Real.pi_pos, Real.sqrt_nonneg B₁]
    have hsq := pow_le_pow_left₀ (by positivity) hrat 2
    dsimp [Λ]; linarith [show (Real.pi / L₁ * S_P) ^ 2 = (Real.pi / L₁) ^ 2 * S_P ^ 2 by ring]
  have hΛ_rhs : Λ * S_P * (2 * (S_P * C_V + C_U)) ≤ c_low / 4 := by
    have hrat : Real.pi / L₁ ≤ 1 / Real.sqrt B₁ := by
      rw [div_le_div_iff₀ hL₁_pos (Real.sqrt_pos.mpr hB1_pos)]
      dsimp [L₁]; nlinarith [Real.pi_pos]
    have hsq : Λ ≤ 1 / B₁ := by
      have h := pow_le_pow_left₀ (by positivity) hrat 2
      rwa [show (1 / Real.sqrt B₁) ^ 2 = 1 / B₁ by
        rw [div_pow, one_pow, Real.sq_sqrt hB1_pos.le]] at h
    have h1 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hsq hB1_pos.le).trans_eq (one_div_mul_cancel hB1_pos.ne'))
      hclow_pos.le
    dsimp [B₁] at h1; rw [mul_div_assoc', div_mul_cancel₀ _ hclow_pos.ne'] at h1; linarith
  obtain ⟨hCu_nn, hCv_nn, hM4_nn, hv0, hu_hist, hv_eq, hpde, hu_bd, hu_cd, hv_reg, hu_reg,
    hu_grad1, hu_grad2⟩ := pde_model_satisfies_all hL₁_pos
  obtain ⟨C, hC_pos, hC_est⟩ := hmain hL₁_pos hCu_nn hCv_nn hM4_nn hv0 hu_hist hv_eq hpde
    hu_bd hu_cd hv_reg hu_reg hu_grad1 hu_grad2
  have hG53 : 0 < Real.Gamma (5 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hphi_pos : 0 < Real.sqrt (L₁ / 2) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨N_big, hN_big⟩ := exists_nat_gt
    (max (4 * Real.Gamma (5 / 3) * S_P)
      (max (8 * Real.Gamma (5 / 3) * (S_P * C_V + C_U) / c_low)
        (8 * C / (c_low * Real.sqrt (L₁ / 2)))))
  let N : ℕ := max N₀ N_big
  have hN0 : N₀ ≤ N := le_max_left _ _; have hN1 : 1 ≤ N := hN0_1.trans hN0
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_gt : max (4 * Real.Gamma (5 / 3) * S_P)
      (max (8 * Real.Gamma (5 / 3) * (S_P * C_V + C_U) / c_low)
        (8 * C / (c_low * Real.sqrt (L₁ / 2)))) < (N : ℝ) :=
    hN_big.trans_le (by exact_mod_cast le_max_right N₀ N_big)
  let B₂ : ℝ := 64 * S_P * Λ ^ 2 * (N : ℝ) ^ (5 / 3 : ℝ) / c_low
  have hB2_pos : 0 < B₂ := by
    have hΛp : 0 < Λ := by dsimp [Λ]; positivity
    dsimp [B₂]; positivity
  obtain ⟨m_big, hm_big⟩ := exists_nat_gt
    (max (Real.sqrt (2 * (N : ℝ) ^ (3 : ℕ)) * L₁) (Real.sqrt B₂ * L₁))
  let m : ℕ := max 1 m_big; have hm_pos : 0 < m := by omega
  let h₁ : ℝ := L₁ / ((m : ℝ) + 1)
  have hh₁_pos : 0 < h₁ := div_pos hL₁_pos (by positivity)
  have hfact : Fact (0 < h₁) := ⟨hh₁_pos⟩
  have hm_ge : (m_big : ℝ) ≤ m := by exact_mod_cast le_max_right 1 m_big
  have hh1_sq_sp : 2 * h₁ ^ 2 ≤ (N : ℝ) ^ (-3 : ℝ) := by
    have hrat : h₁ ≤ 1 / Real.sqrt (2 * (N : ℝ) ^ (3 : ℕ)) := by
      dsimp [h₁]; rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
      linarith [(le_max_left _ _).trans_lt hm_big]
    have hsq : h₁ ^ 2 ≤ 1 / (2 * (N : ℝ) ^ (3 : ℕ)) :=
      (pow_le_pow_left₀ hh₁_pos.le hrat 2).trans_eq
        (by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)])
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
    have hmul := mul_le_mul_of_nonneg_left hsq zero_le_two
    have heq : 2 * (1 / (2 * (N : ℝ) ^ 3)) = ((N : ℝ) ^ 3)⁻¹ := by field_simp [hN_pos.ne']
    linarith
  let lam := sineEig1D m h₁
  have hlam_pos : 0 < lam := sineEig1D_pos hm_pos hh₁_pos
  have hlam_le : lam ≤ Λ := sineEig1D_le hL₁_pos rfl
  let R_S_bd : ℝ := 4 * |lam - Λ|
  have hRS_small : 2 * S_P * R_S_bd ≤ (c_low / 4) * (N : ℝ) ^ (-5 / 3 : ℝ) := by
    have hlam_diff : |lam - Λ| ≤ Λ ^ 2 * h₁ ^ 2 := by
      have h := abs_sineEig1D_sub_le hm_pos hL₁_pos (rfl : h₁ = L₁ / ((m : ℝ) + 1))
      dsimp [lam, Λ]; linarith [show ((Real.pi / L₁) ^ 2) ^ 2 = (Real.pi / L₁) ^ 4 by ring]
    have hrat : h₁ ≤ 1 / Real.sqrt B₂ := by
      dsimp [h₁]; rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hB2_pos)]
      linarith [(le_max_right _ _).trans_lt hm_big]
    have hsq : h₁ ^ 2 ≤ 1 / B₂ :=
      (pow_le_pow_left₀ hh₁_pos.le hrat 2).trans_eq
        (by rw [div_pow, one_pow, Real.sq_sqrt hB2_pos.le])
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 8 * S_P * Λ ^ 2)
    have heq : 8 * S_P * Λ ^ 2 * (1 / B₂) = (c_low / 8) * (N : ℝ) ^ (-5 / 3 : ℝ) := by
      dsimp [B₂]; rw [show (-5 / 3 : ℝ) = -(5 / 3 : ℝ) by norm_num, Real.rpow_neg hN_pos.le]
      have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
      have hNp : 0 < (N : ℝ) ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      field_simp [hSP_pos.ne', hΛ_pos.ne', hNp.ne', hclow_pos.ne']; ring
    have h8 : 2 * S_P * R_S_bd ≤ 8 * S_P * Λ ^ 2 * h₁ ^ 2 := by
      dsimp [R_S_bd]; nlinarith [hlam_diff, hSP_pos]
    exact h8.trans (hmul.trans (heq.trans_le (mul_le_mul_of_nonneg_right
      (by linarith [hclow_pos]) (Real.rpow_nonneg hN_pos.le _))))
  let t := symGradedNode 1 9 N; let φ := sineMode1D m hm_pos h₁
  let U : ℕ → DiscreteL2Space (Fin m) h₁ := fun n ↦ (symL1ScalarPair N L₁ lam n).1 • φ
  let V : ℕ → DiscreteL2Space (Fin m) h₁ := fun n ↦ (symL1ScalarPair N L₁ lam n).2 • φ
  have hres := hC_est (m := m) (N := N) (h₁ := h₁) rfl hN1 (U := U) (V := V)
    (isSymL1Scheme1D_of_scalarPair hm_pos hN1 hL₁_pos rfl)
    2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    (4 * N + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  let eV41 : ℝ := temporalW (t (4 * N + 1)) - (symL1ScalarPair N L₁ lam (4 * N + 1)).2
  have heV_low : (c_low / 4) * (N : ℝ) ^ (-5 / 3 : ℝ) ≤ |eV41| :=
    scalar_eV_lower hN0 hN1 hclow_pos hlam_pos hlam_le hSP_pos rfl
      (by dsimp [Λ]; positivity) hG53 hCU_bd hCV_bd hRv_low rfl ((le_max_left _ _).trans hN_gt.le)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hN_gt.le) hΛ_sp hΛ_rhs le_rfl hRS_small
  have ht_mono := strictMono_symGradedNode zero_lt_one (by norm_num : (0 : ℝ) < 9) hN1
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul 1 hN1 (by norm_num)
  have ht41_le2 : t (4 * N + 1) ≤ 2 := symGradedNode_4N_add_one_le_two hN1
  have hsub41 : t (4 * N + 1) - 1 = symGradedRho 1 9 N := by
    have hs := symGradedNode_sub_block_eq 1 hN1 (γ := 9) (by norm_num) 2 (j := 1) le_rfl hN1
    rw [symGradedNode_two_mul_mul 1 hN1 (by norm_num) 2] at hs; push_cast at hs; dsimp [t]; linarith
  have hLHS_ge : (c_low / 4) * Real.sqrt (L₁ / 2) * (N : ℝ) ^ (-5 / 3 : ℝ) ≤
      ‖(⟨fun i ↦ Real.sin (Real.pi / L₁ * (((i : ℝ) + 1) * h₁)) * temporalW (t (4 * N + 1))⟩ :
          DiscreteL2Space (Fin m) h₁) - V (4 * N + 1)‖ := by
    have hv_smul : (⟨fun i ↦ Real.sin (Real.pi / L₁ * (((i : ℝ) + 1) * h₁)) *
          temporalW (t (4 * N + 1))⟩ : DiscreteL2Space (Fin m) h₁) - V (4 * N + 1) =
        eV41 • φ := by
      ext i
      dsimp only [V, eV41, φ]
      rw [DiscreteL2Space.sub_apply, DiscreteL2Space.coe_mk, DiscreteL2Space.smul_apply,
        DiscreteL2Space.smul_apply, sineMode1D_apply_eq hm_pos hL₁_pos rfl i]
      ring
    rw [hv_smul, norm_smul, Real.norm_eq_abs, norm_sineMode1D hm_pos hL₁_pos rfl]
    calc (c_low / 4) * Real.sqrt (L₁ / 2) * (N : ℝ) ^ (-5 / 3 : ℝ)
        = (c_low / 4 * (N : ℝ) ^ (-5 / 3 : ℝ)) * Real.sqrt (L₁ / 2) := by ring
      _ ≤ |eV41| * Real.sqrt (L₁ / 2) :=
          mul_le_mul_of_nonneg_right heV_low hphi_pos.le
  have hM_le : localErrorMLiteral 1 9 (1 / 3) N 2 (4 * N + 1) ≤ (N : ℝ) ^ (-3 : ℝ) := by
    rw [localErrorMLiteral_def, ite_eq_right_iff.mpr (by norm_num),
      ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num),
      show symGradedNode 1 9 N (4 * N + 1) - (((2 : ℕ) : ℝ) - 1) * 1 = symGradedRho 1 9 N by
        rw [show (((2 : ℕ) : ℝ) - 1) * 1 = 1 by norm_num]; exact hsub41]
    have hρ_pow :
        symGradedRho 1 9 N ^ ((1 / 3 : ℝ) - (2 - 1 / 3) / 9) ≤ (N : ℝ) ^ (-4 / 3 : ℝ) := by
      rw [symGradedRho_def, show (1 / 3 : ℝ) - (2 - 1 / 3) / 9 = 4 / 27 by norm_num,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
        show (-9 : ℝ) * (4 / 27) = -4 / 3 by norm_num]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _)
        ((Real.rpow_le_rpow (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num)).trans_eq
          (Real.one_rpow _))
    calc (N : ℝ) ^ ((1 / 3 : ℝ) - 2) * symGradedRho 1 9 N ^ ((1 / 3 : ℝ) - (2 - 1 / 3) / 9)
        ≤ (N : ℝ) ^ (-5 / 3 : ℝ) * (N : ℝ) ^ (-4 / 3 : ℝ) := by
          rw [show (1 / 3 : ℝ) - 2 = -5 / 3 by norm_num]
          exact mul_le_mul_of_nonneg_left hρ_pow (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-3 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hsp_le : t (4 * N + 1) ^ (1 / 3 : ℝ) * h₁ ^ 2 ≤ (N : ℝ) ^ (-3 : ℝ) := by
    have ht_pow : t (4 * N + 1) ^ (1 / 3 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow (ht0 ▸ ht_mono.monotone (by omega)) ht41_le2 (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _))
    exact (mul_le_mul_of_nonneg_right ht_pow (sq_nonneg h₁)).trans hh1_sq_sp
  have hcomb : (c_low / 4) * Real.sqrt (L₁ / 2) * (N : ℝ) ^ (-5 / 3 : ℝ) ≤
      2 * C * (N : ℝ) ^ (-3 : ℝ) :=
    (hLHS_ge.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hres)).trans
      (by nlinarith [hsp_le, hM_le, hC_pos])
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hN_pos.le (3 : ℝ))
  rw [mul_assoc, ← Real.rpow_add hN_pos, show (-5 / 3 : ℝ) + 3 = 4 / 3 by norm_num,
    mul_assoc _ _ ((N : ℝ) ^ (3 : ℝ)), ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero,
    mul_one] at hmul
  have hN_le_pow : (N : ℝ) ≤ (N : ℝ) ^ (4 / 3 : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hN1 : (1 : ℝ) ≤ N) (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have hN_ub := (mul_le_mul_of_nonneg_left hN_le_pow (by positivity)).trans hmul
  have hcontra := (div_lt_iff₀ (mul_pos hclow_pos hphi_pos)).mp
    (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN_gt)
  linarith

/-- **Standing-hypothesis non-vacuity witness for `not_thm_error_pde_literal_case_four`**:
on `Ω = (0, π)` (`L₁ = π`), `τ = 1`, `α = 2 / 3`, `β = 1 / 3`, `γ = 9`, `K = 2`, the exact
single-mode PDE solution `u(x, t) = sin(x) * (if t ≤ 0 then 0 else t ^ 2)` satisfies every PDE,
Dirichlet boundary, spatial `C^4`, and temporal `BlockReg` hypothesis of
`not_thm_error_pde_literal_case_four`, admits an `m = 1, N = 1` SYM L1 discrete solution, and is
non-degenerate (`0 < ‖v_h‖` and `0 < ‖∇_h u_h‖` at `t = 2`). -/
theorem thm_error_pde_case_four_witness :
    let L₁ : ℝ := Real.pi
    let C_u : ℝ := 8
    let C_v : ℝ := cVConst
    let M₄ : ℝ := 4
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.sin (Real.pi / L₁ * x) * temporalG t
    let v : ℝ → ℝ → ℝ := fun x t ↦ Real.sin (Real.pi / L₁ * x) * temporalW t
    let a₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let f : ℝ → ℝ → ℝ := fun x t ↦
      Real.sin (Real.pi / L₁ * x) *
        (temporalDv t + (Real.pi / L₁) ^ 2 * temporalG t + temporalG (t - 1))
    (0 < L₁ ∧ 0 ≤ C_u ∧ 0 ≤ C_v ∧ 0 ≤ M₄ ∧
      (∀ x, v x 0 = 0) ∧
      (∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc (-1 : ℝ) 0, u x s = a₀ x s) ∧
      (∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 (2 : ℝ),
        v x s = caputoDeriv (1 / 3) 0 (fun r ↦ u x r) s) ∧
      (∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 (2 : ℝ),
        caputoDeriv (1 / 3) 0 (fun r ↦ v x r) s +
          (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x) +
          u x (s - 1) = f x s) ∧
      (∀ s ∈ Icc (0 : ℝ) 2, u 0 s = 0 ∧ u L₁ s = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 2, ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 L₁) x| ≤ M₄) ∧
      (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ x ∈ Ioo 0 L₁,
        BlockReg C_v ((l : ℝ) * (1 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1)
          (fun s ↦ v x s)) ∧
      (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ x ∈ Ioo 0 L₁,
        BlockReg C_u ((l : ℝ) * (2 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1)
          (fun s ↦ u x s)) ∧
      (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ s ∈ Ioo (((l : ℝ) - 1) * 1) ((l : ℝ) * 1),
        ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * 1) ^ ((l : ℝ) * (2 / 3) - 1))) ∧
      (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ s ∈ Ioo (((l : ℝ) - 1) * 1) ((l : ℝ) * 1),
        ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
        DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
        ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
          C_u * (1 + (s - ((l : ℝ) - 1) * 1) ^ ((l : ℝ) * (2 / 3) - 2)))) ∧
    (let h₁ : ℝ := Real.pi / 2
     let hfact : Fact (0 < h₁) := ⟨by dsimp [h₁]; positivity⟩
     let t := symGradedNode 1 9 1
     let u_h : DiscreteL2Space (Fin 1) h₁ := ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) (t 6)⟩
     let v_h : DiscreteL2Space (Fin 1) h₁ := ⟨fun i ↦ v (((i : ℝ) + 1) * h₁) (t 6)⟩
     0 < ‖v_h‖ ∧ 0 < ‖discreteGrad1DCLM 1 h₁ u_h‖ ∧
     ∃ U V : ℕ → DiscreteL2Space (Fin 1) h₁,
       IsSymL1Scheme1D 1 h₁ 1 9 (1 / 3) 2 1
         (fun n ↦ ⟨fun i ↦ a₀ (((i : ℝ) + 1) * h₁) (t n)⟩)
         (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (t n)⟩) U V) := by
  intro L₁ C_u C_v M₄ u v a₀ f
  have hpi : Real.pi / L₁ = 1 := div_self Real.pi_pos.ne'
  obtain ⟨hCu_nn, hCv_nn, hM4_nn, hv0, hu_hist, hv_eq, hpde, hu_bd, hu_cd, hv_reg, hu_reg,
    hu_grad1, hu_grad2⟩ := pde_model_satisfies_all Real.pi_pos
  have hCu_eq : 4 * (1 + Real.pi / Real.pi) = C_u := by
    rw [div_self Real.pi_pos.ne']; dsimp [C_u]; norm_num
  have hM4_eq : 4 * (Real.pi / Real.pi) ^ 4 = M₄ := by
    rw [div_self Real.pi_pos.ne']; dsimp [M₄]; norm_num
  rw [hCu_eq] at hCu_nn hu_reg hu_grad1 hu_grad2
  rw [hM4_eq] at hM4_nn hu_cd
  refine ⟨⟨Real.pi_pos, hCu_nn, hCv_nn, hM4_nn, hv0, hu_hist, hv_eq, hpde, hu_bd, hu_cd, hv_reg,
    hu_reg, hu_grad1, hu_grad2⟩, ?_⟩
  intro h₁ hfact t u_h v_h
  have ht6 : t 6 = 2 := by
    have h := symGradedNode_two_mul_mul (1 : ℝ) (γ := 9) (N := 1) le_rfl (by norm_num) 3
    norm_num at h
    simpa [t] using h
  have hv_pos : 0 < ‖v_h‖ := by
    have hv0_val : v_h 0 = cW * (2 : ℝ) ^ (5 / 3 : ℝ) := by
      dsimp only [v_h, v, h₁]
      rw [DiscreteL2Space.coe_mk, hpi, ht6, temporalW_apply, ite_eq_right (by norm_num)]
      norm_num [Real.sin_pi_div_two]
    have hsq : ‖v_h‖ ^ 2 = h₁ * (cW * (2 : ℝ) ^ (5 / 3 : ℝ)) ^ 2 := by
      rw [DiscreteL2Space.norm_sq_eq_sum, Fin.sum_univ_one, hv0_val]
    have hpos : 0 < ‖v_h‖ ^ 2 := by
      rw [hsq]
      exact mul_pos Fact.out (sq_pos_of_pos (mul_pos cW_pos (Real.rpow_pos_of_pos zero_lt_two _)))
    exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp hpos).symm
  have hu_pos : 0 < ‖discreteGrad1DCLM 1 h₁ u_h‖ := by
    have hpoinc := norm_le_domain_mul_discreteGrad1DCLM (m := 1) (h₁ := h₁) (L₁ := Real.pi)
      Real.pi_pos (by dsimp [h₁]; linarith) u_h
    have hu0_val : u_h 0 = 4 := by
      dsimp only [u_h, u, h₁]
      rw [DiscreteL2Space.coe_mk, hpi, ht6, temporalG_apply, ite_eq_right (by norm_num)]
      norm_num [Real.sin_pi_div_two]
    have hsq : ‖u_h‖ ^ 2 = h₁ * 16 := by
      rw [DiscreteL2Space.norm_sq_eq_sum, Fin.sum_univ_one, hu0_val]; norm_num
    have hpos : 0 < ‖u_h‖ := by
      have : 0 < ‖u_h‖ ^ 2 := by rw [hsq]; exact mul_pos Fact.out (by norm_num)
      exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp this).symm
    nlinarith [Real.pi_pos]
  have hsch := isSymL1Scheme1D_of_scalarPair (m := 1) (N := 1) Nat.one_pos le_rfl Real.pi_pos
    (by dsimp [h₁]; norm_num : h₁ = Real.pi / (((1 : ℕ) : ℝ) + 1))
  exact ⟨hv_pos, hu_pos, _, _, hsch⟩

end MainResults

end Papers.arxiv_2609_33406
