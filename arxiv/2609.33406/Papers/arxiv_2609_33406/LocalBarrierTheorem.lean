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

public import Papers.arxiv_2609_33406.LocalStability

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Log
import Papers.arxiv_2609_33406.SingularQuadrature

/-!
# Multi-Delay Localized Stability Theorems and Complementary-Kernel Bounds

Completes Section 4.1 (`arXiv:2609.33406v1`, L892–1261): `localBarrier_case_two`,
`localBarrier_case_three`, `theorem_M_case_two_three`, `theorem_M_case_four_eq_zero`,
`theorem_M_case_four_neg`, `theorem_M_case_four`, `theorem_M`, `localKernelB`,
`localKernelB_le_localBarrierM`, and discrepancy counterexamples (`not_lem_B_with_gamma_factor`,
`not_case_four_with_V0`).
-/

public section

namespace Papers.arxiv_2609_33406

/-! ### 1. Shared Graded-Mesh, Geometric-Sum, and Dyadic-Block Helpers -/

section Helpers

private abbrev SingleCutoffProp (τ γ β c₀ : ℝ) (d₀ : ℕ) : Prop :=
  ∀ {N p n : ℕ}, 1 ≤ N → 2 * N + d₀ ≤ p → p ≤ 3 * N → 2 * N + 1 ≤ n →
    0 ≤ NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦
        localBarrierSingle (1 - β) (symGradedNode τ γ N p) (symGradedNode τ γ N k)) n ∧
      (p < n → c₀ * symGradedNode τ γ N p ^ β * symGradedNode τ γ N n ^ (-β - 1) ≤
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦
          localBarrierSingle (1 - β) (symGradedNode τ γ N p) (symGradedNode τ γ N k)) n)

private noncomputable def unifBarrierConst (γ β η c₀ : ℝ) (d₀ K : ℕ) : ℝ :=
  min ((d₀ : ℝ) ^ (-γ * (2 - β)) / Real.Gamma (2 - β))
    (c₀ * min 1 ((d₀ : ℝ) ^ (γ * η)) * ((K : ℝ) * (2 : ℝ) ^ (γ + 1)) ^ (-(β - η)))

private lemma unifBarrierConst_pos {γ β η c₀ : ℝ} (hβ1 : β < 1) (hc0 : 0 < c₀)
    {d₀ K : ℕ} (hd0 : 1 ≤ d₀) (hK : 1 ≤ K) : 0 < unifBarrierConst γ β η c₀ d₀ K :=
  lt_min (div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hd0) _)
      (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (mul_pos hc0 (lt_min zero_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hd0) _)))
      (Real.rpow_pos_of_pos (mul_pos (by exact_mod_cast hK)
        (Real.rpow_pos_of_pos zero_lt_two _)) _))

private lemma l1CaputoDiff_finset_sum {ι : Type*} (s : Finset ι) (t : ℕ → ℝ) (β : ℝ)
    (n₀ : ℕ) (f : ι → ℕ → ℝ) (n : ℕ) :
    NumericalAnalysis.l1CaputoDiff t β n₀ (fun k ↦ ∑ i ∈ s, f i k) n =
      ∑ i ∈ s, NumericalAnalysis.l1CaputoDiff t β n₀ (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (NumericalAnalysis.l1CaputoDiff_add t β n₀ (f a) _ n).trans (by rw [ih])

private lemma symGradedNode_pos {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) {N k : ℕ}
    (hN : 1 ≤ N) (hk : 2 * N < k) : 0 < symGradedNode τ γ N k :=
  (symGradedNode_two_mul τ hN hγ.ne').symm.trans_lt (strictMono_symGradedNode hτ hγ hN hk)

private lemma symGradedNode_sub_block_ge_rho {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {N l j : ℕ} (hN : 1 ≤ N) (hj : 2 * l * N + 1 ≤ j) :
    symGradedRho τ γ N ≤ symGradedNode τ γ N j - ((l : ℝ) - 1) * τ := by
  have hsub := symGradedNode_sub_block_eq τ hN hγ.ne' l (j := 1) le_rfl hN
  rw [symGradedNode_two_mul_mul τ hN hγ.ne' l, Nat.cast_one, Real.one_rpow, mul_one] at hsub
  linarith [(strictMono_symGradedNode hτ hγ hN).monotone hj]

private lemma symGradedNode_sub_mem_ge_rho {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {N l p j : ℕ} (hN : 1 ≤ N) (hl : l ∈ Finset.Icc 1 p) (hj : 2 * p * N + 1 ≤ j) :
    symGradedRho τ γ N ≤ symGradedNode τ γ N j - ((l : ℝ) - 1) * τ :=
  symGradedNode_sub_block_ge_rho hτ hγ hN (by nlinarith [(Finset.mem_Icc.mp hl).2])

private lemma symGradedRho_mul_rpow_N (τ γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    symGradedRho τ γ N * (N : ℝ) ^ γ = τ / 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [symGradedRho_def, Real.rpow_neg hN_pos.le, mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hN_pos γ).ne', mul_one]

private lemma sum_two_rpow_neg_mul_eq (γ η : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(m : ℝ) * γ * η) =
      ∑ m ∈ Finset.range (k + 1), ((2 : ℝ) ^ (-γ * η)) ^ m :=
  Finset.sum_congr rfl fun m _ ↦ by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ * η)) m, ← Real.rpow_mul zero_le_two]; congr 1; ring

private lemma nat_lt_two_mul_mul_pow_log {N d₀ : ℕ} (hd0 : 0 < d₀) :
    N < 2 * (d₀ * 2 ^ Nat.log 2 (N / d₀)) := by
  have h1 := Nat.div_add_mod N d₀; have h2 := Nat.mod_lt N hd0
  have h3 := Nat.mul_le_mul_left d₀ (Nat.lt_pow_succ_log_self one_lt_two (N / d₀))
  rw [Nat.pow_succ] at h3; nlinarith

private lemma two_pow_log_le_self {d₀ q : ℕ} (hd0 : 1 ≤ d₀) (hq : d₀ ≤ q) :
    (2 : ℝ) ^ (Nat.log 2 (q / d₀) : ℝ) ≤ (q : ℝ) := by
  have h1 : 2 ^ Nat.log 2 (q / d₀) ≤ q :=
    (Nat.pow_log_le_self 2 (Nat.div_pos hq hd0).ne').trans (Nat.div_le_self q d₀)
  simpa using (by exact_mod_cast h1 : ((2 ^ Nat.log 2 (q / d₀) : ℕ) : ℝ) ≤ q)

private lemma exists_dyadic_bracket {a d₀ M j' : ℕ} (hgt : a + d₀ < j')
    (hle : j' ≤ a + d₀ * 2 ^ M) :
    ∃ m < M, a + d₀ * 2 ^ m < j' ∧ j' ≤ a + d₀ * 2 ^ (m + 1) := by
  induction M with
  | zero => rw [pow_zero, mul_one] at hle; omega
  | succ M ih =>
    rcases le_or_gt j' (a + d₀ * 2 ^ M) with h | h
    · obtain ⟨m, hm, h1, h2⟩ := ih h; exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
    · exact ⟨M, Nat.lt_succ_self M, h, hle⟩

private lemma dyadic_truncated_rpow_le {τ γ : ℝ} (hτ : 0 < τ) (hγ0 : 0 < γ) {d₀ N ℓ n : ℕ}
    (hN : 1 ≤ N) (hd0 : 1 ≤ d₀) (hNd : d₀ ≤ N) (hn1 : 2 * ℓ * N + 1 ≤ n) :
    let M_ℓ := if n - 2 * ℓ * N ≤ d₀ then 0 else Nat.log 2 (min (n - 2 * ℓ * N) N / d₀)
    ((2 : ℝ) ^ (M_ℓ : ℝ)) ^ γ ≤
      (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) / symGradedRho τ γ N := by
  intro M_ℓ; have hρ := symGradedRho_pos (γ := γ) hτ hN; dsimp [M_ℓ]; split_ifs with hnd0
  · rw [Nat.cast_zero, Real.rpow_zero, Real.one_rpow]
    exact (one_le_div hρ).mpr (symGradedNode_sub_block_ge_rho hτ hγ0 hN hn1)
  · push Not at hnd0; let q := min (n - 2 * ℓ * N) N; have hq_lo : d₀ ≤ q := le_min hnd0.le hNd
    have hsub := symGradedNode_sub_block_eq τ hN hγ0.ne' ℓ (hd0.trans hq_lo) (min_le_right _ _)
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' ℓ] at hsub
    have hle_n := (strictMono_symGradedNode hτ hγ0 hN).monotone
      (by have := min_le_left (n - 2 * ℓ * N) N; omega : 2 * ℓ * N + q ≤ n)
    exact (Real.rpow_le_rpow (by positivity) (two_pow_log_le_self hd0 hq_lo) hγ0.le).trans
      ((le_div_iff₀ hρ).mpr (by linarith))

private lemma smallN_rho_eta_g_bounds {τ γ : ℝ} (hτ : 0 < τ) (hγ0 : 0 < γ) {η : ℝ}
    (hη : 0 ≤ η + 1) {K N : ℕ} (hN : 1 ≤ N) (idx : ℕ → ℕ → ℕ)
    (hidx : ∀ r' ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∀ l ∈ Finset.Icc 1 (min K ((r' - 1) / (2 * N))),
        1 ≤ idx r' l ∧ idx r' l ≤ min K ((r' - 1) / (2 * N))) :
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
    let g : ℕ → ℝ := fun r' ↦ ∑ l ∈ Finset.Icc 1 (min K ((r' - 1) / (2 * N))),
      ρ ^ η * (t r' - ((idx r' l : ℝ) - 1) * τ) ^ (-η - 1)
    (∀ r' ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), 0 ≤ g r') ∧
      (∀ r' ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), g r' ≤ (K : ℝ) * ρ⁻¹) := by
  intro t ρ g; have hρ := symGradedRho_pos (γ := γ) hτ hN
  have hsub : ∀ r' ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∀ l ∈ Finset.Icc 1 (min K ((r' - 1) / (2 * N))),
        ρ ≤ t r' - ((idx r' l : ℝ) - 1) * τ := fun r' hr' l hl ↦ by
    have hle := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mp
      ((hidx r' hr' l hl).2.trans (min_le_right _ _))
    have : idx r' l * (2 * N) = 2 * idx r' l * N := by ring
    exact symGradedNode_sub_block_ge_rho hτ hγ0 hN
      (by have := (Finset.mem_Icc.mp hr').1; omega : 2 * idx r' l * N + 1 ≤ r')
  refine ⟨fun r' hr' ↦ Finset.sum_nonneg fun l hl ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
      (Real.rpow_nonneg (hρ.le.trans (hsub r' hr' l hl)) _),
    fun r' hr' ↦ (Finset.sum_le_sum fun l hl ↦ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hρ (hsub r' hr' l hl) (by linarith))
      (Real.rpow_nonneg hρ.le _)).trans_eq (by
        rw [← Real.rpow_add hρ, show η + (-η - 1) = -1 by ring, Real.rpow_neg_one])).trans
      (by rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
          gcongr; exact_mod_cast min_le_left _ _)⟩

private lemma single_cutoff_caputoDiff_ge_eta {τ γ β η R c₀ : ℝ} (hτ : 0 < τ) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hη_lo : β - 1 ≤ η) (hη_hi : η ≤ β) (hR : 1 ≤ R) {d₀ : ℕ} (hd0 : 2 ≤ d₀)
    (hc0 : 0 < c₀) (h_single : SingleCutoffProp τ γ β c₀ d₀) {N m j' : ℕ} (hNd : d₀ ≤ N)
    (hdm_le : d₀ * 2 ^ m ≤ N) (hj' : 2 * N + 1 ≤ j') :
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N; let p := 2 * N + d₀ * 2 ^ m
    0 ≤ NumericalAnalysis.l1CaputoDiff t β (2 * N)
        (fun k ↦ localBarrierSingle (1 - β) (t p) (t k)) j' ∧
      (j' ≤ p → m = 0 →
        ((d₀ : ℝ) ^ (-γ * (2 - β)) / Real.Gamma (2 - β)) * ρ ^ η * t j' ^ (-η - 1) ≤
          NumericalAnalysis.l1CaputoDiff t β (2 * N)
            (fun k ↦ localBarrierSingle (1 - β) (t p) (t k)) j') ∧
      (p < j' → (η = β ∨ t j' ≤ R * t p) →
        (c₀ * min 1 ((d₀ : ℝ) ^ (γ * η)) * R ^ (-(β - η))) *
            (2 : ℝ) ^ ((m : ℝ) * γ * η) * ρ ^ η * t j' ^ (-η - 1) ≤
          NumericalAnalysis.l1CaputoDiff t β (2 * N)
            (fun k ↦ localBarrierSingle (1 - β) (t p) (t k)) j') := by
  intro t ρ p
  have hN : 1 ≤ N := by omega
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have hdm_ge : 1 ≤ d₀ * 2 ^ m := Nat.mul_pos (by omega) (Nat.one_le_pow m 2 (by norm_num))
  have hhs := h_single hN (p := p)
    (by change 2 * N + d₀ ≤ 2 * N + d₀ * 2 ^ m; nlinarith [Nat.one_le_pow m 2 (by norm_num)])
    (by change 2 * N + d₀ * 2 ^ m ≤ 3 * N; omega) hj'
  have htj'_ge_ρ : ρ ≤ t j' := (symGradedNode_two_mul_add_one τ hN hγ0.ne').symm.trans_le
    ((strictMono_symGradedNode hτ hγ0 hN).monotone hj')
  have htj'_pos : 0 < t j' := hρ.trans_le htj'_ge_ρ
  have hd0_pos : (0 : ℝ) < d₀ := by exact_mod_cast (by omega : 1 ≤ d₀)
  have htp_eq : t p = ρ * (d₀ : ℝ) ^ γ * (2 : ℝ) ^ ((m : ℝ) * γ) := by
    dsimp [t, ρ, p]; rw [symGradedNode_one_block_eq τ hγ0.ne' hN hdm_ge hdm_le]; push_cast
    rw [Real.mul_rpow hd0_pos.le (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
      ← Real.rpow_mul zero_le_two]; ring
  have htp_pos : 0 < t p := by rw [htp_eq]; positivity
  refine ⟨hhs.1, fun hjp hm0 ↦ ?_, fun hpj h_bd ↦ ?_⟩
  · subst hm0; rw [l1CaputoDiff_localBarrierSingle_le_cutoff hτ hγ0 hβ1 hN hj' hjp]
    have hpow_j' : ρ ^ (2 - β + η) * t j' ^ (-η - 1) ≤ t j' ^ (1 - β) :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le htj'_ge_ρ (by linarith))
        (by positivity)).trans_eq (by rw [← Real.rpow_add htj'_pos]; congr 1; ring)
    have hpow_p : t p ^ (-(1 - β) - 1) = (d₀ : ℝ) ^ (-γ * (2 - β)) * ρ ^ (β - 2) := by
      rw [show t p = ρ * (d₀ : ℝ) ^ γ by rw [htp_eq]; simp, show -(1 - β) - 1 = β - 2 by ring,
        Real.mul_rpow hρ.le (by positivity), ← Real.rpow_mul hd0_pos.le,
        show γ * (β - 2) = -γ * (2 - β) by ring]; dsimp [ρ]; ring
    have hG2 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
    calc ((d₀ : ℝ) ^ (-γ * (2 - β)) / Real.Gamma (2 - β)) * ρ ^ η * t j' ^ (-η - 1)
        = (ρ ^ (2 - β + η) * t j' ^ (-η - 1)) *
            ((d₀ : ℝ) ^ (-γ * (2 - β)) * ρ ^ (β - 2)) / Real.Gamma (2 - β) := by
          rw [show ρ ^ η = ρ ^ (2 - β + η) * ρ ^ (β - 2) by
            rw [← Real.rpow_add hρ]; congr 1; ring]; ring
      _ ≤ _ := by rw [← hpow_p]; gcongr
  · have hR_pos : 0 < R := zero_lt_one.trans_le hR
    have hrat : R ^ (-(β - η)) ≤ (t p / t j') ^ (β - η) := by
      rcases h_bd with rfl | htj_R
      · simp
      · rw [Real.rpow_neg hR_pos.le, ← Real.inv_rpow hR_pos.le]
        exact Real.rpow_le_rpow (inv_nonneg.mpr hR_pos.le)
          (by rw [← one_div, div_le_div_iff₀ hR_pos htj'_pos]; linarith) (sub_nonneg.mpr hη_hi)
    have htp_eta : min 1 ((d₀ : ℝ) ^ (γ * η)) * (2 : ℝ) ^ ((m : ℝ) * γ * η) * ρ ^ η ≤
        t p ^ η := by
      rw [htp_eq, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hρ.le (by positivity), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul hd0_pos.le]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg hρ.le _)).trans_eq (by ring)
    have hmin_nn : 0 ≤ min 1 ((d₀ : ℝ) ^ (γ * η)) :=
      le_min zero_le_one (Real.rpow_nonneg hd0_pos.le _)
    calc (c₀ * min 1 ((d₀ : ℝ) ^ (γ * η)) * R ^ (-(β - η))) *
            (2 : ℝ) ^ ((m : ℝ) * γ * η) * ρ ^ η * t j' ^ (-η - 1)
        = c₀ * (min 1 ((d₀ : ℝ) ^ (γ * η)) * (2 : ℝ) ^ ((m : ℝ) * γ * η) * ρ ^ η) *
            R ^ (-(β - η)) * t j' ^ (-η - 1) := by ring
      _ ≤ c₀ * t p ^ η * (t p / t j') ^ (β - η) * t j' ^ (-η - 1) := by gcongr
      _ = c₀ * t p ^ β * t j' ^ (-β - 1) := by
          rw [Real.div_rpow htp_pos.le htj'_pos.le, div_eq_mul_inv, ← Real.rpow_neg htj'_pos.le,
            show c₀ * t p ^ η * (t p ^ (β - η) * t j' ^ (-(β - η))) * t j' ^ (-η - 1) =
              c₀ * (t p ^ η * t p ^ (β - η)) * (t j' ^ (-(β - η)) * t j' ^ (-η - 1)) by ring,
            ← Real.rpow_add htp_pos, ← Real.rpow_add htj'_pos, show η + (β - η) = β by ring,
            show -(β - η) + (-η - 1) = -β - 1 by ring]
      _ ≤ _ := hhs.2 hpj

private lemma sum_localBarrierSingle_le {τ γ β u : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) {N d₀ M : ℕ}
    (hN : 1 ≤ N) (hd0 : 1 ≤ d₀) (hu : 0 < u) {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m) :
    ∑ m ∈ Finset.range (M + 1), c m *
        localBarrierSingle (1 - β) (symGradedNode τ γ N (2 * N + d₀ * 2 ^ m)) u ≤
      (∑ m ∈ Finset.range (M + 1), c m) * u ^ (β - 1) := by
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hc m)
  have htp := symGradedNode_pos hτ hγ hN
    (by have := Nat.one_le_pow m 2 (by norm_num); nlinarith : 2 * N < 2 * N + d₀ * 2 ^ m)
  simpa [show -(1 - β) = β - 1 by ring] using
    (localBarrierSingle_nonneg_and_le (ν := 1 - β) htp hu).2

private lemma single_block_dyadic_ge {τ γ β η c₀ : ℝ} (hτ : 0 < τ) (hβ1 : β < 1) (hγ1 : 1 ≤ γ)
    (hη_lo : β - 1 ≤ η) (hη_hi : η ≤ β) {K d₀ N M_l n_loc j' : ℕ} (hK : 1 ≤ K) (hd0 : 2 ≤ d₀)
    (hNd : d₀ ≤ N) (hM_le : M_l ≤ Nat.log 2 (N / d₀)) (hj'_ge : 2 * N + 1 ≤ j')
    (hj'_le : j' ≤ 2 * (K + 1) * N) (hc0 : 0 < c₀) (h_single : SingleCutoffProp τ γ β c₀ d₀)
    (h_tail : η = β ∨ M_l = Nat.log 2 (N / d₀) ∨
      (j' - 2 * N ≤ n_loc ∧ M_l = if n_loc ≤ d₀ then 0 else Nat.log 2 (min n_loc N / d₀))) :
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
    unifBarrierConst γ β η c₀ d₀ K * (ρ ^ η * t j' ^ (-η - 1)) ≤
      ∑ m ∈ Finset.range (M_l + 1), (2 : ℝ) ^ (-(m : ℝ) * γ * η) *
        NumericalAnalysis.l1CaputoDiff t β (2 * N)
          (fun k ↦ localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t k)) j' := by
  intro t ρ
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := by linarith
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  have htj'_pos : 0 < t j' := symGradedNode_pos hτ hγ0 hN (by omega)
  let R : ℝ := (K : ℝ) * (2 : ℝ) ^ (γ + 1)
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hK)
    (Real.one_le_rpow one_le_two (by linarith))
  have h2γ_le_R : (2 : ℝ) ^ γ ≤ R := by
    have h2le := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : γ ≤ γ + 1)
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    dsimp [R]; nlinarith
  have hdm_le : ∀ {m : ℕ}, m ≤ M_l → d₀ * 2 ^ m ≤ N := fun {m} hm ↦
    (Nat.mul_le_mul_left d₀ (Nat.pow_le_pow_right (by norm_num) (hm.trans hM_le))).trans
      ((Nat.mul_le_mul_left d₀ (Nat.pow_log_le_self 2 (Nat.div_pos hNd (by omega)).ne')).trans
        (Nat.mul_div_le N d₀))
  let f : ℕ → ℝ := fun m' ↦ (2 : ℝ) ^ (-(m' : ℝ) * γ * η) *
    NumericalAnalysis.l1CaputoDiff t β (2 * N)
      (fun k ↦ localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m')) (t k)) j'
  have h_nn : ∀ m ∈ Finset.range (M_l + 1), 0 ≤ f m := fun m hm ↦ mul_nonneg
    (Real.rpow_nonneg zero_le_two _) (single_cutoff_caputoDiff_ge_eta hτ hβ1 hγ0 hη_lo hη_hi
      hR1 hd0 hc0 h_single hNd (hdm_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) hj'_ge).1
  have h_pos_step : ∀ m : ℕ, m ≤ M_l → 2 * N + d₀ * 2 ^ m < j' →
      (η = β ∨ t j' ≤ R * t (2 * N + d₀ * 2 ^ m)) →
      unifBarrierConst γ β η c₀ d₀ K * (ρ ^ η * t j' ^ (-η - 1)) ≤
        ∑ m' ∈ Finset.range (M_l + 1), f m' := fun m hm hgt hbd ↦ by
    have hsc := (single_cutoff_caputoDiff_ge_eta hτ hβ1 hγ0 hη_lo hη_hi hR1 hd0 hc0 h_single hNd
      (hdm_le hm) hj'_ge (m := m)).2.2 hgt hbd
    have hmul_c : (2 : ℝ) ^ (-(m : ℝ) * γ * η) * (2 : ℝ) ^ ((m : ℝ) * γ * η) = 1 := by
      rw [← Real.rpow_add zero_lt_two, show -(m : ℝ) * γ * η + (m : ℝ) * γ * η = 0 by ring,
        Real.rpow_zero]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    calc (c₀ * min 1 ((d₀ : ℝ) ^ (γ * η)) * R ^ (-(β - η))) * (ρ ^ η * t j' ^ (-η - 1))
        = (2 : ℝ) ^ (-(m : ℝ) * γ * η) * ((c₀ * min 1 ((d₀ : ℝ) ^ (γ * η)) * R ^ (-(β - η))) *
            (2 : ℝ) ^ ((m : ℝ) * γ * η) * ρ ^ η * t j' ^ (-η - 1)) := by
          rw [show (2 : ℝ) ^ (-(m : ℝ) * γ * η) * ((c₀ * min 1 ((d₀ : ℝ) ^ (γ * η)) *
                R ^ (-(β - η))) * (2 : ℝ) ^ ((m : ℝ) * γ * η) * ρ ^ η * t j' ^ (-η - 1)) =
              ((2 : ℝ) ^ (-(m : ℝ) * γ * η) * (2 : ℝ) ^ ((m : ℝ) * γ * η)) *
                (c₀ * min 1 ((d₀ : ℝ) ^ (γ * η)) * R ^ (-(β - η)) * (ρ ^ η * t j' ^ (-η - 1))) by
              ring, hmul_c, one_mul]
      _ ≤ f m := mul_le_mul_of_nonneg_left hsc (Real.rpow_nonneg zero_le_two _)
      _ ≤ _ := Finset.single_le_sum h_nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have h_pow_bd : ∀ {m q : ℕ}, m ≤ M_l → q ≤ 2 * (d₀ * 2 ^ m) →
      ρ * (q : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * t (2 * N + d₀ * 2 ^ m) := fun {m q} hm hq2 ↦ by
    have htp := symGradedNode_one_block_eq τ hγ0.ne' hN
      (Nat.mul_pos (by omega) (Nat.one_le_pow m 2 (by norm_num))) (hdm_le hm)
    have hq_r : (q : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * ((d₀ * 2 ^ m : ℕ) : ℝ) ^ γ :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hq2 : (q : ℝ) ≤ ((2 * (d₀ * 2 ^ m) : ℕ) : ℝ)) hγ0.le).trans_eq
        (by push_cast; exact Real.mul_rpow zero_le_two (by positivity))
    dsimp [t]; rw [htp, mul_left_comm]; exact mul_le_mul_of_nonneg_left hq_r hρ.le
  have htp_nn : ∀ {m : ℕ}, m ≤ M_l → 0 ≤ t (2 * N + d₀ * 2 ^ m) := fun {m} _ ↦
    (symGradedNode_pos hτ hγ0 hN (by have := Nat.one_le_pow m 2 (by norm_num); nlinarith)).le
  have h_oneblk_bd : ∀ {m : ℕ}, m ≤ M_l → j' - 2 * N ≤ N → j' - 2 * N ≤ 2 * (d₀ * 2 ^ m) →
      t j' ≤ R * t (2 * N + d₀ * 2 ^ m) := fun {m} hm hj'N hj'2 ↦ by
    have htj' := symGradedNode_one_block_eq τ hγ0.ne' hN (by omega : 1 ≤ j' - 2 * N) hj'N
    rw [show 2 * N + (j' - 2 * N) = j' by omega] at htj'
    exact (htj'.symm ▸ h_pow_bd hm hj'2).trans (mul_le_mul_of_nonneg_right h2γ_le_R (htp_nn hm))
  have h_full_bd : M_l = Nat.log 2 (N / d₀) → t j' ≤ R * t (2 * N + d₀ * 2 ^ M_l) := fun hf ↦ by
    have hN_lt := nat_lt_two_mul_mul_pow_log (N := N) (by omega : 0 < d₀); rw [← hf] at hN_lt
    have h_half := (symGradedRho_mul_rpow_N τ γ hN).symm.trans_le (h_pow_bd le_rfl hN_lt.le)
    have h2 := (ht_mono.monotone hj'_le).trans_eq (symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1))
    push_cast at h2
    calc t j' ≤ 2 * (K : ℝ) * (τ / 2) := by linarith
      _ ≤ 2 * (K : ℝ) * ((2 : ℝ) ^ γ * t (2 * N + d₀ * 2 ^ M_l)) :=
          mul_le_mul_of_nonneg_left h_half (by positivity)
      _ = R * t (2 * N + d₀ * 2 ^ M_l) := by
          dsimp [R]; rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  rcases le_or_gt j' (2 * N + d₀) with h_le0 | h_gt0
  · have h0 := (single_cutoff_caputoDiff_ge_eta hτ hβ1 hγ0 hη_lo hη_hi hR1 hd0 hc0 h_single hNd
      (hdm_le (Nat.zero_le _)) hj'_ge (m := 0)).2.1 (by simpa using h_le0) rfl
    have h0' : ((d₀ : ℝ) ^ (-γ * (2 - β)) / Real.Gamma (2 - β)) * (ρ ^ η * t j' ^ (-η - 1)) ≤
        f 0 := by simpa [f, mul_assoc] using h0
    have h_ub : unifBarrierConst γ β η c₀ d₀ K ≤
        (d₀ : ℝ) ^ (-γ * (2 - β)) / Real.Gamma (2 - β) := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right h_ub (by positivity)).trans
      (h0'.trans (Finset.single_le_sum h_nn (Finset.mem_range.mpr (Nat.zero_lt_succ _))))
  · rcases le_or_gt j' (2 * N + d₀ * 2 ^ M_l) with h_leM | h_gtM
    · obtain ⟨m, hm_lt, hm_gt, hm_le⟩ := exists_dyadic_bracket h_gt0 h_leM
      have hdm1 : d₀ * 2 ^ (m + 1) ≤ N := hdm_le hm_lt
      rw [show d₀ * 2 ^ (m + 1) = 2 * (d₀ * 2 ^ m) by ring] at hdm1 hm_le
      exact h_pos_step m hm_lt.le hm_gt (Or.inr (h_oneblk_bd hm_lt.le (by omega) (by omega)))
    · refine h_pos_step M_l le_rfl h_gtM ?_
      rcases h_tail with rfl | hfull | ⟨hj'_n, htrunc⟩
      · exact Or.inl rfl
      · exact Or.inr (h_full_bd hfull)
      · refine Or.inr ?_; by_cases hnd0 : n_loc ≤ d₀
        · rw [ite_eq_left hnd0] at htrunc; rw [htrunc, pow_zero, mul_one] at h_gtM; omega
        · push Not at hnd0; rw [ite_eq_right (not_le.mpr hnd0)] at htrunc
          rcases le_or_gt n_loc N with hnN | hNn
          · rw [min_eq_left hnN] at htrunc
            have hn_lt := nat_lt_two_mul_mul_pow_log (N := n_loc) (by omega : 0 < d₀)
            rw [← htrunc] at hn_lt; exact h_oneblk_bd le_rfl (hj'_n.trans hnN) (by omega)
          · rw [min_eq_right hNn.le] at htrunc; exact h_full_bd htrunc

private lemma multi_cutoff_barrier_block_bound {τ γ β η c₀ : ℝ} (hτ : 0 < τ) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hη_lo : β - 1 ≤ η) (hη_hi : η ≤ β) {K d₀ N ℓ M_ℓ : ℕ} (hK : 1 ≤ K)
    (hd0 : 2 ≤ d₀) (hNd : d₀ ≤ N) (hℓK : ℓ ≤ K) (hM_ℓ : M_ℓ ≤ Nat.log 2 (N / d₀)) (hc0 : 0 < c₀)
    (h_single : SingleCutoffProp τ γ β c₀ d₀) {n : ℕ} (h_tail : η = β ∨ M_ℓ = Nat.log 2 (N / d₀) ∨
      M_ℓ = if n - 2 * ℓ * N ≤ d₀ then 0 else Nat.log 2 (min (n - 2 * ℓ * N) N / d₀)) :
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
    let M_fn : ℕ → ℕ := fun l ↦ if l = ℓ then M_ℓ else Nat.log 2 (N / d₀)
    let B : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.Icc 1 ℓ, ∑ m ∈ Finset.range (M_fn l + 1),
      (2 : ℝ) ^ (-(m : ℝ) * γ * η) *
        localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t k - ((l : ℝ) - 1) * τ)
    0 < unifBarrierConst γ β η c₀ d₀ K ∧ B (2 * N) = 0 ∧ (∀ k : ℕ, 0 ≤ B k) ∧
      (∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        unifBarrierConst γ β η c₀ d₀ K *
            ∑ l ∈ Finset.Icc 1 p, ρ ^ η * (t j - ((l : ℝ) - 1) * τ) ^ (-η - 1) ≤
          NumericalAnalysis.l1CaputoDiff t β (2 * N) B j) := by
  intro t ρ M_fn B
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := by linarith
  have hM_le : ∀ l, M_fn l ≤ Nat.log 2 (N / d₀) := fun l ↦ by
    dsimp [M_fn]; split_ifs <;> [exact hM_ℓ; exact le_rfl]
  have hB0 : B (2 * N) = 0 := Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun _ _ ↦ by
    have hle := (strictMono_symGradedNode hτ hγ0 hN).monotone
      (by nlinarith [(Finset.mem_Icc.mp hl).1] : 2 * N ≤ 2 * l * N)
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' l] at hle
    rw [localBarrierSingle_of_nonpos (by linarith), mul_zero]
  have hB_nn : ∀ k : ℕ, 0 ≤ B k := fun k ↦ Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun m _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (by
      rcases le_or_gt (t k - ((l : ℝ) - 1) * τ) 0 with hu | hu
      · rw [localBarrierSingle_of_nonpos hu]
      · exact (localBarrierSingle_nonneg_and_le (symGradedNode_pos hτ hγ0 hN (by
          have := Nat.one_le_pow m 2 (by norm_num); nlinarith)) hu).1)
  refine ⟨unifBarrierConst_pos hβ1 hc0 (by omega) hK, hB0, hB_nn, fun p hp j hj ↦ ?_⟩
  have hpm := Finset.mem_Icc.mp hp; have hjm := Finset.mem_Icc.mp hj
  have hdiff_B : NumericalAnalysis.l1CaputoDiff t β (2 * N) B j =
      ∑ l ∈ Finset.Icc 1 ℓ, ∑ m ∈ Finset.range (M_fn l + 1),
        (2 : ℝ) ^ (-(m : ℝ) * γ * η) * NumericalAnalysis.l1CaputoDiff t β (2 * N)
          (fun k ↦ localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m))
            (t k - ((l : ℝ) - 1) * τ)) j := by
    dsimp [B]; rw [l1CaputoDiff_finset_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (l1CaputoDiff_finset_sum _ _ _ _ _ _).trans
      (Finset.sum_congr rfl fun m _ ↦ NumericalAnalysis.l1CaputoDiff_smul t β (2 * N) _ _ j)
  rw [hdiff_B, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun l hl ↦ ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right hpm.2) fun l hl hlp ↦ Finset.sum_nonneg fun m _ ↦ by
      have hhl := Finset.mem_Icc.mp hl
      have hpl : p < l := by simp only [Finset.mem_Icc] at hlp; omega
      have hjl : j ≤ 2 * l * N := (hjm.2.trans (min_le_right _ _)).trans (by nlinarith)
      rw [l1CaputoDiff_shift_block hτ hγ0 hN hhl.1 (by nlinarith [hpm.1, hjm.1])
        (fun _ hu ↦ localBarrierSingle_of_nonpos hu), ite_eq_left hjl, mul_zero])
  have hhl := Finset.mem_Icc.mp hl; let j' := j - 2 * (l - 1) * N
  have h2l : 2 * l * N = 2 * N + 2 * (l - 1) * N := by
    have : l = l - 1 + 1 := (Nat.sub_add_cancel hhl.1).symm; nlinarith
  have hj_gt : 2 * l * N < j := by nlinarith [hhl.2, hjm.1]
  have htj'_eq : t j' = t j - ((l : ℝ) - 1) * τ := by
    have hadd := symGradedNode_add_two_mul_mul τ hN hγ0.ne' j' (l - 1)
    rw [show j' + 2 * (l - 1) * N = j by dsimp [j']; omega, Nat.cast_sub hhl.1,
      Nat.cast_one] at hadd; dsimp [t]; linarith
  have hj'_le_K : j' ≤ 2 * (K + 1) * N := by
    have h1 := (hjm.2.trans (min_le_right _ _)).trans
      (by nlinarith [hpm.2.trans hℓK] : 2 * (p + 1) * N ≤ 2 * (K + 1) * N)
    dsimp [j']; omega
  have h_tail_l : η = β ∨ M_fn l = Nat.log 2 (N / d₀) ∨ (j' - 2 * N ≤ n - 2 * ℓ * N ∧
      M_fn l = if n - 2 * ℓ * N ≤ d₀ then 0 else Nat.log 2 (min (n - 2 * ℓ * N) N / d₀)) := by
    by_cases hlℓ : l = ℓ
    · rcases h_tail with rfl | hfull | htrunc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp [M_fn, hlℓ, hfull]))
      · have hjn : j ≤ n := hjm.2.trans (min_le_left _ _)
        refine Or.inr (Or.inr ⟨?_, by simp [M_fn, hlℓ, htrunc]⟩)
        dsimp [j']; rw [hlℓ] at h2l ⊢; omega
    · exact Or.inr (Or.inl (by simp [M_fn, hlℓ]))
  rw [← htj'_eq]
  refine (single_block_dyadic_ge hτ hβ1 hγ1 hη_lo hη_hi hK hd0 hNd (hM_le l)
    (by dsimp [j']; omega) hj'_le_K hc0 h_single h_tail_l).trans_eq
    (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [l1CaputoDiff_shift_block (β := β) (j := j) hτ hγ0 hN hhl.1 (by nlinarith [hpm.1, hjm.1])
    (fun _ hu ↦ localBarrierSingle_of_nonpos hu)
    (g := fun u ↦ localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) u),
    ite_eq_right (not_le.mpr hj_gt)]

end Helpers

/-! ### 2. Multi-Delay Localized Barriers (`Lemma case-2` and `Lemma case-3`) -/

private lemma rhs_delay_bound {τ γ β η₀ : ℝ} (hτ : 0 < τ) (hγ0 : 0 < γ) (hβ0 : 0 < β)
    {K N p j : ℕ} (hN : 1 ≤ N) (hpK : p ≤ K) (hp_lo : 2 * p * N + 1 ≤ j)
    (hp_hi : j ≤ 2 * (p + 1) * N) {η : ℕ → ℝ} (hη : ∀ l ∈ Finset.Icc 1 K, η₀ ≤ η l) :
    ∑ l ∈ Finset.Icc 1 p, (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
        (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^ (η l + 1) ≤
      max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * β) * symGradedRho τ γ N *
        ∑ l ∈ Finset.Icc 1 p, symGradedRho τ γ N ^ η₀ *
          (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (-η₀ - 1) := by
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
  have hlm := Finset.mem_Icc.mp hl
  have hsub := symGradedNode_sub_block_ge_rho hτ hγ0 hN
    (by nlinarith [hlm.2, hp_lo] : 2 * l * N + 1 ≤ j)
  have hu_pos := hρ.trans_le hsub
  have h1 := ((strictMono_symGradedNode hτ hγ0 hN).monotone
    (hp_hi.trans (by nlinarith [hpK]))).trans_eq (symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1))
  push_cast at h1
  have hu_le : t j - ((l : ℝ) - 1) * τ ≤ max 1 ((K : ℝ) * τ) := le_trans (by
    have : 0 ≤ ((l : ℝ) - 1) * τ := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hlm.1)) hτ.le
    linarith) (le_max_right 1 _)
  have hexp_nn : 0 ≤ ((l : ℝ) - 1) * β :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hlm.1)) hβ0.le
  have hexp_le : ((l : ℝ) - 1) * β ≤ (K : ℝ) * β := by
    have hlK : (l : ℝ) ≤ K := by exact_mod_cast hlm.2.trans hpK
    exact mul_le_mul_of_nonneg_right (by linarith) hβ0.le
  have hMT : (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) ≤
      max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * β) :=
    (Real.rpow_le_rpow hu_pos.le hu_le hexp_nn).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) hexp_le)
  have hrat : (ρ / (t j - ((l : ℝ) - 1) * τ)) ^ (η l + 1) ≤
      ρ * (ρ ^ η₀ * (t j - ((l : ℝ) - 1) * τ) ^ (-η₀ - 1)) :=
    (Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hu_pos) ((div_le_one hu_pos).mpr hsub)
      (by linarith [hη l (Finset.mem_Icc.mpr ⟨hlm.1, hlm.2.trans hpK⟩)] :
        η₀ + 1 ≤ η l + 1)).trans_eq (by
      rw [Real.div_rpow hρ.le hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le,
        Real.rpow_add hρ, Real.rpow_one, show -(η₀ + 1) = -η₀ - 1 by ring]; ring)
  exact (mul_le_mul hMT hrat (Real.rpow_nonneg (div_nonneg hρ.le hu_pos.le) _)
    (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)).trans_eq (by ring)

private lemma localBarrier_pos_eta_aux {τ γ β η : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) (hη0 : 0 < η) (hηβ : η ≤ β) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C₁ > 0, ∃ c₁ > 0, ∀ {N : ℕ}, 1 ≤ N → ∃ B : ℕ → ℝ, B (2 * N) = 0 ∧
      (∀ ℓ ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
        0 ≤ B j ∧ B j ≤ C₁ * ∑ l ∈ Finset.Icc 1 ℓ,
          (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (β - 1) ∧
        c₁ * ∑ l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ η *
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (-η - 1) ≤
          NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) B j) := by
  obtain ⟨d₀, hd0, c₀, hc0, h_single⟩ := localBarrierSingle_caputoDiff_ge hτ hβ0 hβ1 hγ1 hγ2
  have hγ0 : 0 < γ := by linarith
  let r : ℝ := (2 : ℝ) ^ (-γ * η); have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  let C_dyad := (1 - r)⁻¹
  let C₁ := max C_dyad (2 * (K : ℝ) ^ 2 * (d₀ : ℝ) ^ γ / Real.Gamma (1 + β))
  have hC_dyad_pos : 0 < C_dyad := inv_pos.mpr (sub_pos.mpr hr1)
  refine ⟨C₁, lt_max_of_lt_left hC_dyad_pos, min 1 (unifBarrierConst γ β η c₀ d₀ K),
    lt_min zero_lt_one (unifBarrierConst_pos hβ1 hc0 (by omega) hK), fun {N} hN ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  rcases lt_or_ge N d₀ with hNd | hNd
  · obtain ⟨hg_nn, hg_le⟩ := smallN_rho_eta_g_bounds hτ hγ0 (η := η) (by linarith) hN
      (fun _ l ↦ l) fun _ _ _ hl ↦ Finset.mem_Icc.mp hl
    obtain ⟨B, hB0, hB⟩ :=
      smallN_kernel_barrier_exists hτ hβ0 hβ1 hγ1 hK (by omega : 1 ≤ d₀) hN hNd hg_nn hg_le
    refine ⟨B, hB0, fun ℓ hℓ j hj ↦ ?_⟩
    obtain ⟨hBnn, hBup, hBdiff⟩ := hB ℓ hℓ j hj
    have hℓm := Finset.mem_Icc.mp hℓ; have hjm := Finset.mem_Icc.mp hj
    have htj_pos : 0 < t j := symGradedNode_pos hτ hγ0 hN (by nlinarith [hℓm.1, hjm.1])
    have htj_le_sum : t j ^ (β - 1) ≤
        ∑ l ∈ Finset.Icc 1 ℓ, (t j - ((l : ℝ) - 1) * τ) ^ (β - 1) :=
      (by simp : (t j - ((1 : ℕ) - 1 : ℝ) * τ) ^ (β - 1) = t j ^ (β - 1)).symm.trans_le
        (Finset.single_le_sum (fun l hl ↦ Real.rpow_nonneg
          (hρ.le.trans (symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hjm.1)) _)
          (Finset.mem_Icc.mpr ⟨le_rfl, hℓm.1⟩))
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc 1 ℓ, ρ ^ η * (t j - ((l : ℝ) - 1) * τ) ^ (-η - 1) :=
      Finset.sum_nonneg fun l hl ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
        (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hjm.1)) _)
    rw [hBdiff, div_two_mul_eq_block hN hjm.1 hjm.2, min_eq_right hℓm.2]
    exact ⟨hBnn, hBup.trans (mul_le_mul (le_max_right _ _) htj_le_sum
        (Real.rpow_nonneg htj_pos.le _) (hC_dyad_pos.le.trans (le_max_left _ _))),
      mul_le_of_le_one_left hsum_nn (min_le_left (1 : ℝ) _)⟩
  · let M := Nat.log 2 (N / d₀)
    have hblk := multi_cutoff_barrier_block_bound hτ hβ1 hγ1 (by linarith) hηβ hK hd0 hNd
      (ℓ := K) (M_ℓ := M) le_rfl le_rfl hc0 h_single (n := 2 * (K + 1) * N) (Or.inr (Or.inl rfl))
    let B : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (M + 1),
      (2 : ℝ) ^ (-(m : ℝ) * γ * η) *
        localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t k - ((l : ℝ) - 1) * τ)
    have hB_eq : (fun k ↦ ∑ l ∈ Finset.Icc 1 K,
        ∑ m ∈ Finset.range ((if l = K then M else Nat.log 2 (N / d₀)) + 1),
          (2 : ℝ) ^ (-(m : ℝ) * γ * η) *
            localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t k - ((l : ℝ) - 1) * τ)) = B :=
      funext fun k ↦ Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> rfl
    change 0 < unifBarrierConst γ β η c₀ d₀ K ∧ _ at hblk; rw [hB_eq] at hblk
    refine ⟨B, hblk.2.1, fun ℓ hℓ j hj ↦ ?_⟩
    have hℓm := Finset.mem_Icc.mp hℓ; have hjm := Finset.mem_Icc.mp hj
    have h_split : B j = ∑ l ∈ Finset.Icc 1 ℓ, ∑ m ∈ Finset.range (M + 1),
        (2 : ℝ) ^ (-(m : ℝ) * γ * η) *
          localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t j - ((l : ℝ) - 1) * τ) := by
      dsimp [B]
      rw [show Finset.Icc 1 K = Finset.Icc 1 ℓ ∪ Finset.Icc (ℓ + 1) K by
          ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun l h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega)]
      exact add_eq_left.mpr (Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have hle := (strictMono_symGradedNode hτ hγ0 hN).monotone (hjm.2.trans
          (by nlinarith [(Finset.mem_Icc.mp hl).1] : 2 * (ℓ + 1) * N ≤ 2 * l * N))
        rw [symGradedNode_two_mul_mul τ hN hγ0.ne' l] at hle
        rw [localBarrierSingle_of_nonpos (by linarith), mul_zero])
    have hgeom : ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ (-(m : ℝ) * γ * η) ≤ C_dyad := by
      rw [sum_two_rpow_neg_mul_eq]
      have hsum : (1 - r) * ∑ m ∈ Finset.range (M + 1), r ^ m = 1 - r ^ (M + 1) := by
        rw [← neg_sub r 1, neg_mul, mul_geom_sum]; ring
      rw [show C_dyad = 1 / (1 - r) by dsimp [C_dyad]; rw [one_div],
        le_div_iff₀ (sub_pos.mpr hr1), mul_comm, hsum]; linarith [pow_nonneg hr0 (M + 1)]
    have hle_sum : B j ≤ C_dyad * ∑ l ∈ Finset.Icc 1 ℓ, (t j - ((l : ℝ) - 1) * τ) ^ (β - 1) := by
      rw [h_split, Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
      have hu := hρ.trans_le (symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hjm.1)
      exact (sum_localBarrierSingle_le hτ hγ0 hN (by omega) hu
        (c := fun m ↦ (2 : ℝ) ^ (-(m : ℝ) * γ * η)) (fun _ ↦ Real.rpow_nonneg zero_le_two _)
        (M := M)).trans (mul_le_mul_of_nonneg_right hgeom (Real.rpow_nonneg hu.le _))
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc 1 ℓ, ρ ^ η * (t j - ((l : ℝ) - 1) * τ) ^ (-η - 1) :=
      Finset.sum_nonneg fun l hl ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
        (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hjm.1)) _)
    exact ⟨hblk.2.2.1 j, hle_sum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.sum_nonneg fun l hl ↦ Real.rpow_nonneg
          (hρ.le.trans (symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hjm.1)) _)),
      (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) _) hsum_nn).trans (hblk.2.2.2 ℓ hℓ j
        (Finset.mem_Icc.mpr ⟨hjm.1, le_min (hjm.2.trans (by nlinarith [hℓm.2])) hjm.2⟩))⟩

/-- **Existence of global localized barrier for `η = β` (`Lemma case-2`, L967–1083)**. -/
theorem localBarrier_case_two {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C₁ > 0, ∃ c₁ > 0, ∀ {N : ℕ}, 1 ≤ N → ∃ B : ℕ → ℝ, B (2 * N) = 0 ∧
      (∀ ℓ ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
        0 ≤ B j ∧ B j ≤ C₁ * ∑ l ∈ Finset.Icc 1 ℓ,
          (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (β - 1) ∧
        c₁ * ∑ l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ β *
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (-β - 1) ≤
          NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) B j) :=
  localBarrier_pos_eta_aux hτ hβ0 hβ1 hγ1 hγ2 hβ0 le_rfl hK

/-- **Existence of global localized barrier for `0 < η < β` (`Lemma case-3`, L1201–1207)**. -/
theorem localBarrier_case_three {τ γ β η : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) (hη0 : 0 < η) (hηβ : η < β)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ C₁ > 0, ∃ c₁ > 0, ∀ {N : ℕ}, 1 ≤ N → ∃ B : ℕ → ℝ, B (2 * N) = 0 ∧
      (∀ ℓ ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
        0 ≤ B j ∧ B j ≤ C₁ * ∑ l ∈ Finset.Icc 1 ℓ,
          (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (β - 1) ∧
        c₁ * ∑ l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ η *
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (-η - 1) ≤
          NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) B j) :=
  localBarrier_pos_eta_aux hτ hβ0 hβ1 hγ1 hγ2 hη0 hηβ.le hK

/-! ### 3. Repaired `Lemma case-4`, `Theorem theorem-M`, and `Lemma lem-BM` -/

/-- **Theorem `theorem-M` for positive exponents `0 < η_l`**. -/
theorem theorem_M_case_two_three {τ γ β C₀ : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) (hC₀ : 0 ≤ C₀) {K : ℕ} (hK : 1 ≤ K)
    {η : ℕ → ℝ} (hη : ∀ l ∈ Finset.Icc 1 K, 0 < η l) :
    ∃ C > 0, ∀ {N ℓ n : ℕ} {v : ℕ → ℝ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → v (2 * N) = 0 →
      (∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v j ≤
          C₀ * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^ (η l + 1)) →
      v n ≤ C * C₀ * localBarrierM τ γ β N ℓ n η := by
  have hK_ne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  let η₀ := min (β / 2) ((Finset.Icc 1 K).inf' hK_ne η)
  obtain ⟨C₁, hC₁, c₁, hc₁, hB_all⟩ := localBarrier_case_three hτ hβ0 hβ1 hγ1 hγ2
    (lt_min (half_pos hβ0) ((Finset.lt_inf'_iff hK_ne).mpr hη))
    ((min_le_left _ _).trans_lt (half_lt_self hβ0)) hK
  let M_T : ℝ := max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * β)
  have hMT_pos : 0 < M_T := Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _
  refine ⟨M_T * C₁ / c₁, div_pos (mul_pos hMT_pos hC₁) hc₁,
    fun {N ℓ n v} hN hℓ1 hℓK hn1 hn2 hv0 hv_diff ↦ ?_⟩
  obtain ⟨B, hB0, hB⟩ := hB_all hN
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hγ0 : 0 < γ := by linarith
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  let w : ℕ → ℝ := (C₀ * M_T * ρ / c₁) • B
  have hle := NumericalAnalysis.le_of_l1CaputoDiff_le hβ0.le hβ1
    (strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N)) (by nlinarith : 2 * N ≤ n)
    (v := v) (w := w) (by simp [hv0, w, hB0]) fun j hj ↦ by
      obtain ⟨hp1, hpℓ, hpK, hp_lo, hp_hi, hj_min⟩ := block_of_mem_Icc hN hℓK hn2 hj
      let p := (j - 1) / (2 * N)
      have hrhs := rhs_delay_bound hτ hγ0 hβ0 hN hpK hp_lo hp_hi (η := η)
        fun l hl ↦ show η₀ ≤ η l from (min_le_right _ _).trans (Finset.inf'_le η hl)
      calc NumericalAnalysis.l1CaputoDiff t β (2 * N) v j
          ≤ (C₀ * M_T * ρ / c₁) *
              (c₁ * ∑ l ∈ Finset.Icc 1 p, ρ ^ η₀ * (t j - ((l : ℝ) - 1) * τ) ^ (-η₀ - 1)) :=
            ((hv_diff p (Finset.mem_Icc.mpr ⟨hp1, hpℓ⟩) j hj_min).trans
              (mul_le_mul_of_nonneg_left hrhs hC₀)).trans_eq (by
                rw [← mul_assoc (C₀ * M_T * ρ / c₁), div_mul_cancel₀ _ hc₁.ne']; ring)
        _ ≤ (C₀ * M_T * ρ / c₁) * NumericalAnalysis.l1CaputoDiff t β (2 * N) B j :=
            mul_le_mul_of_nonneg_left (hB p (Finset.mem_Icc.mpr ⟨hp1, hpK⟩) j
              (Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩)).2.2 (by positivity)
        _ = _ := (NumericalAnalysis.l1CaputoDiff_smul t β (2 * N) _ B j).symm
  have hBn := (hB ℓ (Finset.mem_Icc.mpr ⟨hℓ1, hℓK⟩) n (Finset.mem_Icc.mpr ⟨hn1, hn2⟩)).2.1
  rw [localBarrierM_of_pos τ γ β N ℓ n fun l hl ↦ hη l (Finset.Icc_subset_Icc_right hℓK hl)]
  exact (hle.trans (mul_le_mul_of_nonneg_left hBn (by positivity))).trans_eq (by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma case_four_largeN_barrier {τ γ β η₀ C₀ scale c₀ : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hγ1 : 1 ≤ γ) (hη_lo : β - 1 ≤ η₀) (hη_hi : η₀ ≤ 0) (hC₀ : 0 ≤ C₀)
    (hscale : 0 ≤ scale) {K d₀ N ℓ n : ℕ} (hK : 1 ≤ K) (hd0 : 2 ≤ d₀) (hNd : d₀ ≤ N)
    (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) (hn1 : 2 * ℓ * N + 1 ≤ n) (hn2 : n ≤ 2 * (ℓ + 1) * N)
    (hc0 : 0 < c₀) (h_single : SingleCutoffProp τ γ β c₀ d₀) {v : ℕ → ℝ} (hv0 : v (2 * N) = 0)
    (hv_diff : ∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
      NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v j ≤ scale * C₀ *
        ∑ l ∈ Finset.Icc 1 p,
          symGradedRho τ γ N ^ η₀ * (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (-η₀ - 1)) :
    let t := symGradedNode τ γ N; let M := Nat.log 2 (N / d₀)
    let M_ℓ := if n - 2 * ℓ * N ≤ d₀ then 0 else Nat.log 2 (min (n - 2 * ℓ * N) N / d₀)
    v n ≤ (scale * C₀ / unifBarrierConst γ β η₀ c₀ d₀ K) *
      ((∑ l ∈ Finset.Icc 1 (ℓ - 1), ∑ m ∈ Finset.range (M + 1),
          (2 : ℝ) ^ (-(m : ℝ) * γ * η₀) *
            localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t n - ((l : ℝ) - 1) * τ)) +
        ∑ m ∈ Finset.range (M_ℓ + 1), (2 : ℝ) ^ (-(m : ℝ) * γ * η₀) *
          localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t n - ((ℓ : ℝ) - 1) * τ)) := by
  intro t M M_ℓ
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := by linarith
  have hM_ℓ_le : M_ℓ ≤ M := by
    dsimp [M_ℓ, M]; split_ifs
    · exact Nat.zero_le _
    · exact Nat.log_mono_right (Nat.div_le_div_right (min_le_right _ _))
  have hblk := multi_cutoff_barrier_block_bound hτ hβ1 hγ1 hη_lo (hη_hi.trans hβ0.le) hK hd0 hNd
    hℓK hM_ℓ_le hc0 h_single (n := n) (Or.inr (Or.inr rfl))
  let M_fn : ℕ → ℕ := fun l ↦ if l = ℓ then M_ℓ else M
  let B : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.Icc 1 ℓ, ∑ m ∈ Finset.range (M_fn l + 1),
    (2 : ℝ) ^ (-(m : ℝ) * γ * η₀) *
      localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t k - ((l : ℝ) - 1) * τ)
  let w : ℕ → ℝ := (scale * C₀ / unifBarrierConst γ β η₀ c₀ d₀ K) • B
  have hB0 : B (2 * N) = 0 := hblk.2.1
  have hle := NumericalAnalysis.le_of_l1CaputoDiff_le hβ0.le hβ1
    (strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N)) (by nlinarith : 2 * N ≤ n)
    (v := v) (w := w) (by simp [hv0, w, hB0]) fun j hj ↦ by
      obtain ⟨hp1, hpℓ, _, _, _, hj_min⟩ := block_of_mem_Icc hN hℓK hn2 hj
      let p := (j - 1) / (2 * N)
      calc NumericalAnalysis.l1CaputoDiff t β (2 * N) v j
          ≤ (scale * C₀ / unifBarrierConst γ β η₀ c₀ d₀ K) * (unifBarrierConst γ β η₀ c₀ d₀ K *
              ∑ l ∈ Finset.Icc 1 p, symGradedRho τ γ N ^ η₀ *
                (t j - ((l : ℝ) - 1) * τ) ^ (-η₀ - 1)) :=
            (hv_diff p (Finset.mem_Icc.mpr ⟨hp1, hpℓ⟩) j hj_min).trans_eq
              (by rw [← mul_assoc, div_mul_cancel₀ _ hblk.1.ne'])
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hblk.2.2.2 p (Finset.mem_Icc.mpr ⟨hp1, hpℓ⟩) j
              hj_min) (div_nonneg (mul_nonneg hscale hC₀) hblk.1.le)).trans_eq
              (NumericalAnalysis.l1CaputoDiff_smul t β (2 * N) _ B j).symm
  refine hle.trans_eq (congrArg ((scale * C₀ / unifBarrierConst γ β η₀ c₀ d₀ K) * ·) ?_)
  dsimp [B]; rw [show Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l hl ↦ ?_)
    (by dsimp [M_fn]; rw [ite_eq_left rfl])
  dsimp [M_fn]; rw [ite_eq_right (by have := (Finset.mem_Icc.mp hl).2; omega)]

private lemma case_four_eq_zero_hist {τ γ β : ℝ} (hτ : 0 < τ) (hβ1 : β < 1) (hγ1 : 1 ≤ γ)
    {K d₀ N ℓ n : ℕ} (hd0 : 1 ≤ d₀) (hNd : d₀ ≤ N) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K)
    (hn1 : 2 * ℓ * N + 1 ≤ n) :
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N; let M := Nat.log 2 (N / d₀)
    let s_n := t n - ((ℓ : ℝ) - 1) * τ; let C_A := 1 + 2 / Real.log 2
    let C_B := (K : ℝ) * (1 + (Real.log 2)⁻¹ * ((1 - β) / 2)⁻¹)
    ∑ l ∈ Finset.Icc 1 (ℓ - 1), ∑ m ∈ Finset.range (M + 1),
        (2 : ℝ) ^ (-(m : ℝ) * γ * (0 : ℝ)) *
          localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t n - ((l : ℝ) - 1) * τ) ≤
      max C_A C_B * ∑ l ∈ Finset.Icc 1 ℓ,
        (t n - ((l : ℝ) - 1) * τ) ^ (β - 1) * (1 + Real.log (s_n / ρ)) := by
  intro t ρ M s_n C_A C_B
  have hN : 1 ≤ N := hd0.trans hNd
  have hγ0 : 0 < γ := by linarith
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsn_ge_ρ : ρ ≤ s_n := symGradedNode_sub_block_ge_rho hτ hγ0 hN hn1
  have hsn_pos : 0 < s_n := hρ.trans_le hsn_ge_ρ
  have hlog_nn : 0 ≤ Real.log (s_n / ρ) := Real.log_nonneg ((one_le_div hρ).mpr hsn_ge_ρ)
  have h_sub_ge : ∀ l ∈ Finset.Icc 1 ℓ, ρ ≤ t n - ((l : ℝ) - 1) * τ := fun l hl ↦
    symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hn1
  let S := ∑ l ∈ Finset.Icc 1 ℓ, (t n - ((l : ℝ) - 1) * τ) ^ (β - 1) * (1 + Real.log (s_n / ρ))
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l hl ↦
    mul_nonneg (Real.rpow_nonneg (hρ.le.trans (h_sub_ge l hl)) _) (by linarith)
  have hCA_nn : 0 ≤ C_A := add_nonneg zero_le_one (div_nonneg zero_le_two hlog2_pos.le)
  rcases eq_or_lt_of_le hℓ1 with rfl | _
  · simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by norm_num : 1 > 0), Finset.sum_empty]
    exact mul_nonneg (hCA_nn.trans (le_max_left _ _)) hS_nn
  · have hM_logN : (M : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_rpow zero_lt_two]
      exact Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _) (two_pow_log_le_self hd0 hNd)
    have h_hist_le : (∑ l ∈ Finset.Icc 1 (ℓ - 1), ∑ m ∈ Finset.range (M + 1),
          (2 : ℝ) ^ (-(m : ℝ) * γ * (0 : ℝ)) *
            localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t n - ((l : ℝ) - 1) * τ)) ≤
        ((M : ℝ) + 1) * ∑ l ∈ Finset.Icc 1 (ℓ - 1), (t n - ((l : ℝ) - 1) * τ) ^ (β - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
      have hu := hρ.trans_le (h_sub_ge l (Finset.Icc_subset_Icc_right (Nat.sub_le _ _) hl))
      simpa [Nat.cast_add, Nat.cast_one] using sum_localBarrierSingle_le hτ hγ0 hN hd0 hu
        (c := fun m ↦ (2 : ℝ) ^ (-(m : ℝ) * γ * (0 : ℝ))) (fun _ ↦ Real.rpow_nonneg zero_le_two _)
        (M := M)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rcases le_or_gt (Real.sqrt (ρ * τ)) s_n with h_big | h_small
    · have hsq : (N : ℝ) ≤ (s_n / ρ) ^ 2 := by
        have h2 := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h_big hρ.le) 2
        have h3 : (Real.sqrt (ρ * τ) / ρ) ^ 2 = τ / ρ := by
          rw [div_pow, Real.sq_sqrt (mul_pos hρ hτ).le, sq,
            div_eq_div_iff (mul_ne_zero hρ.ne' hρ.ne') hρ.ne']; ring
        have hτ_ρ : τ / ρ = 2 * (N : ℝ) ^ γ := by
          rw [div_eq_iff hρ.ne']; linarith [symGradedRho_mul_rpow_N τ γ hN]
        have hNγ : (N : ℝ) ≤ 2 * (N : ℝ) ^ γ := (Real.self_le_rpow_of_one_le hN1 hγ1).trans
          (by linarith [Real.rpow_pos_of_pos hN_pos γ])
        linarith
      have hlog_sq : Real.log (N : ℝ) ≤ 2 * Real.log (s_n / ρ) := by
        simpa [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hN_pos hsq
      have hM1_le : (M : ℝ) + 1 ≤ C_A * (1 + Real.log (s_n / ρ)) := by
        have hM2 : (M : ℝ) ≤ (2 / Real.log 2) * Real.log (s_n / ρ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
        have : (1 : ℝ) ≤ C_A := le_add_of_nonneg_right (div_nonneg zero_le_two hlog2_pos.le)
        dsimp [C_A] at *; nlinarith
      calc _ ≤ C_A * ∑ l ∈ Finset.Icc 1 (ℓ - 1),
              (t n - ((l : ℝ) - 1) * τ) ^ (β - 1) * (1 + Real.log (s_n / ρ)) :=
            (h_hist_le.trans (mul_le_mul_of_nonneg_right hM1_le (Finset.sum_nonneg fun l hl ↦
              Real.rpow_nonneg (hρ.le.trans
                (h_sub_ge l (Finset.Icc_subset_Icc_right (Nat.sub_le _ _) hl))) _))).trans_eq
              (by rw [mul_assoc, Finset.mul_sum]
                  exact congrArg (C_A * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))
        _ ≤ C_A * S := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.sub_le _ _)) fun l hl _ ↦ mul_nonneg
              (Real.rpow_nonneg (hρ.le.trans (h_sub_ge l hl)) _) (by linarith)) hCA_nn
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn
    · have hc_half : 0 < (1 - β) / 2 := by linarith
      let A := 1 + (Real.log 2)⁻¹ * ((1 - β) / 2)⁻¹
      have hCB_nn : 0 ≤ C_B := mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one
        (mul_nonneg (inv_nonneg.mpr hlog2_pos.le) (inv_nonneg.mpr hc_half.le)))
      have hM1_N : (M : ℝ) + 1 ≤ A * (N : ℝ) ^ ((1 - β) / 2) := by
        have hM_N : (M : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (N : ℝ) := by
          rw [← one_div, div_mul_eq_mul_div, le_div_iff₀ hlog2_pos, one_mul]; exact hM_logN
        calc (M : ℝ) + 1 ≤ (Real.log 2)⁻¹ * (((1 - β) / 2)⁻¹ * (N : ℝ) ^ ((1 - β) / 2)) +
              (N : ℝ) ^ ((1 - β) / 2) := add_le_add (hM_N.trans (mul_le_mul_of_nonneg_left
                (real_log_le_rpow_div hc_half hN1) (inv_nonneg.mpr hlog2_pos.le)))
                (Real.one_le_rpow hN1 hc_half.le)
          _ = _ := by dsimp [A]; ring
      have hsum_τ : ∑ l ∈ Finset.Icc 1 (ℓ - 1), (t n - ((l : ℝ) - 1) * τ) ^ (β - 1) ≤
          (K : ℝ) * τ ^ (β - 1) :=
        (Finset.sum_le_sum fun l hl ↦ by
          have hlℓ : l + 1 ≤ ℓ := by have := (Finset.mem_Icc.mp hl).2; omega
          have hsub_τ : τ ≤ t n - ((l : ℝ) - 1) * τ := by
            have h1 := ((strictMono_symGradedNode hτ hγ0 hN).monotone
              (by nlinarith : 2 * (l + 1) * N ≤ n)).trans_eq'
                (symGradedNode_two_mul_mul τ hN hγ0.ne' (l + 1))
            push_cast at h1; dsimp [t]; linarith
          exact Real.rpow_le_rpow_of_nonpos hτ hsub_τ (by linarith)).trans (by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            gcongr; exact_mod_cast (by omega : ℓ - 1 + 1 - 1 ≤ K))
      have hsn_lo : τ ^ (β - 1) * (N : ℝ) ^ ((1 - β) / 2) ≤ s_n ^ (β - 1) := by
        have hρτ_le : ρ * τ ≤ τ ^ 2 * (N : ℝ) ^ (-1 : ℝ) := by
          have hNγ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : -γ ≤ (-1 : ℝ))
          calc ρ * τ = 2⁻¹ * τ ^ 2 * (N : ℝ) ^ (-γ) := by dsimp [ρ]; rw [symGradedRho_def]; ring
            _ ≤ τ ^ 2 * (N : ℝ) ^ (-1 : ℝ) :=
                mul_le_mul (by nlinarith [sq_nonneg τ]) hNγ (Real.rpow_nonneg hN_pos.le _)
                  (sq_nonneg τ)
        have hpow_le := Real.rpow_le_rpow_of_nonpos (mul_pos hρ hτ) hρτ_le
          (by linarith : (β - 1) / 2 ≤ 0)
        have hlhs : (τ ^ 2 * (N : ℝ) ^ (-1 : ℝ)) ^ ((β - 1) / 2) =
            τ ^ (β - 1) * (N : ℝ) ^ ((1 - β) / 2) := by
          rw [Real.mul_rpow (sq_nonneg τ) (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_natCast τ 2,
            ← Real.rpow_mul hτ.le, ← Real.rpow_mul hN_pos.le,
            show ((2 : ℕ) : ℝ) * ((β - 1) / 2) = β - 1 by push_cast; ring,
            show (-1 : ℝ) * ((β - 1) / 2) = (1 - β) / 2 by ring]
        have hrhs : (ρ * τ) ^ ((β - 1) / 2) = Real.sqrt (ρ * τ) ^ (β - 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hρ hτ).le]; congr 1; ring
        exact (hlhs ▸ hrhs ▸ hpow_le).trans
          (Real.rpow_le_rpow_of_nonpos hsn_pos h_small.le (by linarith))
      calc _ ≤ C_B * (τ ^ (β - 1) * (N : ℝ) ^ ((1 - β) / 2)) :=
            (h_hist_le.trans (mul_le_mul hM1_N hsum_τ (Finset.sum_nonneg fun l hl ↦
              Real.rpow_nonneg (hρ.le.trans (h_sub_ge l
                (Finset.Icc_subset_Icc_right (Nat.sub_le _ _) hl))) _) (by positivity))).trans_eq
              (by dsimp [C_B, A]; ring)
        _ ≤ C_B * s_n ^ (β - 1) := mul_le_mul_of_nonneg_left hsn_lo hCB_nn
        _ ≤ C_B * S := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right
            (Real.rpow_nonneg hsn_pos.le _) (by linarith)).trans (Finset.single_le_sum (fun l hl ↦
              mul_nonneg (Real.rpow_nonneg (hρ.le.trans (h_sub_ge l hl)) _) (by linarith))
              (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩))) hCB_nn
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn

private lemma case_four_eq_zero_aux {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ {C₀ : ℝ} {N ℓ n : ℕ} {v : ℕ → ℝ}, 0 ≤ C₀ → 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → v (2 * N) = 0 →
      (∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v j ≤
          C₀ * ∑ l ∈ Finset.Icc 1 p, (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (-1 : ℝ)) →
      v n ≤ C * C₀ * ∑ l ∈ Finset.Icc 1 ℓ,
        (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - 1) *
          (1 + Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) / symGradedRho τ γ N)) := by
  obtain ⟨d₀, hd0, c₀, hc0, h_single⟩ := localBarrierSingle_caputoDiff_ge hτ hβ0 hβ1 hγ1 hγ2
  have hγ0 : 0 < γ := by linarith
  let c_unif := unifBarrierConst γ β 0 c₀ d₀ K
  let C_small := 2 * (K : ℝ) ^ 2 * (d₀ : ℝ) ^ γ / Real.Gamma (1 + β)
  let C_cur := max 1 (Real.log 2)⁻¹; let C_A := 1 + 2 / Real.log 2
  let C_B := (K : ℝ) * (1 + (Real.log 2)⁻¹ * ((1 - β) / 2)⁻¹)
  let C := max C_small ((C_cur + max C_A C_B) / c_unif)
  refine ⟨C, lt_max_of_lt_left (by dsimp [C_small]; positivity),
    fun {C₀ N ℓ n v} hC₀ hN hℓ1 hℓK hn1 hn2 hv0 hv_diff ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hρ := symGradedRho_pos (γ := γ) hτ hN; let s_n := t n - ((ℓ : ℝ) - 1) * τ
  have hsn_ge_ρ : ρ ≤ s_n := symGradedNode_sub_block_ge_rho hτ hγ0 hN hn1
  have hsn_pos : 0 < s_n := hρ.trans_le hsn_ge_ρ
  have hlog_nn : 0 ≤ Real.log (s_n / ρ) := Real.log_nonneg ((one_le_div hρ).mpr hsn_ge_ρ)
  have htn_pos : 0 < t n := symGradedNode_pos hτ hγ0 hN (by nlinarith)
  let S := ∑ l ∈ Finset.Icc 1 ℓ, (t n - ((l : ℝ) - 1) * τ) ^ (β - 1) * (1 + Real.log (s_n / ρ))
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l hl ↦
    mul_nonneg (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hn1)) _)
      (by linarith)
  rcases lt_or_ge N d₀ with hNd | hNd
  · obtain ⟨hg_nn, hg_le⟩ := smallN_rho_eta_g_bounds hτ hγ0 (η := 0) (by norm_num) hN
      (fun _ l ↦ l) fun _ _ _ hl ↦ Finset.mem_Icc.mp hl
    have hsm := smallN_caputo_bound hτ hβ0 hβ1 hγ1 hC₀ hK (by omega : 1 ≤ d₀) hN hNd hℓ1 hℓK
      hn1 hn2 hg_nn hg_le hv0 fun p hp j hj ↦ (hv_diff p hp j hj).trans_eq (by
        have hjm := Finset.mem_Icc.mp hj
        rw [div_two_mul_eq_block hN hjm.1 (hjm.2.trans (min_le_right _ _)),
          min_eq_right ((Finset.mem_Icc.mp hp).2.trans hℓK)]
        exact (congrArg (C₀ * ·) (Finset.sum_congr rfl fun _ _ ↦ by simp)).symm)
    have htn_le : t n ^ (β - 1) ≤ S :=
      (le_mul_of_one_le_right (Real.rpow_nonneg htn_pos.le _) (by linarith)).trans
        ((by simp : t n ^ (β - 1) * (1 + Real.log (s_n / ρ)) =
            (t n - ((1 : ℕ) - 1 : ℝ) * τ) ^ (β - 1) * (1 + Real.log (s_n / ρ))).symm ▸
          Finset.single_le_sum (fun l hl ↦ mul_nonneg (Real.rpow_nonneg
            (hρ.le.trans (symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hn1)) _) (by linarith))
            (Finset.mem_Icc.mpr ⟨le_rfl, hℓ1⟩))
    exact hsm.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hC₀) htn_le
      (Real.rpow_nonneg htn_pos.le _) (by positivity))
  · have hbar := case_four_largeN_barrier hτ hβ0 hβ1 hγ1 (by linarith) le_rfl hC₀ zero_le_one
      hK hd0 hNd hℓ1 hℓK hn1 hn2 hc0 h_single hv0 (v := v) fun p hp j hj ↦ by
        simpa [one_mul] using hv_diff p hp j hj
    let M_ℓ := if n - 2 * ℓ * N ≤ d₀ then 0 else Nat.log 2 (min (n - 2 * ℓ * N) N / d₀)
    have hMℓ_bd : (M_ℓ : ℝ) + 1 ≤ C_cur * (1 + Real.log (s_n / ρ)) := by
      have hlog_bd : (M_ℓ : ℝ) * Real.log 2 ≤ Real.log (s_n / ρ) := by
        rw [← Real.log_rpow zero_lt_two]
        exact Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _)
          ((Real.self_le_rpow_of_one_le (Real.one_le_rpow one_le_two (Nat.cast_nonneg _)) hγ1).trans
            (dyadic_truncated_rpow_le hτ hγ0 hN (by omega : 1 ≤ d₀) hNd hn1))
      have hM_log : (M_ℓ : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (s_n / ρ) := by
        rw [← one_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (Real.log_pos one_lt_two)]
        exact hlog_bd
      have : (M_ℓ : ℝ) + 1 ≤ C_cur * Real.log (s_n / ρ) + C_cur :=
        add_le_add (hM_log.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn))
          (le_max_left _ _)
      linarith
    have hsum_m := sum_localBarrierSingle_le hτ hγ0 hN (by omega : 1 ≤ d₀) hsn_pos (β := β)
      (c := fun m ↦ (2 : ℝ) ^ (-(m : ℝ) * γ * (0 : ℝ)))
      (fun _ ↦ Real.rpow_nonneg zero_le_two _) (M := M_ℓ)
    simp only [mul_zero, Real.rpow_zero, one_mul, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hsum_m
    have h_cur : ∑ m ∈ Finset.range (M_ℓ + 1), (2 : ℝ) ^ (-(m : ℝ) * γ * (0 : ℝ)) *
          localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) s_n ≤ C_cur * S :=
      ((by simpa only [mul_zero, Real.rpow_zero, one_mul] using hsum_m :
          _ ≤ ((M_ℓ : ℝ) + 1) * s_n ^ (β - 1)).trans
        (mul_le_mul_of_nonneg_right hMℓ_bd (Real.rpow_nonneg hsn_pos.le _))).trans
        ((mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l hl ↦ mul_nonneg
          (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hn1)) _)
          (by linarith)) (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩))
          (zero_le_one.trans (le_max_left _ _))).trans_eq' (by ring))
    have h_hist := case_four_eq_zero_hist hτ hβ1 hγ1 (by omega : 1 ≤ d₀) hNd hℓ1 hℓK hn1
    have hc_pos : 0 < c_unif := unifBarrierConst_pos hβ1 hc0 (by omega) hK
    calc v n ≤ ((C_cur + max C_A C_B) / c_unif) * C₀ * S :=
          (hbar.trans (mul_le_mul_of_nonneg_left ((add_le_add h_hist h_cur).trans_eq
            (add_mul _ _ _).symm) (by positivity))).trans_eq (by ring)
      _ ≤ C * C₀ * S := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hC₀) hS_nn

/-- **Repaired `Lemma case-4` for the critical exponent `η_l = 0` (`L1209–1231`)**. -/
theorem theorem_M_case_four_eq_zero {τ γ β C₀ : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) (hC₀ : 0 ≤ C₀) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ {N ℓ n : ℕ} {V : ℕ → ℝ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → V (2 * N) = 0 →
      (∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦ |V k|) j ≤
          C₀ * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (-1 : ℝ)) →
      |V n| ≤ C * C₀ * ∑ l ∈ Finset.Icc 1 ℓ,
        (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - 1) *
          (1 + Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) / symGradedRho τ γ N)) := by
  obtain ⟨C, hC, hmain⟩ := case_four_eq_zero_aux hτ hβ0 hβ1 hγ1 hγ2 hK
  exact ⟨C, hC, fun hN hℓ1 hℓK hn1 hn2 hV0 ↦ hmain hC₀ hN hℓ1 hℓK hn1 hn2 (by simp [hV0])⟩

private lemma case_four_neg_aux {τ γ β η₀ : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) (hη_lo : β - 1 ≤ η₀) (hη_hi : η₀ < 0)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ {C₀ : ℝ} {N ℓ n : ℕ} {v : ℕ → ℝ}, 0 ≤ C₀ → 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → v (2 * N) = 0 →
      (∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v j ≤
          C₀ * ∑ _l ∈ Finset.Icc 1 p, symGradedRho τ γ N ^ η₀ *
            (symGradedNode τ γ N j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1)) →
      v n ≤ C * C₀ * ∑ _l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ η₀ *
        (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - η₀ - 1) := by
  obtain ⟨d₀, hd0, c₀, hc0, h_single⟩ := localBarrierSingle_caputoDiff_ge hτ hβ0 hβ1 hγ1 hγ2
  have hγ0 : 0 < γ := by linarith
  let r : ℝ := (2 : ℝ) ^ (γ * (-η₀))
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two (by nlinarith)
  let C_geom := r / (r - 1)
  have hC_geom_pos : 0 < C_geom := div_pos (zero_lt_one.trans hr1) (sub_pos.mpr hr1)
  let c_unif := unifBarrierConst γ β η₀ c₀ d₀ K
  let C_small := 2 * (K : ℝ) ^ 2 * (d₀ : ℝ) ^ γ / Real.Gamma (1 + β)
  let C := max C_small ((K : ℝ) * C_geom / c_unif)
  refine ⟨C, lt_max_of_lt_left (by dsimp [C_small]; positivity),
    fun {C₀ N ℓ n v} hC₀ hN hℓ1 hℓK hn1 hn2 hv0 hv_diff ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  let s_n := t n - ((ℓ : ℝ) - 1) * τ
  have hsn_ge_ρ : ρ ≤ s_n := symGradedNode_sub_block_ge_rho hτ hγ0 hN hn1
  have hsn_pos : 0 < s_n := hρ.trans_le hsn_ge_ρ
  have hsn_le_τ : s_n ≤ τ := by
    have h1 := (ht_mono.monotone hn2).trans_eq (symGradedNode_two_mul_mul τ hN hγ0.ne' (ℓ + 1))
    push_cast at h1; dsimp [s_n]; linarith
  let S := ∑ _l ∈ Finset.Icc 1 ℓ, ρ ^ η₀ * s_n ^ (β - η₀ - 1)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  rcases lt_or_ge N d₀ with hNd | hNd
  · obtain ⟨hg_nn, hg_le⟩ := smallN_rho_eta_g_bounds hτ hγ0 (η := η₀) (by linarith) hN
      (fun r' _ ↦ min K ((r' - 1) / (2 * N))) fun r' hr' _ _ ↦ ⟨le_min hK ((Nat.le_div_iff_mul_le
        (by omega : 0 < 2 * N)).mpr (by have := (Finset.mem_Icc.mp hr').1; omega)), le_rfl⟩
    have hsm := smallN_caputo_bound hτ hβ0 hβ1 hγ1 hC₀ hK (by omega : 1 ≤ d₀) hN hNd hℓ1 hℓK
      hn1 hn2 hg_nn hg_le hv0 fun p hp j hj ↦ (hv_diff p hp j hj).trans_eq (by
        have hjm := Finset.mem_Icc.mp hj
        rw [div_two_mul_eq_block hN hjm.1 (hjm.2.trans (min_le_right _ _)),
          min_eq_right ((Finset.mem_Icc.mp hp).2.trans hℓK)])
    have h1 : s_n ≤ t n := by
      have : 0 ≤ ((ℓ : ℝ) - 1) * τ := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hℓ1)) hτ.le
      dsimp [s_n]; linarith
    have h3 : (1 : ℝ) ≤ ρ ^ η₀ * s_n ^ (-η₀) :=
      (Real.one_le_rpow ((one_le_div hρ).mpr hsn_ge_ρ) (by linarith : 0 ≤ -η₀)).trans_eq (by
        rw [Real.div_rpow hsn_pos.le hρ.le, div_eq_mul_inv, ← Real.rpow_neg hρ.le, mul_comm,
          neg_neg])
    have h4 : s_n ^ (β - 1) ≤ ρ ^ η₀ * s_n ^ (β - η₀ - 1) :=
      (le_mul_of_one_le_right (Real.rpow_nonneg hsn_pos.le _) h3).trans_eq (by
        rw [mul_comm (s_n ^ (β - 1)), mul_assoc (ρ ^ η₀), ← Real.rpow_add hsn_pos]; congr 2; ring)
    have htn_le : t n ^ (β - 1) ≤ S :=
      (Real.rpow_le_rpow_of_nonpos hsn_pos h1 (by linarith)).trans (h4.trans (Finset.single_le_sum
        (f := fun _ ↦ ρ ^ η₀ * s_n ^ (β - η₀ - 1)) (fun _ _ ↦ by positivity)
        (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩)))
    exact hsm.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hC₀) htn_le
      (Real.rpow_nonneg (symGradedNode_pos hτ hγ0 hN (by nlinarith)).le _) (by positivity))
  · have hbar := case_four_largeN_barrier hτ hβ0 hβ1 hγ1 hη_lo hη_hi.le hC₀
      (by positivity : (0 : ℝ) ≤ K) hK hd0 hNd hℓ1 hℓK hn1 hn2 hc0 h_single hv0 (v := v)
      fun p hp j hj ↦ by
        have hpm := Finset.mem_Icc.mp hp; have hjm := Finset.mem_Icc.mp hj
        have hp_term : ρ ^ η₀ * (t j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1) ≤
            ∑ l ∈ Finset.Icc 1 p, ρ ^ η₀ * (t j - ((l : ℝ) - 1) * τ) ^ (-η₀ - 1) :=
          Finset.single_le_sum (fun l hl ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
            (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_mem_ge_rho hτ hγ0 hN hl hjm.1)) _))
            (Finset.mem_Icc.mpr ⟨hpm.1, le_rfl⟩)
        have hp_sum : ∑ _l ∈ Finset.Icc 1 p, ρ ^ η₀ * (t j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1) ≤
            (K : ℝ) * (ρ ^ η₀ * (t j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
          gcongr
          · exact mul_nonneg (Real.rpow_nonneg hρ.le _)
              (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_block_ge_rho hτ hγ0 hN hjm.1)) _)
          · exact_mod_cast hpm.2.trans hℓK
        exact (hv_diff p hp j hj).trans ((mul_le_mul_of_nonneg_left
          (hp_sum.trans (mul_le_mul_of_nonneg_left hp_term (Nat.cast_nonneg _))) hC₀).trans_eq
          (by ring))
    let M := Nat.log 2 (N / d₀)
    let M_ℓ := if n - 2 * ℓ * N ≤ d₀ then 0 else Nat.log 2 (min (n - 2 * ℓ * N) N / d₀)
    have h_step : ∀ {k : ℕ} {u : ℝ}, 0 < u → ((2 : ℝ) ^ (k : ℝ)) ^ γ ≤ u / ρ →
        ∀ {v : ℝ}, 0 < v → u ≤ v →
        ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(m : ℝ) * γ * η₀) *
          localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) v ≤
          C_geom * (ρ ^ η₀ * u ^ (β - η₀ - 1)) := fun {k u} hu h2u {v} hv huv ↦ by
      have hr_pow : r ^ k = (((2 : ℝ) ^ (k : ℝ)) ^ γ) ^ (-η₀) := by
        dsimp [r]; rw [← Real.rpow_natCast ((2 : ℝ) ^ _) k, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hgeom : ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(m : ℝ) * γ * η₀) ≤
          C_geom * r ^ k := by
        rw [sum_two_rpow_neg_mul_eq, show -γ * η₀ = γ * (-η₀) by ring, div_mul_eq_mul_div,
          le_div_iff₀ (sub_pos.mpr hr1), mul_comm _ (r - 1), mul_geom_sum, pow_succ']; linarith
      have hrk : r ^ k ≤ ρ ^ η₀ * u ^ (-η₀) :=
        (hr_pow ▸ Real.rpow_le_rpow (by positivity) h2u (by linarith)).trans_eq (by
          rw [Real.div_rpow hu.le hρ.le, div_eq_mul_inv, ← Real.rpow_neg hρ.le, mul_comm, neg_neg])
      have hsm := sum_localBarrierSingle_le hτ hγ0 hN (by omega : 1 ≤ d₀) hv (β := β)
        (c := fun m ↦ (2 : ℝ) ^ (-(m : ℝ) * γ * η₀)) (fun _ ↦ Real.rpow_nonneg zero_le_two _)
        (M := k)
      calc _ ≤ (C_geom * (ρ ^ η₀ * u ^ (-η₀))) * u ^ (β - 1) :=
            hsm.trans (mul_le_mul (hgeom.trans (mul_le_mul_of_nonneg_left hrk hC_geom_pos.le))
              (Real.rpow_le_rpow_of_nonpos hu huv (by linarith)) (Real.rpow_nonneg hv.le _)
              (by positivity))
        _ = _ := by
            rw [mul_assoc C_geom, mul_assoc (ρ ^ η₀), ← Real.rpow_add hu]; congr 3; ring
    have h_cur := h_step hsn_pos (dyadic_truncated_rpow_le hτ hγ0 hN (by omega : 1 ≤ d₀) hNd hn1)
      hsn_pos le_rfl
    have h_hist : ∀ l ∈ Finset.Icc 1 (ℓ - 1), ∑ m ∈ Finset.range (M + 1),
          (2 : ℝ) ^ (-(m : ℝ) * γ * η₀) *
            localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t n - ((l : ℝ) - 1) * τ) ≤
        C_geom * (ρ ^ η₀ * s_n ^ (β - η₀ - 1)) := fun l hl ↦ by
      have h_ge_τ : τ ≤ t n - ((l : ℝ) - 1) * τ := by
        have hlℓ : l + 1 ≤ ℓ := by have := (Finset.mem_Icc.mp hl).2; omega
        have h1 := ((strictMono_symGradedNode hτ hγ0 hN).monotone
          (by nlinarith : 2 * (l + 1) * N ≤ n)).trans_eq'
            (symGradedNode_two_mul_mul τ hN hγ0.ne' (l + 1))
        push_cast at h1; dsimp [t]; linarith
      have h2M : ((2 : ℝ) ^ (M : ℝ)) ^ γ ≤ τ / ρ :=
        (Real.rpow_le_rpow (by positivity) (two_pow_log_le_self (by omega : 1 ≤ d₀) hNd)
          hγ0.le).trans ((le_div_iff₀ hρ).mpr (by linarith [symGradedRho_mul_rpow_N τ γ hN]))
      exact (h_step hτ h2M (hτ.trans_le h_ge_τ) h_ge_τ).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          hsn_pos hsn_le_τ (by linarith)) (Real.rpow_nonneg hρ.le _)) hC_geom_pos.le)
    have hB_tot :
        (∑ l ∈ Finset.Icc 1 (ℓ - 1), ∑ m ∈ Finset.range (M + 1),
            (2 : ℝ) ^ (-(m : ℝ) * γ * η₀) *
              localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) (t n - ((l : ℝ) - 1) * τ)) +
          ∑ m ∈ Finset.range (M_ℓ + 1), (2 : ℝ) ^ (-(m : ℝ) * γ * η₀) *
            localBarrierSingle (1 - β) (t (2 * N + d₀ * 2 ^ m)) s_n ≤ C_geom * S := by
      dsimp [S]
      rw [Finset.mul_sum, show Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) by
          ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      exact (add_le_add (Finset.sum_le_sum h_hist) h_cur).trans_eq (add_comm _ _)
    calc v n ≤ ((K : ℝ) * C_geom / c_unif) * C₀ * S :=
          (hbar.trans (mul_le_mul_of_nonneg_left hB_tot (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            hC₀) (unifBarrierConst_pos hβ1 hc0 (by omega) hK).le))).trans_eq (by ring)
      _ ≤ C * C₀ * S := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hC₀) hS_nn

/-- **Repaired `Lemma case-4` for `β - 1 ≤ η₀ < 0` (`L1209–1236`)**. -/
theorem theorem_M_case_four_neg {τ γ β η₀ C₀ : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) (hη_lo : β - 1 ≤ η₀) (hη_hi : η₀ < 0)
    (hC₀ : 0 ≤ C₀) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ {N ℓ n : ℕ} {V : ℕ → ℝ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → V (2 * N) = 0 →
      (∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦ |V k|) j ≤
          C₀ * ∑ _l ∈ Finset.Icc 1 p, symGradedRho τ γ N ^ η₀ *
            (symGradedNode τ γ N j - ((p : ℝ) - 1) * τ) ^ (-η₀ - 1)) →
      |V n| ≤ C * C₀ * ∑ _l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ η₀ *
        (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - η₀ - 1) := by
  obtain ⟨C, hC, hmain⟩ := case_four_neg_aux hτ hβ0 hβ1 hγ1 hγ2 hη_lo hη_hi hK
  exact ⟨C, hC, fun hN hℓ1 hℓK hn1 hn2 hV0 ↦ hmain hC₀ hN hℓ1 hℓK hn1 hn2 (by simp [hV0])⟩

/-- **Repaired `Lemma case-4` (`L1209–1236`, `V^{2N} = 0`)**: unifies `η_l = 0` and
`β - 1 ≤ η_l < 0` with `η_1 = ⋯ = η_ℓ`. -/
theorem theorem_M_case_four {τ γ β C₀ : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) (hC₀ : 0 ≤ C₀) {K : ℕ} (hK : 1 ≤ K)
    {η : ℕ → ℝ}
    (hη : (∀ l ∈ Finset.Icc 1 K, η l = 0) ∨
      ((∀ l ∈ Finset.Icc 1 K, β - 1 ≤ η l ∧ η l < 0) ∧
        (∀ l ∈ Finset.Icc 1 K, η l = η 1))) :
    ∃ C > 0, ∀ {N ℓ n : ℕ} {V : ℕ → ℝ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → V (2 * N) = 0 →
      (∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦ |V k|) j ≤
          C₀ * ∑ l ∈ Finset.Icc 1 p, symGradedRho τ γ N ^ η l *
            (symGradedNode τ γ N j - (((if η l = 0 then l else p) : ℝ) - 1) * τ) ^
              (-η l - 1)) →
      |V n| ≤ C * C₀ *
        if ∀ l ∈ Finset.Icc 1 ℓ, η l = 0 then
          ∑ l ∈ Finset.Icc 1 ℓ, (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - 1) *
            (1 + Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) / symGradedRho τ γ N))
        else
          ∑ l ∈ Finset.Icc 1 ℓ, symGradedRho τ γ N ^ η l *
            (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - η l - 1) := by
  rcases hη with h_zero | ⟨h_neg, h_const⟩
  · obtain ⟨C, hC, h_main⟩ := theorem_M_case_four_eq_zero hτ hβ0 hβ1 hγ1 hγ2 hC₀ hK
    refine ⟨C, hC, fun hN hℓ1 hℓK hn1 hn2 hV0 hV_diff ↦ ?_⟩
    rw [ite_eq_left (fun l hl ↦ h_zero l (Finset.Icc_subset_Icc_right hℓK hl))]
    refine h_main hN hℓ1 hℓK hn1 hn2 hV0 fun p hp j hj ↦ (hV_diff p hp j hj).trans_eq
      (congrArg (C₀ * ·) (Finset.sum_congr rfl fun l hl ↦ by
        have hlK := Finset.Icc_subset_Icc_right ((Finset.mem_Icc.mp hp).2.trans hℓK) hl
        rw [h_zero l hlK, ite_eq_left rfl, Real.rpow_zero, one_mul, neg_zero, zero_sub]))
  · have hm1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
    obtain ⟨C, hC, h_main⟩ := theorem_M_case_four_neg hτ hβ0 hβ1 hγ1 hγ2
      (h_neg 1 hm1).1 (h_neg 1 hm1).2 hC₀ hK
    refine ⟨C, hC, fun {N ℓ n V} hN hℓ1 hℓK hn1 hn2 hV0 hV_diff ↦ ?_⟩
    rw [ite_eq_right (fun h ↦ (h_neg 1 hm1).2.ne (h 1 (Finset.mem_Icc.mpr ⟨le_rfl, hℓ1⟩)))]
    have h_res := h_main hN hℓ1 hℓK hn1 hn2 hV0 fun p hp j hj ↦ (hV_diff p hp j hj).trans_eq
      (congrArg (C₀ * ·) (Finset.sum_congr rfl fun l hl ↦ by
        have hlK := Finset.Icc_subset_Icc_right ((Finset.mem_Icc.mp hp).2.trans hℓK) hl
        rw [ite_eq_right (h_neg l hlK).2.ne, h_const l hlK]))
    exact h_res.trans_eq (congrArg (C * C₀ * ·) (Finset.sum_congr rfl fun l hl ↦ by
      rw [h_const l (Finset.Icc_subset_Icc_right hℓK hl)]))

/-- **Unified four-regime localized stability theorem (`Theorem theorem-M`, L916–936)**. -/
theorem theorem_M {τ γ β C₀ : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) (hC₀ : 0 ≤ C₀) {K : ℕ} (hK : 1 ≤ K)
    {η : ℕ → ℝ}
    (hη : (∀ l ∈ Finset.Icc 1 K, 0 < η l) ∨ (∀ l ∈ Finset.Icc 1 K, η l = 0) ∨
      ((∀ l ∈ Finset.Icc 1 K, β - 1 ≤ η l ∧ η l < 0) ∧ (∀ l ∈ Finset.Icc 1 K, η l = η 1)) ∨
      (∀ l ∈ Finset.Icc 1 K, η l ≤ β - 1)) :
    ∃ C > 0, ∀ {N ℓ n : ℕ} {v : ℕ → ℝ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → v (2 * N) = 0 →
      (∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v j ≤
          C₀ * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^ (η l + 1)) →
      v n ≤ C * C₀ * localBarrierM τ γ β N ℓ n η := by
  have hγ0 : 0 < γ := by linarith
  let M_T : ℝ := max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * β)
  have hMT_pos : 0 < M_T := Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _
  rcases hη with h_pos | h_zero | ⟨h_neg, h_const⟩ | h_le
  · exact theorem_M_case_two_three hτ hβ0 hβ1 hγ1 hγ2 hC₀ hK h_pos
  · obtain ⟨C, hC, h_main⟩ := case_four_eq_zero_aux hτ hβ0 hβ1 hγ1 hγ2 hK
    refine ⟨M_T * C, mul_pos hMT_pos hC, fun {N ℓ n v} hN hℓ1 hℓK hn1 hn2 hv0 hv_diff ↦ ?_⟩
    have hρ := symGradedRho_pos (γ := γ) hτ hN
    have h_res := h_main (mul_nonneg (mul_nonneg hMT_pos.le hC₀) hρ.le) hN hℓ1 hℓK hn1 hn2 hv0
      fun p hp j hj ↦ by
        have hjm := Finset.mem_Icc.mp hj
        have hrhs := rhs_delay_bound hτ hγ0 hβ0 hN ((Finset.mem_Icc.mp hp).2.trans hℓK) hjm.1
          (hjm.2.trans (min_le_right _ _)) (fun l hl ↦ (h_zero l hl).ge)
        refine (hv_diff p hp j hj).trans ((mul_le_mul_of_nonneg_left hrhs hC₀).trans_eq ?_)
        simp only [Real.rpow_zero, one_mul, neg_zero, zero_sub]; ring
    rw [localBarrierM_of_eq_zero τ γ β N hℓ1 n
      (fun l hl ↦ h_zero l (Finset.Icc_subset_Icc_right hℓK hl))]
    exact h_res.trans_eq (by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  · have hm1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
    obtain ⟨C, hC, h_main⟩ := case_four_neg_aux hτ hβ0 hβ1 hγ1 hγ2
      (h_neg 1 hm1).1 (h_neg 1 hm1).2 hK
    refine ⟨M_T * C, mul_pos hMT_pos hC, fun {N ℓ n v} hN hℓ1 hℓK hn1 hn2 hv0 hv_diff ↦ ?_⟩
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
    have hρ := symGradedRho_pos (γ := γ) hτ hN
    have h_res := h_main (mul_nonneg (mul_nonneg hMT_pos.le hC₀) hρ.le) hN hℓ1 hℓK hn1 hn2 hv0
      fun p hp j hj ↦ by
        have hjm := Finset.mem_Icc.mp hj; have hpm := Finset.mem_Icc.mp hp
        have hrhs := rhs_delay_bound hτ hγ0 hβ0 hN (hpm.2.trans hℓK) hjm.1
          (hjm.2.trans (min_le_right _ _)) (fun l hl ↦ (h_const l hl).ge)
        have hsum : ∑ l ∈ Finset.Icc 1 p, ρ ^ η 1 * (t j - ((l : ℝ) - 1) * τ) ^ (-η 1 - 1) ≤
            ∑ l ∈ Finset.Icc 1 p, ρ ^ η 1 * (t j - ((p : ℝ) - 1) * τ) ^ (-η 1 - 1) :=
          Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            (hρ.trans_le (symGradedNode_sub_block_ge_rho hτ hγ0 hN hjm.1)) (by
              have hlp : (l : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hl).2
              linarith [show ((l : ℝ) - 1) * τ ≤ ((p : ℝ) - 1) * τ by nlinarith only [hlp, hτ]])
            (by linarith [(h_neg 1 hm1).1])) (Real.rpow_nonneg hρ.le _)
        refine (hv_diff p hp j hj).trans ((mul_le_mul_of_nonneg_left
          (hrhs.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) hC₀).trans_eq (by ring))
    rw [localBarrierM_of_mem_Ico τ γ β N hℓ1 n
      (fun l hl ↦ h_neg l (Finset.Icc_subset_Icc_right hℓK hl))
      (fun l hl ↦ h_const l (Finset.Icc_subset_Icc_right hℓK hl))]
    exact h_res.trans_eq (by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl ↦ by
        rw [h_const l (Finset.Icc_subset_Icc_right hℓK hl), Real.rpow_add hρ, Real.rpow_one]
        ring)
  · refine ⟨Real.Gamma (1 - β) * M_T, mul_pos (Real.Gamma_pos_of_pos (by linarith)) hMT_pos,
      fun {N ℓ n v} hN hℓ1 hℓK hn1 hn2 hv0 hv_diff ↦ ?_⟩
    have h_res := theorem_M_case_le_beta_sub_one hτ (symGradedRho_pos (γ := γ) hτ hN) hβ0 hβ1 hC₀
      hN hℓ1 hℓK hn1 hn2 (strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N))
      (fun l _ ↦ symGradedNode_two_mul_mul τ hN hγ0.ne' l)
      (fun l hl ↦ h_le l (Finset.Icc_subset_Icc_right hℓK hl)) hv0 hv_diff
    rwa [localBarrierM_of_le_beta_sub_one τ γ hβ1 N hℓ1 n
      (fun l hl ↦ h_le l (Finset.Icc_subset_Icc_right hℓK hl))]

/-- Complementary-kernel sequence `B^n` of `Lemma lem-BM` (`L1243–1247`) on `symGradedNode`. -/
@[expose] noncomputable def localKernelB (τ γ β : ℝ) (N : ℕ) (η : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ 2 * N then 0
  else
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
    Real.Gamma (2 - β) * NumericalAnalysis.l1Step t n ^ β *
      ∑ j ∈ Finset.Icc (2 * N + 1) n, NumericalAnalysis.l1CompKernelG t β (2 * N) n j *
        ∑ l ∈ Finset.Icc 1 ((j - 1) / (2 * N)), (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
          (ρ / (t j - ((l : ℝ) - 1) * τ)) ^ (η l + 1)

/-- Definitional unfolding of `localKernelB`. -/
lemma localKernelB_def (τ γ β : ℝ) (N : ℕ) (η : ℕ → ℝ) (n : ℕ) :
    localKernelB τ γ β N η n = if n ≤ 2 * N then 0 else
      let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
      Real.Gamma (2 - β) * NumericalAnalysis.l1Step t n ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) n, NumericalAnalysis.l1CompKernelG t β (2 * N) n j *
          ∑ l ∈ Finset.Icc 1 ((j - 1) / (2 * N)),
            (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
              (ρ / (t j - ((l : ℝ) - 1) * τ)) ^ (η l + 1) := rfl

/-- Initial vanishing `localKernelB τ γ β N η (2 * N) = 0`. -/
@[simp, grind =]
lemma localKernelB_two_mul (τ γ β : ℝ) (N : ℕ) (η : ℕ → ℝ) :
    localKernelB τ γ β N η (2 * N) = 0 := by rw [localKernelB_def, ite_eq_left le_rfl]

/-- Exact discrete L1 Caputo difference of `localKernelB` (repaired `Lemma lem-B` without spurious
`Γ(2 - β)`). -/
theorem localKernelB_caputoDiff {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hβ1 : β < 1)
    {N ℓ n : ℕ} (hN : 1 ≤ N) (hℓ1 : 1 ≤ ℓ) (hn1 : 2 * ℓ * N + 1 ≤ n)
    (hn2 : n ≤ 2 * (ℓ + 1) * N) (η : ℕ → ℝ) :
    NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
        (localKernelB τ γ β N η) n =
      ∑ l ∈ Finset.Icc 1 ℓ,
        (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ)) ^ (η l + 1) := by
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let g : ℕ → ℝ := fun j ↦ ∑ l ∈ Finset.Icc 1 ((j - 1) / (2 * N)),
    (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
      (ρ / (t j - ((l : ℝ) - 1) * τ)) ^ (η l + 1)
  have hdiff := l1CaputoDiff_sum_l1CompKernelG_symGraded hτ hγ hβ1 hN (by nlinarith)
    (localKernelB_two_mul τ γ β N η) (fun m hm ↦ by
      rw [localKernelB_def, ite_eq_right (not_le.mpr (Finset.mem_Icc.mp hm).1)]) (g := g)
  exact hdiff.trans (by dsimp [g]; rw [div_two_mul_eq_block hN hn1 hn2])

/-- **Complementary-kernel stability bound (`Lemma lem-BM`, L1242–1254)**. -/
theorem localKernelB_le_localBarrierM {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) {K : ℕ} (hK : 1 ≤ K) {η : ℕ → ℝ}
    (hη : (∀ l ∈ Finset.Icc 1 K, 0 < η l) ∨ (∀ l ∈ Finset.Icc 1 K, η l = 0) ∨
      ((∀ l ∈ Finset.Icc 1 K, β - 1 ≤ η l ∧ η l < 0) ∧ (∀ l ∈ Finset.Icc 1 K, η l = η 1)) ∨
      (∀ l ∈ Finset.Icc 1 K, η l ≤ β - 1)) :
    ∃ C > 0, ∀ {N ℓ n : ℕ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ K →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      localKernelB τ γ β N η n ≤ C * localBarrierM τ γ β N ℓ n η := by
  obtain ⟨C, hC, hM⟩ := theorem_M hτ hβ0 hβ1 hγ1 hγ2 zero_le_one hK hη
  refine ⟨C, hC, fun {N ℓ n} hN hℓ1 hℓK hn1 hn2 ↦ ?_⟩
  have h_res := hM hN hℓ1 hℓK hn1 hn2 (localKernelB_two_mul τ γ β N η) fun p hp j hj ↦ by
    have hjm := Finset.mem_Icc.mp hj
    rw [localKernelB_caputoDiff hτ (by linarith) hβ1 hN (Finset.mem_Icc.mp hp).1 hjm.1
      (hjm.2.trans (min_le_right _ _)), one_mul]
  simpa only [mul_one] using h_res

/-! ### 4. Source Counterexamples -/

/-- Counterexample showing the literal `Lemma lem-B` conclusion `bar∂_t^β B^n = Γ(2 - β) g^n`
(`L896`) fails (`β = 1/2`, `τ = 1`, `γ = 1`, `N = 1`, `g ≡ 1`, `n = 3`): the true identity has
coefficient `1`, not `Γ(3/2) = √π / 2 < 1`. -/
theorem not_lem_B_with_gamma_factor :
    ¬ (∀ {τ γ β : ℝ} {N n : ℕ} {B g : ℕ → ℝ}, 0 < τ → 0 < γ → 0 < β → β < 1 →
      1 ≤ N → 2 * N + 1 ≤ n → B (2 * N) = 0 →
      (∀ m ∈ Finset.Icc (2 * N + 1) n,
        B m = Real.Gamma (2 - β) * NumericalAnalysis.l1Step (symGradedNode τ γ N) m ^ β *
          ∑ j ∈ Finset.Icc (2 * N + 1) m,
            NumericalAnalysis.l1CompKernelG (symGradedNode τ γ N) β (2 * N) m j * g j) →
      NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) B n =
        Real.Gamma (2 - β) * g n) := by
  intro h; let t := symGradedNode (1 : ℝ) 1 1
  let B : ℕ → ℝ := fun m ↦ if m ≤ 2 then 0 else Real.Gamma (2 - 1 / 2) *
    NumericalAnalysis.l1Step t m ^ (1 / 2 : ℝ) *
      ∑ j ∈ Finset.Icc (2 * 1 + 1) m, NumericalAnalysis.l1CompKernelG t (1 / 2) (2 * 1) m j * 1
  have hBm : ∀ m ∈ Finset.Icc (2 * 1 + 1) 3, B m = Real.Gamma (2 - 1 / 2) *
      NumericalAnalysis.l1Step t m ^ (1 / 2 : ℝ) *
        ∑ j ∈ Finset.Icc (2 * 1 + 1) m,
          NumericalAnalysis.l1CompKernelG t (1 / 2) (2 * 1) m j * 1 :=
    fun m hm ↦ by dsimp [B]; rw [ite_eq_right (by have := (Finset.mem_Icc.mp hm).1; omega)]
  have h_true := l1CaputoDiff_sum_l1CompKernelG_symGraded (τ := 1) (γ := 1) (β := 1 / 2)
    zero_lt_one zero_lt_one (by norm_num) le_rfl (by norm_num : 2 * 1 + 1 ≤ 3) (by simp [B]) hBm
  have h_lit := h (τ := 1) (γ := 1) (β := 1 / 2) (N := 1) (n := 3) (B := B) (g := fun _ ↦ 1)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) le_rfl (by norm_num) (by simp [B]) hBm
  have hG : Real.Gamma (2 - (1 / 2 : ℝ)) = Real.sqrt Real.pi / 2 := by
    rw [show (2 - (1 / 2 : ℝ)) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hlt : Real.sqrt Real.pi / 2 < 1 := by
    have := Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at this; linarith
  linarith

/-- Counterexample showing the literal `Lemma case-4` hypothesis `V^0 = 0` (`L1210`) without
`V^{2N} = 0` fails: taking `V k = 0` at `k = 0` and constant positive elsewhere gives
`\bar∂_t^β |V^j| = 0` for `j ≥ 2N + 1` while `|V^n|` is arbitrarily large. -/
theorem not_case_four_with_V0 :
    ¬ (∃ C > 0, ∀ {N ℓ n : ℕ} {V : ℕ → ℝ}, 1 ≤ N → 1 ≤ ℓ → ℓ ≤ 1 →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      V 0 = 0 →
      (∀ j ∈ Finset.Icc (2 * ℓ * N + 1) n,
        NumericalAnalysis.l1CaputoDiff (symGradedNode 1 1 N) (1 / 2) (2 * N) (fun k ↦ |V k|) j ≤
          1 * ∑ l ∈ Finset.Icc 1 ℓ, (symGradedNode 1 1 N j - ((l : ℝ) - 1) * 1) ^ (-1 : ℝ)) →
      |V n| ≤ C * 1 * ∑ l ∈ Finset.Icc 1 ℓ,
        (symGradedNode 1 1 N n - ((l : ℝ) - 1) * 1) ^ ((1 / 2 : ℝ) - 1) *
          (1 + Real.log ((symGradedNode 1 1 N n - ((ℓ : ℝ) - 1) * 1) /
            symGradedRho 1 1 N))) := by
  rintro ⟨C, hC, h⟩; let V : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 2 * C + 1
  have hV_diff : ∀ j ∈ Finset.Icc (2 * 1 * 1 + 1) 3,
      NumericalAnalysis.l1CaputoDiff (symGradedNode 1 1 1) (1 / 2) (2 * 1) (fun k ↦ |V k|) j ≤
        1 * ∑ l ∈ Finset.Icc (1 : ℕ) 1,
          (symGradedNode 1 1 1 j - ((l : ℝ) - 1) * 1) ^ (-1 : ℝ) := fun j hj ↦ by
    have h0 : NumericalAnalysis.l1CaputoDiff (symGradedNode 1 1 1) (1 / 2) (2 * 1)
        (fun k ↦ |V k|) j = 0 := by
      rw [NumericalAnalysis.l1CaputoDiff_def]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_Icc.mp hk).1
        simp [V, show k ≠ 0 by omega, show k - 1 ≠ 0 by omega]
    rw [h0, one_mul, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, sub_self, zero_mul,
      sub_zero]
    exact Real.rpow_nonneg (symGradedNode_pos zero_lt_one zero_lt_one le_rfl
      (by have := (Finset.mem_Icc.mp hj).1; omega)).le _
  have hres := h (N := 1) (ℓ := 1) (n := 3) (V := V) le_rfl le_rfl le_rfl (by norm_num)
    (by norm_num) (by simp [V]) hV_diff
  have ht3 : symGradedNode 1 1 1 3 = 1 / 2 := by
    have := symGradedNode_one_block_eq (1 : ℝ) (γ := 1) one_ne_zero le_rfl (k := 1) le_rfl le_rfl
    simpa [symGradedRho_def] using this
  have hρ : symGradedRho 1 1 1 = 1 / 2 := by simp [symGradedRho_def]
  have h2pow : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (1 / 2 : ℝ) < 1)
  have hrhs : (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) - 1) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
      one_div, Real.inv_rpow (by norm_num), inv_inv]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, sub_self, sub_zero,
    mul_one, ht3, hρ, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, add_zero] at hres
  have hV3 : |V 3| = 2 * C + 1 := by simp [V, abs_of_pos (by linarith : 0 < 2 * C + 1)]
  rw [hV3, hrhs] at hres; nlinarith

end Papers.arxiv_2609_33406
