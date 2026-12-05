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

public import Papers.arxiv_2609_33406.LocalErrorBounds

import Papers.arxiv_2609_33406.TruncationError

/-!
# Main 1D SYM L1 Local Error Theorem (`Theorem thm-error`) and `Corollary Local error`

Formalizes `Theorem thm-error` (`symL1_1D_local_error`, repaired Case 4) and `Corollary Local
error` (`symL1_1D_local_error_away_from_singularity` and `_max`) from Section 4.2 of Dakang Cen,
Caixia Ou, Seakweng Vong, and Zhibo Wang, *Some new numerical schemes for delay sub-diffusion
equations via the idea of symmetry*, `arXiv:2609.33406v1`.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Local Error Theorem and Away-from-Singularity Corollary (`L1302–1446`) -/

section MainTheorems

/-- Square-root energy form of **Theorem `thm-error` (`L1302–1317`, repaired Case 4)** for any 1D
SYM L1 error system with mesh-independent constant `C > 0`. -/
theorem symL1_1D_local_error_sqrt {L₁ τ γ α β C_u C_v C_s : ℝ} {K : ℕ}
    (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hβα : β ≤ α) (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hCs : 0 ≤ C_s) :
    ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      ((m : ℝ) + 1) * h₁ ≤ L₁ → 1 ≤ N →
      ∀ {R_u R_v R_s eU eV : ℕ → DiscreteL2Space (Fin m) h₁},
        IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s eU eV →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_u * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * α + 1) ((2 - β) / γ)) →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖R_v j‖ ≤ C_v * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * β + 1) ((2 - β) / γ)) →
        (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * h₁ ^ 2) →
        ∀ ℓ ∈ Finset.Icc 1 K, ∀ n ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
          Real.sqrt (‖eV n‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU n)‖ ^ 2) ≤
            C * (symGradedNode τ γ N n ^ β * h₁ ^ 2 + localErrorMRepaired τ γ β N ℓ n) := by
  have hβ1 : β < 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  obtain ⟨⟨C_inh, hC_inh, hInh⟩, ⟨C_del, hC_del, hDel⟩⟩ :=
    localError_inhomog_and_delay hτ hβ0 hβ_half hγ hK
  let C_rvu : ℝ := C_v + C_u * max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * α)
  let M_K : ℝ := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
  have hclaim : ∀ r : ℕ, r ≤ K → ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      ((m : ℝ) + 1) * h₁ ≤ L₁ → 1 ≤ N →
      ∀ {R_u R_v R_s eU eV : ℕ → DiscreteL2Space (Fin m) h₁},
        IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s eU eV →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_u * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * α + 1) ((2 - β) / γ)) →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖R_v j‖ ≤ C_v * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * β + 1) ((2 - β) / γ)) →
        (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * h₁ ^ 2) →
        ∀ ℓ ∈ Finset.Icc 1 r, ∀ n ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
          Real.sqrt (‖eV n‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU n)‖ ^ 2) ≤
            C * (symGradedNode τ γ N n ^ β * h₁ ^ 2 + localErrorMRepaired τ γ β N ℓ n) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨1, zero_lt_one, fun {m N h₁ _} _ _ {R_u R_v R_s eU eV} _ _ _ _ ℓ hℓ ↦ by
        have hℓm := Finset.mem_Icc.mp hℓ; omega⟩
    | succ r ih =>
      intro hrK
      obtain ⟨C_prev, hCp, hih⟩ := ih (Nat.le_of_succ_le hrK)
      let A₁ : ℝ := C_s / Real.Gamma (1 + β) + (L₁ / 2) * M_K * C_prev
      let A₂ : ℝ := C_rvu * C_inh + (L₁ / 2) * C_prev * C_del
      let C_next : ℝ := max C_prev (max A₁ A₂)
      refine ⟨C_next, lt_of_lt_of_le hCp (le_max_left _ _),
        fun {m N h₁ _} hmh hN {R_u R_v R_s eU eV} herr hRu hRv hRs ℓ hℓ n hn ↦ ?_⟩
      have hℓm := Finset.mem_Icc.mp hℓ; have hnm := Finset.mem_Icc.mp hn
      have htn_nn : 0 ≤ symGradedNode τ γ N n :=
        (symGradedNode_two_mul τ hN hγ0.ne').symm.trans_le
          ((strictMono_symGradedNode hτ hγ0 hN).monotone (by nlinarith [hℓm.1, hnm.1]))
      have hrhs_nn : 0 ≤ symGradedNode τ γ N n ^ β * h₁ ^ 2 +
          localErrorMRepaired τ γ β N ℓ n :=
        add_nonneg (mul_nonneg (Real.rpow_nonneg htn_nn _) (sq_nonneg _))
          (localErrorMRepaired_nonneg hτ hγ0 hN hℓm.1 hnm.1)
      rcases lt_or_eq_of_le hℓm.2 with hℓ_lt | rfl
      · exact (hih hmh hN herr hRu hRv hRs ℓ (Finset.mem_Icc.mpr ⟨hℓm.1, Nat.lt_succ_iff.mp hℓ_lt⟩)
          n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)
      · have hℓK : r + 1 ≤ K := hrK
        have hbase := localError_base_step hτ hγ hα0 hβ0 hβ1 hβα hN hCu hCs herr
          hRu hRv hRs (by nlinarith [hℓm.1, hnm.1] : 2 * N + 1 ≤ n)
          (hnm.2.trans (by nlinarith [hrK]))
        have hInh_bd := hInh hN hℓm.1 hℓK hnm.1 hnm.2
        have hsplit := localError_delay_split hL₁ hmh hτ hγ0 hβ0 hβ1 hN hℓm.1 hℓK hnm.1 hnm.2
          hCp.le herr.u_hist (fun p hp k hk ↦
            hih hmh hN herr hRu hRv hRs p (by simpa using hp) k hk)
        have hDel_bd := hDel hN hℓm.1 hℓK hnm.1 hnm.2
        have hC_rvu_nn : 0 ≤ C_rvu := by
          dsimp [C_rvu]; exact add_nonneg hCv (mul_nonneg hCu (Real.rpow_nonneg (by positivity) _))
        dsimp only at hbase hsplit hDel_bd
        have h1 : (C_s / Real.Gamma (1 + β)) * (symGradedNode τ γ N n ^ β * h₁ ^ 2) +
            C_rvu * localKernelB τ γ β N
              (fun l ↦ min ((l : ℝ) * β + 1) ((2 - β) / γ) - 1) n +
            Real.Gamma (2 - β) * l1Step (symGradedNode τ γ N) n ^ β *
              ∑ j ∈ Finset.Icc (2 * N + 1) n,
                l1CompKernelG (symGradedNode τ γ N) β (2 * N) n j * ‖eU (j - 2 * N)‖ ≤
            A₁ * (symGradedNode τ γ N n ^ β * h₁ ^ 2) +
              A₂ * localErrorMRepaired τ γ β N (r + 1) n := by
          have h_m := mul_le_mul_of_nonneg_left hInh_bd hC_rvu_nn
          have h_d := mul_le_mul_of_nonneg_left hDel_bd (by positivity : 0 ≤ (L₁ / 2) * C_prev)
          dsimp [A₁, A₂, M_K]; linarith [hsplit.1]
        have h2 : A₁ * (symGradedNode τ γ N n ^ β * h₁ ^ 2) +
              A₂ * localErrorMRepaired τ γ β N (r + 1) n ≤
            C_next * (symGradedNode τ γ N n ^ β * h₁ ^ 2 +
              localErrorMRepaired τ γ β N (r + 1) n) := by
          have hA1 : A₁ ≤ C_next := (le_max_left _ _).trans (le_max_right _ _)
          have hA2 : A₂ ≤ C_next := (le_max_right _ _).trans (le_max_right _ _)
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_right hA1 (mul_nonneg (Real.rpow_nonneg htn_nn _) (sq_nonneg _)))
            (mul_le_mul_of_nonneg_right hA2 (localErrorMRepaired_nonneg hτ hγ0 hN hℓm.1 hnm.1))
        exact hbase.trans (h1.trans h2)
  exact hclaim K le_rfl

/-- **Local error estimate for the 1D SYM L1 scheme (`Theorem thm-error`, L1302–1317, repaired
Case 4)**: for any `1 ≤ γ` and `0 < β < 1/2`, yields a mesh-independent `C > 0` such that
`‖eV n‖ + ‖∇_h (eU n)‖ ≤ C * (t_n ^ β * h₁ ^ 2 + localErrorMRepaired τ γ β N ℓ n)`. -/
theorem symL1_1D_local_error {L₁ τ γ α β C_u C_v C_s : ℝ} {K : ℕ}
    (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hβα : β ≤ α) (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hCs : 0 ≤ C_s) :
    ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      ((m : ℝ) + 1) * h₁ ≤ L₁ → 1 ≤ N →
      ∀ {R_u R_v R_s eU eV : ℕ → DiscreteL2Space (Fin m) h₁},
        IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s eU eV →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_u * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * α + 1) ((2 - β) / γ)) →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖R_v j‖ ≤ C_v * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * β + 1) ((2 - β) / γ)) →
        (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * h₁ ^ 2) →
        ∀ ℓ ∈ Finset.Icc 1 K, ∀ n ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
          ‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖ ≤
            C * (symGradedNode τ γ N n ^ β * h₁ ^ 2 + localErrorMRepaired τ γ β N ℓ n) := by
  obtain ⟨C₀, hC₀, hsq⟩ := symL1_1D_local_error_sqrt hL₁ hτ hγ hα0 hβ0 hβ_half hβα hK hCu hCv hCs
  refine ⟨Real.sqrt 2 * C₀, mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC₀,
    fun {m N h₁ _} hmh hN {R_u R_v R_s eU eV} herr hRu hRv hRs ℓ hℓ n hn ↦ ?_⟩
  have h_sum_le : ‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖ ≤
      Real.sqrt 2 * Real.sqrt (‖eV n‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU n)‖ ^ 2) := by
    have h1 : (‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖) ^ 2 ≤
        2 * (‖eV n‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU n)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖eV n‖ - ‖discreteGrad1DCLM m h₁ (eU n)‖)]
    calc ‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖
        = Real.sqrt ((‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * (‖eV n‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU n)‖ ^ 2)) :=
          Real.sqrt_le_sqrt h1
      _ = _ := Real.sqrt_mul zero_le_two _
  exact h_sum_le.trans ((mul_le_mul_of_nonneg_left
    (hsq hmh hN herr hRu hRv hRs ℓ hℓ n hn) (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- Piecewise temporal local-error rate away from block-corner singularities
(`Corollary Local error`, L1434–1439). -/
noncomputable def localErrorAwayRate (γ β : ℝ) (N : ℕ) : ℝ :=
  if γ < 2 - β then (N : ℝ) ^ (-γ)
  else if γ ≤ (2 - β) / β then (N : ℝ) ^ (-(2 - β)) * Real.log (2 * (N : ℝ))
  else (N : ℝ) ^ (-(2 - β))

/-- Definitional unfolding of `localErrorAwayRate`. -/
theorem localErrorAwayRate_def (γ β : ℝ) (N : ℕ) :
    localErrorAwayRate γ β N =
      if γ < 2 - β then (N : ℝ) ^ (-γ)
      else if γ ≤ (2 - β) / β then (N : ℝ) ^ (-(2 - β)) * Real.log (2 * (N : ℝ))
      else (N : ℝ) ^ (-(2 - β)) := by rfl

private lemma localErrorMRepaired_le_away_rate {τ γ β t_star : ℝ} {K ℓ : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ_half : β < 1 / 2) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K)
    (ht_star : ((ℓ : ℝ) - 1) * τ < t_star) :
    ∃ C > 0, ∀ {N n : ℕ}, 1 ≤ N → 2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      t_star ≤ symGradedNode τ γ N n →
      localErrorMRepaired τ γ β N ℓ n ≤ C * localErrorAwayRate γ β N := by
  have hβ1 : β < 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  let δ := t_star - ((ℓ : ℝ) - 1) * τ
  have hδ : 0 < δ := sub_pos.mpr ht_star
  rcases lt_trichotomy γ (2 - β) with h1 | rfl | h1
  · refine ⟨δ ^ (β - 1), Real.rpow_pos_of_pos hδ _, fun {N n} hN _ _ htn ↦ ?_⟩
    rw [localErrorMRepaired_of_lt τ γ β N ℓ n h1, localErrorAwayRate_def, ite_eq_left h1]
    have hs : δ ≤ symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ := by dsimp [δ]; linarith
    have hpow := Real.rpow_le_rpow_of_nonpos hδ hs (by linarith : β - 1 ≤ 0)
    exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
      (mul_comm _ _)
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hle_div : (2 - β : ℝ) ≤ (2 - β) / β := (le_div_iff₀ hβ0).mpr (by nlinarith)
    refine ⟨δ ^ (β - 1) * ((Real.log 2)⁻¹ + 2), by positivity,
      fun {N n} hN hn1 hn2 htn ↦ ?_⟩
    rw [localErrorMRepaired_of_eq τ (2 - β) β N ℓ n rfl, localErrorAwayRate_def,
      ite_eq_right (lt_irrefl _), ite_eq_left hle_div]
    let s := symGradedNode τ (2 - β) N n - ((ℓ : ℝ) - 1) * τ
    let ρ := symGradedRho τ (2 - β) N
    have hρ := symGradedRho_pos (γ := 2 - β) hτ hN
    have hs_ge : δ ≤ s := by dsimp [δ, s]; linarith
    have hs_le : s ≤ τ := node_sub_block_le_tau hτ hγ hN hn2
    have hs_pow : s ^ (β - 1) ≤ δ ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hδ hs_ge (by linarith : β - 1 ≤ 0)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hrat_le : s / ρ ≤ (2 * (N : ℝ)) ^ (2 : ℕ) := by
      have hτ_ρ : τ / ρ = 2 * (N : ℝ) ^ (2 - β) := by
        dsimp [ρ]; rw [symGradedRho_def, Real.rpow_neg hN_pos.le]
        field_simp [(Real.rpow_pos_of_pos hN_pos (2 - β)).ne']
      have hN_pow : (N : ℝ) ^ (2 - β) ≤ (N : ℝ) ^ (2 : ℕ) :=
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 2 - β ≤ 2)).trans_eq
          (Real.rpow_natCast _ 2)
      calc s / ρ ≤ τ / ρ := div_le_div_of_nonneg_right hs_le hρ.le
        _ = 2 * (N : ℝ) ^ (2 - β) := hτ_ρ
        _ ≤ 2 * (N : ℝ) ^ (2 : ℕ) := by gcongr
        _ ≤ (2 * (N : ℝ)) ^ (2 : ℕ) := by nlinarith [sq_nonneg (N : ℝ)]
    have hlog_bd : 1 + Real.log (s / ρ) ≤ ((Real.log 2)⁻¹ + 2) * Real.log (2 * (N : ℝ)) := by
      have hlog_s : Real.log (s / ρ) ≤ 2 * Real.log (2 * (N : ℝ)) := by
        simpa [Real.log_pow, Nat.cast_ofNat] using
          Real.log_le_log (div_pos (hδ.trans_le hs_ge) hρ) hrat_le
      have h1_log : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * (N : ℝ)) := by
        rw [← one_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2, one_mul]
        exact Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ 2 * N))
      linarith
    have hlog_nn : 0 ≤ 1 + Real.log (s / ρ) :=
      add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hρ).mpr
        (symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩) hn1)))
    have hmul := mul_le_mul hs_pow hlog_bd hlog_nn (Real.rpow_nonneg hδ.le _)
    have hbd := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hN_pos.le (β - 2))
    dsimp [s, ρ] at hbd
    rw [← mul_assoc] at hbd
    refine hbd.trans_eq ?_
    rw [show -(2 - β) = β - 2 by ring]; ring
  · rcases le_or_gt γ ((2 - β) / β) with h2 | h2
    · have hexp_nonpos : β - (2 - β) / γ ≤ 0 := by
        have := (le_div_iff₀ hγ0).mpr (mul_comm β γ ▸ (le_div_iff₀ hβ0).mp h2)
        linarith
      refine ⟨δ ^ (β - (2 - β) / γ), Real.rpow_pos_of_pos hδ _, fun {N n} hN _ _ htn ↦ ?_⟩
      rw [localErrorMRepaired_of_Ioc τ γ β N ℓ n h1 h2, localErrorAwayRate_def,
        ite_eq_right (not_lt.mpr h1.le), ite_eq_left h2]
      have hs : δ ≤ symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ := by dsimp [δ]; linarith
      have hpow := Real.rpow_le_rpow_of_nonpos hδ hs hexp_nonpos
      have hlog2N : 0 ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Nat.cast_nonneg N) (β - 2))) hlog2N
      refine hmul.trans_eq ?_
      rw [show -(2 - β) = β - 2 by ring]; ring
    · have hexp_pos : 0 < β - (2 - β) / γ := sub_pos.mpr ((div_lt_iff₀ hγ0).mpr (by
        have := (div_lt_iff₀ hβ0).mp h2; linarith))
      have hK_pos : (0 : ℝ) < K := by exact_mod_cast (hℓ1.trans hℓK)
      refine ⟨(K : ℝ) * ((K : ℝ) * τ) ^ (β - (2 - β) / γ), by positivity,
        fun {N n} hN hn1 hn2 _ ↦ ?_⟩
      rw [localErrorMRepaired_of_gt τ γ β N ℓ n h1 h2, localErrorAwayRate_def,
        ite_eq_right (not_lt.mpr h1.le), ite_eq_right (not_le.mpr h2)]
      have htn_K : symGradedNode τ γ N n ≤ (K : ℝ) * τ := by
        have htK := symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1)
        push_cast at htK
        have hnK : n ≤ 2 * (K + 1) * N := hn2.trans (by nlinarith [hℓK])
        have := (strictMono_symGradedNode hτ hγ0 hN).monotone hnK
        linarith
      have hsum_le : ∑ l ∈ Finset.Icc 1 ℓ, (N : ℝ) ^ (β - 2) *
            (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) ≤
          (K : ℝ) * ((N : ℝ) ^ (β - 2) * ((K : ℝ) * τ) ^ (β - (2 - β) / γ)) := by
        calc ∑ l ∈ Finset.Icc 1 ℓ, (N : ℝ) ^ (β - 2) *
              (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - (2 - β) / γ)
            ≤ ∑ _l ∈ Finset.Icc 1 ℓ, (N : ℝ) ^ (β - 2) * ((K : ℝ) * τ) ^ (β - (2 - β) / γ) :=
              Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
                (by have := (symGradedRho_pos (γ := γ) hτ hN).le.trans
                      (symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN hl hn1)
                    linarith)
                (by have : 0 ≤ ((l : ℝ) - 1) * τ :=
                      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
                        hτ.le
                    linarith)
                hexp_pos.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = (ℓ : ℝ) * ((N : ℝ) ^ (β - 2) * ((K : ℝ) * τ) ^ (β - (2 - β) / γ)) := by
              rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
          _ ≤ (K : ℝ) * ((N : ℝ) ^ (β - 2) * ((K : ℝ) * τ) ^ (β - (2 - β) / γ)) := by
              gcongr
      refine hsum_le.trans_eq ?_
      rw [show -(2 - β) = β - 2 by ring]; ring

/-- Pointwise local error away from block-corner singularities (`Corollary Local error`,
L1431–1446) on `t_* ≤ t_n ≤ ℓ * τ` for `((ℓ : ℝ) - 1) * τ < t_*`. -/
theorem symL1_1D_local_error_away_from_singularity {L₁ τ γ α β C_u C_v C_s t_star : ℝ}
    {K ℓ : ℕ} (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hβα : β ≤ α) (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hCs : 0 ≤ C_s) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) (ht_star : ((ℓ : ℝ) - 1) * τ < t_star) :
    ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      ((m : ℝ) + 1) * h₁ ≤ L₁ → 1 ≤ N →
      ∀ {R_u R_v R_s eU eV : ℕ → DiscreteL2Space (Fin m) h₁},
        IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s eU eV →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_u * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * α + 1) ((2 - β) / γ)) →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖R_v j‖ ≤ C_v * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * β + 1) ((2 - β) / γ)) →
        (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * h₁ ^ 2) →
        ∀ n ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
          t_star ≤ symGradedNode τ γ N n →
          ‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖ ≤
            C * (h₁ ^ 2 + localErrorAwayRate γ β N) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_thm, hC_thm, hthm⟩ :=
    symL1_1D_local_error hL₁ hτ hγ hα0 hβ0 hβ_half hβα hK hCu hCv hCs
  obtain ⟨C_away, hC_away, haway⟩ :=
    localErrorMRepaired_le_away_rate hτ hγ hβ0 hβ_half hℓ1 hℓK ht_star
  refine ⟨C_thm * max (((K : ℝ) * τ) ^ β) C_away, by positivity,
    fun {m N h₁ _} hmh hN {R_u R_v R_s eU eV} herr hRu hRv hRs n hn htn ↦ ?_⟩
  have hnm := Finset.mem_Icc.mp hn
  have hloc := hthm hmh hN herr hRu hRv hRs ℓ (Finset.mem_Icc.mpr ⟨hℓ1, hℓK⟩) n hn
  have hM := haway hN hnm.1 hnm.2 htn
  have htn_pow : symGradedNode τ γ N n ^ β ≤ ((K : ℝ) * τ) ^ β := by
    have h0 : 0 ≤ symGradedNode τ γ N n :=
      (symGradedNode_two_mul τ hN hγ0.ne').symm.trans_le
        ((strictMono_symGradedNode hτ hγ0 hN).monotone (by nlinarith [hℓ1, hnm.1]))
    have htK := symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1)
    push_cast at htK
    have hnK : n ≤ 2 * (K + 1) * N := hnm.2.trans (by nlinarith [hℓK])
    have hle := (strictMono_symGradedNode hτ hγ0 hN).monotone hnK
    exact Real.rpow_le_rpow h0 (by linarith) hβ0.le
  calc ‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖
      ≤ C_thm * (symGradedNode τ γ N n ^ β * h₁ ^ 2 + localErrorMRepaired τ γ β N ℓ n) := hloc
    _ ≤ C_thm * (max (((K : ℝ) * τ) ^ β) C_away * h₁ ^ 2 +
          max (((K : ℝ) * τ) ^ β) C_away * localErrorAwayRate γ β N) := by
        have h1 : symGradedNode τ γ N n ^ β * h₁ ^ 2 ≤
            max (((K : ℝ) * τ) ^ β) C_away * h₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (htn_pow.trans (le_max_left _ _)) (sq_nonneg _)
        have h2 : localErrorMRepaired τ γ β N ℓ n ≤
            max (((K : ℝ) * τ) ^ β) C_away * localErrorAwayRate γ β N :=
          hM.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
            rw [localErrorAwayRate_def]; split_ifs
            · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
            · refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.log_nonneg ?_)
              exact_mod_cast (by omega : 1 ≤ 2 * N)
            · exact Real.rpow_nonneg (Nat.cast_nonneg _) _))
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_thm.le
    _ = _ := by ring

/-- Maximum-norm-in-time formulation of **`Corollary Local error`** (`L1434–1439`):
`max_{t_* ≤ t_n ≤ ℓτ} ‖eV n‖ + max_{t_* ≤ t_n ≤ ℓτ} ‖∇_h eU n‖ ≤ C * (h₁^2 + rate)`. -/
theorem symL1_1D_local_error_away_from_singularity_max {L₁ τ γ α β C_u C_v C_s t_star : ℝ}
    {K ℓ : ℕ} (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hβα : β ≤ α) (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hCs : 0 ≤ C_s) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) (ht_star_lo : ((ℓ : ℝ) - 1) * τ < t_star)
    (ht_star_hi : t_star ≤ (ℓ : ℝ) * τ) :
    ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      ((m : ℝ) + 1) * h₁ ≤ L₁ → 1 ≤ N →
      ∀ {R_u R_v R_s eU eV : ℕ → DiscreteL2Space (Fin m) h₁},
        IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s eU eV →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_u * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * α + 1) ((2 - β) / γ)) →
        (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
          ‖R_v j‖ ≤ C_v * ∑ l ∈ Finset.Icc 1 p,
            (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
              (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
                min ((l : ℝ) * β + 1) ((2 - β) / γ)) →
        (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * h₁ ^ 2) →
        let S := (Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N)).filter
          (fun n ↦ t_star ≤ symGradedNode τ γ N n)
        S.Nonempty ∧ ∀ (hS : S.Nonempty),
          S.sup' hS (fun n ↦ ‖eV n‖) +
            S.sup' hS (fun n ↦ ‖discreteGrad1DCLM m h₁ (eU n)‖) ≤
            C * (h₁ ^ 2 + localErrorAwayRate γ β N) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C₀, hC₀, hpt⟩ := symL1_1D_local_error_away_from_singularity hL₁ hτ hγ hα0 hβ0 hβ_half
    hβα hK hCu hCv hCs hℓ1 hℓK ht_star_lo
  refine ⟨2 * C₀, mul_pos two_pos hC₀,
    fun {m N h₁ _} hmh hN {R_u R_v R_s eU eV} herr hRu hRv hRs ↦ ?_⟩
  intro S
  have h_end_mem : 2 * (ℓ + 1) * N ∈ S := by
    dsimp [S]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, le_rfl⟩, ?_⟩
    have ht_end := symGradedNode_two_mul_mul τ hN hγ0.ne' (ℓ + 1)
    push_cast at ht_end; linarith
  refine ⟨⟨2 * (ℓ + 1) * N, h_end_mem⟩, fun hS ↦ ?_⟩
  have hsup_v : S.sup' hS (fun n ↦ ‖eV n‖) ≤ C₀ * (h₁ ^ 2 + localErrorAwayRate γ β N) := by
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    dsimp [S] at hn; rw [Finset.mem_filter] at hn
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (hpt hmh hN herr hRu hRv hRs n hn.1 hn.2)
  have hsup_u : S.sup' hS (fun n ↦ ‖discreteGrad1DCLM m h₁ (eU n)‖) ≤
      C₀ * (h₁ ^ 2 + localErrorAwayRate γ β N) := by
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    dsimp [S] at hn; rw [Finset.mem_filter] at hn
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      (hpt hmh hN herr hRu hRv hRs n hn.1 hn.2)
  linarith

end MainTheorems

end Papers.arxiv_2609_33406

