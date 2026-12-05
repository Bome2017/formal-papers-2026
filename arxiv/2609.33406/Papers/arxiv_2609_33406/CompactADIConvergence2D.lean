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

public import Papers.arxiv_2609_33406.CompactADIScheme2D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unconditional Convergence and Benchmark (`Example ex2`) for the 2D Compact ADI Scheme

Formalizes unconditional fourth-order convergence of the 2D compact weighted SYM L1-ADI scheme
(`compactSymL1ConvConst2D`, `compactSymL1ADI_2D_unconditional_convergence`, Remark L871–873), the 2D
benchmark (`example2DHistory`, `example2DSource`, `example2D_data`, `Example ex2`, L1616–1620), and
the non-degenerate concrete witness (`compactSymL1ADI_2D_concrete_witness`) from
`arXiv:2609.33406v1` under standard Lean axioms.

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 3.4 Remark, L871–873; Section 5,
  `Example ex2`, L1616–1620).
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Unconditional Convergence of the 2D Compact SYM L1-ADI Scheme -/

section CompactUnconditionalConvergence2D

private lemma l1_gronwall_coupled_sq_zero {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Ici n₀)) (hn : n₀ < n) (u v g : ℕ → ℝ)
    (hu0 : u n₀ = 0) (hv0 : v n₀ = 0) (hg_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ g j)
    (hineq : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j ≤ (u j + v j) * g j) :
    u n + v n ≤ 2 * (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
      fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * g j := by
  let w : ℕ → ℝ := fun k ↦ u k + v k
  let F : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * g j
  let S : ℝ := (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ F
  obtain ⟨m, hm_mem, hm_max⟩ :=
    (Finset.Icc n₀ n).exists_max_image w ⟨n, Finset.mem_Icc.mpr ⟨hn.le, le_rfl⟩⟩
  have hwn_le := hm_max n (Finset.mem_Icc.mpr ⟨hn.le, le_rfl⟩)
  rcases le_or_gt (w m) 0 with hwm0 | hwm_pos
  · have hS_nn : 0 ≤ S := (Finset.sum_nonneg fun j hj ↦
      mul_nonneg (l1CompKernelP_nonneg hβ0 hβ1 ht) (hg_nn j hj)).trans
      (Finset.le_sup' F (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
    dsimp only [w] at hwn_le; linarith
  · have hm_gt : n₀ < m := by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm_mem).1 with rfl | hgt
      · dsimp only [w] at hwm_pos; linarith [hu0, hv0]
      · exact hgt
    have hker := sum_l1CompKernelP_mul_l1CaputoDiff hβ1 ht hm_gt.le (fun k ↦ u k ^ 2 + v k ^ 2)
    rw [show u n₀ ^ 2 + v n₀ ^ 2 = 0 by simp [hu0, hv0], sub_zero] at hker
    have hsum_le : u m ^ 2 + v m ^ 2 ≤ w m * F m := by
      rw [← hker, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_in : j ∈ Finset.Icc (n₀ + 1) n := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hm_mem).2⟩
      have hwj := hm_max j (Finset.mem_Icc.mpr
        ⟨Nat.le_of_succ_le (Finset.mem_Icc.mp hj_in).1, (Finset.mem_Icc.mp hj_in).2⟩)
      have hP_nn := l1CompKernelP_nonneg hβ0 hβ1 ht (n := m) (j := j)
      calc l1CompKernelP t β n₀ m j * l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j
          ≤ l1CompKernelP t β n₀ m j * (w j * g j) :=
            mul_le_mul_of_nonneg_left (hineq j hj_in) hP_nn
        _ ≤ l1CompKernelP t β n₀ m j * (w m * g j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwj (hg_nn j hj_in)) hP_nn
        _ = w m * (l1CompKernelP t β n₀ m j * g j) := by ring
    have hFm_le : F m ≤ S :=
      Finset.le_sup' F (Finset.mem_Icc.mpr ⟨hm_gt, (Finset.mem_Icc.mp hm_mem).2⟩)
    have hsq_lb : (1 / 2 : ℝ) * w m ^ 2 ≤ u m ^ 2 + v m ^ 2 := by
      dsimp only [w]; nlinarith [sq_nonneg (u m - v m)]
    have hwm_le : w m ≤ 2 * S := by nlinarith [mul_le_mul_of_nonneg_left hFm_le hwm_pos.le]
    dsimp only [w] at hwn_le; linarith

private lemma affine_iterate_nonneg {A₀ q : ℝ} (hA₀ : 0 ≤ A₀) (hq : 0 ≤ q) (ℓ : ℕ) :
    0 ≤ (fun x ↦ A₀ + q * x)^[ℓ] 0 := by
  induction ℓ with | zero => simp | succ ℓ _ => rw [Function.iterate_succ_apply']; positivity

private lemma sum_l1CompKernelP_symGraded_le {τ γ β : ℝ} {K N k : ℕ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hN : 1 ≤ N)
    (hk : k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j ≤
      ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β) := by
  have hk_mem := Finset.mem_Icc.mp hk
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have hsum := sum_l1CompKernelP_le hβ0 hβ1 ht (by omega : 2 * N ≤ k)
  have htK : symGradedNode τ γ N (2 * (K + 1) * N) = (K : ℝ) * τ := by
    simpa using symGradedNode_two_mul_mul τ hN hγ.ne' (K + 1)
  have htk_nn : 0 ≤ symGradedNode τ γ N k - symGradedNode τ γ N (2 * N) :=
    sub_nonneg.mpr (ht.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega))
  have htk_le : symGradedNode τ γ N k - symGradedNode τ γ N (2 * N) ≤ (K : ℝ) * τ := by
    rw [symGradedNode_two_mul τ hN hγ.ne', sub_zero, ← htK]
    exact ht.monotoneOn (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) hk_mem.2
  exact hsum.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow htk_nn htk_le hβ0.le)
    (Real.Gamma_pos_of_pos (by linarith)).le)

private lemma sum_l1CompKernelP_mul_le {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ k : ℕ} (ht : StrictMonoOn t (Ici n₀)) {M_P A : ℝ}
    (hP : ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j ≤ M_P)
    (f0 : ℕ → ℝ) (hf : ∀ j ∈ Finset.Icc (n₀ + 1) k, f0 j ≤ A) (hA : 0 ≤ A) :
    ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * f0 j ≤ M_P * A :=
  (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hf j hj)
    (l1CompKernelP_nonneg hβ0 hβ1 ht)).trans
    (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hP hA)

/-- Explicit mesh-independent convergence constant for the 2D compact SYM L1-ADI scheme. -/
noncomputable def compactSymL1ConvConst2D (τ γ α : ℝ) (K : ℕ)
    (L₁ L₂ C_u C_v C_s C_mix : ℝ) : ℝ :=
  let β := α / 2; let M_P := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
  let C_μ := (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3
  (fun x ↦ 4 * max (C_v + C_u + M_P * C_μ * C_mix) (M_P * C_s) +
    (2 * min L₁ L₂ * M_P) * x)^[K] 0

theorem compactSymL1ConvConst2D_def (τ γ α : ℝ) (K : ℕ) (L₁ L₂ C_u C_v C_s C_mix : ℝ) :
    compactSymL1ConvConst2D τ γ α K L₁ L₂ C_u C_v C_s C_mix =
      let β := α / 2; let M_P := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
      let C_μ := (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3
      (fun x ↦ 4 * max (C_v + C_u + M_P * C_μ * C_mix) (M_P * C_s) +
        (2 * min L₁ L₂ * M_P) * x)^[K] 0 := by rfl

private lemma compactSymL1ADI_2D_step_gronwall {m₁ m₂ : ℕ} {h₁ h₂ : ℝ} [Fact (0 < h₁ * h₂)]
    {τ γ β : ℝ} {K N : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hN : 1 ≤ N)
    {R_u R_v R_s u_h eU eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (herr : IsCompactSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N (fun n ↦ -R_v n + R_s n)
      (fun n ↦ R_u n - (adiMu (symGradedNode τ γ N) β n ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h n))) eU eV)
    {n : ℕ} (hn : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    let t := symGradedNode τ γ N; let D := compactGrad2DCLM m₁ m₂ h₁ h₂
    let g : ℕ → ℝ := fun j ↦ 2 * (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖D (R_u j)‖ +
      adiMu t β j ^ 3 * ‖D (compactOpInvCLM m₁ m₂ h₁ h₂
        (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j)))‖)
    ‖eV n‖ + ‖D (eU n)‖ ≤ 2 * (Finset.Icc (2 * N + 1) n).sup'
      ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, le_rfl⟩⟩
      (fun k ↦ ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j * g j) := by
  intro t D g; have hn_mem := Finset.mem_Icc.mp hn
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  refine l1_gronwall_coupled_sq_zero hβ0 hβ1 ht hn_mem.1 (fun k ↦ ‖eV k‖) (fun k ↦ ‖D (eU k)‖)
    g (by rw [herr.v_init, norm_zero])
    (by rw [herr.u_hist (2 * N) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), map_zero, norm_zero])
    (fun j hj ↦ by
      have hmu := (adiMu_pos hβ1 ht (Finset.mem_Icc.mp hj).1).le; dsimp [g]; positivity)
    fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have hst := compactSymL1ADI_2D_step_energy_ineq hτ hγ hβ0 hβ1 hN herr
    (Finset.mem_Icc.mpr ⟨hj_mem.1, hj_mem.2.trans hn_mem.2⟩)
  have hR1 : ‖-R_v j + R_s j‖ ≤ ‖R_v j‖ + ‖R_s j‖ := by
    simpa [norm_neg] using norm_add_le (-R_v j) (R_s j)
  have hR2 : ‖D (R_u j - (adiMu t β j ^ 3) • compactOpInvCLM m₁ m₂ h₁ h₂
      (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j)))‖ ≤
      ‖D (R_u j)‖ + adiMu t β j ^ 3 * ‖D (compactOpInvCLM m₁ m₂ h₁ h₂
        (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j)))‖ := by
    rw [map_sub, map_smul]
    exact (norm_sub_le _ _).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (adiMu_pos hβ1 ht hj_mem.1).le 3)])
  dsimp only [t, D, g] at hst hR1 hR2 ⊢
  have hbd : ‖-R_v j + R_s j‖ + ‖eU (j - 2 * N)‖ + ‖D (R_u j - (adiMu (symGradedNode τ γ N)
        β j ^ 3) • compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j)))‖ ≤
      ‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖D (R_u j)‖ +
        adiMu (symGradedNode τ γ N) β j ^ 3 *
          ‖D (compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j)))‖ := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ ‖eV j‖ + ‖D (eU j)‖)
  linarith

/-- **Unconditional convergence of the 2D compact SYM L1-ADI scheme** (`Remark`, L871–873):
proved unconditionally for all `N ≥ 1` across `2 * N + 1 ≤ n ≤ 2 * (K + 1) * N` with fourth-order
spatial accuracy `O(N ^ (-min (γ * β) (3 * α / 2)) + h₁ ^ 4 + h₂ ^ 4)`. -/
theorem compactSymL1ADI_2D_unconditional_convergence {m₁ m₂ : ℕ} {h₁ h₂ L₁ L₂ : ℝ}
    {τ γ α β C_u C_v C_s C_mix : ℝ} {K N : ℕ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) [Fact (0 < h₁ * h₂)]
    (hmh₁ : ((m₁ : ℝ) + 1) * h₁ ≤ L₁) (hmh₂ : ((m₂ : ℝ) + 1) * h₂ ≤ L₂)
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1) (hβ : β = α / 2)
    (hN : 1 ≤ N) (hCs : 0 ≤ C_s)
    {R_u R_v R_s u_h eU eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (herr : IsCompactSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N (fun n ↦ -R_v n + R_s n)
      (fun n ↦ R_u n - (adiMu (symGradedNode τ γ N) β n ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h n))) eU eV)
    (hRu : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
        ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (R_u j)‖ ≤ C_u * (N : ℝ) ^ (-min (γ * α) (2 - β)))
    (hRv : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
        ‖R_v j‖ ≤ C_v * (N : ℝ) ^ (-min (γ * β) (2 - β)))
    (hRs : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * (h₁ ^ 4 + h₂ ^ 4))
    (hMix : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖compactGrad2DCLM m₁ m₂ h₁ h₂
        (compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j)))‖ ≤ C_mix) :
    ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖eV n‖ + ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (eU n)‖ ≤
        compactSymL1ConvConst2D τ γ α K L₁ L₂ C_u C_v C_s C_mix *
          ((N : ℝ) ^ (-min (γ * β) ((3 / 2 : ℝ) * α)) + h₁ ^ 4 + h₂ ^ 4) := by
  by_cases hK0 : K = 0
  · subst hK0; intro n hn; have := Finset.mem_Icc.mp hn; omega
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  have hγ0 : 0 < γ := by linarith
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβ1 : β < 1 := by rw [hβ]; linarith
  let t := symGradedNode τ γ N; let D := compactGrad2DCLM m₁ m₂ h₁ h₂
  let M_P : ℝ := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
  let C_μ : ℝ := (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3
  let M1 : ℝ := max (C_v + C_u + M_P * C_μ * C_mix) (M_P * C_s)
  let stepF : ℝ → ℝ := fun x ↦ 4 * M1 + (2 * min L₁ L₂ * M_P) * x
  let p0 : ℝ := (N : ℝ) ^ (-min (γ * β) ((3 / 2 : ℝ) * α))
  let E_err : ℝ := p0 + h₁ ^ 4 + h₂ ^ 4
  have hG : 0 < Real.Gamma (1 + β) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hMP_nn : 0 ≤ M_P := by dsimp [M_P]; positivity
  have hCμ_nn : 0 ≤ C_μ := by dsimp [C_μ]; positivity
  have hA₀_nn : 0 ≤ 4 * M1 := mul_nonneg (by norm_num) (le_max_of_le_right (mul_nonneg hMP_nn hCs))
  have hq_nn : 0 ≤ 2 * min L₁ L₂ * M_P :=
    mul_nonneg (mul_nonneg two_pos.le (lt_min hL₁ hL₂).le) hMP_nn
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp0_nn : 0 ≤ p0 := Real.rpow_nonneg hN_pos.le _
  have hE_nn : 0 ≤ E_err := by dsimp [E_err]; positivity
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N)
  have h2N1 : 2 * N + 1 ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
    Finset.mem_Icc.mpr ⟨le_rfl, by nlinarith⟩
  have hCu_nn : 0 ≤ C_u := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hN_pos _)).mp
    ((Finset.sum_nonneg fun _ _ ↦ mul_nonneg (l1CompKernelP_nonneg hβ0.le hβ1 ht)
      (norm_nonneg _)).trans (hRu (2 * N + 1) h2N1))
  have hCv_nn : 0 ≤ C_v := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hN_pos _)).mp
    ((Finset.sum_nonneg fun _ _ ↦ mul_nonneg (l1CompKernelP_nonneg hβ0.le hβ1 ht)
      (norm_nonneg _)).trans (hRv (2 * N + 1) h2N1))
  have hCmix_nn : 0 ≤ C_mix := (norm_nonneg _).trans (hMix (2 * N + 1) h2N1)
  have h4terms : C_v * (N : ℝ) ^ (-min (γ * β) (2 - β)) + M_P * (C_s * (h₁ ^ 4 + h₂ ^ 4)) +
      C_u * (N : ℝ) ^ (-min (γ * α) (2 - β)) +
      M_P * (C_μ * (N : ℝ) ^ (-((3 / 2 : ℝ) * α)) * C_mix) ≤ M1 * E_err := by
    have hexp1 : (N : ℝ) ^ (-min (γ * β) (2 - β)) ≤ p0 := Real.rpow_le_rpow_of_exponent_le hN_ge1
      (neg_le_neg (le_min (min_le_left _ _) ((min_le_right _ _).trans (by rw [hβ]; linarith))))
    have hexp2 : (N : ℝ) ^ (-min (γ * α) (2 - β)) ≤ p0 := Real.rpow_le_rpow_of_exponent_le hN_ge1
      (neg_le_neg (le_min
        ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by rw [hβ]; linarith) hγ0.le))
        ((min_le_right _ _).trans (by rw [hβ]; linarith))))
    have hexp3 : (N : ℝ) ^ (-((3 / 2 : ℝ) * α)) ≤ p0 :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (neg_le_neg (min_le_right _ _))
    have h1 := mul_le_mul_of_nonneg_left hexp1 hCv_nn
    have h2 := mul_le_mul_of_nonneg_left hexp2 hCu_nn
    have h3 := mul_le_mul_of_nonneg_left hexp3 (by positivity : 0 ≤ M_P * C_μ * C_mix)
    calc C_v * (N : ℝ) ^ (-min (γ * β) (2 - β)) + M_P * (C_s * (h₁ ^ 4 + h₂ ^ 4)) +
          C_u * (N : ℝ) ^ (-min (γ * α) (2 - β)) +
          M_P * (C_μ * (N : ℝ) ^ (-((3 / 2 : ℝ) * α)) * C_mix)
        ≤ (C_v + C_u + M_P * C_μ * C_mix) * p0 + (M_P * C_s) * (h₁ ^ 4 + h₂ ^ 4) := by linarith
      _ ≤ M1 * p0 + M1 * (h₁ ^ 4 + h₂ ^ 4) := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = M1 * E_err := by dsimp only [E_err]; ring
  let g : ℕ → ℝ := fun j ↦ 2 * (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖D (R_u j)‖ +
    adiMu t β j ^ 3 * ‖D (compactOpInvCLM m₁ m₂ h₁ h₂
      (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j)))‖)
  have hblock : ∀ ℓ : ℕ, ℓ ≤ K → ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (ℓ + 1) * N),
      ‖eV n‖ + ‖D (eU n)‖ ≤ stepF^[ℓ] 0 * E_err := by
    intro ℓ; induction ℓ with
    | zero => intro _ n hn; have := Finset.mem_Icc.mp hn; omega
    | succ ℓ ih =>
      intro hℓK n hn; have hn_mem := Finset.mem_Icc.mp hn
      have hn_all : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
        Finset.mem_Icc.mpr ⟨hn_mem.1, hn_mem.2.trans (by nlinarith)⟩
      have hih := ih (Nat.le_of_succ_le hℓK)
      have hB_nn : 0 ≤ stepF^[ℓ] 0 := affine_iterate_nonneg hA₀_nn hq_nn ℓ
      refine (compactSymL1ADI_2D_step_gronwall hτ hγ0 hβ0.le hβ1 hN herr hn_all).trans ?_
      have hsup_le : (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn_mem.1, le_rfl⟩⟩
            (fun k ↦ ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j * g j) ≤
          2 * (M1 * E_err + M_P * ((min L₁ L₂ / 2) * (stepF^[ℓ] 0 * E_err))) := by
        refine Finset.sup'_le _ _ fun k hk ↦ ?_
        have hk_mem := Finset.mem_Icc.mp hk
        have hk_all : k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
          Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.trans (hn_mem.2.trans (by nlinarith))⟩
        have hP_sum := sum_l1CompKernelP_symGraded_le hτ hγ0 hβ0 hβ1 hN hk_all
        let P : ℕ → ℝ := l1CompKernelP t β (2 * N) k
        have hsum_Rs := sum_l1CompKernelP_mul_le hβ0.le hβ1 ht hP_sum (fun j ↦ ‖R_s j‖)
          (fun j hj ↦ hRs j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk_all).2⟩)) (by positivity)
        have hsum_mix := sum_l1CompKernelP_mul_le hβ0.le hβ1 ht hP_sum
          (fun j ↦ adiMu t β j ^ 3 * ‖D (compactOpInvCLM m₁ m₂ h₁ h₂
            (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j)))‖)
          (fun j hj ↦ mul_le_mul
            (adiMu_cube_symGraded_le hτ hγ hα0 hα1 hβ hN (Finset.mem_Icc.mp hj).1)
            (hMix j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
              (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk_all).2⟩))
            (norm_nonneg _) (by positivity)) (by positivity)
        have hsum_del := sum_l1CompKernelP_mul_le hβ0.le hβ1 ht hP_sum (fun j ↦ ‖eU (j - 2 * N)‖)
          (A := (min L₁ L₂ / 2) * (stepF^[ℓ] 0 * E_err)) (fun j hj ↦ by
            have hj_mem := Finset.mem_Icc.mp hj
            rcases le_or_gt j (4 * N) with hj4 | hj4
            · rw [herr.u_hist (j - 2 * N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), norm_zero]
              exact mul_nonneg (div_nonneg (lt_min hL₁ hL₂).le two_pos.le) (mul_nonneg hB_nn hE_nn)
            · have hk_hi : k ≤ 2 * (ℓ + 1) * N + 2 * N := by
                have := hk_mem.2.trans hn_mem.2; linarith
              have hgrad := (le_add_of_nonneg_left (norm_nonneg _)).trans
                (hih (j - 2 * N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              exact (norm_le_domain_mul_compactGrad2DCLM hL₁ hL₂ hh₁ hh₂ hmh₁ hmh₂
                (eU (j - 2 * N))).trans (mul_le_mul_of_nonneg_left hgrad
                  (div_nonneg (lt_min hL₁ hL₂).le two_pos.le)))
          (mul_nonneg (div_nonneg (lt_min hL₁ hL₂).le two_pos.le) (mul_nonneg hB_nn hE_nn))
        have hsplit : ∑ j ∈ Finset.Icc (2 * N + 1) k, P j * g j =
            2 * ((∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖R_v j‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖R_s j‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖eU (j - 2 * N)‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖D (R_u j)‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * (adiMu t β j ^ 3 *
                ‖D (compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j)))‖))) := by
          simp_rw [g, mul_left_comm (P _) 2, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
          ring
        have hRv_k := hRv k hk_all; have hRu_k := hRu k hk_all
        change ∑ j ∈ Finset.Icc (2 * N + 1) k, P j * g j ≤ _; rw [hsplit]
        dsimp only [P, t, D] at hsum_Rs hsum_mix hsum_del hRv_k hRu_k ⊢; linarith
      calc 2 * (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn_mem.1, le_rfl⟩⟩
            (fun k ↦ ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j * g j)
          ≤ 2 * (2 * (M1 * E_err + M_P * ((min L₁ L₂ / 2) * (stepF^[ℓ] 0 * E_err)))) :=
            by linarith [hsup_le]
        _ = (4 * M1 + (2 * min L₁ L₂ * M_P) * stepF^[ℓ] 0) * E_err := by ring
        _ = stepF^[ℓ + 1] 0 * E_err := by rw [Function.iterate_succ_apply']
  intro n hn; simpa only [compactSymL1ConvConst2D_def, ← hβ] using hblock K le_rfl n hn

end CompactUnconditionalConvergence2D

/-! ### 2. Two-Dimensional Benchmark (`Example ex2`, L1616–1620) and Concrete Witness -/

section Example2DAndWitness

/-- Initial delay history `a₀(x, y, t) = sin(x) sin(y) exp(t)` from `Example ex2`
(L1616–1620). -/
noncomputable def example2DHistory (x y t : ℝ) : ℝ := Real.sin x * Real.sin y * Real.exp t

theorem example2DHistory_def :
    example2DHistory = fun x y t ↦ Real.sin x * Real.sin y * Real.exp t := by rfl

@[simp, grind =]
theorem example2DHistory_apply (x y t : ℝ) :
    example2DHistory x y t = Real.sin x * Real.sin y * Real.exp t := by rfl

/-- Source term `f(x, y, t) = sin(x) sin(y) cos(t)` from `Example ex2` (L1616–1620). -/
noncomputable def example2DSource (x y t : ℝ) : ℝ := Real.sin x * Real.sin y * Real.cos t

theorem example2DSource_def :
    example2DSource = fun x y t ↦ Real.sin x * Real.sin y * Real.cos t := by rfl

@[simp, grind =]
theorem example2DSource_apply (x y t : ℝ) :
    example2DSource x y t = Real.sin x * Real.sin y * Real.cos t := by rfl

/-- **2D numerical test problem (`Example ex2`, L1616–1620)** on `Ω = (0, π) × (0, π)` with
`τ = 1 / 4` and `K = 2`: verifies boundary vanishing, `C^6` spatial regularity and second-derivative
boundary vanishing for compact consistency, and unconditional existence of solutions to both
`IsSymL1ADIScheme2D` and `IsCompactSymL1ADIScheme2D`. -/
theorem example2D_data {γ β : ℝ} (hγ : 0 < γ) (hβ1 : β < 1) {m₁ m₂ N : ℕ} (hN : 1 ≤ N) :
    let h₁ : ℝ := Real.pi / ((m₁ : ℝ) + 1)
    let h₂ : ℝ := Real.pi / ((m₂ : ℝ) + 1)
    let hfact : Fact (0 < h₁ * h₂) := ⟨by dsimp [h₁, h₂]; positivity⟩
    let a₀_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      fun n ↦ ⟨fun p ↦ example2DHistory (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂)
        (symGradedNode (1 / 4) γ N n)⟩
    let f_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      fun n ↦ ⟨fun p ↦ example2DSource (((p.1 : ℝ) + 1) * h₁) (((p.2 : ℝ) + 1) * h₂)
        (symGradedNode (1 / 4) γ N n)⟩
    (∀ x y t : ℝ, example2DHistory 0 y t = 0 ∧ example2DHistory Real.pi y t = 0 ∧
        example2DHistory x 0 t = 0 ∧ example2DHistory x Real.pi t = 0) ∧
      (∀ x y t : ℝ, example2DSource 0 y t = 0 ∧ example2DSource Real.pi y t = 0 ∧
        example2DSource x 0 t = 0 ∧ example2DSource x Real.pi t = 0) ∧
      (∀ y t : ℝ, ContDiff ℝ 6 (fun x ↦ example2DHistory x y t) ∧
        iteratedDerivWithin 2 (fun x ↦ example2DHistory x y t) (Icc 0 Real.pi) 0 = 0 ∧
        iteratedDerivWithin 2 (fun x ↦ example2DHistory x y t) (Icc 0 Real.pi) Real.pi = 0) ∧
      (∀ x t : ℝ, ContDiff ℝ 6 (fun y ↦ example2DHistory x y t) ∧
        iteratedDerivWithin 2 (fun y ↦ example2DHistory x y t) (Icc 0 Real.pi) 0 = 0 ∧
        iteratedDerivWithin 2 (fun y ↦ example2DHistory x y t) (Icc 0 Real.pi) Real.pi = 0) ∧
      (∃ U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂),
        IsSymL1ADIScheme2D m₁ m₂ h₁ h₂ (1 / 4) γ β 2 N a₀_h f_h U V) ∧
      (∃ U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂),
        IsCompactSymL1ADIScheme2D m₁ m₂ h₁ h₂ (1 / 4) γ β 2 N a₀_h f_h U V) := by
  intro h₁ h₂ hfact a₀_h f_h
  have hsin2 : ∀ c x : ℝ, iteratedDeriv 2 (fun z ↦ Real.sin z * c) x = -Real.sin x * c := by
    intro c x
    have h1 : deriv (fun w ↦ Real.sin w * c) = fun z ↦ Real.cos z * c := by
      ext z; exact ((Real.hasDerivAt_sin z).mul_const c).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    exact (((Real.hasDerivAt_cos x).mul_const c).deriv).trans (by ring)
  have hpi_ud := uniqueDiffOn_Icc Real.pi_pos
  refine ⟨fun x y t ↦ by simp, fun x y t ↦ by simp, fun y t ↦ ?_, fun x t ↦ ?_,
    exists_isSymL1ADIScheme2D m₁ m₂ h₁ h₂ 2 (by norm_num) hγ hβ1 hN a₀_h f_h,
    exists_isCompactSymL1ADIScheme2D m₁ m₂ h₁ h₂ 2 (by norm_num) hγ hβ1 hN a₀_h f_h⟩
  · have hcd : ContDiff ℝ 6 (fun x ↦ example2DHistory x y t) :=
      (Real.contDiff_sin.mul contDiff_const).mul contDiff_const
    have heq : (fun x ↦ example2DHistory x y t) =
        fun x ↦ Real.sin x * (Real.sin y * Real.exp t) :=
      funext fun x ↦ by rw [example2DHistory_apply, mul_assoc]
    refine ⟨hcd, ?_, ?_⟩
    · rw [iteratedDerivWithin_eq_iteratedDeriv hpi_ud (hcd.contDiffAt.of_le (by norm_num))
        ⟨le_rfl, Real.pi_pos.le⟩, heq, hsin2, Real.sin_zero, neg_zero, zero_mul]
    · rw [iteratedDerivWithin_eq_iteratedDeriv hpi_ud (hcd.contDiffAt.of_le (by norm_num))
        ⟨Real.pi_pos.le, le_rfl⟩, heq, hsin2, Real.sin_pi, neg_zero, zero_mul]
  · have hcd : ContDiff ℝ 6 (fun y ↦ example2DHistory x y t) :=
      (contDiff_const.mul Real.contDiff_sin).mul contDiff_const
    have heq : (fun y ↦ example2DHistory x y t) =
        fun y ↦ Real.sin y * (Real.sin x * Real.exp t) := by
      ext y; rw [example2DHistory_apply]; ring
    refine ⟨hcd, ?_, ?_⟩
    · rw [iteratedDerivWithin_eq_iteratedDeriv hpi_ud (hcd.contDiffAt.of_le (by norm_num))
        ⟨le_rfl, Real.pi_pos.le⟩, heq, hsin2, Real.sin_zero, neg_zero, zero_mul]
    · rw [iteratedDerivWithin_eq_iteratedDeriv hpi_ud (hcd.contDiffAt.of_le (by norm_num))
        ⟨Real.pi_pos.le, le_rfl⟩, heq, hsin2, Real.sin_pi, neg_zero, zero_mul]

private lemma caputoDeriv_quad_smul_2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (φ : E) :
    caputoDeriv (1 / 4 : ℝ) 0 (fun t : ℝ ↦ ((t - 0) ^ (2 : ℝ)) • φ) x =
      ((2 / Real.Gamma (11 / 4)) * x ^ (7 / 4 : ℝ)) • φ ∧
    caputoDeriv (1 / 4 : ℝ) 0
        (fun t : ℝ ↦ ((2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) • φ) x =
      ((2 / Real.Gamma (5 / 2)) * x ^ (3 / 2 : ℝ)) • φ := by
  let S : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) φ
  have hS_app : ∀ r : ℝ, S r = r • φ := fun r ↦ by simp [S]
  have hS1 := (clm_caputoDeriv_eq S (β := 1 / 4) (T := 1) (s := x) (by norm_num)
    (u := fun t : ℝ ↦ (t - 0) ^ (2 : ℝ))
    ((Real.contDiff_rpow_const_of_le (p := 2) (n := 1) (by norm_num)).comp
      (contDiff_id.sub contDiff_const)).contDiffOn ⟨hx0.le, hx1⟩).symm
  have hS2 := (clm_caputoDeriv_eq S (β := 1 / 4) (T := 1) (s := x) (by norm_num)
    (u := fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ))
    (contDiff_const.mul (Real.contDiff_rpow_const_of_le (n := 1) (by norm_num))).contDiffOn
    ⟨hx0.le, hx1⟩).symm
  simp only [hS_app] at hS1 hS2
  have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hc1 : caputoDeriv (1 / 4 : ℝ) 0 (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) x =
      (2 / Real.Gamma (11 / 4)) * x ^ (7 / 4 : ℝ) := by
    rw [caputoDeriv_sub_rpow (by norm_num) (by norm_num) hx0, hG3]; norm_num
  have hc2 : caputoDeriv (1 / 4 : ℝ) 0
      (fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) x =
      (2 / Real.Gamma (5 / 2)) * x ^ (3 / 2 : ℝ) := by
    rw [show (fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) =
        ((2 / Real.Gamma (11 / 4)) • fun t : ℝ ↦ (t - 0) ^ (7 / 4 : ℝ)) from by ext t; simp,
      ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
      caputoDeriv_sub_rpow (by norm_num) (by norm_num) hx0]
    have hG : Real.Gamma (11 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simp only [sub_zero, smul_eq_mul]; norm_num; field_simp [hG]
  exact ⟨hS1.trans (hc1 ▸ rfl), hS2.trans (hc2 ▸ rfl)⟩

/-- **Concrete 2D compact ADI inhabitation, mixed-term positivity, and convergence witness**
(`m₁ = m₂ = 1`, `N = 1`, `K = 2`, `h₁ = h₂ = π / 2`, `γ = 2`, `α = 1 / 2`, `β = 1 / 4`,
`τ = 1 / 2`). -/
theorem compactSymL1ADI_2D_concrete_witness :
    let h₁ : ℝ := Real.pi / 2; let h₂ : ℝ := Real.pi / 2
    let hfact : Fact (0 < h₁ * h₂) := ⟨by dsimp [h₁, h₂]; positivity⟩
    let t := symGradedNode (1 / 2) 2 1
    let φ : DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂) := ⟨fun _ ↦ 1⟩
    let u : ℝ → DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂) := fun s ↦ ((s - 0) ^ (2 : ℝ)) • φ
    let v : ℝ → DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂) :=
      fun s ↦ ((2 / Real.Gamma (11 / 4)) * s ^ (7 / 4 : ℝ)) • φ
    let f_pde : ℕ → DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂) :=
      fun n ↦ ((2 / Real.Gamma (5 / 2)) * (t n) ^ (3 / 2 : ℝ)) • φ +
        compactLaplacianCLM 1 1 h₁ h₂ (u (t n)) + u (t n - 1 / 2)
    0 < ‖v (t 6)‖ ∧ 0 < ‖compactGrad2DCLM 1 1 h₁ h₂ (u (t 6))‖ ∧
    0 < ⟪compactGrad2DCLM 1 1 h₁ h₂
          (compactOpInvCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ φ)),
        compactGrad2DCLM 1 1 h₁ h₂ φ⟫ ∧
    ∃ U V : ℕ → DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂),
      ∃ C_u C_v C_mix : ℝ, 0 ≤ C_u ∧ 0 ≤ C_v ∧ 0 ≤ C_mix ∧
      IsCompactSymL1ADIScheme2D 1 1 h₁ h₂ (1 / 2) 2 (1 / 4) 2 1 (fun n ↦ u (t n)) f_pde U V ∧
      IsCompactSymL1ErrorSystem2D 1 1 h₁ h₂ (1 / 2) 2 (1 / 4) 2 1
        (fun n ↦ -l1CaputoError (1 / 2) 2 (1 / 4) 1 n v)
        (fun n ↦ l1CaputoError (1 / 2) 2 (1 / 4) 1 n u - (adiMu t (1 / 4) n ^ 3) •
          compactOpInvCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ (u (t n))))
        (fun n ↦ u (t n) - U n) (fun n ↦ v (t n) - V n) ∧
      (∀ n ∈ Finset.Icc 3 6, ‖v (t n) - V n‖ + ‖compactGrad2DCLM 1 1 h₁ h₂ (u (t n) - U n)‖ ≤
        compactSymL1ConvConst2D (1 / 2) 2 (1 / 2) 2 Real.pi Real.pi C_u C_v 0 C_mix *
          ((1 : ℝ) ^ (-min (2 * (1 / 4 : ℝ)) ((3 / 2 : ℝ) * (1 / 2))) + h₁ ^ 4 + h₂ ^ 4)) := by
  intro h₁ h₂ hfact t φ u v f_pde
  have hh₁ : 0 < h₁ := by dsimp [h₁]; positivity
  have hh₂ : 0 < h₂ := by dsimp [h₂]; positivity
  have ht2 : t 2 = 0 := by
    simpa [t] using symGradedNode_two_mul (1 / 2) (γ := 2) (N := 1) le_rfl (by norm_num)
  have ht6 : t 6 = 1 := by
    have h := symGradedNode_two_mul_mul (1 / 2) (γ := 2) (N := 1) le_rfl (by norm_num) 3
    dsimp [t]; linarith
  have hφ_norm : ‖φ‖ = Real.sqrt (h₁ * h₂) := by
    have hsq : ‖φ‖ ^ 2 = h₁ * h₂ := by rw [DiscreteL2Space.norm_sq_eq_sum]; simp [φ]
    rw [← Real.sqrt_sq (norm_nonneg φ), hsq]
  have hv6_pos : 0 < ‖v (t 6)‖ := by
    rw [ht6]; dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hφ_norm]
    exact mul_pos (mul_pos (div_pos two_pos (Real.Gamma_pos_of_pos (by norm_num))) (by norm_num))
      (Real.sqrt_pos.mpr Fact.out)
  have hDu6_pos : 0 < ‖compactGrad2DCLM 1 1 h₁ h₂ (u (t 6))‖ := by
    have hpoinc := norm_le_domain_mul_compactGrad2DCLM (m₁ := 1) (m₂ := 1) (h₁ := h₁) (h₂ := h₂)
      (L₁ := Real.pi) (L₂ := Real.pi) Real.pi_pos Real.pi_pos hh₁ hh₂
      (by dsimp [h₁]; linarith) (by dsimp [h₂]; linarith) (u (t 6))
    rw [min_self] at hpoinc
    have hu6_pos : 0 < ‖u (t 6)‖ := by
      rw [ht6]; dsimp only [u]; rw [sub_zero, Real.one_rpow, one_smul, hφ_norm]
      exact Real.sqrt_pos.mpr Fact.out
    nlinarith [Real.pi_pos]
  have hmix_pos : 0 < ⟪compactGrad2DCLM 1 1 h₁ h₂
      (compactOpInvCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ φ)),
      compactGrad2DCLM 1 1 h₁ h₂ φ⟫ := by
    have h1inv : (compact1DMatrix 1)⁻¹ = !![(6 / 5 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, compact1DMatrix_apply, Matrix.poissonTridiag_apply]; norm_num
    rw [← inner_compactLaplacianCLM_eq_inner_compactGrad, DiscreteL2Space.inner_eq_dotProduct]
    have hval : dotProduct (⇑(compactLaplacianCLM 1 1 h₁ h₂
        (compactOpInvCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ φ)))) (⇑φ) =
        ((6 / 5 : ℝ) * (2 / h₁ ^ 2) + (6 / 5 : ℝ) * (2 / h₂ ^ 2)) * ((6 / 5 : ℝ) * (6 / 5 : ℝ) *
          ((2 / h₁ ^ 2) * (2 / h₂ ^ 2))) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
        compactLaplacianCLM_apply_eq_matrix, compactOpInvCLM_apply, mixedSecondDiffCLM_apply,
        Matrix.mulVec, compactLaplacianMatrix_def, compactOpXInvMatrix_def,
        compactOpYInvMatrix_def, negSecondDiffXMatrix_apply, negSecondDiffYMatrix_apply,
        compactOpInvMatrix_def, mixedSecondDiffMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.kronecker_apply, Matrix.one_apply, Matrix.dirichletLaplacian1D_apply,
        Matrix.poissonTridiag_apply, Fin.isValue, Fin.val_zero, h1inv, φ]
      norm_num; ring
    rw [hval]
    exact mul_pos Fact.out (mul_pos
      (add_pos (mul_pos (by norm_num) (div_pos two_pos (sq_pos_of_pos hh₁)))
        (mul_pos (by norm_num) (div_pos two_pos (sq_pos_of_pos hh₂))))
      (mul_pos (by norm_num) (mul_pos (div_pos two_pos (sq_pos_of_pos hh₁))
        (div_pos two_pos (sq_pos_of_pos hh₂)))))
  obtain ⟨U, V, hsch⟩ := exists_isCompactSymL1ADIScheme2D 1 1 h₁ h₂ 2 (τ := 1 / 2) (γ := 2)
    (β := 1 / 4) (N := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (fun n ↦ u (t n)) f_pde
  have ht_mono : StrictMono t := strictMono_symGradedNode (by norm_num) (by norm_num) le_rfl
  have hv0 : v 0 = 0 := by dsimp [v]; rw [Real.zero_rpow (by norm_num), mul_zero, zero_smul]
  have ht_bds : ∀ n ∈ Finset.Icc 3 6, 0 < t n ∧ t n ≤ 1 := fun n hn ↦
    ⟨by rw [← ht2]; exact ht_mono (by have := (Finset.mem_Icc.mp hn).1; omega),
      by rw [← ht6]; exact ht_mono.monotone (Finset.mem_Icc.mp hn).2⟩
  have herr0 := compactSymL1ADI_2D_error_system_of_scheme (m₁ := 1) (m₂ := 1) (h₁ := h₁)
    (h₂ := h₂) (τ := 1 / 2) (γ := 2) (β := 1 / 4) (K := 2) (N := 1)
    (negDeltaU := fun n ↦ compactLaplacianCLM 1 1 h₁ h₂ (u (t n))) (by norm_num) le_rfl hv0
    (fun _ _ ↦ rfl) (fun n hn ↦ (caputoDeriv_quad_smul_2D (ht_bds n hn).1 (ht_bds n hn).2 φ).1.symm)
    (fun n hn ↦ by rw [(caputoDeriv_quad_smul_2D (ht_bds n hn).1 (ht_bds n hn).2 φ).2]) hsch
  let f_u : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 3 k, l1CompKernelP t (1 / 4) 2 k j *
    ‖compactGrad2DCLM 1 1 h₁ h₂ (l1CaputoError (1 / 2) 2 (1 / 4) 1 j u)‖
  let f_v : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 3 k,
    l1CompKernelP t (1 / 4) 2 k j * ‖l1CaputoError (1 / 2) 2 (1 / 4) 1 j v‖
  let f_mix : ℕ → ℝ := fun j ↦ ‖compactGrad2DCLM 1 1 h₁ h₂
    (compactOpInvCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ (u (t j))))‖
  let C_u : ℝ := (Finset.Icc 3 6).sup' ⟨3, by decide⟩ f_u
  let C_v : ℝ := (Finset.Icc 3 6).sup' ⟨3, by decide⟩ f_v
  let C_mix : ℝ := (Finset.Icc 3 6).sup' ⟨3, by decide⟩ f_mix
  have ht_Ici := strictMonoOn_symGradedNode_Ici (τ := 1 / 2) (γ := 2) (N := 1)
    (by norm_num) (by norm_num) le_rfl 2
  have hCu_nn : 0 ≤ C_u := (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (l1CompKernelP_nonneg (β := 1 / 4) (by norm_num) (by norm_num) ht_Ici)
    (norm_nonneg _)).trans (Finset.le_sup' f_u (by decide : 3 ∈ Finset.Icc 3 6))
  have hCv_nn : 0 ≤ C_v := (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (l1CompKernelP_nonneg (β := 1 / 4) (by norm_num) (by norm_num) ht_Ici)
    (norm_nonneg _)).trans (Finset.le_sup' f_v (by decide : 3 ∈ Finset.Icc 3 6))
  have hCmix_nn : 0 ≤ C_mix :=
    (norm_nonneg _).trans (Finset.le_sup' f_mix (by decide : 3 ∈ Finset.Icc 3 6))
  have herr : IsCompactSymL1ErrorSystem2D 1 1 h₁ h₂ (1 / 2) 2 (1 / 4) 2 1
      (fun n ↦ -l1CaputoError (1 / 2) 2 (1 / 4) 1 n v)
      (fun n ↦ l1CaputoError (1 / 2) 2 (1 / 4) 1 n u - (adiMu t (1 / 4) n ^ 3) •
        compactOpInvCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ (u (t n))))
      (fun n ↦ u (t n) - U n) (fun n ↦ v (t n) - V n) := by
    simpa only [t, u, sub_self, add_zero] using herr0
  have herr_rs : IsCompactSymL1ErrorSystem2D 1 1 h₁ h₂ (1 / 2) 2 (1 / 4) 2 1
      (fun n ↦ -l1CaputoError (1 / 2) 2 (1 / 4) 1 n v + (0 : ℕ → _) n)
      (fun n ↦ l1CaputoError (1 / 2) 2 (1 / 4) 1 n u - (adiMu t (1 / 4) n ^ 3) •
        compactOpInvCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ (u (t n))))
      (fun n ↦ u (t n) - U n) (fun n ↦ v (t n) - V n) := by
    simpa only [Pi.zero_apply, add_zero] using herr
  have hconv := compactSymL1ADI_2D_unconditional_convergence (m₁ := 1) (m₂ := 1) (h₁ := h₁)
    (h₂ := h₂) (L₁ := Real.pi) (L₂ := Real.pi) (τ := 1 / 2) (γ := 2) (α := 1 / 2) (β := 1 / 4)
    (K := 2) (N := 1) (C_u := C_u) (C_v := C_v) (C_s := 0) (C_mix := C_mix) (R_s := 0)
    Real.pi_pos Real.pi_pos hh₁ hh₂ (by dsimp [h₁]; linarith) (by dsimp [h₂]; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl herr_rs
    (fun k hk ↦ calc
      f_u k ≤ C_u := Finset.le_sup' f_u (hk : k ∈ Finset.Icc 3 6)
      _ = C_u * ((1 : ℕ) : ℝ) ^ (-min (2 * (1 / 2 : ℝ)) (2 - 1 / 4)) := by
        rw [Nat.cast_one, Real.one_rpow, mul_one])
    (fun k hk ↦ calc
      f_v k ≤ C_v := Finset.le_sup' f_v (hk : k ∈ Finset.Icc 3 6)
      _ = C_v * ((1 : ℕ) : ℝ) ^ (-min (2 * (1 / 4 : ℝ)) (2 - 1 / 4)) := by
        rw [Nat.cast_one, Real.one_rpow, mul_one])
    (fun _ _ ↦ by simp) (fun j hj ↦ Finset.le_sup' f_mix (hj : j ∈ Finset.Icc 3 6))
  refine ⟨hv6_pos, hDu6_pos, hmix_pos, U, V, C_u, C_v, C_mix, hCu_nn, hCv_nn, hCmix_nn,
    hsch, herr, fun n hn ↦ ?_⟩
  simpa only [Nat.cast_one] using hconv n (hn : n ∈ Finset.Icc (2 * 1 + 1) (2 * (2 + 1) * 1))

end Example2DAndWitness

end Papers.arxiv_2609_33406
