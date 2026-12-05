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

public import Papers.arxiv_2609_33406.GradedMesh

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2609_33406.SingularQuadrature

/-!
# Pointwise, Multi-Singularity, and Kernel-Weighted L1 Caputo Truncation Error Bounds

Formalizes the temporal L1 Caputo truncation error estimates on `symGradedNode τ γ N` from
Section 3.1 (`Lemma lem-r`) and Section 4 of Dakang Cen, Caixia Ou, Seakweng Vong, and Zhibo Wang,
*Some new numerical schemes for delay sub-diffusion equations via the idea of symmetry*,
`arXiv:2609.33406v1`:

1. **Multi-singularity truncation error bound (`norm_l1CaputoError_symGraded_le_multi`)**: for
   piecewise-$C^2$ Banach-space-valued functions with block-dependent singularity exponents
   $\sigma_l > 0$ near $t = (l - 1)\tau$,
   $$\|R_w^n\| \le C_{\mathrm{multi}} \sum_{l=1}^{\ell}
   (t_n - (l - 1)\tau)^{\sigma_l - \beta}
   \left(\frac{\rho}{t_n - (l - 1)\tau}\right)^{\min\{\sigma_l + 1,\, (2 - \beta)/\gamma\}}.$$
2. **Single-exponent pointwise bounds (`norm_l1CaputoError_symGraded_le_pointwise`,
   `norm_l1CaputoError_symGraded_le_pointwise_uniform`)**: for $\sigma > 0$,
   $$\|R_w^n\| \le C_{\mathrm{pt}}
   \left(\frac{\rho}{t_n - (\ell - 1)\tau}\right)^{\min\{\sigma + 1,\, (2 - \beta)/\gamma\}},$$
   with $C_{\mathrm{pt}} > 0$ independent of $N$ whenever $\beta \le \sigma$.
3. **Complementary-kernel-weighted truncation error sums
   (`sum_l1CompKernelP_mul_l1CaputoError_le`, `sum_l1CompKernelP_mul_l1CaputoError_le_of_pos`,
   `sum_l1CompKernelP_mul_l1CaputoError_le_uniform`)**:
   $$\sum_{j = 2N + 1}^k P_{k-j}^{(k)} \|R_w^j\| \le C_{\mathrm{sum}}
   N^{-\min\{\gamma\sigma,\, 2-\beta\}},$$
   together with the $O(N^{-\min\{\gamma\min\{\sigma,\beta\},\, 2-\beta\}})$ bound matching the
   pointwise-bound diagonal contribution $P_0^{(k)} (\rho / s_k)^\eta = \Gamma(2-\beta)\rho^\beta
   \asymp N^{-\gamma\beta}$ when $\sigma = \alpha = 2\beta > \beta$.
4. **Non-degenerate power-function witness (`l1CaputoError_symGraded_power_witness`)**: verifies
   all regularity assumptions and truncation error bounds on $w(t) = t^{1/2}$ at $\beta = 1/2$,
   $\tau = 1$, $\gamma = 2$, $N = 2$, $K = 1$.

## Main declarations

- `Papers.«arxiv-2609.33406».norm_l1CaputoError_symGraded_le_multi`
- `Papers.«arxiv-2609.33406».norm_l1CaputoError_symGraded_le_pointwise`,
  `Papers.«arxiv-2609.33406».norm_l1CaputoError_symGraded_le_pointwise_uniform`
- `Papers.«arxiv-2609.33406».sum_l1CompKernelP_mul_l1CaputoError_le`,
  `Papers.«arxiv-2609.33406».sum_l1CompKernelP_mul_l1CaputoError_le_of_pos`,
  `Papers.«arxiv-2609.33406».sum_l1CompKernelP_mul_l1CaputoError_le_uniform`
- `Papers.«arxiv-2609.33406».l1CaputoError_symGraded_power_witness`

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 3.1, Lemma `lem-r`, and Section 4).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Mesh Step and Block-Offset Geometry Helpers -/

section MeshHelpers

lemma rpow_succ_sub_bounds {γ : ℝ} (hγ : 1 ≤ γ) (m : ℕ) :
    (((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ ≤ γ * ((m + 1 : ℕ) : ℝ) ^ (γ - 1)) ∧
      (1 ≤ m → γ * (m : ℝ) ^ (γ - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ) := by
  have hγ0 : γ ≠ 0 := by linarith
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨by simp [hγ, hγ0], fun h ↦ by omega⟩
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
      (fun t ↦ γ * t ^ (γ - 1)) (Nat.cast_lt.mpr (Nat.lt_succ_self m))
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hm_pos.trans_le hx.1).ne')
      fun x hx ↦ by
        simpa [mul_comm] using
          (hasDerivAt_id' x).rpow_const (p := γ) (Or.inl (hm_pos.trans hx.1).ne')
    rw [show ((m + 1 : ℕ) : ℝ) - m = 1 by push_cast; ring, div_one] at hmv
    exact ⟨hmv ▸ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hm_pos.trans hc.1).le hc.2.le (by linarith)) (by linarith),
      fun _ ↦ hmv ▸ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hm_pos.le hc.1.le (by linarith)) (by linarith)⟩

lemma symGradedRho_le_half_tau {τ γ : ℝ} {N : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ) (hN : 1 ≤ N) :
    symGradedRho τ γ N ≤ τ / 2 := by
  have hpow : (N : ℝ) ^ (-γ) ≤ 1 := by
    rw [← Real.one_rpow (-γ)]
    exact Real.rpow_le_rpow_of_nonpos zero_lt_one (by exact_mod_cast hN) (by linarith)
  rw [symGradedRho_def]; nlinarith

lemma symGradedRho_le_node_sub_block {τ γ : ℝ} {N l j : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hj : 2 * l * N + 1 ≤ j) :
    symGradedRho τ γ N ≤ symGradedNode τ γ N j - ((l : ℝ) - 1) * τ := by
  have hγ0 : 0 < γ := by linarith
  have hper := symGradedStep_delay_periodic τ hN hγ0.ne' l
  rw [NumericalAnalysis.l1Step_def, Nat.add_sub_cancel,
    symGradedNode_two_mul_mul τ hN hγ0.ne' l] at hper
  linarith [(strictMono_symGradedNode hτ hγ0 hN).monotone hj]

lemma node_sub_block_le_tau {τ γ : ℝ} {N l j : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hj : j ≤ 2 * (l + 1) * N) :
    symGradedNode τ γ N j - ((l : ℝ) - 1) * τ ≤ τ := by
  have hγ0 : 0 < γ := by linarith
  have hmono := (strictMono_symGradedNode hτ hγ0 hN).monotone hj
  rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (l + 1)] at hmono
  push_cast at hmono; linarith

lemma node_sub_block_ratio_le {τ γ : ℝ} {N l j : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hl : 1 ≤ l) (hj1 : 2 * l * N + 2 ≤ j) (hj2 : j ≤ 2 * (l + 1) * N) :
    symGradedNode τ γ N j - ((l : ℝ) - 1) * τ ≤
      (2 : ℝ) ^ (2 * γ + 1) * (symGradedNode τ γ N (j - 1) - ((l : ℝ) - 1) * τ) := by
  have hγ0 : 0 < γ := by linarith
  have hrho : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  let i := j - 2 * l * N
  have h2l : 2 * (l + 1) * N = 2 * l * N + 2 * N := by ring
  have ht_l := symGradedNode_two_mul_mul τ hN hγ0.ne' l
  have hb1 := symGradedNode_sub_block_bounds (τ := τ) hτ hγ hN hl (by omega : 1 ≤ i) (by omega)
  have hb2 := symGradedNode_sub_block_bounds (τ := τ) hτ hγ hN hl
    (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ 2 * N)
  rw [← show j = 2 * l * N + i by omega, ht_l] at hb1
  rw [← show j - 1 = 2 * l * N + (i - 1) by omega, ht_l] at hb2
  have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast show 1 ≤ i - 1 by omega
  have hipow : (i : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * ((i - 1 : ℕ) : ℝ) ^ γ := by
    rw [← Real.mul_rpow zero_le_two hi1_pos.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast show i ≤ 2 * (i - 1) by omega) hγ0.le
  have h2pow : (2 : ℝ) ^ (2 * γ + 1) = (2 * (2 : ℝ) ^ γ) * (2 : ℝ) ^ γ := by
    rw [show 2 * γ + 1 = 1 + γ + γ by ring, Real.rpow_add zero_lt_two,
      Real.rpow_add zero_lt_two, Real.rpow_one]
  have hmul : symGradedRho τ γ N * ((i - 1 : ℕ) : ℝ) ^ γ ≤
      (2 : ℝ) ^ γ * (symGradedNode τ γ N (j - 1) - ((l : ℝ) - 1) * τ) := by
    have h := mul_le_mul_of_nonneg_left hb2.1 (Real.rpow_nonneg zero_le_two γ)
    rwa [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at h
  have h1 := mul_le_mul_of_nonneg_left hipow (by positivity : 0 ≤ 2 * symGradedRho τ γ N)
  have h2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * (2 : ℝ) ^ γ)
  rw [h2pow]; linarith [hb1.2]

lemma left_half_step_ge {τ γ : ℝ} {N l j : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hj1 : 2 * l * N + 2 ≤ j) (hjN : j ≤ 2 * l * N + N) :
    γ * (2 : ℝ) ^ (1 - γ) * symGradedRho τ γ N ^ (1 / γ) *
        (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (1 - 1 / γ) ≤
      symGradedNode τ γ N j - symGradedNode τ γ N (j - 1) := by
  have hγ0 : 0 < γ := by linarith
  have hrho : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  let i := j - 2 * l * N
  have ht_l := symGradedNode_two_mul_mul τ hN hγ0.ne' l
  have htj : symGradedNode τ γ N j - ((l : ℝ) - 1) * τ = symGradedRho τ γ N * (i : ℝ) ^ γ := by
    rw [← ht_l, show j = 2 * l * N + i by omega]
    exact symGradedNode_sub_block_eq τ hN hγ0.ne' l (by omega) (by omega)
  have htj1 : symGradedNode τ γ N (j - 1) - ((l : ℝ) - 1) * τ =
      symGradedRho τ γ N * ((i - 1 : ℕ) : ℝ) ^ γ := by
    rw [← ht_l, show j - 1 = 2 * l * N + (i - 1) by omega]
    exact symGradedNode_sub_block_eq τ hN hγ0.ne' l (by omega) (by omega)
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast show 1 ≤ i by omega
  have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast show 1 ≤ i - 1 by omega
  have hge := (rpow_succ_sub_bounds hγ (i - 1)).2 (by omega)
  rw [show i - 1 + 1 = i by omega] at hge
  have hi_pow_le : (2 : ℝ) ^ (1 - γ) * (i : ℝ) ^ (γ - 1) ≤ ((i - 1 : ℕ) : ℝ) ^ (γ - 1) := by
    have hmul : (i : ℝ) ^ (γ - 1) ≤ (2 : ℝ) ^ (γ - 1) * ((i - 1 : ℕ) : ℝ) ^ (γ - 1) := by
      rw [← Real.mul_rpow zero_le_two hi1_pos.le]
      exact Real.rpow_le_rpow hi_pos.le
        (by exact_mod_cast show i ≤ 2 * (i - 1) by omega) (by linarith)
    rw [show (1 : ℝ) - γ = -(γ - 1) by ring, Real.rpow_neg zero_le_two,
      mul_comm ((2 : ℝ) ^ (γ - 1))⁻¹]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)).mpr (by linarith)
  have hmul_pow : symGradedRho τ γ N ^ (1 / γ) *
      (symGradedRho τ γ N * (i : ℝ) ^ γ) ^ (1 - 1 / γ) =
      symGradedRho τ γ N * (i : ℝ) ^ (γ - 1) := by
    rw [Real.mul_rpow hrho.le (Real.rpow_nonneg hi_pos.le _), ← mul_assoc,
      ← Real.rpow_add hrho, show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one,
      ← Real.rpow_mul hi_pos.le, show γ * (1 - 1 / γ) = γ - 1 by field_simp [hγ0.ne']]
  rw [htj, show symGradedNode τ γ N j - symGradedNode τ γ N (j - 1) =
    symGradedRho τ γ N * ((i : ℝ) ^ γ - ((i - 1 : ℕ) : ℝ) ^ γ) by linarith,
    mul_assoc (γ * _), hmul_pow]
  have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hi_pow_le hγ0.le).trans hge) hrho.le
  linarith [show γ * (2 : ℝ) ^ (1 - γ) * (symGradedRho τ γ N * (i : ℝ) ^ (γ - 1)) =
    symGradedRho τ γ N * (γ * ((2 : ℝ) ^ (1 - γ) * (i : ℝ) ^ (γ - 1))) by ring]

lemma right_half_geom {τ γ : ℝ} {N l j : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hj1 : 2 * l * N + N + 1 ≤ j) (hj2 : j < 2 * (l + 1) * N) :
    ((l : ℝ) * τ - symGradedNode τ γ N (j - 1) ≤
        (2 : ℝ) ^ γ * ((l : ℝ) * τ - symGradedNode τ γ N j)) ∧
      (γ * symGradedRho τ γ N ^ (1 / γ) *
          ((l : ℝ) * τ - symGradedNode τ γ N j) ^ (1 - 1 / γ) ≤
        symGradedNode τ γ N j - symGradedNode τ γ N (j - 1)) ∧
      (symGradedNode τ γ N j - symGradedNode τ γ N (j - 1) ≤
        γ * (2 : ℝ) ^ (γ - 1) * symGradedRho τ γ N ^ (1 / γ) *
          ((l : ℝ) * τ - symGradedNode τ γ N j) ^ (1 - 1 / γ)) := by
  have hγ0 : 0 < γ := by linarith
  have hrho : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let m := 2 * (l + 1) * N - j
  have h2l : 2 * (l + 1) * N = 2 * l * N + 2 * N ∧ (2 + 2 * l) * N = 2 * l * N + 2 * N ∧
      (2 * l + 1) * N = 2 * l * N + N ∧ (2 * l + 2) * N = 2 * l * N + 2 * N := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast show m + 1 ≤ 2 * m by omega
  have hdiff_j : (l : ℝ) * τ - symGradedNode τ γ N j = symGradedRho τ γ N * (m : ℝ) ^ γ := by
    rw [symGradedNode_eq_right_half τ γ hN (m := l) (p := 2 * l) rfl (by omega) (by omega),
      show (2 + 2 * l) * N - j = m by omega, symGradedRho_def,
      Real.div_rpow hm_pos.le hN_pos.le, Real.rpow_neg hN_pos.le]; push_cast; ring
  have hdiff_j1 : (l : ℝ) * τ - symGradedNode τ γ N (j - 1) =
      symGradedRho τ γ N * ((m + 1 : ℕ) : ℝ) ^ γ := by
    rw [symGradedNode_eq_right_half τ γ hN (m := l) (p := 2 * l) rfl (by omega) (by omega),
      show (2 + 2 * l) * N - (j - 1) = m + 1 by omega, symGradedRho_def,
      Real.div_rpow (Nat.cast_nonneg _) hN_pos.le, Real.rpow_neg hN_pos.le]; push_cast; ring
  have hstep : symGradedNode τ γ N j - symGradedNode τ γ N (j - 1) =
      symGradedRho τ γ N * (((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ) := by linarith
  have hmul_pow : symGradedRho τ γ N ^ (1 / γ) *
      (symGradedRho τ γ N * (m : ℝ) ^ γ) ^ (1 - 1 / γ) =
      symGradedRho τ γ N * (m : ℝ) ^ (γ - 1) := by
    rw [Real.mul_rpow hrho.le (Real.rpow_nonneg hm_pos.le _), ← mul_assoc,
      ← Real.rpow_add hrho, show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one,
      ← Real.rpow_mul hm_pos.le, show γ * (1 - 1 / γ) = γ - 1 by field_simp [hγ0.ne']]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff_j, hdiff_j1]
    have hpow : ((m + 1 : ℕ) : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * (m : ℝ) ^ γ := by
      rw [← Real.mul_rpow zero_le_two hm_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hm1_le hγ0.le
    nlinarith
  · rw [hdiff_j, hstep, mul_assoc, hmul_pow]
    have := mul_le_mul_of_nonneg_left ((rpow_succ_sub_bounds hγ m).2 hm1) hrho.le
    linarith [show γ * (symGradedRho τ γ N * (m : ℝ) ^ (γ - 1)) =
      symGradedRho τ γ N * (γ * (m : ℝ) ^ (γ - 1)) by ring]
  · have hpow : ((m + 1 : ℕ) : ℝ) ^ (γ - 1) ≤ (2 : ℝ) ^ (γ - 1) * (m : ℝ) ^ (γ - 1) := by
      rw [← Real.mul_rpow zero_le_two hm_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hm1_le (by linarith)
    rw [hdiff_j, hstep, mul_assoc (γ * _), hmul_pow]
    have h1 := mul_le_mul_of_nonneg_left (rpow_succ_sub_bounds hγ m).1 hrho.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hγ0.le) hrho.le
    linarith [show symGradedRho τ γ N * (γ * ((2 : ℝ) ^ (γ - 1) * (m : ℝ) ^ (γ - 1))) =
      γ * (2 : ℝ) ^ (γ - 1) * (symGradedRho τ γ N * (m : ℝ) ^ (γ - 1)) by ring]

lemma symGradedNode_block_end_step {τ γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0) (l : ℕ) :
    symGradedNode τ γ N (2 * (l + 1) * N) - symGradedNode τ γ N (2 * (l + 1) * N - 1) =
      symGradedRho τ γ N := by
  have h2l : (2 * l + 1) * N = 2 * l * N + N ∧ (2 * l + 2) * N = 2 * l * N + 2 * N ∧
      (2 + 2 * l) * N = 2 * l * N + 2 * N ∧ 2 * (l + 1) * N = 2 * l * N + 2 * N := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rw [symGradedNode_two_mul_mul τ hN hγ (l + 1),
    symGradedNode_eq_right_half τ γ hN (m := l) (p := 2 * l) rfl (by omega) (by omega),
    show (2 + 2 * l) * N - (2 * (l + 1) * N - 1) = 1 by omega,
    Nat.cast_one, one_div, Real.inv_rpow (Nat.cast_nonneg N), ← Real.rpow_neg (Nat.cast_nonneg N),
    symGradedRho_def]; push_cast; ring

lemma symGradedNode_midpoint_eq {τ γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (_hγ : γ ≠ 0) (l : ℕ) :
    symGradedNode τ γ N (2 * l * N + N) = ((l : ℝ) - 1) * τ + τ / 2 := by
  have h2l : (2 * l + 1) * N = 2 * l * N + N ∧ (2 * l + 2) * N = 2 * l * N + 2 * N ∧
      (2 + 2 * l) * N = 2 * l * N + 2 * N := by refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [symGradedNode_eq_right_half τ γ hN (m := l) (p := 2 * l) rfl (by omega) (by omega),
    show (2 + 2 * l) * N - (2 * l * N + N) = N by omega,
    div_self (Nat.cast_ne_zero.mpr (by omega)), Real.one_rpow]
  push_cast; ring

end MeshHelpers

/-! ### 2. Single-Block Truncation Error Estimates -/

section BlockError

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Blockwise piecewise-$C^2$ regularity on `[a, b]` with initial singularity exponent `σ`
at `a`. -/
def BlockReg (C σ a b : ℝ) (w : ℝ → E) : Prop :=
  ContinuousOn w (Icc a b) ∧ ContDiffOn ℝ 2 w (Ioo a b) ∧
    (∀ r ∈ Ioo a b, ‖deriv w r‖ ≤ C * (1 + (r - a) ^ (σ - 1))) ∧
    (∀ r ∈ Ioo a b, ‖iteratedDeriv 2 w r‖ ≤ C * (1 + (r - a) ^ (σ - 2)))

/-- Norm of the step-$j$ L1 Caputo quadrature error integral against `(t_n - s) ^ (-β)`. -/
noncomputable def stepErrInt (t : ℕ → ℝ) (β : ℝ) (n j : ℕ) (w : ℝ → E) : ℝ :=
  ‖∫ s in t (j - 1)..t j, (t n - s) ^ (-β) •
    (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1))))‖

lemma rpow_sub_two_le_of_ratio_le {x y c σ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hσ2 : σ ≤ 2) (hxy : y ≤ c * x) : x ^ (σ - 2) ≤ c ^ (2 - σ) * y ^ (σ - 2) := by
  have h1 : y ^ (2 - σ) ≤ c ^ (2 - σ) * x ^ (2 - σ) := by
    rw [← Real.mul_rpow hc.le hx.le]; exact Real.rpow_le_rpow hy.le hxy (by linarith)
  have hp1 : 0 < y ^ (2 - σ) := Real.rpow_pos_of_pos hy _
  have hp2 : 0 < x ^ (2 - σ) := Real.rpow_pos_of_pos hx _
  rw [show σ - 2 = -(2 - σ) by ring, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  have hmul := mul_le_mul_of_nonneg_right h1
    (mul_nonneg (inv_nonneg.mpr hp1.le) (inv_nonneg.mpr hp2.le))
  field_simp [hp1.ne', hp2.ne'] at hmul ⊢; linarith

lemma rpow_sub_block_combine {ρ T γ β σ : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    ρ ^ ((2 - β) / γ) * T ^ ((2 - β) * (1 - 1 / γ)) * T ^ (σ - 2) =
      T ^ (σ - β) * (ρ / T) ^ ((2 - β) / γ) := by
  have hT_exp : T ^ ((2 - β) * (1 - 1 / γ)) * T ^ (σ - 2) =
      T ^ (σ - β) * T ^ (-((2 - β) / γ)) := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
  rw [mul_assoc, hT_exp, Real.rpow_neg hT.le, Real.div_rpow hρ.le hT.le, div_eq_mul_inv]; ring

lemma rpow_sub_block_combine' {ρ T γ β σ c : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    T ^ (σ - 2 / γ) * (ρ ^ (-β / γ) * T ^ (-β * (1 - 1 / γ))) * ρ ^ (2 / γ) * c ^ (-β) =
      c ^ (-β) * (T ^ (σ - β) * (ρ / T) ^ ((2 - β) / γ)) := by
  have h1 : ρ ^ (2 / γ) * ρ ^ (-β / γ) = ρ ^ ((2 - β) / γ) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  have h2 : T ^ (σ - 2 / γ) * T ^ (-β * (1 - 1 / γ)) =
      T ^ (σ - β) * T ^ (-((2 - β) / γ)) := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
  calc T ^ (σ - 2 / γ) * (ρ ^ (-β / γ) * T ^ (-β * (1 - 1 / γ))) * ρ ^ (2 / γ) * c ^ (-β)
      = c ^ (-β) * ((T ^ (σ - 2 / γ) * T ^ (-β * (1 - 1 / γ))) *
          (ρ ^ (2 / γ) * ρ ^ (-β / γ))) := by ring
    _ = c ^ (-β) * (T ^ (σ - β) * (ρ / T) ^ ((2 - β) / γ)) := by
        rw [h1, h2, Real.rpow_neg hT.le, Real.div_rpow hρ.le hT.le, div_eq_mul_inv]; ring

lemma sq_mul_rpow_step {γ ρ X : ℝ} (hρ : 0 ≤ ρ) (hX : 0 ≤ X) :
    (γ * ρ ^ (1 / γ) * X ^ (1 - 1 / γ)) ^ 2 = γ ^ 2 * ρ ^ (2 / γ) * X ^ (2 - 2 / γ) := by
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (ρ ^ _), ← Real.rpow_natCast (X ^ _),
    ← Real.rpow_mul hρ, ← Real.rpow_mul hX]; push_cast
  exact congrArg₂ (· * ·) (congrArg (γ ^ 2 * ·) (congrArg (ρ ^ ·) (by ring)))
    (congrArg (X ^ ·) (by ring))

lemma tau_to_T_rpow_le {τ T η β σ : ℝ} {K_blk : ℕ}
    (hτ : 0 < τ) (hT_ge : τ ≤ T) (hT_le : T ≤ max 1 (K_blk : ℝ) * τ) (hη : 0 ≤ η) :
    τ ^ (σ - β - η) ≤ (max 1 τ) ^ max 0 (η + β - σ) *
      (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) * T ^ (σ - β - η) := by
  have hT : 0 < T := hτ.trans_le hT_ge
  have hK1 : (1 : ℝ) ≤ max 1 (K_blk : ℝ) := le_max_left _ _
  rcases le_or_gt (σ - β - η) 0 with hexp_le | hexp_gt
  · have hneg : 0 ≤ η + β - σ := by linarith
    rw [max_eq_right hneg]
    have h2 := rpow_sub_two_le_of_ratio_le hτ hT (by positivity)
      (by linarith : 2 - (η + β - σ) ≤ 2) hT_le
    rw [show (2 - (η + β - σ)) - 2 = σ - β - η by ring,
      show 2 - (2 - (η + β - σ)) = η + β - σ by ring] at h2
    have h3 : (1 : ℝ) ≤ (max 1 τ) ^ (η + β - σ) := Real.one_le_rpow (le_max_left _ _) hneg
    have h4 : (max 1 (K_blk : ℝ)) ^ (η + β - σ) ≤ (max 1 (K_blk : ℝ)) ^ ((η + β - σ) + η) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    calc τ ^ (σ - β - η)
        ≤ 1 * ((max 1 (K_blk : ℝ)) ^ (η + β - σ) * T ^ (σ - β - η)) := by rwa [one_mul]
      _ ≤ (max 1 τ) ^ (η + β - σ) *
            ((max 1 (K_blk : ℝ)) ^ ((η + β - σ) + η) * T ^ (σ - β - η)) := by gcongr
      _ = _ := by ring
  · have h1 : τ ^ (σ - β - η) ≤ T ^ (σ - β - η) := Real.rpow_le_rpow hτ.le hT_ge hexp_gt.le
    have h2 : (1 : ℝ) ≤ (max 1 τ) ^ max 0 (η + β - σ) :=
      Real.one_le_rpow (le_max_left _ _) (le_max_left _ _)
    have h3 : (1 : ℝ) ≤ (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) :=
      Real.one_le_rpow hK1 (add_nonneg (le_max_left _ _) hη)
    calc τ ^ (σ - β - η) = 1 * 1 * τ ^ (σ - β - η) := by ring
      _ ≤ _ := by gcongr

omit [CompleteSpace E] in
lemma interior_deriv_bounds_of_le_two {τ C σ : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) (hσ2 : σ ≤ 2) :
    ∃ C_M > 0, ∀ {a c d : ℝ} {w : ℝ → E}, a < c → c < d → d ≤ a + τ → BlockReg C σ a (a + τ) w →
      let M := C * C_M * (c - a) ^ (σ - 2)
      (∀ r ∈ Ioo c d, ‖iteratedDeriv 2 w r‖ ≤ M) ∧
        (∀ r ∈ Ioo ((a + c) / 2) (a + τ),
          ‖deriv w r‖ ≤ M * (1 + (r - (a + c) / 2) ^ ((1 : ℝ) - 1))) := by
  let C_M := 1 + τ ^ (2 - σ) + (2 ^ max 0 (1 - σ) + 1) * τ
  refine ⟨C_M, by positivity, fun {a c d w} hac hcd hdτ ⟨_, _, hw_d1, hw_d2⟩ ↦ ?_⟩
  intro M
  have hca_pos : 0 < c - a := sub_pos.mpr hac
  have h1_le_ca : (1 : ℝ) ≤ τ ^ (2 - σ) * (c - a) ^ (σ - 2) := by
    calc (1 : ℝ) = (c - a) ^ (2 - σ) * (c - a) ^ (σ - 2) := by
          rw [← Real.rpow_add hca_pos, show (2 - σ) + (σ - 2) = 0 by ring, Real.rpow_zero]
      _ ≤ τ ^ (2 - σ) * (c - a) ^ (σ - 2) := by gcongr; linarith
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr_in : r ∈ Ioo a (a + τ) := ⟨hac.trans hr.1, hr.2.trans_le hdτ⟩
    have hr_pos : 0 < r - a := sub_pos.mpr hr_in.1
    have h1 : (1 : ℝ) ≤ τ ^ (2 - σ) * (r - a) ^ (σ - 2) := by
      calc (1 : ℝ) = (r - a) ^ (2 - σ) * (r - a) ^ (σ - 2) := by
            rw [← Real.rpow_add hr_pos, show (2 - σ) + (σ - 2) = 0 by ring, Real.rpow_zero]
        _ ≤ τ ^ (2 - σ) * (r - a) ^ (σ - 2) := by gcongr; linarith [hr_in.2]
    have hr_pow : (r - a) ^ (σ - 2) ≤ (c - a) ^ (σ - 2) :=
      Real.rpow_le_rpow_of_nonpos hca_pos (by linarith [hr.1]) (by linarith)
    have hCM1 : 1 + τ ^ (2 - σ) ≤ C_M := by
      dsimp [C_M]; linarith [show 0 ≤ (2 ^ max 0 (1 - σ) + 1) * τ by positivity]
    calc ‖iteratedDeriv 2 w r‖ ≤ C * (1 + (r - a) ^ (σ - 2)) := hw_d2 r hr_in
      _ ≤ C * ((1 + τ ^ (2 - σ)) * (r - a) ^ (σ - 2)) := by gcongr; linarith
      _ ≤ C * (C_M * (c - a) ^ (σ - 2)) := by gcongr
      _ = M := by dsimp [M]; ring
  · have hr_in : r ∈ Ioo a (a + τ) := ⟨by linarith [hac, hr.1], hr.2⟩
    have hd_bd : 1 + (r - a) ^ (σ - 1) ≤ C_M * (c - a) ^ (σ - 2) := by
      rcases le_or_gt σ 1 with hσ1 | hσ1
      · have hr_pow : (r - a) ^ (σ - 1) ≤ ((c - a) / 2) ^ (σ - 1) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hca_pos) (by linarith [hr.1]) (by linarith)
        have h2eq : ((c - a) / 2) ^ (σ - 1) = (2 : ℝ) ^ (1 - σ) * (c - a) ^ (σ - 1) := by
          rw [div_eq_mul_inv, Real.mul_rpow hca_pos.le (by norm_num), Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two, show -(σ - 1) = 1 - σ by ring, mul_comm]
        have hca_eq : (c - a) ^ (σ - 1) = (c - a) * (c - a) ^ (σ - 2) := by
          conv_lhs => rw [show σ - 1 = 1 + (σ - 2) by ring, Real.rpow_add hca_pos, Real.rpow_one]
        have h2le : (2 : ℝ) ^ (1 - σ) ≤ (2 : ℝ) ^ max 0 (1 - σ) := by
          rw [max_eq_right (by linarith)]
        have hca_tau : (c - a) ^ (σ - 1) ≤ τ * (c - a) ^ (σ - 2) := by
          rw [hca_eq]; gcongr; linarith
        have hCM2 : τ ^ (2 - σ) + 2 ^ max 0 (1 - σ) * τ ≤ C_M := by dsimp [C_M]; linarith
        have := mul_le_mul h2le hca_tau (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_right hCM2 (Real.rpow_nonneg hca_pos.le (σ - 2))
        linarith [h1_le_ca, hr_pow, h2eq]
      · have hr_pow : (r - a) ^ (σ - 1) ≤ τ ^ (σ - 1) :=
          Real.rpow_le_rpow (sub_pos.mpr hr_in.1).le (by linarith [hr_in.2]) (by linarith)
        have htau_eq : τ ^ (σ - 1) = τ * τ ^ (σ - 2) := by
          conv_lhs => rw [show σ - 1 = 1 + (σ - 2) by ring, Real.rpow_add hτ, Real.rpow_one]
        have htau_pow : τ ^ (σ - 2) ≤ (c - a) ^ (σ - 2) :=
          Real.rpow_le_rpow_of_nonpos hca_pos (by linarith) (by linarith)
        have hCM3 : τ ^ (2 - σ) + τ ≤ C_M := by
          have : 1 ≤ (2 : ℝ) ^ max 0 (1 - σ) := Real.one_le_rpow one_le_two (le_max_left _ _)
          dsimp [C_M]; nlinarith
        have := mul_le_mul_of_nonneg_left htau_pow hτ.le
        have := mul_le_mul_of_nonneg_right hCM3 (Real.rpow_nonneg hca_pos.le (σ - 2))
        linarith [h1_le_ca, hr_pow, htau_eq]
    calc ‖deriv w r‖ ≤ C * (1 + (r - a) ^ (σ - 1)) := hw_d1 r hr_in
      _ ≤ M * 1 := by dsimp [M]; have := mul_le_mul_of_nonneg_left hd_bd hC; linarith
      _ ≤ M * (1 + (r - (a + c) / 2) ^ ((1 : ℝ) - 1)) := by gcongr; simp

omit [CompleteSpace E] in
lemma blockReg_to_le_two {τ C σ a : ℝ} {w : ℝ → E} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hw : BlockReg C σ a (a + τ) w) :
    BlockReg (C * (1 + τ ^ max 0 (σ - 2) + τ ^ max 0 (σ - 1))) (min σ 2) a (a + τ) w := by
  let fac := 1 + τ ^ max 0 (σ - 2) + τ ^ max 0 (σ - 1)
  have hnn1 : 0 ≤ τ ^ max 0 (σ - 1) := Real.rpow_nonneg hτ.le _
  have hnn2 : 0 ≤ τ ^ max 0 (σ - 2) := Real.rpow_nonneg hτ.le _
  refine ⟨hw.1, hw.2.1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : 0 < x - a := sub_pos.mpr hx.1
    have h1 : 1 + (x - a) ^ (σ - 1) ≤ fac * (1 + (x - a) ^ (min σ 2 - 1)) := by
      rcases le_or_gt σ 2 with hσ2 | hσ2
      · rw [min_eq_left hσ2]; exact le_mul_of_one_le_left (by positivity) (by dsimp [fac]; linarith)
      · rw [min_eq_right hσ2.le]
        have hp1 : (x - a) ^ (σ - 1) ≤ τ ^ max 0 (σ - 1) := by
          rw [max_eq_right (by linarith)]
          exact Real.rpow_le_rpow hx0.le (by linarith [hx.2]) (by linarith)
        exact (show 1 + (x - a) ^ (σ - 1) ≤ fac by dsimp [fac]; linarith).trans
          (le_mul_of_one_le_right (by positivity)
            (by linarith [Real.rpow_nonneg hx0.le ((2 : ℝ) - 1)]))
    have := mul_le_mul_of_nonneg_left h1 hC
    linarith [hw.2.2.1 x hx]
  · have hx0 : 0 < x - a := sub_pos.mpr hx.1
    have h2 : 1 + (x - a) ^ (σ - 2) ≤ fac * (1 + (x - a) ^ (min σ 2 - 2)) := by
      rcases le_or_gt σ 2 with hσ2 | hσ2
      · rw [min_eq_left hσ2]; exact le_mul_of_one_le_left (by positivity) (by dsimp [fac]; linarith)
      · rw [min_eq_right hσ2.le]
        have hp2 : (x - a) ^ (σ - 2) ≤ τ ^ max 0 (σ - 2) := by
          rw [max_eq_right (by linarith)]
          exact Real.rpow_le_rpow hx0.le (by linarith [hx.2]) (by linarith)
        exact (show 1 + (x - a) ^ (σ - 2) ≤ fac by dsimp [fac]; linarith).trans
          (le_mul_of_one_le_right (by positivity)
            (by linarith [Real.rpow_nonneg hx0.le ((2 : ℝ) - 2)]))
    have := mul_le_mul_of_nonneg_left h2 hC
    linarith [hw.2.2.2 x hx]

lemma sum_step_integral_le_of_subset {t : ℕ → ℝ} {F : ℝ → ℝ} {S : Finset ℕ}
    {a m : ℕ} {c₀ d₀ : ℝ}
    (ha : 1 ≤ a) (hsub : ∀ j ∈ S, j ∈ Finset.Icc a m)
    (ht_mono : StrictMono t) (hc₀d₀ : c₀ ≤ d₀) (hc₀ : c₀ ≤ t (a - 1)) (hd₀ : t m ≤ d₀)
    (hF_int : IntervalIntegrable F volume c₀ d₀) (hF_nn : ∀ s ∈ Ioc c₀ d₀, 0 ≤ F s) :
    ∑ j ∈ S, ∫ s in t (j - 1)..t j, F s ≤ ∫ s in c₀..d₀, F s := by
  have h_sub_int : ∀ i j, a - 1 ≤ i → i ≤ j → j ≤ m → IntervalIntegrable F volume (t i) (t j) :=
    fun i j hi hij hjm ↦ by
      have hlo : c₀ ≤ t i := hc₀.trans (ht_mono.monotone hi)
      have hhi : t j ≤ d₀ := (ht_mono.monotone hjm).trans hd₀
      exact hF_int.mono_set (by
        rw [uIcc_of_le (ht_mono.monotone hij),
          uIcc_of_le (hlo.trans ((ht_mono.monotone hij).trans hhi))]
        exact Icc_subset_Icc hlo hhi)
  have hnn_j : ∀ j ∈ Finset.Icc a m, 0 ≤ ∫ s in t (j - 1)..t j, F s := fun j hj ↦ by
    have hjm := Finset.mem_Icc.mp hj
    rw [intervalIntegral.integral_of_le (ht_mono.monotone (by omega))]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hF_nn s
      ⟨lt_of_le_of_lt (hc₀.trans (ht_mono.monotone (by omega))) hs.1,
        hs.2.trans ((ht_mono.monotone hjm.2).trans hd₀)⟩
  have htele : ∀ k, a ≤ k → k ≤ m →
      ∑ j ∈ Finset.Icc a k, ∫ s in t (j - 1)..t j, F s = ∫ s in t (a - 1)..t k, F s := by
    intro k hak hkm
    induction k, hak using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      rw [show Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Nat.add_sub_cancel,
        ih (hkm.trans' (Nat.le_succ k)), add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (h_sub_int (a - 1) k le_rfl (by omega) (hkm.trans' (Nat.le_succ k)))
        (by simpa only [Nat.add_sub_cancel]
          using h_sub_int k (k + 1) (by omega) (Nat.le_succ k) hkm)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hnn_j j hj).trans ?_
  rcases lt_or_ge m a with hlt | ham
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, intervalIntegral.integral_of_le hc₀d₀]
    exact setIntegral_nonneg measurableSet_Ioc hF_nn
  · rw [htele m ham le_rfl]
    refine intervalIntegral.integral_mono_interval hc₀ (ht_mono.monotone (by omega)) hd₀ ?_ hF_int
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hF_nn s hs

lemma diag_step_le_of_le_two {τ γ β C σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∃ K > 0, ∀ {N ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      BlockReg C σ (((ℓ : ℝ) - 1) * τ) ((ℓ : ℝ) * τ) w →
      stepErrInt (symGradedNode τ γ N) β n n w ≤
        K * (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨K₁, hK₁, hfirst⟩ := norm_integral_first_step_eq_end (E := E) hτ hβ0 hβ1 hC hσ0
  obtain ⟨C_M, hCM, hderiv_int⟩ := interior_deriv_bounds_of_le_two (E := E) hτ hC hσ2
  let K₂ := (1 - β)⁻¹ * γ ^ (2 - β) * (C * C_M * (2 ^ (2 * γ + 1)) ^ (2 - σ))
  let K := max (K₁ * (1 + τ ^ (2 - σ))) K₂ + 1
  refine ⟨K, by positivity, fun {N ℓ n w} hN hℓ hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let a := ((ℓ : ℝ) - 1) * τ; let b := (ℓ : ℝ) * τ
  have h_ab : a + τ = b := by dsimp [a, b]; ring
  have hw' : BlockReg C σ a (a + τ) w := by rwa [h_ab]
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hρ_le_τ : ρ ≤ τ := by linarith [symGradedRho_le_half_tau hτ hγ hN]
  have hta : t (2 * ℓ * N) = a := symGradedNode_two_mul_mul τ hN hγ0.ne' ℓ
  have htb : t (2 * (ℓ + 1) * N) = b := by
    change symGradedNode τ γ N (2 * (ℓ + 1) * N) = b
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (ℓ + 1)]; dsimp [b]; push_cast; ring
  have hT_ge : ρ ≤ t n - a := symGradedRho_le_node_sub_block hτ hγ hN hn1
  have hT_pos : 0 < t n - a := hρ_pos.trans_le hT_ge
  rcases eq_or_lt_of_le hn1 with rfl | hn2_ge
  · have htn : t (2 * ℓ * N + 1) = a + ρ := by
      have hp := symGradedStep_delay_periodic τ hN hγ0.ne' ℓ
      rw [NumericalAnalysis.l1Step_def, Nat.add_sub_cancel] at hp
      dsimp [t, ρ] at hta hp ⊢; linarith
    change stepErrInt t β (2 * ℓ * N + 1) (2 * ℓ * N + 1) w ≤
      K * (t (2 * ℓ * N + 1) - a) ^ (σ - β) *
        (ρ / (t (2 * ℓ * N + 1) - a)) ^ min (σ + 1) ((2 - β) / γ)
    dsimp only [stepErrInt]
    rw [Nat.add_sub_cancel, hta, htn]
    have hab : a + ρ ≤ b := by dsimp [a, b]; linarith
    have hbd := hfirst hρ_pos hρ_le_τ hab
      (hw.1.mono (Icc_subset_Icc le_rfl hab)) hw.2.1 hw.2.2.1 hw.2.2.2
    rw [add_sub_cancel_left, div_self hρ_pos.ne', Real.one_rpow, mul_one]
    have hρ2 : ρ ^ (2 - β) ≤ τ ^ (2 - σ) * ρ ^ (σ - β) := by
      rw [show 2 - β = (2 - σ) + (σ - β) by ring, Real.rpow_add hρ_pos]; gcongr
    have hKle : K₁ * (1 + τ ^ (2 - σ)) ≤ K := le_trans (le_max_left _ _) (by linarith)
    exact (by linarith [mul_le_mul_of_nonneg_left hρ2 hK₁.le] :
      _ ≤ K₁ * (1 + τ ^ (2 - σ)) * ρ ^ (σ - β)).trans
      (mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hρ_pos.le _))
  · have hac : a < t (n - 1) := by rw [← hta]; exact strictMono_symGradedNode hτ hγ0 hN (by omega)
    have hcd : t (n - 1) < t n := strictMono_symGradedNode hτ hγ0 hN (by omega)
    have hdb : t n ≤ b := by rw [← htb]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone hn2
    obtain ⟨hd2_m, hd1_m⟩ := hderiv_int hac hcd (by dsimp [a, b] at hdb ⊢; linarith) hw'
    have hd1_m' : ∀ r ∈ Ioo ((a + t (n - 1)) / 2) b,
        ‖deriv w r‖ ≤ C * C_M * (t (n - 1) - a) ^ (σ - 2) *
          (1 + (r - (a + t (n - 1)) / 2) ^ ((1 : ℝ) - 1)) := by rwa [← h_ab]
    let M := C * C_M * (t (n - 1) - a) ^ (σ - 2)
    have hint := norm_integral_interior_eq_end (a := (a + t (n - 1)) / 2) (b := b)
      (hac := by linarith) hcd hdb hβ1 (by positivity)
      (hw.1.mono (Icc_subset_Icc hac.le hdb))
      (hw.2.1.mono (Ioo_subset_Ioo_left (by linarith))) hd2_m hd1_m'
    have hstep := symGradedStep_le hτ hγ hN hℓ hn1 hn2
    rw [NumericalAnalysis.l1Step_def] at hstep
    have hstep_pow : (t n - t (n - 1)) ^ (2 - β) ≤
        γ ^ (2 - β) * ρ ^ ((2 - β) / γ) * (t n - a) ^ ((2 - β) * (1 - 1 / γ)) := by
      refine (Real.rpow_le_rpow (sub_nonneg.mpr hcd.le) hstep (by linarith)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT_pos.le _),
        Real.mul_rpow hγ0.le (Real.rpow_nonneg hρ_pos.le _),
        ← Real.rpow_mul hρ_pos.le, ← Real.rpow_mul hT_pos.le]
      exact congrArg₂ (· * ·) (congrArg (γ ^ (2 - β) * ·) (congrArg (ρ ^ ·) (by ring)))
        (congrArg ((t n - a) ^ ·) (by ring))
    have htn1_pow := rpow_sub_two_le_of_ratio_le (sub_pos.mpr hac) hT_pos (by positivity) hσ2
      (node_sub_block_ratio_le hτ hγ hN hℓ hn2_ge hn2)
    have hrpow_min : (ρ / (t n - a)) ^ ((2 - β) / γ) ≤
        (ρ / (t n - a)) ^ min (σ + 1) ((2 - β) / γ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hρ_pos hT_pos) ((div_le_one hT_pos).mpr hT_ge)
        (min_le_right _ _)
    have hK2_le : K₂ ≤ K := le_trans (le_max_right _ _) (by linarith)
    have hM_le : M ≤ C * C_M * ((2 ^ (2 * γ + 1)) ^ (2 - σ) * (t n - a) ^ (σ - 2)) := by
      dsimp [M]; gcongr
    dsimp [stepErrInt, t, ρ] at hint hstep_pow hM_le hrpow_min ⊢
    calc _ ≤ (1 - β)⁻¹ * (symGradedNode τ γ N n - symGradedNode τ γ N (n - 1)) ^ (2 - β) * M := hint
      _ ≤ (1 - β)⁻¹ * (γ ^ (2 - β) * symGradedRho τ γ N ^ ((2 - β) / γ) *
            (symGradedNode τ γ N n - a) ^ ((2 - β) * (1 - 1 / γ))) *
            (C * C_M * ((2 ^ (2 * γ + 1)) ^ (2 - σ) *
              (symGradedNode τ γ N n - a) ^ (σ - 2))) := by gcongr
      _ = K₂ * ((symGradedNode τ γ N n - a) ^ (σ - β) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - a)) ^ ((2 - β) / γ)) := by
            dsimp [K₂]; rw [← rpow_sub_block_combine hρ_pos hT_pos]; ring
      _ ≤ K * (symGradedNode τ γ N n - a) ^ (σ - β) *
            (symGradedRho τ γ N / (symGradedNode τ γ N n - a)) ^ min (σ + 1) ((2 - β) / γ) := by
            rw [mul_assoc K]; gcongr

lemma first_step_lt_end_le_of_le_two {τ γ β C σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∃ K > 0, ∀ {N p ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ p → p ≤ ℓ →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N → 2 * p * N + 2 ≤ n →
      BlockReg C σ (((p : ℝ) - 1) * τ) ((p : ℝ) * τ) w →
      stepErrInt (symGradedNode τ γ N) β n (2 * p * N + 1) w ≤
        K * (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨K₁, hK₁, hfirst⟩ := norm_integral_first_step_lt_end (E := E) hτ hβ0 hβ1 hC hσ0
  let K := K₁ * (1 + τ ^ (2 - σ)) + 1
  refine ⟨K, by positivity, fun {N p ℓ n w} hN hp hpℓ hn1 _ hpn2 hw ↦ ?_⟩
  let a := ((p : ℝ) - 1) * τ; let b := (p : ℝ) * τ
  have hρ_pos : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  have hρ_le_τ : symGradedRho τ γ N ≤ τ := by linarith [symGradedRho_le_half_tau hτ hγ hN]
  have hta : symGradedNode τ γ N (2 * p * N) = a := symGradedNode_two_mul_mul τ hN hγ0.ne' p
  have hta1 : symGradedNode τ γ N (2 * p * N + 1) = a + symGradedRho τ γ N := by
    have hper := symGradedStep_delay_periodic τ hN hγ0.ne' p
    rw [NumericalAnalysis.l1Step_def, Nat.add_sub_cancel, hta] at hper; linarith
  have htwo_ρ : 2 * symGradedRho τ γ N ≤ symGradedNode τ γ N n - a := by
    rcases eq_or_lt_of_le hpℓ with rfl | hp_lt
    · rcases eq_or_lt_of_le hN with rfl | hN2
      · have hrho1 : symGradedRho τ γ 1 = τ / 2 := by
          rw [symGradedRho_def, Nat.cast_one, Real.one_rpow, mul_one]
        have h2p : 2 * (p + 1) * 1 = 2 * p * 1 + 2 := by ring
        have hmono := (strictMono_symGradedNode hτ hγ0 le_rfl).monotone (h2p ▸ hpn2)
        rw [symGradedNode_two_mul_mul τ le_rfl hγ0.ne' (p + 1)] at hmono
        dsimp [a]; push_cast at hmono; linarith
      · have hsub := symGradedNode_sub_block_eq τ hN hγ0.ne' p (by omega : 1 ≤ 2) hN2
        rw [hta, Nat.cast_ofNat] at hsub
        have h2γ : (2 : ℝ) ≤ (2 : ℝ) ^ γ := by
          simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hγ
        nlinarith [(strictMono_symGradedNode hτ hγ0 hN).monotone hpn2]
    · have hp1 : 2 * (p + 1) * N + 1 ≤ n := by have : p + 1 ≤ ℓ := hp_lt; nlinarith
      have hmono := (strictMono_symGradedNode hτ hγ0 hN).monotone hp1
      have hper := symGradedStep_delay_periodic τ hN hγ0.ne' (p + 1)
      rw [NumericalAnalysis.l1Step_def, Nat.add_sub_cancel,
        symGradedNode_two_mul_mul τ hN hγ0.ne' (p + 1)] at hper
      dsimp [a]; push_cast at hper; linarith
  have hT_pos : 0 < symGradedNode τ γ N n - a := by linarith
  have hab : a + symGradedRho τ γ N ≤ b := by dsimp [a, b]; linarith
  have hbd := hfirst hρ_pos hρ_le_τ hab (by linarith) (by linarith)
    (hw.1.mono (Icc_subset_Icc le_rfl hab)) hw.2.1 hw.2.2.1 hw.2.2.2
  have hρ3 : symGradedRho τ γ N ^ 3 ≤ τ ^ (2 - σ) * symGradedRho τ γ N ^ (σ + 1) := by
    rw [← Real.rpow_natCast, show ((3 : ℕ) : ℝ) = (2 - σ) + (σ + 1) by push_cast; ring,
      Real.rpow_add hρ_pos]; gcongr
  have hpow_comb : symGradedRho τ γ N ^ (σ + 1) * (symGradedNode τ γ N n - a) ^ (-β - 1) =
      (symGradedNode τ γ N n - a) ^ (σ - β) *
        (symGradedRho τ γ N / (symGradedNode τ γ N n - a)) ^ (σ + 1) := by
    rw [show -β - 1 = (σ - β) + -(σ + 1) by ring, Real.rpow_add hT_pos,
      Real.rpow_neg hT_pos.le, Real.div_rpow hρ_pos.le hT_pos.le, div_eq_mul_inv]; ring
  have hrpow_min : (symGradedRho τ γ N / (symGradedNode τ γ N n - a)) ^ (σ + 1) ≤
      (symGradedRho τ γ N / (symGradedNode τ γ N n - a)) ^ min (σ + 1) ((2 - β) / γ) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hρ_pos hT_pos) ((div_le_one hT_pos).mpr (by linarith))
      (min_le_left _ _)
  have hKle : K₁ * (1 + τ ^ (2 - σ)) ≤ K := by dsimp [K]; linarith
  dsimp [stepErrInt]; rw [hta, hta1, add_sub_cancel_left]
  refine hbd.trans ?_
  calc K₁ * (symGradedRho τ γ N ^ (σ + 1) + symGradedRho τ γ N ^ 3) *
        (symGradedNode τ γ N n - a) ^ (-β - 1)
      ≤ K₁ * (symGradedRho τ γ N ^ (σ + 1) + τ ^ (2 - σ) * symGradedRho τ γ N ^ (σ + 1)) *
          (symGradedNode τ γ N n - a) ^ (-β - 1) := by
        have hT_nn : 0 ≤ (symGradedNode τ γ N n - a) ^ (-β - 1) :=
          Real.rpow_nonneg hT_pos.le (-β - 1)
        gcongr
    _ = (K₁ * (1 + τ ^ (2 - σ))) * ((symGradedNode τ γ N n - a) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - a)) ^ (σ + 1)) := by
        rw [← hpow_comb]; ring
    _ ≤ K * (symGradedNode τ γ N n - a) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - a)) ^ min (σ + 1) ((2 - β) / γ) := by
        rw [mul_assoc K]; gcongr

lemma left_half_far_sum_le_of_le_two {τ γ β C σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∃ K > 0, ∀ {K_blk N p ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ p → p ≤ ℓ → ℓ ≤ K_blk →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      BlockReg C σ (((p : ℝ) - 1) * τ) ((p : ℝ) * τ) w →
      ∑ j ∈ (Finset.Icc (2 * p * N + 2) (min (n - 1) (2 * p * N + N))).filter
          (fun j ↦ symGradedNode τ γ N j - ((p : ℝ) - 1) * τ ≤
            (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) / 2),
        stepErrInt (symGradedNode τ γ N) β n j w ≤
        K * (max 1 (K_blk : ℝ)) ^ (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) +
            min (σ + 1) ((2 - β) / γ)) *
          (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_M, hCM, hderiv_int⟩ := interior_deriv_bounds_of_le_two (E := E) hτ hC hσ2
  obtain ⟨K_fh, hKfh, hfh⟩ := rpow_integral_first_half_bound hγ hβ0 hβ1 hσ0
  let η := min (σ + 1) ((2 - β) / γ)
  let C' := C * C_M * (2 ^ (2 * γ + 1)) ^ (2 - σ)
  let C_F := γ ^ 2 * C' * (2 ^ (2 * γ + 1)) ^ max 0 (σ - 2 / γ) * 2 ^ (β + 1)
  let K := β * C_F * K_fh * (max 1 τ) ^ max 0 (η + β - σ) + 1
  refine ⟨K, by positivity, fun {K_blk N p ℓ n w} hN hp hpℓ hℓK hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let a := ((p : ℝ) - 1) * τ; let b := (p : ℝ) * τ
  have h_ab : a + τ = b := by dsimp [a, b]; ring
  have hw' : BlockReg C σ a (a + τ) w := by rwa [h_ab]
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hta : t (2 * p * N) = a := symGradedNode_two_mul_mul τ hN hγ0.ne' p
  have htb : t (2 * (p + 1) * N) = b := by
    change symGradedNode τ γ N (2 * (p + 1) * N) = b
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (p + 1)]; dsimp [b]; push_cast; ring
  have hta1 : t (2 * p * N + 1) = a + ρ := by
    have hper := symGradedStep_delay_periodic τ hN hγ0.ne' p
    rw [NumericalAnalysis.l1Step_def, Nat.add_sub_cancel] at hper
    change t (2 * p * N + 1) - t (2 * p * N) = ρ at hper; linarith
  have hT_ge : ρ ≤ t n - a := symGradedRho_le_node_sub_block hτ hγ hN (by nlinarith)
  have hT_pos : 0 < t n - a := hρ_pos.trans_le hT_ge
  let S₁ := (Finset.Icc (2 * p * N + 2) (min (n - 1) (2 * p * N + N))).filter
    (fun j ↦ t j - a ≤ (t n - a) / 2)
  change ∑ j ∈ S₁, stepErrInt t β n j w ≤ _
  rcases S₁.eq_empty_or_nonempty with hS1 | ⟨j₀, hj₀⟩
  · rw [hS1, Finset.sum_empty]; positivity
  · have hj₀_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀).1
    let b' := min (t n - a) τ
    have hb'_pos : 0 < b' := lt_min hT_pos hτ
    have hb'_ge : ρ ≤ b' := by
      have h2p : 2 * (p + 1) * N = 2 * p * N + 2 * N := by ring
      have hlt : t (2 * p * N + 1) < t j₀ := strictMono_symGradedNode hτ hγ0 hN (by omega)
      have hle_b : t j₀ ≤ b := by
        rw [← htb]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
      exact le_min (by linarith [(Finset.mem_filter.mp hj₀).2])
        (by dsimp [a, b] at hle_b ⊢; linarith)
    let F : ℝ → ℝ := fun s ↦ C_F * ρ ^ (2 / γ) * (t n - a) ^ (-β - 1) * (s - a) ^ (σ - 2 / γ)
    have hstep_j : ∀ j ∈ S₁, stepErrInt t β n j w ≤ β * ∫ s in t (j - 1)..t j, F s := fun j hj ↦ by
      obtain ⟨hjS, hj_half⟩ := Finset.mem_filter.mp hj
      have hjm := Finset.mem_Icc.mp hjS
      have h2p : 2 * (p + 1) * N = 2 * p * N + 2 * N := by ring
      have hac : a < t (j - 1) := by rw [← hta]; exact strictMono_symGradedNode hτ hγ0 hN (by omega)
      have hcd : t (j - 1) < t j := strictMono_symGradedNode hτ hγ0 hN (by omega)
      have hdb : t j ≤ b := by
        rw [← htb]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
      have hjn : t j < t n := strictMono_symGradedNode hτ hγ0 hN (by omega)
      obtain ⟨hd2_m, hd1_m⟩ := hderiv_int hac hcd (by dsimp [a, b] at hdb ⊢; linarith) hw'
      have hd1_m' : ∀ r ∈ Ioo ((a + t (j - 1)) / 2) b,
          ‖deriv w r‖ ≤ C * C_M * (t (j - 1) - a) ^ (σ - 2) *
            (1 + (r - (a + t (j - 1)) / 2) ^ ((1 : ℝ) - 1)) := by rwa [← h_ab]
      have hF_int : IntervalIntegrable F volume (t (j - 1)) (t j) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hcd.le]
        exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun s hs ↦
          Or.inl (sub_ne_zero.mpr (ne_of_gt (hac.trans_le hs.1))))
      refine norm_integral_interior_lt_end_mono (a := (a + t (j - 1)) / 2) (b := b)
        (hac := by linarith) hcd hdb hjn hβ0 hβ1 (by positivity)
        (hw.1.mono (Icc_subset_Icc hac.le hdb))
        (hw.2.1.mono (Ioo_subset_Ioo_left (by linarith))) hd2_m hd1_m' hF_int fun s hs ↦ ?_
      have htj_pos : 0 < t j - a := sub_pos.mpr (hac.trans hcd)
      have hsa_pos : 0 < s - a := sub_pos.mpr (hac.trans hs.1)
      have hratio := node_sub_block_ratio_le hτ hγ hN (l := p) (j := j) hp (by omega) (by omega)
      have hM_le : C * C_M * (t (j - 1) - a) ^ (σ - 2) ≤ C' * (t j - a) ^ (σ - 2) := by
        have := mul_le_mul_of_nonneg_left (rpow_sub_two_le_of_ratio_le (sub_pos.mpr hac) htj_pos
          (by positivity) hσ2 hratio) (mul_nonneg hC hCM.le)
        dsimp [C']; linarith
      have hstep := symGradedStep_le hτ hγ hN (ℓ := p) (k := j) hp (by omega) (by omega)
      rw [NumericalAnalysis.l1Step_def] at hstep
      have hstep2 : (t j - t (j - 1)) ^ 2 ≤ γ ^ 2 * ρ ^ (2 / γ) * (t j - a) ^ (2 - 2 / γ) :=
        (pow_le_pow_left₀ (sub_nonneg.mpr hcd.le) hstep 2).trans_eq
          (sq_mul_rpow_step hρ_pos.le htj_pos.le)
      have htj_sa : (t j - a) ^ (σ - 2 / γ) ≤
          (2 ^ (2 * γ + 1)) ^ max 0 (σ - 2 / γ) * (s - a) ^ (σ - 2 / γ) := by
        rcases le_or_gt (σ - 2 / γ) 0 with hle | hgt
        · rw [max_eq_left hle, Real.rpow_zero, one_mul]
          exact Real.rpow_le_rpow_of_nonpos hsa_pos (by linarith [hs.2]) hle
        · rw [max_eq_right hgt.le, ← Real.mul_rpow (by positivity) hsa_pos.le]
          exact Real.rpow_le_rpow htj_pos.le
            (hratio.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity))) hgt.le
      have hTs_le : (t n - s) ^ (-β - 1) ≤ 2 ^ (β + 1) * (t n - a) ^ (-β - 1) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (half_pos hT_pos)
          (by linarith [hs.2, hj_half] : (t n - a) / 2 ≤ t n - s) (by linarith : -β - 1 ≤ 0)
        rwa [div_eq_mul_inv, Real.mul_rpow hT_pos.le (by norm_num), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, show -(-β - 1) = β + 1 by ring, mul_comm] at h1
      have hexp : (t j - a) ^ (2 - 2 / γ) * (t j - a) ^ (σ - 2) = (t j - a) ^ (σ - 2 / γ) := by
        rw [← Real.rpow_add htj_pos]; congr 1; ring
      have hTs_nn : 0 ≤ (t n - s) ^ (-β - 1) := Real.rpow_nonneg (by linarith [hs.2, hjn]) _
      dsimp [F, C_F]
      calc (t j - t (j - 1)) ^ 2 * (C * C_M * (t (j - 1) - a) ^ (σ - 2)) * (t n - s) ^ (-β - 1)
          ≤ (γ ^ 2 * ρ ^ (2 / γ) * (t j - a) ^ (2 - 2 / γ)) * (C' * (t j - a) ^ (σ - 2)) *
              (2 ^ (β + 1) * (t n - a) ^ (-β - 1)) := by gcongr
        _ = γ ^ 2 * C' * 2 ^ (β + 1) * ρ ^ (2 / γ) * (t n - a) ^ (-β - 1) *
              (t j - a) ^ (σ - 2 / γ) := by rw [← hexp]; ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left htj_sa
              (show 0 ≤ γ ^ 2 * C' * 2 ^ (β + 1) * ρ ^ (2 / γ) * (t n - a) ^ (-β - 1) by positivity)
            linarith [show γ ^ 2 * C' * 2 ^ (β + 1) * ρ ^ (2 / γ) * (t n - a) ^ (-β - 1) *
              ((2 ^ (2 * γ + 1)) ^ max 0 (σ - 2 / γ) * (s - a) ^ (σ - 2 / γ)) =
              γ ^ 2 * C' * (2 ^ (2 * γ + 1)) ^ max 0 (σ - 2 / γ) * 2 ^ (β + 1) *
              ρ ^ (2 / γ) * (t n - a) ^ (-β - 1) * (s - a) ^ (σ - 2 / γ) by ring]
    have hF_whole : IntervalIntegrable F volume (a + ρ) (a + b') := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun s hs ↦
        Or.inl (sub_ne_zero.mpr (ne_of_gt ?_)))
      have hs1 : a + ρ ≤ s := hs.1
      change a < s; linarith [hs1, hρ_pos]
    have hsum_F := sum_step_integral_le_of_subset (t := t) (F := F) (S := S₁)
      (a := 2 * p * N + 2) (m := min (n - 1) (2 * p * N + N))
      (c₀ := a + ρ) (d₀ := a + b') (by omega)
      (fun j hj ↦ (Finset.mem_filter.mp hj).1) (strictMono_symGradedNode hτ hγ0 hN)
      (by linarith) (by simp [hta1]) (by
        have h2p : 2 * (p + 1) * N = 2 * p * N + 2 * N := by ring
        have hle_n : t (min (n - 1) (2 * p * N + N)) ≤ t n :=
          (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
        have hle_b : t (min (n - 1) (2 * p * N + N)) ≤ b := by
          rw [← htb]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
        dsimp [b', a, b] at hle_b ⊢
        rw [← min_add_add_left, add_sub_cancel]
        exact le_min hle_n (by linarith))
      hF_whole (fun s hs ↦ by
        have hpos : 0 < s - a := by linarith [hs.1]
        dsimp [F]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _))
    have hint_shift : ∫ s in (a + ρ)..(a + b'), F s ≤
        C_F * (ρ ^ (2 / γ) * b' ^ (-β - 1) * ∫ u in ρ..b', u ^ (σ - 2 / γ)) := by
      dsimp [F]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (σ - 2 / γ)) a]
      simp only [add_sub_cancel_left]
      have hT_b' : (t n - a) ^ (-β - 1) ≤ b' ^ (-β - 1) :=
        Real.rpow_le_rpow_of_nonpos hb'_pos (min_le_left _ _) (by linarith)
      have hint_nn : 0 ≤ ∫ u in ρ..b', u ^ (σ - 2 / γ) := by
        rw [intervalIntegral.integral_of_le hb'_ge]
        exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
          Real.rpow_nonneg (by linarith [hu.1]) _
      calc C_F * ρ ^ (2 / γ) * (t n - a) ^ (-β - 1) * ∫ u in ρ..b', u ^ (σ - 2 / γ)
          ≤ C_F * ρ ^ (2 / γ) * b' ^ (-β - 1) * ∫ u in ρ..b', u ^ (σ - 2 / γ) := by gcongr
        _ = C_F * (ρ ^ (2 / γ) * b' ^ (-β - 1) * ∫ u in ρ..b', u ^ (σ - 2 / γ)) := by ring
    have hfh_bd := hfh hρ_pos hb'_ge
    have hKblk_ge1 : (1 : ℝ) ≤ max 1 (K_blk : ℝ) := le_max_left _ _
    have hη_nn : 0 ≤ η := le_min (by linarith) (div_nonneg (by linarith) hγ0.le)
    have hb'_to_T : b' ^ (σ - β) * (ρ / b') ^ η ≤
        (max 1 τ) ^ max 0 (η + β - σ) * (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) *
          (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η := by
      have hb'_eq : b' ^ (σ - β) * (ρ / b') ^ η = ρ ^ η * b' ^ (σ - β - η) := by
        rw [Real.div_rpow hρ_pos.le hb'_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hb'_pos.le, mul_left_comm, ← Real.rpow_add hb'_pos]
        exact congrArg (ρ ^ η * ·) (congrArg (b' ^ ·) (by ring))
      have hT_eq : (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η =
          ρ ^ η * (t n - a) ^ (σ - β - η) := by
        rw [Real.div_rpow hρ_pos.le hT_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hT_pos.le, mul_left_comm, ← Real.rpow_add hT_pos]
        exact congrArg (ρ ^ η * ·) (congrArg ((t n - a) ^ ·) (by ring))
      rcases eq_or_lt_of_le hpℓ with rfl | hp_lt
      · rw [show b' = t n - a from min_eq_left (node_sub_block_le_tau hτ hγ hN hn2)]
        have h1 : (1 : ℝ) ≤ (max 1 τ) ^ max 0 (η + β - σ) :=
          Real.one_le_rpow (le_max_left _ _) (le_max_left _ _)
        have h2 : (1 : ℝ) ≤ (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) :=
          Real.one_le_rpow hKblk_ge1 (add_nonneg (le_max_left _ _) hη_nn)
        calc (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η
            = 1 * 1 * ((t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η) := by ring
          _ ≤ (max 1 τ) ^ max 0 (η + β - σ) * (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) *
                ((t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η) := by gcongr
          _ = _ := by ring
      · have hp1 : 2 * (p + 1) * N ≤ n := by have : p + 1 ≤ ℓ := hp_lt; nlinarith
        have hT_ge_τ : τ ≤ t n - a := by
          have hm := (strictMono_symGradedNode hτ hγ0 hN).monotone hp1
          rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (p + 1)] at hm
          dsimp [a]; push_cast at hm; linarith
        have hT_le_Kτ : t n - a ≤ max 1 (K_blk : ℝ) * τ := by
          have hm := (strictMono_symGradedNode hτ hγ0 hN).monotone hn2
          rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (ℓ + 1)] at hm
          have hℓ1 : ((ℓ + 1 : ℕ) : ℝ) - 1 ≤ max 1 (K_blk : ℝ) := by
            push_cast
            linarith [show (ℓ : ℝ) ≤ (K_blk : ℝ) by exact_mod_cast hℓK,
              le_max_right (1 : ℝ) (K_blk : ℝ)]
          have hp_nn : (0 : ℝ) ≤ ((p : ℝ) - 1) * τ :=
            mul_nonneg (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp]) hτ.le
          dsimp [a]; nlinarith
        rw [hb'_eq, mul_assoc (_ * _), hT_eq, show b' = τ from min_eq_right hT_ge_τ]
        have := mul_le_mul_of_nonneg_left
          (tau_to_T_rpow_le (β := β) (σ := σ) hτ hT_ge_τ hT_le_Kτ hη_nn)
          (Real.rpow_nonneg hρ_pos.le η)
        linarith [show ρ ^ η * ((max 1 τ) ^ max 0 (η + β - σ) *
          (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) * (t n - a) ^ (σ - β - η)) =
          (max 1 τ) ^ max 0 (η + β - σ) * (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) *
          (ρ ^ η * (t n - a) ^ (σ - β - η)) by ring]
    have hKle : β * C_F * K_fh * (max 1 τ) ^ max 0 (η + β - σ) ≤ K := by dsimp [K]; linarith
    calc ∑ j ∈ S₁, stepErrInt t β n j w
        ≤ β * ∫ s in (a + ρ)..(a + b'), F s :=
          (Finset.sum_le_sum hstep_j).trans (by rw [← Finset.mul_sum]; gcongr)
      _ ≤ (β * C_F * K_fh) * (b' ^ (σ - β) * (ρ / b') ^ η) := by
          have := mul_le_mul_of_nonneg_left (hint_shift.trans
            (mul_le_mul_of_nonneg_left hfh_bd (by positivity))) hβ0.le
          linarith
      _ ≤ (β * C_F * K_fh * (max 1 τ) ^ max 0 (η + β - σ)) *
            ((max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) *
              (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η) := by
          have := mul_le_mul_of_nonneg_left hb'_to_T (by positivity : 0 ≤ β * C_F * K_fh)
          linarith [show β * C_F * K_fh * ((max 1 τ) ^ max 0 (η + β - σ) *
            (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) *
            (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η) =
            (β * C_F * K_fh * (max 1 τ) ^ max 0 (η + β - σ)) *
            ((max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) *
              (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η) by ring]
      _ ≤ K * (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) *
            (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η := by
          rw [mul_assoc K, mul_assoc K]; gcongr

lemma left_half_close_sum_le_of_le_two {τ γ β C σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ2 : σ ≤ 2) :
    ∃ K > 0, ∀ {N p ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ p → p ≤ ℓ →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      BlockReg C σ (((p : ℝ) - 1) * τ) ((p : ℝ) * τ) w →
      ∑ j ∈ (Finset.Icc (2 * p * N + 2) (min (n - 1) (2 * p * N + N))).filter
          (fun j ↦ ¬(symGradedNode τ γ N j - ((p : ℝ) - 1) * τ ≤
            (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) / 2)),
        stepErrInt (symGradedNode τ γ N) β n j w ≤
        K * (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_M, hCM, hderiv_int⟩ := interior_deriv_bounds_of_le_two (E := E) hτ hC hσ2
  let η := min (σ + 1) ((2 - β) / γ)
  let C_F := γ ^ 2 * (C * C_M * (2 ^ (2 * γ + 2)) ^ (2 - σ))
  let K₂a := C_F * (γ * 2 ^ (1 - γ)) ^ (-β)
  let K₂b := C_F * (γ * ((τ / 2) * (1 / 2) ^ γ) ^ (1 - 1 / γ) * τ ^ (-(1 - 1 / γ))) ^ (-β)
  let K := max K₂a K₂b + 1
  refine ⟨K, by positivity, fun {N p ℓ n w} hN hp hpℓ hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let a := ((p : ℝ) - 1) * τ; let b := (p : ℝ) * τ
  have h_ab : a + τ = b := by dsimp [a, b]; ring
  have hw' : BlockReg C σ a (a + τ) w := by rwa [h_ab]
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hta : t (2 * p * N) = a := symGradedNode_two_mul_mul τ hN hγ0.ne' p
  have htb : t (2 * (p + 1) * N) = b := by
    change symGradedNode τ γ N (2 * (p + 1) * N) = b
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (p + 1)]; dsimp [b]; push_cast; ring
  have hT_ge : ρ ≤ t n - a := symGradedRho_le_node_sub_block hτ hγ hN (by nlinarith)
  have hT_pos : 0 < t n - a := hρ_pos.trans_le hT_ge
  let S₂ := (Finset.Icc (2 * p * N + 2) (min (n - 1) (2 * p * N + N))).filter
    (fun j ↦ ¬(t j - a ≤ (t n - a) / 2))
  change ∑ j ∈ S₂, stepErrInt t β n j w ≤ _
  rcases S₂.eq_empty_or_nonempty with hS2 | ⟨j₀, hj₀⟩
  · rw [hS2, Finset.sum_empty]; positivity
  · obtain ⟨hj₀S, hj₀_gt⟩ := Finset.mem_filter.mp hj₀
    have hj₀m := Finset.mem_Icc.mp hj₀S
    have hp_eq : p = ℓ := by
      by_contra hne
      have hp_lt : p < ℓ := lt_of_le_of_ne hpℓ hne
      have hj₀_le : t j₀ ≤ a + τ / 2 := by
        rw [← symGradedNode_midpoint_eq hN hγ0.ne' p]
        exact (strictMono_symGradedNode hτ hγ0 hN).monotone (hj₀m.2.trans (min_le_right _ _))
      have hT_ge_τ : τ ≤ t n - a := by
        have hp1 : 2 * (p + 1) * N ≤ n := by have : p + 1 ≤ ℓ := hp_lt; nlinarith
        have hm := (strictMono_symGradedNode hτ hγ0 hN).monotone hp1
        rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (p + 1)] at hm
        dsimp [a]; push_cast at hm; linarith
      apply hj₀_gt; linarith
    subst hp_eq
    let M₀ := C_F * ρ ^ (2 / γ) * (t n - a) ^ (σ - 2 / γ)
    have hstep_j : ∀ j ∈ S₂, stepErrInt t β n j w ≤
        β * M₀ * ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) := fun j hj ↦ by
      obtain ⟨hjS, hj_gt⟩ := Finset.mem_filter.mp hj
      have hjm := Finset.mem_Icc.mp hjS
      have h2p : 2 * (p + 1) * N = 2 * p * N + 2 * N := by ring
      have hac : a < t (j - 1) := by rw [← hta]; exact strictMono_symGradedNode hτ hγ0 hN (by omega)
      have hcd : t (j - 1) < t j := strictMono_symGradedNode hτ hγ0 hN (by omega)
      have hdb : t j ≤ b := by
        rw [← htb]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
      have hjn : t j < t n := strictMono_symGradedNode hτ hγ0 hN (by omega)
      obtain ⟨hd2_m, hd1_m⟩ := hderiv_int hac hcd (by dsimp [a, b] at hdb ⊢; linarith) hw'
      have hd1_m' : ∀ r ∈ Ioo ((a + t (j - 1)) / 2) b,
          ‖deriv w r‖ ≤ C * C_M * (t (j - 1) - a) ^ (σ - 2) *
            (1 + (r - (a + t (j - 1)) / 2) ^ ((1 : ℝ) - 1)) := by rwa [← h_ab]
      have hint := norm_integral_interior_lt_end_const (a := (a + t (j - 1)) / 2) (b := b)
        (hac := by linarith) hcd hdb hjn hβ0 hβ1 (by positivity)
        (hw.1.mono (Icc_subset_Icc hac.le hdb))
        (hw.2.1.mono (Ioo_subset_Ioo_left (by linarith))) hd2_m hd1_m'
      have htj_pos : 0 < t j - a := sub_pos.mpr (hac.trans hcd)
      have hratio := node_sub_block_ratio_le hτ hγ hN (l := p) (j := j) hp (by omega) (by omega)
      have hT_le_tj1 : t n - a ≤ 2 ^ (2 * γ + 2) * (t (j - 1) - a) := by
        have h2pow : (2 : ℝ) ^ (2 * γ + 2) = 2 * 2 ^ (2 * γ + 1) := by
          rw [show 2 * γ + 2 = 1 + (2 * γ + 1) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
        change t j - a ≤ 2 ^ (2 * γ + 1) * (t (j - 1) - a) at hratio
        have hgt_half : (t n - a) / 2 < t j - a := not_le.mp hj_gt
        have := mul_le_mul_of_nonneg_left hratio zero_le_two
        rw [h2pow]; linarith
      have hM_le : C * C_M * (t (j - 1) - a) ^ (σ - 2) ≤
          C * C_M * (2 ^ (2 * γ + 2)) ^ (2 - σ) * (t n - a) ^ (σ - 2) := by
        have := mul_le_mul_of_nonneg_left
          (rpow_sub_two_le_of_ratio_le (sub_pos.mpr hac) hT_pos (by positivity) hσ2 hT_le_tj1)
          (mul_nonneg hC hCM.le)
        linarith
      have hstep := symGradedStep_le hτ hγ hN (ℓ := p) (k := j) hp (by omega) (by omega)
      rw [NumericalAnalysis.l1Step_def] at hstep
      have hstep2 : (t j - t (j - 1)) ^ 2 ≤ γ ^ 2 * ρ ^ (2 / γ) * (t n - a) ^ (2 - 2 / γ) := by
        have h1 : (t j - a) ^ (1 - 1 / γ) ≤ (t n - a) ^ (1 - 1 / γ) :=
          Real.rpow_le_rpow htj_pos.le (by linarith) (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ))
        have hstep_n : t j - t (j - 1) ≤ γ * ρ ^ (1 / γ) * (t n - a) ^ (1 - 1 / γ) :=
          hstep.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        exact (pow_le_pow_left₀ (sub_nonneg.mpr hcd.le) hstep_n 2).trans_eq
          (sq_mul_rpow_step hρ_pos.le hT_pos.le)
      have hexp : (t n - a) ^ (2 - 2 / γ) * (t n - a) ^ (σ - 2) = (t n - a) ^ (σ - 2 / γ) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      have hcoeff : (t j - t (j - 1)) ^ 2 * (C * C_M * (t (j - 1) - a) ^ (σ - 2)) ≤ M₀ := by
        dsimp [M₀, C_F]
        calc (t j - t (j - 1)) ^ 2 * (C * C_M * (t (j - 1) - a) ^ (σ - 2))
            ≤ (γ ^ 2 * ρ ^ (2 / γ) * (t n - a) ^ (2 - 2 / γ)) *
                (C * C_M * (2 ^ (2 * γ + 2)) ^ (2 - σ) * (t n - a) ^ (σ - 2)) := by gcongr
          _ = _ := by rw [← hexp]; ring
      have hint_nn : 0 ≤ ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) := by
        rw [intervalIntegral.integral_of_le hcd.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          Real.rpow_nonneg (by linarith [hs.2, hjn]) _
      exact hint.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hβ0.le) hint_nn)
    have hrpow_min : (ρ / (t n - a)) ^ ((2 - β) / γ) ≤ (ρ / (t n - a)) ^ η :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hρ_pos hT_pos) ((div_le_one hT_pos).mpr hT_ge)
        (min_le_right _ _)
    have htail : M₀ * (β * ∑ j ∈ S₂, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1)) ≤
        max K₂a K₂b * (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η := by
      rcases le_or_gt n (2 * p * N + N) with hn_left | hn_right
      · have htn1_lt : t (n - 1) < t n := strictMono_symGradedNode hτ hγ0 hN (by omega)
        have ha_le_tn1 : a ≤ t (n - 1) := by
          rw [← hta]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
        have hF2_int : IntervalIntegrable (fun s ↦ (t n - s) ^ (-β - 1)) volume a (t (n - 1)) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le ha_le_tn1]
          exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
            Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt htn1_lt)))
        have hsum_int := sum_step_integral_le_of_subset (t := t)
          (F := fun s ↦ (t n - s) ^ (-β - 1)) (S := S₂)
          (a := 2 * p * N + 2) (m := min (n - 1) (2 * p * N + N))
          (c₀ := a) (d₀ := t (n - 1)) (by omega)
          (fun j hj ↦ (Finset.mem_filter.mp hj).1) (strictMono_symGradedNode hτ hγ0 hN)
          ha_le_tn1 (by rw [← hta]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega))
          ((strictMono_symGradedNode hτ hγ0 hN).monotone (by omega))
          hF2_int (fun s hs ↦ Real.rpow_nonneg (by linarith [hs.2, htn1_lt]) _)
        have hint_eq := integral_sub_rpow_neg_sub_one_eq
          (c := a) (d := t (n - 1)) (T := t n) hβ0.ne' ha_le_tn1 htn1_lt
        have hstep_ge := left_half_step_ge hτ hγ hN (by omega) hn_left
        have hpow_neg : (t n - t (n - 1)) ^ (-β) ≤
            (γ * 2 ^ (1 - γ)) ^ (-β) * ρ ^ (-β / γ) * (t n - a) ^ (-β * (1 - 1 / γ)) := by
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) hstep_ge (by linarith)).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT_pos.le _),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ_pos.le _),
            ← Real.rpow_mul hρ_pos.le, ← Real.rpow_mul hT_pos.le]
          exact congrArg₂ (· * ·)
            (congrArg ((γ * 2 ^ (1 - γ)) ^ (-β) * ·) (congrArg (ρ ^ ·) (by ring)))
            (congrArg ((t n - a) ^ ·) (by ring))
        have hint_bd : β * ∑ j ∈ S₂, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) ≤
            (γ * 2 ^ (1 - γ)) ^ (-β) * ρ ^ (-β / γ) * (t n - a) ^ (-β * (1 - 1 / γ)) := by
          refine (?_ : _ ≤ (t n - t (n - 1)) ^ (-β)).trans hpow_neg
          calc β * ∑ j ∈ S₂, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1)
              ≤ β * ∫ s in a..t (n - 1), (t n - s) ^ (-β - 1) := by gcongr
            _ = (t n - t (n - 1)) ^ (-β) - (t n - a) ^ (-β) := by rw [hint_eq]; field_simp [hβ0.ne']
            _ ≤ (t n - t (n - 1)) ^ (-β) := sub_le_self _ (Real.rpow_nonneg hT_pos.le _)
        have hK2a : K₂a ≤ max K₂a K₂b := le_max_left _ _
        have hrc_a := rpow_sub_block_combine' (σ := σ) (γ := γ) (β := β)
          hρ_pos hT_pos (c := γ * 2 ^ (1 - γ))
        calc M₀ * (β * ∑ j ∈ S₂, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1))
            ≤ M₀ * ((γ * 2 ^ (1 - γ)) ^ (-β) * ρ ^ (-β / γ) * (t n - a) ^ (-β * (1 - 1 / γ))) :=
              mul_le_mul_of_nonneg_left hint_bd (by dsimp [M₀]; positivity)
          _ = C_F * ((t n - a) ^ (σ - 2 / γ) *
                (ρ ^ (-β / γ) * (t n - a) ^ (-β * (1 - 1 / γ))) *
                ρ ^ (2 / γ) * (γ * 2 ^ (1 - γ)) ^ (-β)) := by dsimp [M₀]; ring
          _ = K₂a * ((t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ ((2 - β) / γ)) := by
              rw [hrc_a]; dsimp [K₂a]; ring
          _ ≤ max K₂a K₂b * (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η := by
              rw [mul_assoc (max K₂a K₂b)]; gcongr
      · let d_mid := a + τ / 2
        have hd_eq : t (2 * p * N + N) = d_mid := symGradedNode_midpoint_eq hN hγ0.ne' p
        have hmid_lt : d_mid < t n := by
          rw [← hd_eq]; exact strictMono_symGradedNode hτ hγ0 hN hn_right
        have ha_le_mid : a ≤ d_mid := by dsimp [d_mid]; linarith
        have hF2_int : IntervalIntegrable (fun s ↦ (t n - s) ^ (-β - 1)) volume a d_mid := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le ha_le_mid]
          exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
            Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt hmid_lt)))
        have hsum_int := sum_step_integral_le_of_subset (t := t)
          (F := fun s ↦ (t n - s) ^ (-β - 1)) (S := S₂)
          (a := 2 * p * N + 2) (m := min (n - 1) (2 * p * N + N))
          (c₀ := a) (d₀ := d_mid) (by omega)
          (fun j hj ↦ (Finset.mem_filter.mp hj).1) (strictMono_symGradedNode hτ hγ0 hN)
          ha_le_mid (by rw [← hta]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega))
          (by rw [← hd_eq]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega))
          hF2_int (fun s hs ↦ Real.rpow_nonneg (by linarith [hs.2, hmid_lt]) _)
        have hint_eq := integral_sub_rpow_neg_sub_one_eq
          (c := a) (d := d_mid) (T := t n) hβ0.ne' ha_le_mid hmid_lt
        have h2l : (2 * p + 1) * N = 2 * p * N + N ∧ (2 * p + 2) * N = 2 * p * N + 2 * N ∧
            (2 + 2 * p) * N = 2 * p * N + 2 * N ∧ 2 * (p + 1) * N = 2 * p * N + 2 * N := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
        obtain ⟨_, hge_mid, _⟩ := right_half_geom hτ hγ hN
          (l := p) (j := 2 * p * N + N + 1) (by omega) (by omega)
        have hb_mid1 : (τ / 2) * (1 / 2) ^ γ ≤ b - t (2 * p * N + N + 1) := by
          have hdiff := symGradedNode_eq_right_half τ γ hN
            (m := p) (p := 2 * p) (n := 2 * p * N + N + 1) rfl (by omega) (by omega)
          rw [show (2 + 2 * p) * N - (2 * p * N + N + 1) = N - 1 by omega] at hdiff
          have hhalf : (1 / 2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
            rw [div_le_div_iff₀ zero_lt_two (by exact_mod_cast hN), one_mul]
            exact_mod_cast show N ≤ (N - 1) * 2 by omega
          have hpow := Real.rpow_le_rpow (by norm_num) hhalf hγ0.le
          rw [show (↑(2 * p) : ℝ) / 2 * τ = b by dsimp [b]; push_cast; ring] at hdiff
          change t (2 * p * N + N + 1) = -(τ / 2) * (↑(N - 1) / ↑N) ^ γ + b at hdiff
          nlinarith
        let c_mid := γ * ((τ / 2) * (1 / 2) ^ γ) ^ (1 - 1 / γ)
        have hmid_gap : c_mid * ρ ^ (1 / γ) ≤ t n - d_mid := by
          have h1 : ((τ / 2) * (1 / 2) ^ γ) ^ (1 - 1 / γ) ≤
              (b - t (2 * p * N + N + 1)) ^ (1 - 1 / γ) :=
            Real.rpow_le_rpow (by positivity) hb_mid1 (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ))
          have hmono := (strictMono_symGradedNode hτ hγ0 hN).monotone hn_right
          rw [Nat.add_sub_cancel] at hge_mid
          change γ * ρ ^ (1 / γ) * (b - t (2 * p * N + N + 1)) ^ (1 - 1 / γ) ≤
            t (2 * p * N + N + 1) - t (2 * p * N + N) at hge_mid
          rw [hd_eq] at hge_mid
          change t (2 * p * N + N + 1) ≤ t n at hmono
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ γ * ρ ^ (1 / γ))
          dsimp [c_mid]; linarith
        have hpow_neg : (t n - d_mid) ^ (-β) ≤ c_mid ^ (-β) * ρ ^ (-β / γ) := by
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) hmid_gap (by linarith)).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ_pos.le _),
            ← Real.rpow_mul hρ_pos.le]
          exact congrArg (c_mid ^ (-β) * ·) (congrArg (ρ ^ ·) (by ring))
        have h1_le_tau :
            (1 : ℝ) ≤ (τ ^ (-(1 - 1 / γ))) ^ (-β) * (t n - a) ^ (-β * (1 - 1 / γ)) := by
          have h1 : τ ^ (-β * (1 - 1 / γ)) ≤ (t n - a) ^ (-β * (1 - 1 / γ)) :=
            Real.rpow_le_rpow_of_nonpos hT_pos (node_sub_block_le_tau hτ hγ hN hn2)
              (mul_nonpos_of_nonpos_of_nonneg (by linarith)
                (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ)))
          rw [← Real.rpow_mul hτ.le, show -(1 - 1 / γ) * -β = β * (1 - 1 / γ) by ring]
          calc (1 : ℝ) = τ ^ (β * (1 - 1 / γ)) * τ ^ (-β * (1 - 1 / γ)) := by
                rw [← Real.rpow_add hτ,
                  show β * (1 - 1 / γ) + -β * (1 - 1 / γ) = 0 by ring, Real.rpow_zero]
            _ ≤ τ ^ (β * (1 - 1 / γ)) * (t n - a) ^ (-β * (1 - 1 / γ)) := by gcongr
        have hint_bd : β * ∑ j ∈ S₂, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) ≤
            (t n - d_mid) ^ (-β) := by
          calc β * ∑ j ∈ S₂, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1)
              ≤ β * ∫ s in a..d_mid, (t n - s) ^ (-β - 1) := by gcongr
            _ = (t n - d_mid) ^ (-β) - (t n - a) ^ (-β) := by rw [hint_eq]; field_simp [hβ0.ne']
            _ ≤ (t n - d_mid) ^ (-β) := sub_le_self _ (Real.rpow_nonneg hT_pos.le _)
        have hK2b : K₂b ≤ max K₂a K₂b := le_max_right _ _
        have hK2b_eq : C_F * (c_mid ^ (-β) * (τ ^ (-(1 - 1 / γ))) ^ (-β)) = K₂b := by
          dsimp [K₂b, c_mid]; rw [← Real.mul_rpow (by positivity) (by positivity)]
        have hprod_bd : β * ∑ j ∈ S₂, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) ≤
            (c_mid ^ (-β) * ρ ^ (-β / γ)) *
              ((τ ^ (-(1 - 1 / γ))) ^ (-β) * (t n - a) ^ (-β * (1 - 1 / γ))) :=
          (hint_bd.trans hpow_neg).trans
            (le_mul_of_one_le_right (by positivity) h1_le_tau)
        calc M₀ * (β * ∑ j ∈ S₂, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1))
            ≤ (C_F * ρ ^ (2 / γ) * (t n - a) ^ (σ - 2 / γ)) *
                ((c_mid ^ (-β) * ρ ^ (-β / γ)) *
                  ((τ ^ (-(1 - 1 / γ))) ^ (-β) * (t n - a) ^ (-β * (1 - 1 / γ)))) := by
              dsimp [M₀]; gcongr
          _ = K₂b * ((t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ ((2 - β) / γ)) := by
              have hrc := rpow_sub_block_combine' (σ := σ) (γ := γ) (β := β) hρ_pos hT_pos (c := 1)
              rw [Real.one_rpow, mul_one, one_mul] at hrc
              rw [← hK2b_eq, ← hrc]; ring
          _ ≤ max K₂a K₂b * (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η := by
              rw [mul_assoc (max K₂a K₂b)]; gcongr
    have hKle : max K₂a K₂b ≤ K := by dsimp [K]; linarith
    calc ∑ j ∈ S₂, stepErrInt t β n j w
        ≤ M₀ * (β * ∑ j ∈ S₂, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1)) :=
          (Finset.sum_le_sum hstep_j).trans (by rw [← Finset.mul_sum]; linarith)
      _ ≤ max K₂a K₂b * (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η := htail
      _ ≤ K * (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ η := by gcongr

end BlockError

end Papers.arxiv_2609_33406
