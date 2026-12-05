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

public import PaperLib.NumericalAnalysis.TimeIntegration.FractionalL1
public import Papers.arxiv_2609_33406.GradedMesh

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2609_33406.SingularQuadrature

/-!
# Local Stability Barrier Theory for the L1 Discrete Fractional Derivative

Formalizes Section 4.1 (*Stability properties of the L1 discrete fractional derivative operator*)
of Dakang Cen, Caixia Ou, Seakweng Vong, and Zhibo Wang, *Some new numerical schemes for delay
sub-diffusion equations via the idea of symmetry*, `arXiv:2609.33406v1`:
`sum_l1CompKernelG_symGraded_le`, `l1CaputoDiff_sum_l1CompKernelG_symGraded`, `localBarrierM`,
`theorem_M_case_le_beta_sub_one`, `localBarrierSingle`, `localBarrier_case_two`,
`localBarrier_case_three`, `theorem_M_case_four`, `theorem_M`, `localKernelB`, and
`localKernelB_le_localBarrierM`.

## Formalization Notes

- In `Lemma lem-B` and `Lemma lem-BM` of `arXiv:2609.33406v1`, using $A_0^{(n)} = \rho_n^{-\beta}$
  instead of $\rho_n^{-\beta} / \Gamma(2 - \beta)$ introduces a spurious $\Gamma(2 - \beta)$ factor;
  the exact identity is $\bar\partial_t^\beta B^n = \mathrm{g}^n$.
- In Eq. `(definition_B)`, each summand is truncated to $0$ for $s \le (l - 1)\tau$ with local
  cutoff at $2 l N + d_0$ (`localBarrierSingle`) so $\mathbf{B}^{2N} = 0$ holds on one global
  sequence; in `Lemma case-4`, $V^0 = 0$ is repaired to $V^{2N} = 0$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2609_33406

/-- Block index containment for `r ≥ 1` relative to block size `2 * N`. -/
lemma div_two_mul_bounds {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    2 * ((r - 1) / (2 * N)) * N + 1 ≤ r ∧ r ≤ 2 * (((r - 1) / (2 * N)) + 1) * N := by
  have h2N : 0 < 2 * N := by omega
  have h1 := Nat.div_mul_le_self (r - 1) (2 * N)
  have h2 := Nat.lt_div_mul_add h2N (a := r - 1)
  have h3 : (r - 1) / (2 * N) * (2 * N) = 2 * ((r - 1) / (2 * N)) * N := by ring
  have h4 : 2 * (((r - 1) / (2 * N)) + 1) * N = 2 * ((r - 1) / (2 * N)) * N + 2 * N := by ring
  exact ⟨by omega, by omega⟩

/-- Exact block index `(j - 1) / (2 * N) = p` when `2 * p * N + 1 ≤ j ≤ 2 * (p + 1) * N`. -/
lemma div_two_mul_eq_block {N p j : ℕ} (hN : 1 ≤ N)
    (h1 : 2 * p * N + 1 ≤ j) (h2 : j ≤ 2 * (p + 1) * N) : (j - 1) / (2 * N) = p := by
  have h2N : 0 < 2 * N := by omega
  have h3 : 2 * (p + 1) * N = 2 * p * N + 2 * N := by ring
  have hcomm : 2 * N * p = 2 * p * N := by ring
  have h4 : j - 1 = 2 * N * p + (j - 1 - 2 * p * N) := by omega
  rw [h4, Nat.mul_add_div h2N, Nat.div_eq_of_lt (by omega), add_zero]

/-! ### 1. Normalized Complementary Kernel `G` Properties on `symGradedNode` -/

/-- Normalized complementary kernel sum bound on `symGradedNode`:
`Γ(2 - β) * ρ_n ^ β * ∑_{j = 2N + 1}^n G_{n,j} ≤ t_n ^ β / Γ(1 + β)`. -/
theorem sum_l1CompKernelG_symGraded_le {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {N n : ℕ} (hN : 1 ≤ N) (hn : 2 * N + 1 ≤ n) :
    Real.Gamma (2 - β) * NumericalAnalysis.l1Step (symGradedNode τ γ N) n ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) n,
          NumericalAnalysis.l1CompKernelG (symGradedNode τ γ N) β (2 * N) n j ≤
      symGradedNode τ γ N n ^ β / Real.Gamma (1 + β) := by
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  rw [NumericalAnalysis.l1Step_def, Finset.mul_sum,
    Finset.sum_congr rfl fun _ _ ↦ NumericalAnalysis.mul_l1CompKernelG_eq_l1CompKernelP hβ1 ht]
  simpa [symGradedNode_two_mul τ hN hγ.ne'] using
    NumericalAnalysis.sum_l1CompKernelP_le hβ0 hβ1 ht (by omega : 2 * N ≤ n)

/-- Exact discrete L1 Caputo difference of the complementary-kernel sum
`B^m = Γ(2 - β) * ρ_m ^ β * ∑_{j = 2N + 1}^m G_{m,j} g^j` with `B^{2N} = 0` on `symGradedNode`. -/
theorem l1CaputoDiff_sum_l1CompKernelG_symGraded {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hβ1 : β < 1) {N n : ℕ} (hN : 1 ≤ N) (hn : 2 * N + 1 ≤ n) {B g : ℕ → ℝ}
    (hB0 : B (2 * N) = 0)
    (hB : ∀ m ∈ Finset.Icc (2 * N + 1) n,
      B m = Real.Gamma (2 - β) * NumericalAnalysis.l1Step (symGradedNode τ γ N) m ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) m,
          NumericalAnalysis.l1CompKernelG (symGradedNode τ γ N) β (2 * N) m j * g j) :
    NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) B n = g n := by
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  let f_ker : ℕ → ℝ := fun m ↦
    Real.Gamma (2 - β) * (symGradedNode τ γ N m - symGradedNode τ γ N (m - 1)) ^ β *
      ∑ j ∈ Finset.Icc (2 * N + 1) m,
        NumericalAnalysis.l1CompKernelG (symGradedNode τ γ N) β (2 * N) m j * g j
  trans NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) f_ker n
  · refine NumericalAnalysis.l1CaputoDiff_congr (symGradedNode τ γ N) β fun m hm ↦ ?_
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).1 with rfl | hgt
    · simp [hB0, f_ker]
    · simpa [NumericalAnalysis.l1Step_def, f_ker] using
        hB m (Finset.mem_Icc.mpr ⟨hgt, (Finset.mem_Icc.mp hm).2⟩)
  · exact NumericalAnalysis.l1CaputoDiff_sum_l1CompKernelG hβ1 ht (by omega) g

/-! ### 2. Local Barrier Functional `localBarrierM` and Arbitrary-Mesh Case `η ≤ β - 1` -/

/-- Four-regime localized temporal barrier bound $\mathcal{M}^n_{\eta_\ell}$ on delay block `ℓ`
(`1 ≤ ℓ`, `2 * ℓ * N + 1 ≤ n ≤ 2 * (ℓ + 1) * N`). For the canonical truncation-error exponents
`η l = min ((l : ℝ) * β + 1) ((2 - β) / γ) - 1`, the sign is homogeneous across `l ∈ Icc 1 ℓ`. -/
noncomputable def localBarrierM (τ γ β : ℝ) (N ℓ n : ℕ) (η : ℕ → ℝ) : ℝ :=
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  if ∀ l ∈ Finset.Icc 1 ℓ, 0 < η l then
    ∑ l ∈ Finset.Icc 1 ℓ, ρ * (t n - ((l : ℝ) - 1) * τ) ^ (β - 1)
  else if ∀ l ∈ Finset.Icc 1 ℓ, η l = 0 then
    ∑ l ∈ Finset.Icc 1 ℓ, ρ * (t n - ((l : ℝ) - 1) * τ) ^ (β - 1) *
      (1 + Real.log ((t n - ((ℓ : ℝ) - 1) * τ) / ρ))
  else if (∀ l ∈ Finset.Icc 1 ℓ, β - 1 ≤ η l ∧ η l < 0) ∧ (∀ l ∈ Finset.Icc 1 ℓ, η l = η 1) then
    ∑ l ∈ Finset.Icc 1 ℓ, ρ ^ (η l + 1) * (t n - ((ℓ : ℝ) - 1) * τ) ^ (β - η l - 1)
  else
    ∑ l ∈ Finset.Icc 1 ℓ, ρ ^ (η l + 1) * (t n - ((l : ℝ) - 1) * τ) ^ (β - η l - 1)

/-- Evaluation of `localBarrierM` in the regime `∀ l ∈ Finset.Icc 1 ℓ, 0 < η l`. -/
theorem localBarrierM_of_pos (τ γ β : ℝ) (N ℓ n : ℕ) {η : ℕ → ℝ}
    (h : ∀ l ∈ Finset.Icc 1 ℓ, 0 < η l) :
    localBarrierM τ γ β N ℓ n η = ∑ l ∈ Finset.Icc 1 ℓ,
      symGradedRho τ γ N * (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - 1) := by
  dsimp [localBarrierM]; rw [ite_eq_left h]

/-- Evaluation of `localBarrierM` in the critical regime `∀ l ∈ Finset.Icc 1 ℓ, η l = 0`. -/
theorem localBarrierM_of_eq_zero (τ γ β : ℝ) (N : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) {η : ℕ → ℝ}
    (h : ∀ l ∈ Finset.Icc 1 ℓ, η l = 0) :
    localBarrierM τ γ β N ℓ n η = ∑ l ∈ Finset.Icc 1 ℓ,
      symGradedRho τ γ N * (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - 1) *
        (1 + Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) / symGradedRho τ γ N)) := by
  have hm1 : 1 ∈ Finset.Icc 1 ℓ := Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩
  dsimp [localBarrierM]; rw [ite_eq_right (fun hp ↦ (hp 1 hm1).ne' (h 1 hm1)), ite_eq_left h]

/-- Evaluation of `localBarrierM` when `β - 1 ≤ η l < 0` and `η l = η 1` on `Finset.Icc 1 ℓ`. -/
theorem localBarrierM_of_mem_Ico (τ γ β : ℝ) (N : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) {η : ℕ → ℝ}
    (h1 : ∀ l ∈ Finset.Icc 1 ℓ, β - 1 ≤ η l ∧ η l < 0) (h2 : ∀ l ∈ Finset.Icc 1 ℓ, η l = η 1) :
    localBarrierM τ γ β N ℓ n η = ∑ l ∈ Finset.Icc 1 ℓ,
      symGradedRho τ γ N ^ (η l + 1) *
        (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - η l - 1) := by
  have hm1 : 1 ∈ Finset.Icc 1 ℓ := Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩
  dsimp [localBarrierM]
  rw [ite_eq_right (fun hp ↦ not_lt.mpr (h1 1 hm1).2.le (hp 1 hm1)),
    ite_eq_right (fun hz ↦ (h1 1 hm1).2.ne (hz 1 hm1)), ite_eq_left ⟨h1, h2⟩]

/-- Evaluation of `localBarrierM` when `∀ l ∈ Finset.Icc 1 ℓ, η l ≤ β - 1` (`β < 1`). -/
theorem localBarrierM_of_le_beta_sub_one (τ γ : ℝ) {β : ℝ} (hβ1 : β < 1) (N : ℕ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (n : ℕ) {η : ℕ → ℝ} (h : ∀ l ∈ Finset.Icc 1 ℓ, η l ≤ β - 1) :
    localBarrierM τ γ β N ℓ n η = ∑ l ∈ Finset.Icc 1 ℓ,
      symGradedRho τ γ N ^ (η l + 1) *
        (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - η l - 1) := by
  have hm1 : 1 ∈ Finset.Icc 1 ℓ := Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩
  have hneg : η 1 < 0 := by linarith [h 1 hm1]
  dsimp [localBarrierM]
  rw [ite_eq_right (fun hp ↦ not_lt.mpr hneg.le (hp 1 hm1)),
    ite_eq_right (fun hz ↦ hneg.ne (hz 1 hm1))]
  split_ifs with h3
  · exact Finset.sum_congr rfl fun l hl ↦ by simp [le_antisymm (h l hl) (h3.1 l hl).1]
  · rfl

/-- Proof of the localized stability bound on an arbitrary strictly monotone temporal mesh when
`∀ l ∈ Finset.Icc 1 ℓ, η l ≤ β - 1`, via Kopteva's stability estimate. -/
theorem theorem_M_case_le_beta_sub_one {t : ℕ → ℝ} {τ ρ β C₀ : ℝ} {K N ℓ n : ℕ} {η v : ℕ → ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC₀ : 0 ≤ C₀)
    (hN : 1 ≤ N) (_hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K)
    (hn1 : 2 * ℓ * N + 1 ≤ n) (hn2 : n ≤ 2 * (ℓ + 1) * N)
    (ht : StrictMonoOn t (Set.Ici (2 * N)))
    (ht_block : ∀ l ∈ Finset.Icc 1 (K + 1), t (2 * l * N) = ((l : ℝ) - 1) * τ)
    (hη : ∀ l ∈ Finset.Icc 1 ℓ, η l ≤ β - 1) (hv0 : v (2 * N) = 0)
    (hv_diff : ∀ p ∈ Finset.Icc 1 ℓ,
      ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        NumericalAnalysis.l1CaputoDiff t β (2 * N) v j ≤ C₀ * ∑ l ∈ Finset.Icc 1 p,
          (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
            (ρ / (t j - ((l : ℝ) - 1) * τ)) ^ (η l + 1)) :
    v n ≤ (Real.Gamma (1 - β) * max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * β)) * C₀ *
      ∑ l ∈ Finset.Icc 1 ℓ, ρ ^ (η l + 1) * (t n - ((l : ℝ) - 1) * τ) ^ (β - η l - 1) := by
  have h2N_lt_n : 2 * N < n := by nlinarith
  have ht0 : t (2 * N) = 0 := by simpa using ht_block 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have htK : t (2 * (K + 1) * N) = (K : ℝ) * τ := by
    simpa using ht_block (K + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let M_T : ℝ := max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * β)
  have hMT_pos : 0 < M_T := Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _
  let S : ℝ := ∑ l ∈ Finset.Icc 1 ℓ, ρ ^ (η l + 1) * (t n - ((l : ℝ) - 1) * τ) ^ (β - η l - 1)
  have hsub_pos : ∀ {l j : ℕ}, 1 ≤ l → l ≤ ℓ → 2 * l * N < j → 0 < t j - ((l : ℝ) - 1) * τ :=
    fun {l j} hl1 hlℓ hlj ↦ by
      rw [← ht_block l (Finset.mem_Icc.mpr ⟨hl1, hlℓ.trans (hℓK.trans (Nat.le_succ K))⟩)]
      exact sub_pos.mpr (ht (Set.mem_Ici.mpr (by nlinarith)) (Set.mem_Ici.mpr (by nlinarith)) hlj)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l hl ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
    (Real.rpow_nonneg (hsub_pos (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
      (by nlinarith [(Finset.mem_Icc.mp hl).2])).le _)
  have hj_bd : ∀ j ∈ Finset.Icc (2 * N + 1) n,
      (t j - t (2 * N)) ^ β * NumericalAnalysis.l1CaputoDiff t β (2 * N) v j ≤
        M_T * C₀ * S := fun j hj ↦ by
    have hj_mem := Finset.mem_Icc.mp hj
    let p := (j - 1) / (2 * N)
    obtain ⟨hp_lo, hp_hi⟩ := div_two_mul_bounds hN (by omega : 1 ≤ j)
    change 2 * p * N + 1 ≤ j at hp_lo; change j ≤ 2 * (p + 1) * N at hp_hi
    have hp1 : 1 ≤ p := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
    have hpℓ : p ≤ ℓ := by
      by_contra hgt; have : ℓ + 1 ≤ p := by omega
      have hbad : 2 * (ℓ + 1) * N < 2 * p * N + 1 := by nlinarith
      omega
    have htj_pos : 0 < t j :=
      ht0 ▸ ht (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by omega)) (by omega)
    have htj_le : t j ≤ max 1 ((K : ℝ) * τ) := (htK ▸ ht.monotoneOn (Set.mem_Ici.mpr (by omega))
      (Set.mem_Ici.mpr (by nlinarith)) (hj_mem.2.trans (hn2.trans (by nlinarith)))).trans
      (le_max_right _ _)
    have hd_le := hv_diff p (Finset.mem_Icc.mpr ⟨hp1, hpℓ⟩) j
      (Finset.mem_Icc.mpr ⟨hp_lo, le_min hj_mem.2 hp_hi⟩)
    rw [ht0, sub_zero]
    calc t j ^ β * NumericalAnalysis.l1CaputoDiff t β (2 * N) v j
        ≤ C₀ * ∑ l ∈ Finset.Icc 1 p, t j ^ β * ((t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
            (ρ / (t j - ((l : ℝ) - 1) * τ)) ^ (η l + 1)) := by
          have hm := mul_le_mul_of_nonneg_left hd_le (Real.rpow_nonneg htj_pos.le β)
          rwa [← mul_assoc, mul_comm (t j ^ β) C₀, mul_assoc, Finset.mul_sum] at hm
      _ ≤ C₀ * ∑ l ∈ Finset.Icc 1 p,
            M_T * (ρ ^ (η l + 1) * (t n - ((l : ℝ) - 1) * τ) ^ (β - η l - 1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) hC₀
          have hl_mem := Finset.mem_Icc.mp hl
          let u := t j - ((l : ℝ) - 1) * τ
          have hu : 0 < u := hsub_pos hl_mem.1 (hl_mem.2.trans hpℓ) (by nlinarith [hl_mem.2, hp_lo])
          have hun : u ^ (β - η l - 1) ≤ (t n - ((l : ℝ) - 1) * τ) ^ (β - η l - 1) :=
            Real.rpow_le_rpow hu.le (sub_le_sub_right (ht.monotoneOn
              (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr h2N_lt_n.le) hj_mem.2) _)
              (by linarith [hη l (Finset.mem_Icc.mpr ⟨hl_mem.1, hl_mem.2.trans hpℓ⟩)])
          have hcoef : t j ^ β * u ^ (((l : ℝ) - 2) * β) ≤ M_T := by
            rcases eq_or_lt_of_le hl_mem.1 with rfl | hl2
            · rw [show u = t j by simp [u], Nat.cast_one, show ((1 : ℝ) - 2) * β = -β by ring,
                ← Real.rpow_add htj_pos, add_neg_cancel, Real.rpow_zero]
              exact Real.one_le_rpow (le_max_left 1 _) (by positivity)
            · have hl2_c : (2 : ℝ) ≤ l := by exact_mod_cast hl2
              have hlK_c : (l : ℝ) ≤ K := by exact_mod_cast hl_mem.2.trans (hpℓ.trans hℓK)
              have hu_le : u ≤ max 1 ((K : ℝ) * τ) := by
                have : 0 ≤ ((l : ℝ) - 1) * τ := mul_nonneg (by linarith) hτ.le; dsimp [u]; linarith
              calc t j ^ β * u ^ (((l : ℝ) - 2) * β)
                  ≤ max 1 ((K : ℝ) * τ) ^ (((l : ℝ) - 1) * β) := by
                    rw [show ((l : ℝ) - 1) * β = β + ((l : ℝ) - 2) * β by ring,
                      Real.rpow_add (lt_max_of_lt_left zero_lt_one)]
                    exact mul_le_mul (Real.rpow_le_rpow htj_pos.le htj_le hβ0.le)
                      (Real.rpow_le_rpow hu.le hu_le (mul_nonneg (by linarith) hβ0.le))
                      (Real.rpow_nonneg hu.le _) (by positivity)
                _ ≤ M_T := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _)
                    (mul_le_mul_of_nonneg_right (by linarith) hβ0.le)
          have halg : t j ^ β * (u ^ (((l : ℝ) - 1) * β) * (ρ / u) ^ (η l + 1)) =
              (t j ^ β * u ^ (((l : ℝ) - 2) * β)) * (ρ ^ (η l + 1) * u ^ (β - η l - 1)) := by
            rw [Real.div_rpow hρ.le hu.le, div_eq_mul_inv, ← Real.rpow_neg hu.le]
            have hp_eq : u ^ (((l : ℝ) - 1) * β) * u ^ (-(η l + 1)) =
                u ^ (((l : ℝ) - 2) * β) * u ^ (β - η l - 1) := by
              rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
            calc t j ^ β * (u ^ (((l : ℝ) - 1) * β) * (ρ ^ (η l + 1) * u ^ (-(η l + 1))))
                = t j ^ β * ρ ^ (η l + 1) * (u ^ (((l : ℝ) - 1) * β) * u ^ (-(η l + 1))) := by ring
              _ = _ := by rw [hp_eq]; ring
          change t j ^ β * (u ^ (((l : ℝ) - 1) * β) * (ρ / u) ^ (η l + 1)) ≤ _
          rw [halg]
          exact mul_le_mul hcoef (mul_le_mul_of_nonneg_left hun (Real.rpow_nonneg hρ.le _))
            (by positivity) hMT_pos.le
      _ ≤ M_T * C₀ * S := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm C₀ M_T]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right hpℓ) fun l hl _ ↦ mul_nonneg (Real.rpow_nonneg hρ.le _)
              (Real.rpow_nonneg (hsub_pos (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
                (by nlinarith [(Finset.mem_Icc.mp hl).2])).le _)) (mul_nonneg hMT_pos.le hC₀)
  have hkop := NumericalAnalysis.kopteva_l1_stability_max hβ0.le hβ1 ht h2N_lt_n hv0
  have hmax := max_le (mul_nonneg (mul_nonneg hMT_pos.le hC₀) hS_nn)
    (Finset.sup'_le ⟨n, Finset.mem_Icc.mpr ⟨h2N_lt_n, le_rfl⟩⟩ _ hj_bd)
  exact (hkop.trans (mul_le_mul_of_nonneg_left hmax
    (Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)).le)).trans_eq (by ring)

/-! ### 3. Single-Singularity Cutoff Barrier `localBarrierSingle` and Core L1 Estimates -/

/-- Truncated single-singularity continuous barrier `B(u)` with exponent `ν = 1 - β` and local
cutoff `a > 0`: vanishes for `u ≤ 0` and equals `min (u * a ^ (-ν - 1)) (u ^ (-ν))` for `u > 0`. -/
noncomputable def localBarrierSingle (ν a u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else min (u * a ^ (-ν - 1)) (u ^ (-ν))

/-- Definitional unfolding of `localBarrierSingle`. -/
lemma localBarrierSingle_def (ν a u : ℝ) :
    localBarrierSingle ν a u = if u ≤ 0 then 0 else min (u * a ^ (-ν - 1)) (u ^ (-ν)) := rfl

/-- Vanishing of `localBarrierSingle` for nonpositive inputs `u ≤ 0`. -/
lemma localBarrierSingle_of_nonpos {ν a u : ℝ} (hu : u ≤ 0) :
    localBarrierSingle ν a u = 0 := by rw [localBarrierSingle_def, ite_eq_left hu]

/-- Nonnegativity and upper bound `localBarrierSingle ν a u ≤ u ^ (-ν)` for `0 < a` and `0 < u`. -/
lemma localBarrierSingle_nonneg_and_le {ν a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    0 ≤ localBarrierSingle ν a u ∧ localBarrierSingle ν a u ≤ u ^ (-ν) := by
  rw [localBarrierSingle_def, ite_eq_right (not_le.mpr hu)]
  exact ⟨le_min (mul_nonneg hu.le (Real.rpow_nonneg ha.le _)) (Real.rpow_nonneg hu.le _),
    min_le_right _ _⟩

/-- Ratio rewriting identity `u * a ^ (-ν - 1) = u ^ (-ν) * (u / a) ^ (ν + 1)`. -/
lemma localBarrierSingle_ratio_eq {ν a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    u * a ^ (-ν - 1) = u ^ (-ν) * (u / a) ^ (ν + 1) := by
  rw [Real.div_rpow hu.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le, ← mul_assoc,
    ← Real.rpow_add hu, show -ν + (ν + 1) = 1 by ring, Real.rpow_one,
    show -(ν + 1) = -ν - 1 by ring]

/-- Linear branch evaluation of `localBarrierSingle` on `0 ≤ u ≤ a`. -/
lemma localBarrierSingle_eq_linear {ν a u : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (hu0 : 0 ≤ u) (hua : u ≤ a) : localBarrierSingle ν a u = u * a ^ (-ν - 1) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu
  · simp [localBarrierSingle_def]
  · rw [localBarrierSingle_def, ite_eq_right (not_le.mpr hu), min_eq_left_iff,
      localBarrierSingle_ratio_eq ha hu]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu.le _)
      (Real.rpow_le_one (div_nonneg hu.le ha.le) ((div_le_one ha).mpr hua) (by linarith))

/-- Power branch evaluation of `localBarrierSingle` on `a ≤ u`. -/
lemma localBarrierSingle_eq_rpow {ν a u : ℝ} (hν : 0 < ν) (ha : 0 < a) (hau : a ≤ u) :
    localBarrierSingle ν a u = u ^ (-ν) := by
  have hu : 0 < u := ha.trans_le hau
  rw [localBarrierSingle_def, ite_eq_right (not_le.mpr hu), min_eq_right_iff,
    localBarrierSingle_ratio_eq ha hu]
  exact le_mul_of_one_le_right (Real.rpow_nonneg hu.le _)
    (Real.one_le_rpow ((one_le_div ha).mpr hau) (by linarith))

/-- Multi-block delay shift identity `symGradedNode τ γ N (m + 2 * d * N) = t m + d * τ`. -/
lemma symGradedNode_add_two_mul_mul (τ : ℝ) {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0)
    (m d : ℕ) : symGradedNode τ γ N (m + 2 * d * N) = symGradedNode τ γ N m + (d : ℝ) * τ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show m + 2 * (d + 1) * N = (m + 2 * d * N) + 2 * N by ring,
      symGradedNode_add_two_mul τ hN hγ, ih]; push_cast; ring

/-- Block-shift invariance of `l1CaputoDiff` for functions vanishing for nonpositive arguments. -/
lemma l1CaputoDiff_shift_block {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) {N l j : ℕ}
    (hN : 1 ≤ N) (hl : 1 ≤ l) (_hj : 2 * N + 1 ≤ j) {g : ℝ → ℝ} (hg0 : ∀ u ≤ 0, g u = 0) :
    NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
        (fun k ↦ g (symGradedNode τ γ N k - ((l : ℝ) - 1) * τ)) j =
      if j ≤ 2 * l * N then 0
      else NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
        (fun k ↦ g (symGradedNode τ γ N k)) (j - 2 * (l - 1) * N) := by
  let t := symGradedNode τ γ N
  have ht_mono := strictMono_symGradedNode hτ hγ hN
  have hg_le : ∀ k ≤ 2 * l * N, g (t k - ((l : ℝ) - 1) * τ) = 0 := fun k hk ↦
    hg0 _ (sub_nonpos.mpr (symGradedNode_two_mul_mul τ hN hγ.ne' l ▸ ht_mono.monotone hk))
  split_ifs with hjl
  · rw [NumericalAnalysis.l1CaputoDiff_def]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk2 := (Finset.mem_Icc.mp hk).2.trans hjl
      rw [hg_le k hk2, hg_le (k - 1) ((Nat.sub_le k 1).trans hk2), sub_self, smul_zero]
  · push Not at hjl; let d := l - 1; let m := j - 2 * d * N
    have hd_cast : ((l : ℝ) - 1) * τ = (d : ℝ) * τ := by
      dsimp [d]; rw [Nat.cast_sub hl, Nat.cast_one]
    have h2l : 2 * l * N = 2 * N + 2 * d * N := by
      dsimp [d]; have : l = l - 1 + 1 := (Nat.sub_add_cancel hl).symm; nlinarith
    change NumericalAnalysis.l1CaputoDiff t β (2 * N) (fun k ↦ g (t k - ((l : ℝ) - 1) * τ)) j =
      NumericalAnalysis.l1CaputoDiff t β (2 * N) (fun k ↦ g (t k)) m
    rw [NumericalAnalysis.l1CaputoDiff_def, NumericalAnalysis.l1CaputoDiff_def,
      show j = m + 2 * d * N by dsimp [m]; omega,
      show Finset.Icc (2 * N + 1) (m + 2 * d * N) =
        Finset.Icc (2 * N + 1) (2 * l * N) ∪ Finset.Icc (2 * l * N + 1) (m + 2 * d * N) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega),
      Finset.sum_eq_zero fun k hk ↦ by
        have hk2 := (Finset.mem_Icc.mp hk).2
        rw [hg_le k hk2, hg_le (k - 1) ((Nat.sub_le k 1).trans hk2), sub_self, smul_zero], zero_add]
    refine Finset.sum_bij (fun k _ ↦ k - 2 * d * N)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun r hr ↦ ⟨r + 2 * d * N, by simp only [Finset.mem_Icc] at hr ⊢; omega, by omega⟩)
      fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp hk; let r := k - 2 * d * N
    have htm : t (m + 2 * d * N) = t m + (d : ℝ) * τ :=
      symGradedNode_add_two_mul_mul τ hN hγ.ne' m d
    have htr : t k = t r + (d : ℝ) * τ :=
      (show k = r + 2 * d * N by dsimp [r]; omega) ▸ symGradedNode_add_two_mul_mul τ hN hγ.ne' r d
    have htr1 : t (k - 1) = t (r - 1) + (d : ℝ) * τ :=
      (show k - 1 = (r - 1) + 2 * d * N by dsimp [r]; omega) ▸
        symGradedNode_add_two_mul_mul τ hN hγ.ne' (r - 1) d
    change NumericalAnalysis.l1MeshWeight t β (m + 2 * d * N) k • _ =
      NumericalAnalysis.l1MeshWeight t β m r • _
    have hw_eq : NumericalAnalysis.l1MeshWeight t β (m + 2 * d * N) k =
        NumericalAnalysis.l1MeshWeight t β m r := by
      rw [NumericalAnalysis.l1MeshWeight_def, NumericalAnalysis.l1MeshWeight_def, htm, htr, htr1]
      ring_nf
    rw [hw_eq, hd_cast, htr, htr1, add_sub_cancel_right, add_sub_cancel_right]

/-- Exact L1 Caputo difference of `localBarrierSingle (1 - β) (t p)` on `2 * N + 1 ≤ j ≤ p`. -/
lemma l1CaputoDiff_localBarrierSingle_le_cutoff {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hβ1 : β < 1) {N p j : ℕ} (hN : 1 ≤ N) (hj : 2 * N + 1 ≤ j) (hjp : j ≤ p) :
    NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
        (fun k ↦ localBarrierSingle (1 - β) (symGradedNode τ γ N p) (symGradedNode τ γ N k)) j =
      symGradedNode τ γ N j ^ (1 - β) * symGradedNode τ γ N p ^ (-(1 - β) - 1) /
        Real.Gamma (2 - β) := by
  let t := symGradedNode τ γ N
  have ht_mono := strictMono_symGradedNode hτ hγ hN
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
  trans NumericalAnalysis.l1CaputoDiff t β (2 * N)
      (fun k ↦ t p ^ (-(1 - β) - 1) * t k + 0) j
  · refine NumericalAnalysis.l1CaputoDiff_congr t β fun k hk ↦ ?_
    rw [localBarrierSingle_eq_linear (sub_pos.mpr hβ1) (ht0 ▸ ht_mono (by omega))
      (ht0 ▸ ht_mono.monotone (Finset.mem_Icc.mp hk).1)
      (ht_mono.monotone ((Finset.mem_Icc.mp hk).2.trans hjp))]
    dsimp [t]; ring
  · rw [NumericalAnalysis.l1CaputoDiff_affine hβ1 (by omega : 2 * N ≤ j), ht0, sub_zero]
    dsimp [t]; ring

/-- Lower bound for the continuous Caputo derivative of `localBarrierSingle (1 - β) a` at `u > a`.
-/
lemma caputo_main_part_ge {β a u : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a)
    (hau : a < u) :
    ((2 - β) / 2) * a ^ β * u ^ (-β - 1) ≤
      (u ^ (1 - β) - (u - a) ^ (1 - β)) / ((1 - β) * a ^ (2 - β)) +
        ∫ s in a..u, (u - s) ^ (-β) * (-(1 - β) * s ^ (β - 2)) := by
  let ν := 1 - β; have hν0 : 0 < ν := sub_pos.mpr hβ1; have hu : 0 < u := ha.trans hau
  let H : ℝ → ℝ := fun r ↦ r ^ (-ν) * (u - r) ^ ν / u
  have hI2 : ∫ s in a..u, (u - s) ^ (-β) * (-ν * s ^ (β - 2)) = -((u - a) ^ ν / (u * a ^ ν)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hau.le
      (((continuousOn_id.rpow_const fun r (hr : r ∈ Icc a u) ↦ Or.inl (ha.trans_le hr.1).ne').mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hν0.le)).div_const u)
      (fun r hr ↦ by
        have hr0 : 0 < r := ha.trans hr.1; have hur : 0 < u - r := sub_pos.mpr hr.2
        have hd1 := (hasDerivAt_id' r).rpow_const (p := -ν) (Or.inl hr0.ne')
        have hd2 : HasDerivAt (fun y : ℝ ↦ (u - y) ^ ν) ((-1) * ν * (u - r) ^ (ν - 1)) r := by
          simpa using ((hasDerivAt_const r u).sub (hasDerivAt_id' r)).rpow_const (p := ν)
            (Or.inl hur.ne')
        refine ((hd1.mul hd2).div_const u).congr_deriv ?_
        have h1 : (u - r) * (u - r) ^ (-β) = (u - r) ^ ν := by
          nth_rw 1 [← Real.rpow_one (u - r)]
          rw [← Real.rpow_add hur, show 1 + -β = ν by dsimp [ν]; ring]
        have h2 : r * r ^ (-ν - 1) = r ^ (-ν) := by
          nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr0, show 1 + (-ν - 1) = -ν by ring]
        rw [show ν - 1 = -β by dsimp [ν]; ring, show β - 2 = -ν - 1 by dsimp [ν]; ring, ← h1, ← h2]
        field_simp [hu.ne']; ring)
      (by
        have hp := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u - a)
          (r := -β) (by linarith)).comp_sub_left u |>.symm
        rw [sub_sub_cancel, sub_zero] at hp
        exact hp.mul_continuousOn (uIcc_of_le hau.le ▸ continuousOn_const.mul
          (continuousOn_id.rpow_const fun r (hr : r ∈ Icc a u) ↦ Or.inl (ha.trans_le hr.1).ne')))]
    dsimp [H]; rw [sub_self, Real.zero_rpow hν0.ne', mul_zero, zero_div, zero_sub,
      Real.rpow_neg ha.le]; field_simp [hu.ne', (Real.rpow_pos_of_pos ha ν).ne']
  let x := a / u; have hx0 : 0 < x := div_pos ha hu; have hx1 : x < 1 := (div_lt_one hu).mpr hau
  let g : ℝ → ℝ := fun t ↦ (1 - (1 - t) ^ ν) / ν - t * (1 - t) ^ ν - ((2 - β) / 2) * t ^ 2
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ (2 - β) * t * ((1 - t) ^ (-β) - 1)) hx0
    ((((continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ ↦ Or.inr hν0.le)).div_const ν).sub (continuousOn_id.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hν0.le))).sub
      (continuousOn_const.mul (continuousOn_id.pow 2)))
    (fun t ht ↦ by
      have h1t : 0 < 1 - t := by linarith [ht.2, hx1]
      have hd_pow : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ ν) ((-1) * ν * (1 - t) ^ (ν - 1)) t := by
        simpa using ((hasDerivAt_const t 1).sub (hasDerivAt_id' t)).rpow_const (p := ν)
          (Or.inl h1t.ne')
      refine ((((hasDerivAt_const t 1).sub hd_pow).div_const ν).sub ((hasDerivAt_id' t).mul hd_pow)
        |>.sub (((hasDerivAt_id' t).pow 2).const_mul ((2 - β) / 2))).congr_deriv ?_
      have h1 : (1 - t) * (1 - t) ^ (-β) = (1 - t) ^ ν := by
        nth_rw 1 [← Real.rpow_one (1 - t)]
        rw [← Real.rpow_add h1t, show 1 + -β = ν by dsimp [ν]; ring]
      rw [show ν - 1 = -β by dsimp [ν]; ring, ← h1]; dsimp [ν]; field_simp [hν0.ne']; ring)
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero] at hmv
  have h1c : 1 ≤ (1 - c) ^ (-β) := (Real.one_rpow (-β)).symm.trans_le
    (Real.rpow_le_rpow_of_nonpos (by linarith [hc.2, hx1]) (by linarith [hc.1]) (by linarith))
  have hgx : 0 ≤ g x := ((div_nonneg_iff.mp (hmv ▸ mul_nonneg (mul_nonneg (by linarith) hc.1.le)
    (sub_nonneg.mpr h1c))).resolve_right (fun h ↦ absurd h.2 (not_le.mpr hx0))).1
  have hua : (u - a) ^ ν = u ^ ν * (1 - x) ^ ν := by
    rw [show u - a = u * (1 - x) by dsimp [x]; field_simp [hu.ne'],
      Real.mul_rpow hu.le (by linarith)]
  have hscale : u ^ ν / a ^ (ν + 1) * (((2 - β) / 2) * x ^ 2) =
      ((2 - β) / 2) * a ^ β * u ^ (-β - 1) := by
    have ha_p : a ^ (2 : ℕ) / a ^ (ν + 1) = a ^ β := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_sub ha]; congr 1; dsimp [ν]; ring
    have hu_p : u ^ ν / u ^ (2 : ℕ) = u ^ (-β - 1) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu]; congr 1; dsimp [ν]; ring
    dsimp [x]; rw [div_pow, ← ha_p, ← hu_p]; ring
  have hlhs : (u ^ ν - (u - a) ^ ν) / (ν * a ^ (ν + 1)) - (u - a) ^ ν / (u * a ^ ν) =
      u ^ ν / a ^ (ν + 1) * ((1 - (1 - x) ^ ν) / ν - x * (1 - x) ^ ν) := by
    rw [hua, show a ^ (ν + 1) = a * a ^ ν by rw [add_comm ν 1, Real.rpow_add ha, Real.rpow_one]]
    dsimp [x]; field_simp [hν0.ne', ha.ne', hu.ne', (Real.rpow_pos_of_pos ha ν).ne']
  calc ((2 - β) / 2) * a ^ β * u ^ (-β - 1)
      = u ^ ν / a ^ (ν + 1) * (((2 - β) / 2) * x ^ 2) := hscale.symm
    _ ≤ u ^ ν / a ^ (ν + 1) * ((1 - (1 - x) ^ ν) / ν - x * (1 - x) ^ ν) :=
        mul_le_mul_of_nonneg_left (by dsimp [g] at hgx; linarith) (by positivity)
    _ = _ := by rw [hI2, ← sub_eq_add_neg, ← hlhs, show (2 - β : ℝ) = ν + 1 by dsimp [ν]; ring]

/-- Adjacent-node ratio bound `t k ≤ 2 ^ γ * t (k - 1)` for `k ≥ 2 * N + 2`. -/
lemma symGradedNode_le_two_rpow_pred {τ γ : ℝ} {N k : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hk : 2 * N + 2 ≤ k) :
    symGradedNode τ γ N k ≤ (2 : ℝ) ^ γ * symGradedNode τ γ N (k - 1) := by
  have hγ0 : 0 < γ := by linarith
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ γ :=
    (Real.rpow_one (2 : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hγ)
  rcases le_or_gt k (2 * N + N) with hk3N | hk_gt3N
  · let i := k - 2 * N
    have hti : symGradedNode τ γ N k = symGradedRho τ γ N * (i : ℝ) ^ γ := by
      simpa [symGradedNode_two_mul τ hN hγ0.ne', show 2 * 1 * N + i = k by omega] using
        symGradedNode_sub_block_eq τ hN hγ0.ne' 1 (j := i) (by omega) (by omega)
    have hti1 : symGradedNode τ γ N (k - 1) = symGradedRho τ γ N * ((i - 1 : ℕ) : ℝ) ^ γ := by
      simpa [symGradedNode_two_mul τ hN hγ0.ne', show 2 * 1 * N + (i - 1) = k - 1 by omega] using
        symGradedNode_sub_block_eq τ hN hγ0.ne' 1 (j := i - 1) (by omega) (by omega)
    rw [hti, hti1]
    have hp : (i : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * ((i - 1 : ℕ) : ℝ) ^ γ :=
      Real.mul_rpow zero_le_two (Nat.cast_nonneg _) ▸ Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast show i ≤ 2 * (i - 1) by omega) hγ0.le
    nlinarith [symGradedRho_pos (γ := γ) hτ hN]
  · rcases le_or_gt k (4 * N) with hk4N | hk_gt4N
    · have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have hmid : symGradedNode τ γ N (2 * N + N) = τ / 2 := by
        have h := symGradedNode_sub_block_eq τ hN hγ0.ne' 1 hN le_rfl
        rw [symGradedNode_two_mul τ hN hγ0.ne', sub_zero, symGradedRho_def, Real.rpow_neg hN_pos.le,
          mul_assoc (τ / 2), inv_mul_cancel₀ (Real.rpow_pos_of_pos hN_pos γ).ne',
          show 2 * 1 * N + N = 2 * N + N by ring] at h; linarith
      have hlo := hmid.symm.trans_le (ht_mono.monotone (by omega : 2 * N + N ≤ k - 1))
      have hhi : symGradedNode τ γ N k ≤ τ := (ht_mono.monotone hk4N).trans_eq (by
        rw [show 4 * N = 2 * 2 * N by ring, symGradedNode_two_mul_mul τ hN hγ0.ne' 2]; norm_num)
      nlinarith
    · let q := (k - 1) / (2 * N)
      obtain ⟨hq_lo, hq_hi⟩ := div_two_mul_bounds hN (by omega : 1 ≤ k)
      change 2 * q * N + 1 ≤ k at hq_lo; change k ≤ 2 * (q + 1) * N at hq_hi
      have hq2 : (2 : ℝ) ≤ q := by
        exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
      have hlo : ((q : ℝ) - 1) * τ ≤ symGradedNode τ γ N (k - 1) :=
        symGradedNode_two_mul_mul τ hN hγ0.ne' q ▸ ht_mono.monotone (by omega)
      have hq1 := symGradedNode_two_mul_mul τ hN hγ0.ne' (q + 1)
      push_cast at hq1; rw [add_sub_cancel_right] at hq1
      have hhi : symGradedNode τ γ N k ≤ (q : ℝ) * τ := (ht_mono.monotone hq_hi).trans_eq hq1
      have : 0 ≤ ((q : ℝ) - 1) * τ := mul_nonneg (by linarith) hτ.le
      nlinarith

/-- Step-size bound relative to the final step `ρ_m` and the distance `t_m - s`. -/
lemma symGradedStep_le_last_add_dist {τ γ : ℝ} {N k m : ℕ} {s : ℝ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkm : k < m)
    (hs : s ∈ Ioo (symGradedNode τ γ N (k - 1)) (symGradedNode τ γ N k)) :
    symGradedRho τ γ N ≤ NumericalAnalysis.l1Step (symGradedNode τ γ N) m ∧
      NumericalAnalysis.l1Step (symGradedNode τ γ N) k ≤
        γ * (2 : ℝ) ^ (3 * γ) * (NumericalAnalysis.l1Step (symGradedNode τ γ N) m +
          symGradedRho τ γ N ^ (1 / γ) * (symGradedNode τ γ N m - s) ^ (1 - 1 / γ)) := by
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hγ0 : 0 < γ := by linarith
  have hρ : 0 < ρ := symGradedRho_pos hτ hN
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmid : ρ * (N : ℝ) ^ γ = τ / 2 := by
    dsimp [ρ]; rw [symGradedRho_def, Real.rpow_neg hN_pos.le, mul_assoc (τ / 2),
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hN_pos γ).ne', mul_one]
  let μ : ℕ → ℝ := fun i ↦ max 1 (i : ℝ)
  have hpd : ∀ i : ℕ, μ i ^ (γ - 1) ≤ ((i + 1 : ℕ) : ℝ) ^ γ - (i : ℝ) ^ γ ∧
      ((i + 1 : ℕ) : ℝ) ^ γ - (i : ℝ) ^ γ ≤ γ * (2 : ℝ) ^ γ * μ i ^ (γ - 1) := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi_ne
    · simp only [μ, Nat.zero_add, Nat.cast_zero, Nat.cast_one, max_eq_left zero_le_one,
        Real.one_rpow, Real.zero_rpow hγ0.ne', sub_zero, mul_one]
      exact ⟨le_rfl, one_le_mul_of_one_le_of_one_le hγ (Real.one_le_rpow one_le_two hγ0.le)⟩
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi_ne
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ γ)
        (fun x ↦ γ * x ^ (γ - 1)) (Nat.cast_lt.mpr (Nat.lt_succ_self i))
        (continuousOn_id.rpow_const fun x (hx : x ∈ Icc _ _) ↦ Or.inl (hi0.trans_le hx.1).ne')
        fun x hx ↦ by
          simpa [mul_comm] using
            (hasDerivAt_id' x).rpow_const (p := γ) (Or.inl (hi0.trans hx.1).ne')
      rw [show ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 by push_cast; ring, div_one] at hmv
      rw [show μ i = (i : ℝ) from max_eq_right (by exact_mod_cast hi1), ← hmv]
      have h2i : ((i + 1 : ℕ) : ℝ) ≤ 2 * (i : ℝ) := by exact_mod_cast show i + 1 ≤ 2 * i by omega
      have hchi : c ^ (γ - 1) ≤ (2 : ℝ) ^ γ * (i : ℝ) ^ (γ - 1) :=
        (Real.rpow_le_rpow (hi0.trans hc.1).le (hc.2.le.trans h2i) (by linarith)).trans
          (by rw [Real.mul_rpow zero_le_two hi0.le]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
                (Real.rpow_nonneg hi0.le _))
      exact ⟨(le_mul_of_one_le_left (by positivity) hγ).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi0.le hc.1.le (by linarith)) hγ0.le),
        (mul_le_mul_of_nonneg_left hchi hγ0.le).trans_eq (by ring)⟩
  let J : ℕ → ℕ := fun r ↦ r - 2 * ((r - 1) / (2 * N)) * N
  let I : ℕ → ℕ := fun r ↦ min (J r - 1) (2 * N - J r)
  let D : ℕ → ℝ := fun r ↦
    let q := (r - 1) / (2 * N); min (t r - ((q : ℝ) - 1) * τ) ((q : ℝ) * τ - t r)
  have hform : ∀ r : ℕ, 1 ≤ r →
      NumericalAnalysis.l1Step t r = ρ * (((I r + 1 : ℕ) : ℝ) ^ γ - (I r : ℝ) ^ γ) ∧
        ρ * (I r : ℝ) ^ γ ≤ D r ∧ D r ≤ ρ * ((I r + 1 : ℕ) : ℝ) ^ γ := fun r hr1 ↦ by
    let q := (r - 1) / (2 * N)
    obtain ⟨hr_lo, hr_hi⟩ := div_two_mul_bounds hN hr1
    change 2 * q * N + 1 ≤ r at hr_lo; change r ≤ 2 * (q + 1) * N at hr_hi
    have hr_hi' : r ≤ 2 * q * N + 2 * N := by
      rwa [show 2 * (q + 1) * N = 2 * q * N + 2 * N by ring] at hr_hi
    have hj1 : 1 ≤ J r := by dsimp [J, q] at *; omega
    have hj2N : J r ≤ 2 * N := by dsimp [J, q] at *; omega
    have hr_eq : r = 2 * q * N + J r := by dsimp [J, q] at *; omega
    rcases le_or_gt (J r) N with hjN | hNj
    · have hi_eq : I r = J r - 1 := min_eq_left (by omega)
      have hi1 : I r + 1 = J r := by omega
      have htr : t r - ((q : ℝ) - 1) * τ = ρ * (J r : ℝ) ^ γ := by
        rw [← symGradedNode_two_mul_mul τ hN hγ0.ne' q]
        simpa only [← hr_eq] using symGradedNode_sub_block_eq τ hN hγ0.ne' q hj1 hjN
      have hDr : D r = ρ * ((I r + 1 : ℕ) : ℝ) ^ γ := by
        dsimp [D]; change min (t r - ((q : ℝ) - 1) * τ) ((q : ℝ) * τ - t r) = _
        rw [htr, hi1, min_eq_left_iff]
        have : ρ * (J r : ℝ) ^ γ ≤ τ / 2 := hmid ▸ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hjN) hγ0.le) hρ.le
        linarith
      refine ⟨?_, hDr ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_succ (I r)) hγ0.le) hρ.le, hDr.le⟩
      rcases eq_or_lt_of_le hj1 with hj_eq1 | hj2
      · have hi0 : I r = 0 := by omega
        dsimp [t, ρ]; rw [hi0, hr_eq, ← hj_eq1, symGradedStep_delay_periodic τ hN hγ0.ne' q]
        simp [Real.zero_rpow hγ0.ne']
      · have hr1 : 2 * q * N + I r = r - 1 := by rw [hi_eq]; omega
        have htr1 : t (r - 1) - ((q : ℝ) - 1) * τ = ρ * (I r : ℝ) ^ γ := by
          rw [← symGradedNode_two_mul_mul τ hN hγ0.ne' q, ← hr1]
          exact symGradedNode_sub_block_eq τ hN hγ0.ne' q (j := I r) (by omega) (by omega)
        rw [NumericalAnalysis.l1Step_def, hi1]; linarith
    · have hi_eq : I r = 2 * N - J r := min_eq_right (by omega)
      have h_e1 : (2 * q + 1) * N = 2 * q * N + N := by ring
      have h_e2 : (2 * q + 2) * N = 2 * q * N + 2 * N := by ring
      have h_e3 : (2 + 2 * q) * N = 2 * q * N + 2 * N := by ring
      have htr : (q : ℝ) * τ - t r = ρ * (I r : ℝ) ^ γ := by
        dsimp [t, ρ]
        rw [symGradedNode_eq_right_half τ γ hN (m := q) (p := 2 * q) rfl (by omega) (by omega),
          show (2 + 2 * q) * N - r = I r by omega, symGradedRho_def,
          Real.div_rpow (Nat.cast_nonneg _) hN_pos.le, Real.rpow_neg hN_pos.le]; push_cast; ring
      have htr1 : (q : ℝ) * τ - t (r - 1) = ρ * ((I r + 1 : ℕ) : ℝ) ^ γ := by
        dsimp [t, ρ]
        rw [symGradedNode_eq_right_half τ γ hN (m := q) (p := 2 * q) rfl (by omega) (by omega),
          show (2 + 2 * q) * N - (r - 1) = I r + 1 by omega, symGradedRho_def,
          Real.div_rpow (Nat.cast_nonneg _) hN_pos.le, Real.rpow_neg hN_pos.le]; push_cast; ring
      have hDr : D r = ρ * (I r : ℝ) ^ γ := by
        dsimp [D]; change min (t r - ((q : ℝ) - 1) * τ) ((q : ℝ) * τ - t r) = _
        rw [htr, min_eq_right_iff]
        have : ρ * (I r : ℝ) ^ γ ≤ τ / 2 := hmid ▸ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast show I r ≤ N by omega) hγ0.le)
            hρ.le
        linarith
      exact ⟨by rw [NumericalAnalysis.l1Step_def]; linarith, hDr.ge,
        hDr ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.le_succ (I r)) hγ0.le) hρ.le⟩
  have hfk := hform k hk1; have hfm := hform m (by omega)
  have hm_lo : ρ * μ (I m) ^ (γ - 1) ≤ NumericalAnalysis.l1Step t m :=
    hfm.1 ▸ mul_le_mul_of_nonneg_left (hpd (I m)).1 hρ.le
  have hρm : ρ ≤ NumericalAnalysis.l1Step t m :=
    (le_mul_of_one_le_right hρ.le (Real.one_le_rpow (le_max_left 1 _) (by linarith))).trans hm_lo
  refine ⟨hρm, ?_⟩
  have htms : 0 < t m - s := sub_pos.mpr (hs.2.trans (ht_mono hkm))
  have hk_hi : NumericalAnalysis.l1Step t k ≤ γ * (2 : ℝ) ^ γ * (ρ * μ (I k) ^ (γ - 1)) :=
    (hfk.1 ▸ mul_le_mul_of_nonneg_left (hpd (I k)).2 hρ.le).trans_eq (by ring)
  have h3γ : γ * (2 : ℝ) ^ γ * (2 : ℝ) ^ (2 * γ) = γ * (2 : ℝ) ^ (3 * γ) := by
    rw [mul_assoc, ← Real.rpow_add zero_lt_two, show γ + 2 * γ = 3 * γ by ring]
  rcases lt_or_ge (I k) (2 * (I m + 1)) with hsm | hlg
  · have hμ_nn : 0 ≤ μ (I m) := zero_le_one.trans (le_max_left 1 _)
    have hμ_le : μ (I k) ≤ 4 * μ (I m) := max_le (by linarith [le_max_left (1 : ℝ) (I m : ℝ)])
      (by have : (I k : ℝ) ≤ 2 * ((I m : ℝ) + 1) := by exact_mod_cast hsm.le
          linarith [le_max_right (1 : ℝ) (I m : ℝ), le_max_left (1 : ℝ) (I m : ℝ)])
    have h4p : (4 : ℝ) ^ (γ - 1) ≤ (2 : ℝ) ^ (2 * γ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hμp : μ (I k) ^ (γ - 1) ≤ (2 : ℝ) ^ (2 * γ) * μ (I m) ^ (γ - 1) :=
      (Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 _)) hμ_le (by linarith)).trans
        (by
          rw [Real.mul_rpow (by norm_num) hμ_nn]
          exact mul_le_mul_of_nonneg_right h4p (by positivity))
    calc NumericalAnalysis.l1Step t k
        ≤ γ * (2 : ℝ) ^ (3 * γ) * (ρ * μ (I m) ^ (γ - 1)) :=
          (hk_hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμp hρ.le)
            (by positivity))).trans_eq (by rw [← h3γ]; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm_lo.trans (le_add_of_nonneg_right (by positivity)))
          (by positivity)
  · have hDm_nn : 0 ≤ D m :=
      (mul_nonneg hρ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hfm.2.1
    have hD_le : D k ≤ D m + (t m - s) := by
      let qk := (k - 1) / (2 * N); let qm := (m - 1) / (2 * N)
      obtain ⟨_, hk_hi'⟩ := div_two_mul_bounds hN hk1
      obtain ⟨hm_lo', _⟩ := div_two_mul_bounds hN (by omega : 1 ≤ m)
      change k ≤ 2 * (qk + 1) * N at hk_hi'; change 2 * qm * N + 1 ≤ m at hm_lo'
      rcases lt_or_eq_of_le (Nat.div_le_div_right (by omega : k - 1 ≤ m - 1)) with hq_lt | hq_eq
      · have hq1 := symGradedNode_two_mul_mul τ hN hγ0.ne' (qk + 1)
        push_cast at hq1; rw [add_sub_cancel_right] at hq1
        have htk : t k ≤ (qk : ℝ) * τ := (ht_mono.monotone hk_hi').trans_eq hq1
        have htm : ((qm : ℝ) - 1) * τ < t m :=
          symGradedNode_two_mul_mul τ hN hγ0.ne' qm ▸ ht_mono (by omega)
        have hqc : (qk : ℝ) + 1 ≤ (qm : ℝ) := by exact_mod_cast hq_lt
        have : (qk : ℝ) * τ ≤ ((qm : ℝ) - 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
        have : D k ≤ (qk : ℝ) * τ - t k := min_le_right _ _
        linarith [hs.2]
      · have hq_eq' : qk = qm := hq_eq
        dsimp [D]; change min (t k - ((qk : ℝ) - 1) * τ) ((qk : ℝ) * τ - t k) ≤
          min (t m - ((qm : ℝ) - 1) * τ) ((qm : ℝ) * τ - t m) + (t m - s)
        rw [hq_eq']; have := ht_mono hkm
        rcases le_or_gt (t k - ((qm : ℝ) - 1) * τ) (τ / 2) with hkh | hkh
        · rcases le_or_gt (t m - ((qm : ℝ) - 1) * τ) (τ / 2) with hmh | hmh
          · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; linarith
          · rw [min_eq_left (by linarith), min_eq_right (by linarith)]; linarith [hs.2]
        · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; linarith [hs.2]
    have hIk1 : 1 ≤ I k := by omega
    have hIk0 : (0 : ℝ) < I k := by exact_mod_cast hIk1
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ γ :=
      (Real.rpow_one (2 : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hγ)
    have hDm_h : D m ≤ (1 / 2) * (ρ * (I k : ℝ) ^ γ) := by
      have hp1 : (2 : ℝ) * ((I m + 1 : ℕ) : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * ((I m + 1 : ℕ) : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_right h2ge (by positivity)
      have hp2 : (2 : ℝ) ^ γ * ((I m + 1 : ℕ) : ℝ) ^ γ ≤ (I k : ℝ) ^ γ := by
        rw [← Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlg) hγ0.le
      nlinarith [hfm.2.2]
    have hIk_dist : ρ * (I k : ℝ) ^ γ ≤ 2 * (t m - s) := by linarith [hfk.2.1]
    have hprod : ρ * μ (I k) ^ (γ - 1) ≤
        (2 : ℝ) ^ (2 * γ) * (ρ ^ (1 / γ) * (t m - s) ^ (1 - 1 / γ)) := by
      rw [show μ (I k) = (I k : ℝ) from max_eq_right (by exact_mod_cast hIk1)]
      calc ρ * (I k : ℝ) ^ (γ - 1)
          = ρ ^ (1 / γ) * (ρ * (I k : ℝ) ^ γ) ^ (1 - 1 / γ) := by
            rw [Real.mul_rpow hρ.le (by positivity), ← mul_assoc, ← Real.rpow_add hρ,
              show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one, ← Real.rpow_mul hIk0.le,
              show γ * (1 - 1 / γ) = γ - 1 by field_simp [hγ0.ne']]
        _ ≤ (2 : ℝ) ^ (1 - 1 / γ) * (ρ ^ (1 / γ) * (t m - s) ^ (1 - 1 / γ)) := by
            rw [mul_left_comm, ← Real.mul_rpow zero_le_two htms.le]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hIk_dist
              (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ))) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
            (by linarith [div_pos zero_lt_one hγ0])) (by positivity)
    calc NumericalAnalysis.l1Step t k
        ≤ γ * (2 : ℝ) ^ (3 * γ) * (ρ ^ (1 / γ) * (t m - s) ^ (1 - 1 / γ)) :=
          (hk_hi.trans (mul_le_mul_of_nonneg_left hprod (by positivity))).trans_eq
            (by rw [← h3γ]; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hρ.le.trans hρm)) (by positivity)

/-! ### 4. Global Single-Block Caputo Difference Lower Bound -/

/-- Every step size on `symGradedNode τ γ N` is at most `τ / 2`. -/
lemma symGradedNode_step_le_half_tau {τ γ : ℝ} {N k : ℕ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hN : 1 ≤ N) (hk : 1 ≤ k) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) k ≤ τ / 2 := by
  let t := symGradedNode τ γ N
  let m := (k - 1) / (2 * N)
  obtain ⟨hm_lo, hm_hi⟩ := div_two_mul_bounds hN hk
  change 2 * m * N + 1 ≤ k at hm_lo; change k ≤ 2 * (m + 1) * N at hm_hi
  have ht_mono := strictMono_symGradedNode hτ hγ hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmid : t (2 * m * N + N) = ((m : ℝ) - 1) * τ + τ / 2 := by
    have h := symGradedNode_sub_block_eq τ hN hγ.ne' m hN le_rfl
    rw [symGradedNode_two_mul_mul τ hN hγ.ne' m, symGradedRho_def, Real.rpow_neg hN_pos.le,
      mul_assoc (τ / 2), inv_mul_cancel₀ (Real.rpow_pos_of_pos hN_pos γ).ne', mul_one] at h
    linarith
  have hstart := symGradedNode_two_mul_mul τ hN hγ.ne' m
  have hend := symGradedNode_two_mul_mul τ hN hγ.ne' (m + 1)
  push_cast at hend; rw [add_sub_cancel_right] at hend
  rw [NumericalAnalysis.l1Step_def]
  rcases le_or_gt k (2 * m * N + N) with hleft | hright
  · have h1 := ht_mono.monotone (by omega : 2 * m * N ≤ k - 1)
    have h2 := ht_mono.monotone hleft
    change t (2 * m * N) ≤ t (k - 1) at h1; change t k ≤ t (2 * m * N + N) at h2
    linarith
  · have h1 := ht_mono.monotone (by omega : 2 * m * N + N ≤ k - 1)
    have h2 := ht_mono.monotone hm_hi
    change t (2 * m * N + N) ≤ t (k - 1) at h1; change t k ≤ t (2 * (m + 1) * N) at h2
    linarith

/-- On `symGradedNode`, `t n / 2 ≤ t (n - 1)` whenever `p < n`, `2 * N + d₁ ≤ p ≤ 3 * N`,
and `1 / 2 ≤ ((d₁ : ℝ) / (d₁ + 1)) ^ γ`. -/
lemma symGradedNode_half_le_pred {τ γ : ℝ} {N d₁ p n : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (_hd1 : 1 ≤ d₁) (h_rat : (1 / 2 : ℝ) ≤ ((d₁ : ℝ) / (d₁ + 1)) ^ γ)
    (hp1 : 2 * N + d₁ ≤ p) (_hp2 : p ≤ 3 * N) (hpn : p < n) :
    symGradedNode τ γ N n / 2 ≤ symGradedNode τ γ N (n - 1) := by
  let t := symGradedNode τ γ N
  have hγ0 : 0 < γ := by linarith
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  rcases le_or_gt n (3 * N) with hn3N | hn_gt3N
  · let k := n - 1 - 2 * N
    have hk_ge : d₁ ≤ k := by omega
    have hk1 : 1 ≤ k + 1 := by omega
    have htk : t (n - 1) = symGradedRho τ γ N * (k : ℝ) ^ γ := by
      have h := symGradedNode_sub_block_eq τ hN hγ0.ne' 1 (j := k) (by omega) (by omega)
      rwa [symGradedNode_two_mul_mul τ hN hγ0.ne' 1, Nat.cast_one, sub_self, zero_mul, sub_zero,
        show 2 * 1 * N + k = n - 1 by omega] at h
    have htk1 : t n = symGradedRho τ γ N * ((k + 1 : ℕ) : ℝ) ^ γ := by
      have h := symGradedNode_sub_block_eq τ hN hγ0.ne' 1 (j := k + 1) hk1 (by omega)
      rwa [symGradedNode_two_mul_mul τ hN hγ0.ne' 1, Nat.cast_one, sub_self, zero_mul, sub_zero,
        show 2 * 1 * N + (k + 1) = n by omega] at h
    have hfrac : (d₁ : ℝ) / ((d₁ : ℝ) + 1) ≤ (k : ℝ) / ((k : ℝ) + 1) := by
      have hd_pos : (0 : ℝ) < d₁ + 1 := by exact_mod_cast (by omega : 0 < d₁ + 1)
      have hk_pos : (0 : ℝ) < k + 1 := by exact_mod_cast (by omega : 0 < k + 1)
      rw [div_le_div_iff₀ hd_pos hk_pos]
      have hdk : (d₁ : ℝ) ≤ k := by exact_mod_cast hk_ge
      nlinarith
    have hpow : (1 / 2 : ℝ) ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ γ := h_rat.trans (by
      push_cast; exact Real.rpow_le_rpow (by positivity) hfrac hγ0.le)
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hk1) γ)] at hpow
    change t n / 2 ≤ t (n - 1); rw [htk, htk1]; nlinarith
  · rcases le_or_gt n (4 * N) with hn4N | hn_gt4N
    · have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have hmid : t (3 * N) = τ / 2 := by
        have h := symGradedNode_sub_block_eq τ hN hγ0.ne' 1 hN le_rfl
        rw [symGradedNode_two_mul_mul τ hN hγ0.ne' 1, Nat.cast_one, sub_self, zero_mul, sub_zero,
          show 2 * 1 * N + N = 3 * N by ring, symGradedRho_def, Real.rpow_neg hN_pos.le,
          mul_assoc (τ / 2), inv_mul_cancel₀ (Real.rpow_pos_of_pos hN_pos γ).ne', mul_one] at h
        exact h
      have hlo : τ / 2 ≤ t (n - 1) := hmid ▸ ht_mono.monotone (by omega)
      have hhi : t n ≤ τ := (ht_mono.monotone hn4N).trans_eq (by
        have h := symGradedNode_two_mul_mul τ hN hγ0.ne' 2
        rw [show 2 * 2 * N = 4 * N by ring] at h; push_cast at h; linarith)
      change t n / 2 ≤ t (n - 1); linarith
    · have h4N : τ ≤ t (n - 1) := by
        have h := symGradedNode_two_mul_mul τ hN hγ0.ne' 2
        rw [show 2 * 2 * N = 4 * N by ring] at h; push_cast at h
        exact (by linarith : τ ≤ t (4 * N)).trans (ht_mono.monotone (by omega))
      have hstep := symGradedNode_step_le_half_tau hτ hγ0 hN (by omega : 1 ≤ n)
      rw [NumericalAnalysis.l1Step_def] at hstep
      change t n / 2 ≤ t (n - 1); linarith

/-- Global step-size bound relative to any interior point `s ∈ (t (k - 1), t k)`. -/
lemma symGradedStep_le_global {τ γ : ℝ} {N k : ℕ} {s : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hk : 2 * N + 2 ≤ k) (hs : s ∈ Ioo (symGradedNode τ γ N (k - 1))
      (symGradedNode τ γ N k)) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) k ≤
      γ * (2 : ℝ) ^ (γ - 1) * symGradedRho τ γ N ^ (1 / γ) * s ^ (1 - 1 / γ) := by
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hγ0 : 0 < γ := by linarith
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  let q := (k - 1) / (2 * N)
  obtain ⟨hq_lo, hq_hi⟩ := div_two_mul_bounds hN (by omega : 1 ≤ k)
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
  have hs_pos : 0 < s :=
    (symGradedNode_two_mul τ hN hγ0.ne' ▸ ht_mono (by omega : 2 * N < k - 1)).trans hs.1
  have hsub : t k - ((q : ℝ) - 1) * τ ≤ (2 : ℝ) ^ γ * s := by
    have hq_nn : 0 ≤ ((q : ℝ) - 1) * τ :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hq1)) hτ.le
    have hk_le := (symGradedNode_le_two_rpow_pred hτ hγ hN hk).trans
      (mul_le_mul_of_nonneg_left hs.1.le (by positivity))
    linarith
  have hexp : 0 ≤ 1 - 1 / γ := sub_nonneg.mpr ((div_le_one hγ0).mpr hγ)
  have hrpow :
      (t k - ((q : ℝ) - 1) * τ) ^ (1 - 1 / γ) ≤ (2 : ℝ) ^ (γ - 1) * s ^ (1 - 1 / γ) := by
    refine (Real.rpow_le_rpow (sub_nonneg.mpr ?_) hsub hexp).trans_eq ?_
    · rw [← symGradedNode_two_mul_mul τ hN hγ0.ne' q]
      exact ht_mono.monotone (by change 2 * q * N + 1 ≤ k at hq_lo; omega)
    · rw [Real.mul_rpow (by positivity) hs_pos.le, ← Real.rpow_mul zero_le_two,
        show γ * (1 - 1 / γ) = γ - 1 by field_simp [hγ0.ne']]
  calc NumericalAnalysis.l1Step t k
      ≤ γ * ρ ^ (1 / γ) * (t k - ((q : ℝ) - 1) * τ) ^ (1 - 1 / γ) :=
        symGradedStep_le hτ hγ hN hq1 hq_lo hq_hi
    _ ≤ γ * ρ ^ (1 / γ) * ((2 : ℝ) ^ (γ - 1) * s ^ (1 - 1 / γ)) := by gcongr
    _ = γ * (2 : ℝ) ^ (γ - 1) * ρ ^ (1 / γ) * s ^ (1 - 1 / γ) := by ring

/-- Global step-size bound `l1Step t n ≤ γ * ρ ^ (1 / γ) * t n ^ (1 - 1 / γ)` for
`2 * N + 1 ≤ n`. -/
lemma symGradedStep_self_le_global {τ γ : ℝ} {N n : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hn : 2 * N + 1 ≤ n) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) n ≤
      γ * symGradedRho τ γ N ^ (1 / γ) * symGradedNode τ γ N n ^ (1 - 1 / γ) := by
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hγ0 : 0 < γ := by linarith
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  let q := (n - 1) / (2 * N)
  obtain ⟨hq_lo, hq_hi⟩ := div_two_mul_bounds hN (by omega : 1 ≤ n)
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
  have hq_nn : 0 ≤ ((q : ℝ) - 1) * τ :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hq1)) hτ.le
  have hsub_pos : 0 ≤ t n - ((q : ℝ) - 1) * τ := by
    rw [← symGradedNode_two_mul_mul τ hN hγ0.ne' q]
    exact sub_nonneg.mpr ((strictMono_symGradedNode hτ hγ0 hN).monotone
      (by change 2 * q * N + 1 ≤ n at hq_lo; omega))
  calc NumericalAnalysis.l1Step t n
      ≤ γ * ρ ^ (1 / γ) * (t n - ((q : ℝ) - 1) * τ) ^ (1 - 1 / γ) :=
        symGradedStep_le hτ hγ hN hq1 hq_lo hq_hi
    _ ≤ γ * ρ ^ (1 / γ) * t n ^ (1 - 1 / γ) := by
        gcongr
        · exact sub_nonneg.mpr ((div_le_one hγ0).mpr hγ)
        · linarith

/-- Monotonicity comparison `(ρ / u) ^ e * u ^ (-1) ≤ (ρ / a) ^ β * (a ^ β * u ^ (-β - 1))`
for `0 < ρ ≤ a ≤ u` and `β ≤ e`. -/
lemma ratio_rpow_mul_inv_le {ρ a u e β : ℝ} (hρ : 0 < ρ) (hρa : ρ ≤ a) (hau : a ≤ u)
    (hβ : β ≤ e) :
    (ρ / u) ^ e * u ^ (-1 : ℝ) ≤ (ρ / a) ^ β * (a ^ β * u ^ (-β - 1)) := by
  have ha : 0 < a := hρ.trans_le hρa; have hu : 0 < u := ha.trans_le hau
  have hr1 : (ρ / u) ^ e ≤ (ρ / u) ^ β :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hu) ((div_le_one hu).mpr (hρa.trans hau)) hβ
  have hr2 : (ρ / u) ^ β * u ^ (-1 : ℝ) = (ρ / a) ^ β * (a ^ β * u ^ (-β - 1)) := by
    rw [Real.div_rpow hρ.le hu.le, Real.div_rpow hρ.le ha.le, Real.rpow_neg hu.le,
      Real.rpow_sub hu, Real.rpow_neg hu.le, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos ha β).ne', (Real.rpow_pos_of_pos hu β).ne', hu.ne']
  exact (mul_le_mul_of_nonneg_right hr1 (Real.rpow_nonneg hu.le _)).trans_eq hr2

/-- Second-order smoothness and derivative formulas for `s ↦ s ^ r` on `Ioi 0`. -/
lemma rpow_deriv_bounds_Ioi (r : ℝ) :
    ContDiffOn ℝ 2 (fun s : ℝ ↦ s ^ r) (Ioi 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), deriv (fun s : ℝ ↦ s ^ r) x = r * x ^ (r - 1)) ∧
      (∀ x ∈ Ioi (0 : ℝ), iteratedDeriv 2 (fun s : ℝ ↦ s ^ r) x = r * (r - 1) * x ^ (r - 2)) := by
  have hcd : ContDiffOn ℝ 2 (fun s : ℝ ↦ s ^ r) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx)
  have hd1 : ∀ x ∈ Ioi (0 : ℝ), deriv (fun s : ℝ ↦ s ^ r) x = r * x ^ (r - 1) := fun x hx ↦
    ((hasDerivAt_id' x).rpow_const (p := r) (Or.inl (mem_Ioi.mp hx).ne')).deriv.trans
      (by ring)
  refine ⟨hcd, hd1, fun x hx ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun s : ℝ ↦ s ^ r) =ᶠ[𝓝 x] fun s : ℝ ↦ r * s ^ (r - 1) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hd1
  rw [heq.deriv_eq]
  exact (((hasDerivAt_id' x).rpow_const (p := r - 1)
    (Or.inl (mem_Ioi.mp hx).ne')).const_mul r).deriv.trans (by
      rw [show r - 1 - 1 = r - 2 by ring]; ring)

/-- Lower bound comparing `Γ(1 - β) * \bar∂_t^β B(t_n)` against the continuous Caputo
main-part lower bound minus the piecewise-linear interpolation error residuals for `p < n`. -/
lemma l1CaputoDiff_localBarrierSingle_ge_main_sub_err {τ γ β : ℝ} (hτ : 0 < τ)
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1) {N p n : ℕ} (hN : 1 ≤ N)
    (hp : 2 * N + 1 ≤ p) (hpn : p < n) :
    let t := symGradedNode τ γ N
    let w : ℝ → ℝ := fun s ↦ s ^ (β - 1)
    ((2 - β) / 2) * t p ^ β * t n ^ (-β - 1) ≤
      Real.Gamma (1 - β) * NumericalAnalysis.l1CaputoDiff t β (2 * N)
          (fun k ↦ localBarrierSingle (1 - β) (t p) (t k)) n +
        (∑ j ∈ Finset.Icc (p + 1) (n - 1), ‖∫ s in t (j - 1)..t j,
            (t n - s) ^ (-β) • (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1))))‖ +
          ‖∫ s in t (n - 1)..t n,
            (t n - s) ^ (-β) •
              (deriv w s - (t n - t (n - 1))⁻¹ • (w (t n) - w (t (n - 1))))‖) := by
  intro t w
  have ht_mono := strictMono_symGradedNode hτ hγ hN
  have ht_Ici := ht_mono.strictMonoOn (Set.Ici (2 * N))
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
  have htp : 0 < t p := ht0 ▸ ht_mono (by omega)
  have htpn : t p < t n := ht_mono hpn
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hν : 0 < 1 - β := sub_pos.mpr hβ1
  have hw_Icc : ∀ {c d : ℝ}, t p ≤ c → c ≤ d →
      IntervalIntegrable (fun s : ℝ ↦ (t n - s) ^ (-β) * (-(1 - β) * s ^ (β - 2))) volume c d :=
    fun {c d} hpc hcd ↦ by
      have hp_rpow : IntervalIntegrable (fun s : ℝ ↦ (t n - s) ^ (-β)) volume c d := by
        simpa [sub_sub] using (intervalIntegral.intervalIntegrable_rpow'
          (a := t n - d) (b := t n - c) (r := -β) (by linarith)).comp_sub_left (t n) |>.symm
      exact hp_rpow.mul_continuousOn (uIcc_of_le hcd ▸ continuousOn_const.mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (htp.trans_le (hpc.trans hs.1)).ne'))
  have hpow_Icc : ∀ {c d : ℝ}, c ≤ d →
      IntervalIntegrable (fun s : ℝ ↦ (t n - s) ^ (-β)) volume c d := fun {c d} _ ↦ by
    simpa [sub_sub] using (intervalIntegral.intervalIntegrable_rpow'
      (a := t n - d) (b := t n - c) (r := -β) (by linarith)).comp_sub_left (t n) |>.symm
  have hsum_split : Real.Gamma (1 - β) * NumericalAnalysis.l1CaputoDiff t β (2 * N)
        (fun k ↦ localBarrierSingle (1 - β) (t p) (t k)) n =
      ∑ j ∈ Finset.Icc (2 * N + 1) p, Real.Gamma (1 - β) * NumericalAnalysis.l1MeshWeight t β n j *
          (localBarrierSingle (1 - β) (t p) (t j) -
            localBarrierSingle (1 - β) (t p) (t (j - 1))) +
        ∑ j ∈ Finset.Icc (p + 1) n, Real.Gamma (1 - β) * NumericalAnalysis.l1MeshWeight t β n j *
          (localBarrierSingle (1 - β) (t p) (t j) -
            localBarrierSingle (1 - β) (t p) (t (j - 1))) := by
    rw [NumericalAnalysis.l1CaputoDiff_def, Finset.mul_sum,
      show Finset.Icc (2 * N + 1) n = Finset.Icc (2 * N + 1) p ∪ Finset.Icc (p + 1) n by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul]; ring
  have hlin_sum : ∑ j ∈ Finset.Icc (2 * N + 1) p, Real.Gamma (1 - β) *
        NumericalAnalysis.l1MeshWeight t β n j * (localBarrierSingle (1 - β) (t p) (t j) -
          localBarrierSingle (1 - β) (t p) (t (j - 1))) =
      (t n ^ (1 - β) - (t n - t p) ^ (1 - β)) / ((1 - β) * t p ^ (2 - β)) := by
    have hterm : ∀ j ∈ Finset.Icc (2 * N + 1) p, Real.Gamma (1 - β) *
          NumericalAnalysis.l1MeshWeight t β n j * (localBarrierSingle (1 - β) (t p) (t j) -
            localBarrierSingle (1 - β) (t p) (t (j - 1))) =
        t p ^ (-(2 - β)) * ∫ s in t (j - 1)..t j, (t n - s) ^ (-β) := fun j hj ↦ by
      have hj_m := Finset.mem_Icc.mp hj
      have hstep : 0 < t j - t (j - 1) := NumericalAnalysis.l1Step_pos ht_Ici (by omega)
      rw [localBarrierSingle_eq_linear hν htp (ht0 ▸ ht_mono.monotone (by omega))
          (ht_mono.monotone hj_m.2),
        localBarrierSingle_eq_linear hν htp (ht0 ▸ ht_mono.monotone (by omega))
          (ht_mono.monotone (by omega)),
        NumericalAnalysis.l1MeshWeight_eq_integral hβ1 ht_Ici (by omega : 2 * N < j) n]
      have hexp : -(1 - β) - 1 = -(2 - β) := by ring
      rw [hexp, Real.rpow_neg htp.le]
      dsimp [t] at hstep ⊢
      field_simp [hG1.ne', hstep.ne', (Real.rpow_pos_of_pos htp (2 - β)).ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have htel := intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega : 2 * N ≤ p)
      fun k _ ↦ hpow_Icc (ht_mono.monotone (by omega : k ≤ k + 1))
    have hIcc_eq : ∑ j ∈ Finset.Icc (2 * N + 1) p, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β) =
        ∑ k ∈ Finset.Ico (2 * N) p, ∫ s in t k..t (k + 1), (t n - s) ^ (-β) :=
      Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega,
          by omega⟩)
        fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; rw [show j - 1 + 1 = j by omega]
    rw [hIcc_eq, htel]
    dsimp [t] at htp ⊢
    rw [show symGradedNode τ γ N (2 * N) = 0 from ht0,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-β)) (symGradedNode τ γ N n),
      integral_rpow (Or.inl (by linarith)), sub_zero, show -β + 1 = 1 - β by ring,
      Real.rpow_neg htp.le]
    field_simp [hν.ne', (Real.rpow_pos_of_pos htp (2 - β)).ne']
  have hrpow_sum : ∑ j ∈ Finset.Icc (p + 1) n, Real.Gamma (1 - β) *
        NumericalAnalysis.l1MeshWeight t β n j * (localBarrierSingle (1 - β) (t p) (t j) -
          localBarrierSingle (1 - β) (t p) (t (j - 1))) =
      (∫ s in t p..t n, (t n - s) ^ (-β) * (-(1 - β) * s ^ (β - 2))) -
        ∑ j ∈ Finset.Icc (p + 1) n, ∫ s in t (j - 1)..t j,
          (t n - s) ^ (-β) • (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1)))) := by
    have hd1 := (rpow_deriv_bounds_Ioi (β - 1)).2.1
    have hterm : ∀ j ∈ Finset.Icc (p + 1) n, Real.Gamma (1 - β) *
          NumericalAnalysis.l1MeshWeight t β n j * (localBarrierSingle (1 - β) (t p) (t j) -
            localBarrierSingle (1 - β) (t p) (t (j - 1))) =
        (∫ s in t (j - 1)..t j, (t n - s) ^ (-β) * (-(1 - β) * s ^ (β - 2))) -
          ∫ s in t (j - 1)..t j, (t n - s) ^ (-β) •
            (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1)))) := fun j hj ↦ by
      have hj_m := Finset.mem_Icc.mp hj
      have hstep : 0 < t j - t (j - 1) := NumericalAnalysis.l1Step_pos ht_Ici (by omega)
      have hj_eq : localBarrierSingle (1 - β) (t p) (t j) -
            localBarrierSingle (1 - β) (t p) (t (j - 1)) = w (t j) - w (t (j - 1)) := by
        rw [localBarrierSingle_eq_rpow hν htp (ht_mono.monotone (by omega)),
          localBarrierSingle_eq_rpow hν htp (ht_mono.monotone (by omega))]
        dsimp [w, t]; simp only [show -(1 - β) = β - 1 by ring]
      have hint_main := hw_Icc (ht_mono.monotone (by omega : p ≤ j - 1))
        (ht_mono.monotone (by omega : j - 1 ≤ j))
      have hint_sec : IntervalIntegrable (fun s : ℝ ↦ (t n - s) ^ (-β) *
            ((t j - t (j - 1))⁻¹ * (w (t j) - w (t (j - 1))))) volume (t (j - 1)) (t j) :=
        (hpow_Icc (ht_mono.monotone (by omega : j - 1 ≤ j))).mul_const _
      have hint_der : IntervalIntegrable (fun s : ℝ ↦ (t n - s) ^ (-β) * deriv w s)
          volume (t (j - 1)) (t j) :=
        hint_main.congr (fun s hs ↦ by
          rw [uIoc_of_le (ht_mono.monotone (by omega : j - 1 ≤ j))] at hs
          have hs0 : 0 < s := htp.trans_le ((ht_mono.monotone (by omega : p ≤ j - 1)).trans hs.1.le)
          rw [hd1 s hs0, show β - 1 - 1 = β - 2 by ring]; ring)
      have hint_congr : (∫ s in t (j - 1)..t j, (t n - s) ^ (-β) * (-(1 - β) * s ^ (β - 2))) =
          ∫ s in t (j - 1)..t j, (t n - s) ^ (-β) * deriv w s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [uIoc_of_le (ht_mono.monotone (by omega : j - 1 ≤ j))] at hs
        have hs0 : 0 < s := htp.trans_le ((ht_mono.monotone (by omega : p ≤ j - 1)).trans hs.1.le)
        rw [hd1 s hs0, show β - 1 - 1 = β - 2 by ring]; ring
      have hint_sub : (∫ s in t (j - 1)..t j, (t n - s) ^ (-β) * deriv w s) -
            (∫ s in t (j - 1)..t j, (t n - s) ^ (-β) *
              ((t j - t (j - 1))⁻¹ * (w (t j) - w (t (j - 1))))) =
          ∫ s in t (j - 1)..t j, (t n - s) ^ (-β) •
            (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1)))) := by
        rw [← intervalIntegral.integral_sub hint_der hint_sec]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [smul_eq_mul]; ring
      have hl1_eq : Real.Gamma (1 - β) * NumericalAnalysis.l1MeshWeight t β n j *
            (w (t j) - w (t (j - 1))) =
          ∫ s in t (j - 1)..t j, (t n - s) ^ (-β) *
            ((t j - t (j - 1))⁻¹ * (w (t j) - w (t (j - 1)))) := by
        rw [NumericalAnalysis.l1MeshWeight_eq_integral hβ1 ht_Ici (by omega : 2 * N < j) n,
          intervalIntegral.integral_mul_const]
        dsimp [t]; field_simp [hG1.ne', hstep.ne']
      rw [hj_eq, hl1_eq, hint_congr, ← hint_sub]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    have htel := intervalIntegral.sum_integral_adjacent_intervals_Ico hpn.le fun k hk ↦
      hw_Icc (ht_mono.monotone hk.1)
        (ht_mono.monotone (by omega : k ≤ k + 1))
    have hIcc_eq : ∑ j ∈ Finset.Icc (p + 1) n, ∫ s in t (j - 1)..t j,
          (t n - s) ^ (-β) * (-(1 - β) * s ^ (β - 2)) =
        ∑ k ∈ Finset.Ico p n, ∫ s in t k..t (k + 1),
          (t n - s) ^ (-β) * (-(1 - β) * s ^ (β - 2)) :=
      Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega,
          by omega⟩)
        fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; rw [show j - 1 + 1 = j by omega]
    rw [hIcc_eq, htel]
  have herr_sum : ∑ j ∈ Finset.Icc (p + 1) n, ∫ s in t (j - 1)..t j,
        (t n - s) ^ (-β) • (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1)))) ≤
      ∑ j ∈ Finset.Icc (p + 1) (n - 1), ‖∫ s in t (j - 1)..t j,
        (t n - s) ^ (-β) • (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1))))‖ +
      ‖∫ s in t (n - 1)..t n,
        (t n - s) ^ (-β) • (deriv w s - (t n - t (n - 1))⁻¹ • (w (t n) - w (t (n - 1))))‖ := by
    rw [show Finset.Icc (p + 1) n = insert n (Finset.Icc (p + 1) (n - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    exact add_le_add (Finset.sum_le_sum fun j _ ↦ Real.le_norm_self _) (le_abs_self _)
  have hmain := caputo_main_part_ge hβ0 hβ1 htp htpn
  rw [hsum_split, hlin_sum, hrpow_sum]
  linarith

end Papers.arxiv_2609_33406
