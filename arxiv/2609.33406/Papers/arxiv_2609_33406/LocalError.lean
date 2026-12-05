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

public import Papers.arxiv_2609_33406.LocalBarrierTheorem
public import Papers.arxiv_2609_33406.Schemes1D

import PaperLib.NumericalAnalysis.TimeIntegration.FractionalL1Gronwall
import Papers.arxiv_2609_33406.SingularQuadrature

/-!
# Local Error Analysis for the 1D SYM L1 Scheme (`Section 4.2`)

Formalizes Section 4.2 (*The local error analysis of SYM L1 scheme*) of Dakang Cen, Caixia Ou,
Seakweng Vong, and Zhibo Wang, *Some new numerical schemes for delay sub-diffusion equations via
the idea of symmetry*, `arXiv:2609.33406v1`:

1. `symGraded_l1_gronwall_kernel_G` (`Lemma Gronwall-G`, repaired to base index `2N` with
   nonnegative forcing `ξ, ψ ≥ 0`), `l1CaputoDiff_norm_mul_norm_le_discreteL2` (`Lemma lem-norm`),
   and `l1CaputoDiff_sqrt_sum_sq_le_symGraded` (`Lemma lem-ine`, without redundant nonnegativity).
2. `localErrorMLiteral` and `localErrorMRepaired` (`\mathbb{M}^n`), preserving the full
   `∑_{l=1}^ℓ` sum in Case 4 (`γ > (2 - β) / β`).
3. `symL1_1D_local_error` (`Theorem thm-error`, repaired Case 4) and
   `symL1_1D_local_error_away_from_singularity` / `_max` (`Corollary Local error` on `[t_*, ℓτ]`).

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 4.2, L1264–1446).

## Formalization Notes

- `Lemma Gronwall-G` (L1275) writes `u^0 + v^0` for `u^{2N} + v^{2N}` and omits `ξ^n, Ψ^n ≥ 0`.
- `Lemma lem-ine` (L1295) assumes `u_i^n ≥ 0`, which is unnecessary.
- `Theorem thm-error` Case 4 (`γ > (2 - β) / β`, L1313) drops the history blocks `l < ℓ` from
  `∑_{l=1}^ℓ (t_n - (l - 1)τ)^{β - (2 - β)/γ}` (`localErrorMRepaired`); away from block corners
  (`t_* > (ℓ - 1)τ`), `Corollary Local error` (L1434–1439) holds verbatim as stated.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Complementary-Kernel Gronwall and Norm Coercivity Lemmas (`L1268–1300`) -/

section GronwallAndNorms

/-- **Discrete L1 Gronwall inequality with complementary kernel `G` (`Lemma Gronwall-G`,
L1268–1277)** on `symGradedNode τ γ N`, repaired to base index `2 * N` and nonnegative `ξ, ψ`. -/
theorem symGraded_l1_gronwall_kernel_G {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K N n : ℕ} (hN : 1 ≤ N)
    (hn1 : 2 * N + 1 ≤ n) (hn2 : n ≤ 2 * (K + 1) * N) {u v ξ ψ : ℕ → ℝ}
    (hu_nn : ∀ k ∈ Finset.Icc (2 * N) (2 * (K + 1) * N), 0 ≤ u k)
    (hv_nn : ∀ k ∈ Finset.Icc (2 * N) (2 * (K + 1) * N), 0 ≤ v k)
    (hξ_nn : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), 0 ≤ ξ j)
    (hψ_nn : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), 0 ≤ ψ j)
    (hineq : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦ u k + v k) j * (u j + v j) ≤
        ξ j * (u j + v j) + ψ j ^ 2) :
    u n + v n ≤ u (2 * N) + v (2 * N) +
      Real.Gamma (2 - β) * l1Step (symGradedNode τ γ N) n ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) n,
          l1CompKernelG (symGradedNode τ γ N) β (2 * N) n j * (ξ j + ψ j) +
      (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩⟩ ψ := by
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have h2N_lt : 2 * N < n := by omega
  have hmem : ∀ {k}, k ∈ Finset.Icc (2 * N) n → k ∈ Finset.Icc (2 * N) (2 * (K + 1) * N) :=
    fun {k} hk ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hn2⟩
  have hmem1 : ∀ {j}, j ∈ Finset.Icc (2 * N + 1) n →
      j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) := fun {j} hj ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hn2⟩
  have hgr := l1_gronwall_kernel_G (t := symGradedNode τ γ N) hβ0 hβ1 ht h2N_lt
    (w := fun k ↦ u k + v k) (ξ := ξ) (ψ := ψ)
    (fun k hk ↦ add_nonneg (hu_nn k (hmem hk)) (hv_nn k (hmem hk)))
    (fun j hj ↦ hξ_nn j (hmem1 hj)) (fun j hj ↦ hψ_nn j (hmem1 hj))
    (fun j hj ↦ hineq j (hmem1 hj))
  simpa only [l1Step_def] using hgr

/-- **Discrete-$L^2$ L1 norm-product inequality (`Lemma lem-norm`, L1282–1286)** on
`symGradedNode τ γ N`. -/
theorem l1CaputoDiff_norm_mul_norm_le_discreteL2 {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {τ γ β : ℝ} {N n : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hN : 1 ≤ N)
    (u : ℕ → DiscreteL2Space ι w) :
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦ ‖u k‖) n * ‖u n‖ ≤
      ⟪l1CaputoDiff (symGradedNode τ γ N) β (2 * N) u n, u n⟫ := by
  rw [mul_comm]
  exact l1CaputoDiff_norm_mul_norm_le hβ0 hβ1 (strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)) u

/-- **Euclidean-sum L1 product inequality (`Lemma lem-ine`, L1294–1300)** on `symGradedNode τ γ N`
(proved without the redundant nonnegativity assumption). -/
theorem l1CaputoDiff_sqrt_sum_sq_le_symGraded {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ} (hN : 1 ≤ N) {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → ℝ) (n : ℕ) :
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
        (fun k ↦ Real.sqrt (∑ i ∈ s, u i k ^ 2)) n *
        Real.sqrt (∑ i ∈ s, u i n ^ 2) ≤
      ∑ i ∈ s, u i n * l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (u i) n :=
  l1CaputoDiff_sqrt_sum_sq_le hβ0 hβ1 (strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)) s u n

/-- Two-component specialization of `Lemma lem-ine` used in `Theorem thm-error` (`L1335`). -/
theorem l1CaputoDiff_sqrt_sq_add_sq_le_symGraded {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ} (hN : 1 ≤ N) (a b : ℕ → ℝ) (n : ℕ) :
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
        (fun k ↦ Real.sqrt (a k ^ 2 + b k ^ 2)) n *
        Real.sqrt (a n ^ 2 + b n ^ 2) ≤
      a n * l1CaputoDiff (symGradedNode τ γ N) β (2 * N) a n +
        b n * l1CaputoDiff (symGradedNode τ γ N) β (2 * N) b n := by
  let u : Fin 2 → ℕ → ℝ := ![a, b]
  have hsum : ∀ k : ℕ, (∑ i : Fin 2, u i k ^ 2) = a k ^ 2 + b k ^ 2 := fun k ↦ by
    simp [Fin.sum_univ_two, u]
  have h := l1CaputoDiff_sqrt_sum_sq_le_symGraded hτ hγ hβ0 hβ1 hN Finset.univ u n
  simpa only [Fin.sum_univ_two, hsum, u, Matrix.cons_val_zero, Matrix.cons_val_one] using h

end GronwallAndNorms

/-! ### 2. Literal and Repaired Local Error Envelopes (`\mathbb{M}^n`, L1309–1316) -/

section LocalErrorEnvelopes

/-- Literal local error quantity `\mathbb{M}^n` from `Theorem thm-error` (`L1309–1316`), whose
fourth branch (`γ > (2 - β) / β`) drops the history blocks `l < ℓ`. -/
noncomputable def localErrorMLiteral (τ γ β : ℝ) (N ℓ n : ℕ) : ℝ :=
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let s := t n - ((ℓ : ℝ) - 1) * τ
  if γ < 2 - β then (N : ℝ) ^ (-γ) * s ^ (β - 1)
  else if γ = 2 - β then (N : ℝ) ^ (β - 2) * s ^ (β - 1) * (1 + Real.log (s / ρ))
  else if γ ≤ (2 - β) / β then
    (N : ℝ) ^ (β - 2) * s ^ (β - (2 - β) / γ) * Real.log (2 * (N : ℝ))
  else (N : ℝ) ^ (β - 2) * s ^ (β - (2 - β) / γ)

theorem localErrorMLiteral_def (τ γ β : ℝ) (N ℓ n : ℕ) :
    localErrorMLiteral τ γ β N ℓ n =
      let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
      let s := t n - ((ℓ : ℝ) - 1) * τ
      if γ < 2 - β then (N : ℝ) ^ (-γ) * s ^ (β - 1)
      else if γ = 2 - β then (N : ℝ) ^ (β - 2) * s ^ (β - 1) * (1 + Real.log (s / ρ))
      else if γ ≤ (2 - β) / β then
        (N : ℝ) ^ (β - 2) * s ^ (β - (2 - β) / γ) * Real.log (2 * (N : ℝ))
      else (N : ℝ) ^ (β - 2) * s ^ (β - (2 - β) / γ) := by rfl

/-- Repaired local error quantity `\mathbb{M}^n` for `Theorem thm-error`: agrees with
`localErrorMLiteral` for `γ ≤ (2 - β) / β` and retains all blocks `l ∈ Finset.Icc 1 ℓ` in the
fourth branch `γ > (2 - β) / β`. -/
noncomputable def localErrorMRepaired (τ γ β : ℝ) (N ℓ n : ℕ) : ℝ :=
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let s := t n - ((ℓ : ℝ) - 1) * τ
  if γ < 2 - β then (N : ℝ) ^ (-γ) * s ^ (β - 1)
  else if γ = 2 - β then (N : ℝ) ^ (β - 2) * s ^ (β - 1) * (1 + Real.log (s / ρ))
  else if γ ≤ (2 - β) / β then
    (N : ℝ) ^ (β - 2) * s ^ (β - (2 - β) / γ) * Real.log (2 * (N : ℝ))
  else
    ∑ l ∈ Finset.Icc 1 ℓ, (N : ℝ) ^ (β - 2) * (t n - ((l : ℝ) - 1) * τ) ^ (β - (2 - β) / γ)

theorem localErrorMRepaired_def (τ γ β : ℝ) (N ℓ n : ℕ) :
    localErrorMRepaired τ γ β N ℓ n =
      let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
      let s := t n - ((ℓ : ℝ) - 1) * τ
      if γ < 2 - β then (N : ℝ) ^ (-γ) * s ^ (β - 1)
      else if γ = 2 - β then (N : ℝ) ^ (β - 2) * s ^ (β - 1) * (1 + Real.log (s / ρ))
      else if γ ≤ (2 - β) / β then
        (N : ℝ) ^ (β - 2) * s ^ (β - (2 - β) / γ) * Real.log (2 * (N : ℝ))
      else
        ∑ l ∈ Finset.Icc 1 ℓ,
          (N : ℝ) ^ (β - 2) * (t n - ((l : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) := by rfl

/-- Case 1 (`γ < 2 - β`) formula for `localErrorMRepaired`. -/
lemma localErrorMRepaired_of_lt (τ γ β : ℝ) (N ℓ n : ℕ) (h : γ < 2 - β) :
    localErrorMRepaired τ γ β N ℓ n =
      (N : ℝ) ^ (-γ) * (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - 1) := by
  rw [localErrorMRepaired_def, ite_eq_left h]

/-- Case 2 (`γ = 2 - β`) formula for `localErrorMRepaired`. -/
lemma localErrorMRepaired_of_eq (τ γ β : ℝ) (N ℓ n : ℕ) (h : γ = 2 - β) :
    localErrorMRepaired τ γ β N ℓ n =
      (N : ℝ) ^ (β - 2) * (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - 1) *
        (1 + Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) / symGradedRho τ γ N)) := by
  rw [localErrorMRepaired_def, ite_eq_right (not_lt.mpr h.ge), ite_eq_left h]

/-- Case 3 (`2 - β < γ ≤ (2 - β)/β`) formula for `localErrorMRepaired`. -/
lemma localErrorMRepaired_of_Ioc (τ γ β : ℝ) (N ℓ n : ℕ) (h1 : 2 - β < γ)
    (h2 : γ ≤ (2 - β) / β) :
    localErrorMRepaired τ γ β N ℓ n =
      (N : ℝ) ^ (β - 2) * (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) *
        Real.log (2 * (N : ℝ)) := by
  rw [localErrorMRepaired_def, ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne', ite_eq_left h2]

/-- Case 4 (`(2 - β)/β < γ`) formula for `localErrorMRepaired`. -/
lemma localErrorMRepaired_of_gt (τ γ β : ℝ) (N ℓ n : ℕ) (h1 : 2 - β < γ)
    (h2 : (2 - β) / β < γ) :
    localErrorMRepaired τ γ β N ℓ n = ∑ l ∈ Finset.Icc 1 ℓ,
      (N : ℝ) ^ (β - 2) * (symGradedNode τ γ N n - ((l : ℝ) - 1) * τ) ^ (β - (2 - β) / γ) := by
  rw [localErrorMRepaired_def, ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne',
    ite_eq_right (not_le.mpr h2)]

/-- Block-corner distance lower bound `ρ ≤ t_n - (l - 1)τ` for `1 ≤ l ≤ ℓ` and `2ℓN + 1 ≤ n`. -/
lemma symGradedNode_sub_block_ge_rho_mem {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {N l ℓ n : ℕ} (hN : 1 ≤ N) (hl : l ∈ Finset.Icc 1 ℓ) (hn : 2 * ℓ * N + 1 ≤ n) :
    symGradedRho τ γ N ≤ symGradedNode τ γ N n - ((l : ℝ) - 1) * τ := by
  have hln : 2 * l * N + 1 ≤ n := by nlinarith [(Finset.mem_Icc.mp hl).2]
  have h1 := symGradedNode_sub_block_eq τ hN hγ.ne' l (j := 1) le_rfl hN
  rw [symGradedNode_two_mul_mul τ hN hγ.ne' l, Nat.cast_one, Real.one_rpow, mul_one] at h1
  linarith [(strictMono_symGradedNode hτ hγ hN).monotone hln]

/-- Nonnegativity of `localErrorMRepaired` for `2ℓN + 1 ≤ n`. -/
lemma localErrorMRepaired_nonneg {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) {N ℓ n : ℕ}
    (hN : 1 ≤ N) (hℓ : 1 ≤ ℓ) (hn : 2 * ℓ * N + 1 ≤ n) :
    0 ≤ localErrorMRepaired τ γ β N ℓ n := by
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have hsn := symGradedNode_sub_block_ge_rho_mem hτ hγ hN (Finset.mem_Icc.mpr ⟨hℓ, le_rfl⟩) hn
  have hlog_nn : 0 ≤ Real.log ((symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) / symGradedRho τ γ N) :=
    Real.log_nonneg ((one_le_div hρ).mpr hsn)
  have hlog2N : 0 ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  rw [localErrorMRepaired_def]
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (hρ.le.trans hsn) _)
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (hρ.le.trans hsn) _)) (by linarith)
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (hρ.le.trans hsn) _)) hlog2N
  · exact Finset.sum_nonneg fun l hl ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (hρ.le.trans (symGradedNode_sub_block_ge_rho_mem hτ hγ hN hl hn)) _)

end LocalErrorEnvelopes

/-! ### 3. Step Gronwall Estimate and Delay-Block Induction Helpers (`L1318–1429`) -/

section StepAndInduction

/-- Nonnegativity of the complementary kernel `G` on `symGradedNode`. -/
lemma symGraded_l1CompKernelG_nonneg {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N n j : ℕ} (hN : 1 ≤ N) :
    0 ≤ l1CompKernelG (symGradedNode τ γ N) β (2 * N) n j := by
  rcases le_or_gt j (2 * N) with hj | hj
  · rw [l1CompKernelG_of_le _ _ hj]
  · rcases le_or_gt n (2 * N) with hn | hn
    · rw [l1CompKernelG_of_lt _ _ (by omega : n < j)]
    · rw [l1CompKernelG_def]
      have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
      have hP := l1CompKernelP_nonneg hβ0 hβ1 ht (n := n) (j := j)
      have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - β)
      have hstep : 0 < symGradedNode τ γ N n - symGradedNode τ γ N (n - 1) :=
        sub_pos.mpr (ht (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega))
      exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hG2.le (Real.rpow_nonneg hstep.le _))) hP

/-- Complementary-kernel energy bound `(con)` (`L1348`) for the 1D SYM L1 error system. -/
theorem symL1_1D_local_step_gronwall {m : ℕ} {h₁ : ℝ} [Fact (0 < h₁)] {τ γ β : ℝ} {K N : ℕ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hN : 1 ≤ N)
    {R_u R_v R_s eU eV : ℕ → DiscreteL2Space (Fin m) h₁}
    (herr : IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s eU eV)
    {n : ℕ} (hn1 : 2 * N + 1 ≤ n) (hn2 : n ≤ 2 * (K + 1) * N) :
    let t := symGradedNode τ γ N
    Real.sqrt (‖eV n‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU n)‖ ^ 2) ≤
      Real.Gamma (2 - β) * l1Step t n ^ β * ∑ j ∈ Finset.Icc (2 * N + 1) n,
        l1CompKernelG t β (2 * N) n j *
          (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖discreteGrad1DCLM m h₁ (R_u j)‖) := by
  intro t
  let D := discreteGrad1DCLM m h₁
  let u_n : ℕ → ℝ := fun k ↦ ‖eV k‖
  let v_n : ℕ → ℝ := fun k ↦ ‖D (eU k)‖
  let w_n : ℕ → ℝ := fun k ↦ Real.sqrt (u_n k ^ 2 + v_n k ^ 2)
  let ξ : ℕ → ℝ := fun j ↦ ‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖D (R_u j)‖
  have ht_Ici := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have hclm : ∀ k, D (l1CaputoDiff t β (2 * N) eU k) =
      l1CaputoDiff t β (2 * N) (fun r ↦ D (eU r)) k := fun k ↦ by
    simp only [l1CaputoDiff_def, map_sum, map_smul, map_sub]
  have hineq : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      l1CaputoDiff t β (2 * N) w_n j * w_n j ≤ ξ j * w_n j + (0 : ℝ) ^ 2 := fun j hj ↦ by
    have hv_eq := herr.v_err j hj
    have hu_eq := congrArg D (herr.u_err j hj)
    rw [map_add, hclm j] at hu_eq
    have h1 : ⟪l1CaputoDiff t β (2 * N) eV j, eV j⟫ + ⟪D (eU j), D (eV j)⟫ +
        ⟪eU (j - 2 * N), eV j⟫ = ⟪-R_v j + R_s j, eV j⟫ := by
      rw [← inner_dirichletLaplacian1DCLM_eq_inner_grad m h₁ (eU j) (eV j),
        ← inner_add_left, ← inner_add_left, hv_eq]
    have h2 : ⟪D (eU j), D (eV j)⟫ =
        ⟪l1CaputoDiff t β (2 * N) (fun k ↦ D (eU k)) j, D (eU j)⟫ + ⟪D (R_u j), D (eU j)⟫ := by
      rw [real_inner_comm (D (eV j)) (D (eU j)), hu_eq, inner_add_left]
    have hid : ⟪l1CaputoDiff t β (2 * N) eV j, eV j⟫ +
        ⟪l1CaputoDiff t β (2 * N) (fun k ↦ D (eU k)) j, D (eU j)⟫ =
        ⟪-R_v j + R_s j - eU (j - 2 * N), eV j⟫ + ⟪-D (R_u j), D (eU j)⟫ := by
      rw [inner_sub_left, inner_neg_left]; linarith
    have hn_v := l1CaputoDiff_norm_mul_norm_le_discreteL2 hτ hγ hβ0 hβ1 hN eV (n := j)
    have hn_u :=
      l1CaputoDiff_norm_mul_norm_le_discreteL2 hτ hγ hβ0 hβ1 hN (fun k ↦ D (eU k)) (n := j)
    have h_ine := l1CaputoDiff_sqrt_sq_add_sq_le_symGraded hτ hγ hβ0 hβ1 hN u_n v_n j
    have hcs1 : ⟪-R_v j + R_s j - eU (j - 2 * N), eV j⟫ ≤
        (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖) * u_n j := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have ht1 := norm_sub_le (-R_v j + R_s j) (eU (j - 2 * N))
      have ht2 := norm_add_le (-R_v j) (R_s j); rw [norm_neg] at ht2; linarith
    have hcs2 : ⟪-D (R_u j), D (eU j)⟫ ≤ ‖D (R_u j)‖ * v_n j := by
      simpa [v_n, norm_neg] using real_inner_le_norm (-D (R_u j)) (D (eU j))
    have hu_le_w : u_n j ≤ w_n j := by
      dsimp [u_n, w_n]
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (eV j))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hv_le_w : v_n j ≤ w_n j := by
      dsimp [v_n, w_n]
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (D (eU j)))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hrhs : (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖) * u_n j + ‖D (R_u j)‖ * v_n j ≤
        ξ j * w_n j + (0 : ℝ) ^ 2 := by
      have ha_nn : 0 ≤ ‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ := by positivity
      calc (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖) * u_n j + ‖D (R_u j)‖ * v_n j
          ≤ (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖) * w_n j + ‖D (R_u j)‖ * w_n j :=
            add_le_add (mul_le_mul_of_nonneg_left hu_le_w ha_nn)
              (mul_le_mul_of_nonneg_left hv_le_w (norm_nonneg _))
        _ = ξ j * w_n j + (0 : ℝ) ^ 2 := by dsimp [ξ]; ring
    change l1CaputoDiff t β (2 * N) w_n j * w_n j ≤ ξ j * w_n j + (0 : ℝ) ^ 2
    dsimp only [t, D, u_n, v_n, w_n] at hn_v hn_u hid h_ine hrhs ⊢
    linarith
  have hgr := symGraded_l1_gronwall_kernel_G hτ hγ hβ0 hβ1 hN hn1 hn2
    (u := w_n) (v := fun _ ↦ 0) (ξ := ξ) (ψ := fun _ ↦ 0)
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by dsimp [ξ]; positivity) (fun _ _ ↦ le_rfl)
    (fun j hj ↦ by simpa only [add_zero] using hineq j hj)
  have hw2N : w_n (2 * N) = 0 := by
    have heU0 : eU (2 * N) = 0 := herr.u_hist (2 * N) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp [w_n, u_n, v_n, D, herr.v_init, heU0]
  have hsup0 : (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩⟩
      (fun _ : ℕ ↦ (0 : ℝ)) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : ℕ ↦ (0 : ℝ)) (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩))
  simpa only [w_n, u_n, v_n, D, ξ, t, hw2N, hsup0, add_zero, zero_add] using hgr

private lemma multi_alpha_term_le_beta_term {τ γ α β : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hα0 : 0 < α) (hβ0 : 0 ≤ β) (hβα : β ≤ α) {K N p j : ℕ} (hN : 1 ≤ N) (_hp1 : 1 ≤ p)
    (hpK : p ≤ K) (hj1 : 2 * p * N + 1 ≤ j) (hj2 : j ≤ 2 * (p + 1) * N) :
    let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
    ∑ l ∈ Finset.Icc 1 p, (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
        (ρ / (t j - ((l : ℝ) - 1) * τ)) ^ min ((l : ℝ) * α + 1) ((2 - β) / γ) ≤
      max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * α) *
        ∑ l ∈ Finset.Icc 1 p, (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
          (ρ / (t j - ((l : ℝ) - 1) * τ)) ^ min ((l : ℝ) * β + 1) ((2 - β) / γ) := by
  intro t ρ
  have hγ0 : 0 < γ := by linarith
  have hρ := symGradedRho_pos (γ := γ) hτ hN
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  have htK : t (2 * (K + 1) * N) = (K : ℝ) * τ := by
    simpa using symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1)
  have htj_le : t j ≤ (K : ℝ) * τ :=
    htK ▸ ht_mono.monotone (hj2.trans (by nlinarith [hpK]))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
  have hlm := Finset.mem_Icc.mp hl
  let s := t j - ((l : ℝ) - 1) * τ
  have hs_ge : ρ ≤ s := symGradedNode_sub_block_ge_rho_mem hτ hγ0 hN hl hj1
  have hs_pos : 0 < s := hρ.trans_le hs_ge
  have hs_le : s ≤ (K : ℝ) * τ := by
    have : 0 ≤ ((l : ℝ) - 1) * τ := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hlm.1)) hτ.le
    dsimp [s]; linarith
  have hexp_diff : 0 ≤ ((l : ℝ) - 1) * α - ((l : ℝ) - 1) * β := by
    have hl1 : (0 : ℝ) ≤ (l : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hlm.1)
    nlinarith
  have hexp_le : ((l : ℝ) - 1) * α - ((l : ℝ) - 1) * β ≤ (K : ℝ) * α := by
    have hlK : (l : ℝ) - 1 ≤ K := by
      have : (l : ℝ) ≤ K := by exact_mod_cast hlm.2.trans hpK
      linarith
    have h1 := mul_le_mul_of_nonneg_right hlK hα0.le
    have h2 : 0 ≤ ((l : ℝ) - 1) * β := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hlm.1)) hβ0
    linarith
  have hs_pow : s ^ (((l : ℝ) - 1) * α) ≤
      max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * α) * s ^ (((l : ℝ) - 1) * β) := by
    have hsplit : s ^ (((l : ℝ) - 1) * α) =
        s ^ (((l : ℝ) - 1) * α - ((l : ℝ) - 1) * β) * s ^ (((l : ℝ) - 1) * β) := by
      rw [← Real.rpow_add hs_pos]; congr 1; ring
    rw [hsplit]
    have hpow1 : s ^ (((l : ℝ) - 1) * α - ((l : ℝ) - 1) * β) ≤
        max 1 ((K : ℝ) * τ) ^ (((l : ℝ) - 1) * α - ((l : ℝ) - 1) * β) :=
      Real.rpow_le_rpow hs_pos.le (hs_le.trans (le_max_right _ _)) hexp_diff
    have hpow2 : max 1 ((K : ℝ) * τ) ^ (((l : ℝ) - 1) * α - ((l : ℝ) - 1) * β) ≤
        max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * α) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hexp_le
    exact mul_le_mul_of_nonneg_right (hpow1.trans hpow2) (Real.rpow_nonneg hs_pos.le _)
  have hrat_pow : (ρ / s) ^ min ((l : ℝ) * α + 1) ((2 - β) / γ) ≤
      (ρ / s) ^ min ((l : ℝ) * β + 1) ((2 - β) / γ) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hs_pos) ((div_le_one hs_pos).mpr hs_ge)
      (min_le_min (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; nlinarith) le_rfl)
  calc s ^ (((l : ℝ) - 1) * α) * (ρ / s) ^ min ((l : ℝ) * α + 1) ((2 - β) / γ)
      ≤ (max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * α) * s ^ (((l : ℝ) - 1) * β)) *
          (ρ / s) ^ min ((l : ℝ) * β + 1) ((2 - β) / γ) :=
        mul_le_mul hs_pow hrat_pow (Real.rpow_nonneg (div_nonneg hρ.le hs_pos.le) _)
          (by positivity)
    _ = max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * α) *
          (s ^ (((l : ℝ) - 1) * β) * (ρ / s) ^ min ((l : ℝ) * β + 1) ((2 - β) / γ)) := by ring

/-- Single-block inhomogeneous energy step estimate in `Theorem thm-error`. -/
theorem localError_base_step {m : ℕ} {h₁ : ℝ} [Fact (0 < h₁)]
    {τ γ α β C_u C_v C_s : ℝ} {K N : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α)
    (hN : 1 ≤ N) (hCu : 0 ≤ C_u) (hCs : 0 ≤ C_s)
    {R_u R_v R_s eU eV : ℕ → DiscreteL2Space (Fin m) h₁}
    (herr : IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s eU eV)
    (hRu : ∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
      ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_u * ∑ l ∈ Finset.Icc 1 p,
        (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
          (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
            min ((l : ℝ) * α + 1) ((2 - β) / γ))
    (hRv : ∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
      ‖R_v j‖ ≤ C_v * ∑ l ∈ Finset.Icc 1 p,
        (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
            min ((l : ℝ) * β + 1) ((2 - β) / γ))
    (hRs : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * h₁ ^ 2)
    {n : ℕ} (hn1 : 2 * N + 1 ≤ n) (hn2 : n ≤ 2 * (K + 1) * N) :
    let t := symGradedNode τ γ N
    let C_rvu := C_v + C_u * max 1 ((K : ℝ) * τ) ^ ((K : ℝ) * α)
    let η : ℕ → ℝ := fun l ↦ min ((l : ℝ) * β + 1) ((2 - β) / γ) - 1
    Real.sqrt (‖eV n‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU n)‖ ^ 2) ≤
      (C_s / Real.Gamma (1 + β)) * (t n ^ β * h₁ ^ 2) +
        C_rvu * localKernelB τ γ β N η n +
        Real.Gamma (2 - β) * l1Step t n ^ β * ∑ j ∈ Finset.Icc (2 * N + 1) n,
          l1CompKernelG t β (2 * N) n j * ‖eU (j - 2 * N)‖ := by
  intro t C_rvu η
  have hγ0 : 0 < γ := by linarith
  have hgr := symL1_1D_local_step_gronwall hτ hγ0 hβ0.le hβ1 hN herr hn1 hn2
  dsimp only at hgr
  have hG_nn : ∀ j, 0 ≤ l1CompKernelG t β (2 * N) n j := fun j ↦
    symGraded_l1CompKernelG_nonneg hτ hγ0 hβ0.le hβ1 hN
  have hstep_pos : 0 ≤ Real.Gamma (2 - β) * l1Step t n ^ β :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.rpow_nonneg (l1Step_pos (strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N))
        (by omega)).le _)
  let f_g : ℕ → ℝ := fun j ↦ ∑ l ∈ Finset.Icc 1 ((j - 1) / (2 * N)),
    (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
      (symGradedRho τ γ N / (t j - ((l : ℝ) - 1) * τ)) ^ (η l + 1)
  have h_rvu : ∀ j ∈ Finset.Icc (2 * N + 1) n,
      ‖R_v j‖ + ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_rvu * f_g j := fun j hj ↦ by
    have hjm := Finset.mem_Icc.mp hj
    obtain ⟨hp1, _, hpK, hp_lo, hp_hi, _⟩ := block_of_mem_Icc hN le_rfl
      (hn2 : n ≤ 2 * (K + 1) * N) hj
    let p := (j - 1) / (2 * N)
    have h_a := multi_alpha_term_le_beta_term hτ hγ hα0 hβ0.le hβα hN hp1 hpK hp_lo hp_hi
    have h_u := (hRu p (Finset.mem_Icc.mpr ⟨hp1, hpK⟩) j
      (Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩)).trans (mul_le_mul_of_nonneg_left h_a hCu)
    have h_v := hRv p (Finset.mem_Icc.mpr ⟨hp1, hpK⟩) j (Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩)
    have hfg_eq : f_g j = ∑ l ∈ Finset.Icc 1 p, (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
        (symGradedRho τ γ N / (t j - ((l : ℝ) - 1) * τ)) ^ min ((l : ℝ) * β + 1) ((2 - β) / γ) := by
      refine Finset.sum_congr rfl fun _ _ ↦ by dsimp [η]; ring_nf
    rw [← hfg_eq] at h_u h_v
    dsimp [C_rvu]; linarith
  have h_split : ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j *
        (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖discreteGrad1DCLM m h₁ (R_u j)‖) ≤
      ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * (C_s * h₁ ^ 2) +
        ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * (C_rvu * f_g j) +
        ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * ‖eU (j - 2 * N)‖ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm := Finset.mem_Icc.mp hj
    have hjK : j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
      Finset.mem_Icc.mpr ⟨hjm.1, hjm.2.trans hn2⟩
    have h1 := h_rvu j hj
    have h2 := hRs j hjK
    have hG := hG_nn j
    calc l1CompKernelG t β (2 * N) n j *
            (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖discreteGrad1DCLM m h₁ (R_u j)‖)
        ≤ l1CompKernelG t β (2 * N) n j *
            (C_s * h₁ ^ 2 + C_rvu * f_g j + ‖eU (j - 2 * N)‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hG
      _ = _ := by ring
  have hRs_bd : Real.Gamma (2 - β) * l1Step t n ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * (C_s * h₁ ^ 2) ≤
      (C_s / Real.Gamma (1 + β)) * (t n ^ β * h₁ ^ 2) := by
    have hsumG := sum_l1CompKernelG_symGraded_le hτ hγ0 hβ0 hβ1 hN hn1
    calc Real.Gamma (2 - β) * l1Step t n ^ β *
          ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * (C_s * h₁ ^ 2)
        = (C_s * h₁ ^ 2) * (Real.Gamma (2 - β) * l1Step t n ^ β *
            ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (C_s * h₁ ^ 2) * (t n ^ β / Real.Gamma (1 + β)) :=
          mul_le_mul_of_nonneg_left hsumG (mul_nonneg hCs (sq_nonneg h₁))
      _ = (C_s / Real.Gamma (1 + β)) * (t n ^ β * h₁ ^ 2) := by ring
  have hB_eq : Real.Gamma (2 - β) * l1Step t n ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * (C_rvu * f_g j) =
      C_rvu * localKernelB τ γ β N η n := by
    rw [localKernelB_def, ite_eq_right (by omega : ¬ n ≤ 2 * N)]
    have hsum_fg : ∑ j ∈ Finset.Icc (2 * N + 1) n,
          l1CompKernelG t β (2 * N) n j * (C_rvu * f_g j) =
        C_rvu * ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * f_g j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_fg]
    dsimp [f_g, t, η]
    ring
  calc Real.sqrt (‖eV n‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU n)‖ ^ 2)
      ≤ Real.Gamma (2 - β) * l1Step t n ^ β * (∑ j ∈ Finset.Icc (2 * N + 1) n,
            l1CompKernelG t β (2 * N) n j * (C_s * h₁ ^ 2) +
          ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * (C_rvu * f_g j) +
          ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * ‖eU (j - 2 * N)‖) :=
        hgr.trans (mul_le_mul_of_nonneg_left h_split hstep_pos)
    _ = Real.Gamma (2 - β) * l1Step t n ^ β * ∑ j ∈ Finset.Icc (2 * N + 1) n,
            l1CompKernelG t β (2 * N) n j * (C_s * h₁ ^ 2) +
          Real.Gamma (2 - β) * l1Step t n ^ β * ∑ j ∈ Finset.Icc (2 * N + 1) n,
            l1CompKernelG t β (2 * N) n j * (C_rvu * f_g j) +
          Real.Gamma (2 - β) * l1Step t n ^ β * ∑ j ∈ Finset.Icc (2 * N + 1) n,
            l1CompKernelG t β (2 * N) n j * ‖eU (j - 2 * N)‖ := by ring
    _ ≤ _ := add_le_add (add_le_add hRs_bd hB_eq.le) le_rfl

/-- Delay-block error splitting in `Theorem thm-error`. -/
theorem localError_delay_split {m : ℕ} {h₁ L₁ τ γ β C_prev : ℝ} {K N ℓ n : ℕ}
    [Fact (0 < h₁)] (hL₁ : 0 < L₁) (hmh : ((m : ℝ) + 1) * h₁ ≤ L₁) (hτ : 0 < τ) (hγ : 0 < γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hN : 1 ≤ N) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K)
    (hn1 : 2 * ℓ * N + 1 ≤ n) (hn2 : n ≤ 2 * (ℓ + 1) * N) (hCp : 0 ≤ C_prev)
    {eU eV : ℕ → DiscreteL2Space (Fin m) h₁}
    (hu_hist : ∀ k ∈ Finset.Icc 1 (2 * N), eU k = 0)
    (hih : ∀ p ∈ Finset.Icc 1 (ℓ - 1), ∀ k ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
      Real.sqrt (‖eV k‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU k)‖ ^ 2) ≤
        C_prev * (symGradedNode τ γ N k ^ β * h₁ ^ 2 + localErrorMRepaired τ γ β N p k)) :
    let t := symGradedNode τ γ N
    let g_err : ℕ → ℝ := fun j ↦
      if j ≤ 4 * N then 0 else localErrorMRepaired τ γ β N ((j - 1) / (2 * N) - 1) (j - 2 * N)
    let B_err : ℕ → ℝ := fun r ↦
      if r ≤ 2 * N then 0 else Real.Gamma (2 - β) * l1Step t r ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) r, l1CompKernelG t β (2 * N) r j * g_err j
    Real.Gamma (2 - β) * l1Step t n ^ β * ∑ j ∈ Finset.Icc (2 * N + 1) n,
        l1CompKernelG t β (2 * N) n j * ‖eU (j - 2 * N)‖ ≤
      ((L₁ / 2) * (((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) * C_prev) * (t n ^ β * h₁ ^ 2) +
        ((L₁ / 2) * C_prev) * B_err n ∧
      B_err (2 * N) = 0 ∧ (∀ r, 0 ≤ B_err r) ∧
      (∀ j ∈ Finset.Icc (2 * N + 1) n, l1CaputoDiff t β (2 * N) B_err j = g_err j) := by
  intro t g_err B_err
  have ht_mono := strictMono_symGradedNode hτ hγ hN
  have ht_Ici := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have h2N1_n : 2 * N + 1 ≤ n := by nlinarith [hℓ1]
  have hn_K : n ≤ 2 * (K + 1) * N := hn2.trans (by nlinarith [hℓK])
  have htK : t (2 * (K + 1) * N) = (K : ℝ) * τ := by
    simpa using symGradedNode_two_mul_mul τ hN hγ.ne' (K + 1)
  have htn_nn : 0 ≤ t n :=
    (symGradedNode_two_mul τ hN hγ.ne').symm.trans_le (ht_mono.monotone (by omega))
  have htn_K : t n ≤ (K : ℝ) * τ := htK ▸ ht_mono.monotone hn_K
  have htn_pow : t n ^ β ≤ ((K : ℝ) * τ) ^ β := Real.rpow_le_rpow htn_nn htn_K hβ0.le
  have hG1_pos : 0 < Real.Gamma (1 + β) := Real.Gamma_pos_of_pos (by linarith)
  have hG_nn : ∀ r j, 0 ≤ l1CompKernelG t β (2 * N) r j := fun _ _ ↦
    symGraded_l1CompKernelG_nonneg hτ hγ hβ0.le hβ1 hN
  have hg_nn : ∀ j, 2 * N + 1 ≤ j → 0 ≤ g_err j := fun j hj ↦ by
    dsimp [g_err]; split_ifs with hj4
    · exact le_rfl
    · push Not at hj4
      have h2N : 0 < 2 * N := by omega
      let p := (j - 1) / (2 * N)
      have hp2 : 2 ≤ p := (Nat.le_div_iff_mul_le h2N).mpr (by omega)
      obtain ⟨hp_lo, hp_hi⟩ := div_two_mul_bounds hN (by omega : 1 ≤ j)
      have hp1 : 1 ≤ p - 1 := by omega
      have hj_lo : 2 * (p - 1) * N + 1 ≤ j - 2 * N := by
        have hmul : 2 * (p - 1) * N + 2 * N = 2 * p * N := by
          have : p = p - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm; nlinarith
        change 2 * p * N + 1 ≤ j at hp_lo; omega
      exact localErrorMRepaired_nonneg hτ hγ hN hp1 hj_lo
  have hB0 : B_err (2 * N) = 0 := by simp [B_err]
  have hB_nn : ∀ r, 0 ≤ B_err r := fun r ↦ by
    dsimp [B_err]; split_ifs with hr
    · exact le_rfl
    · push Not at hr
      have hstep : 0 < t r - t (r - 1) :=
        sub_pos.mpr (ht_Ici (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega))
      refine mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.rpow_nonneg hstep.le _)) (Finset.sum_nonneg fun j hj ↦ ?_)
      exact mul_nonneg (hG_nn r j) (hg_nn j (Finset.mem_Icc.mp hj).1)
  have hB_diff : ∀ j ∈ Finset.Icc (2 * N + 1) n, l1CaputoDiff t β (2 * N) B_err j = g_err j :=
    fun j hj ↦ by
      have hjm := Finset.mem_Icc.mp hj
      exact l1CaputoDiff_sum_l1CompKernelG_symGraded hτ hγ hβ1 hN hjm.1 hB0 fun m hm ↦ by
        dsimp [B_err]; rw [ite_eq_right (by have := (Finset.mem_Icc.mp hm).1; omega)]
  have hpt : ∀ j ∈ Finset.Icc (2 * N + 1) n,
      ‖eU (j - 2 * N)‖ ≤ (L₁ / 2) * C_prev * (t n ^ β * h₁ ^ 2 + g_err j) := fun j hj ↦ by
    have hjm := Finset.mem_Icc.mp hj
    rcases le_or_gt j (4 * N) with hj4 | hj4
    · have he0 : eU (j - 2 * N) = 0 := hu_hist (j - 2 * N)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [he0, norm_zero]
      have hg0 : g_err j = 0 := by dsimp [g_err]; rw [ite_eq_left hj4]
      rw [hg0, add_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hCp)
        (mul_nonneg (Real.rpow_nonneg htn_nn _) (sq_nonneg _))
    · obtain ⟨hp1, hpℓ, _, hp_lo, hp_hi, _⟩ := block_of_mem_Icc hN hℓK hn2 hj
      let p := (j - 1) / (2 * N)
      have hp2 : 2 ≤ p := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr (by omega)
      have h2p : 2 * p * N = 2 * (p - 1) * N + 2 * N := by
        have : p = p - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm; nlinarith
      have h2p1 : 2 * (p + 1) * N = 2 * (p - 1 + 1) * N + 2 * N := by
        have : p = p - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm; nlinarith
      change 2 * p * N + 1 ≤ j at hp_lo
      change j ≤ 2 * (p + 1) * N at hp_hi
      have hsub_mem : j - 2 * N ∈ Finset.Icc (2 * (p - 1) * N + 1) (2 * (p - 1 + 1) * N) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h_ih := hih (p - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (j - 2 * N) hsub_mem
      have hg_eq : g_err j = localErrorMRepaired τ γ β N (p - 1) (j - 2 * N) := by
        dsimp [g_err]; rw [ite_eq_right (not_le.mpr hj4)]
      have htn_sub : t (j - 2 * N) ^ β ≤ t n ^ β := by
        have h0 : 0 ≤ t (j - 2 * N) := (symGradedNode_two_mul τ hN hγ.ne').symm.trans_le
          (ht_mono.monotone (by omega))
        exact Real.rpow_le_rpow h0 (ht_mono.monotone (by omega)) hβ0.le
      have h_norm : ‖eU (j - 2 * N)‖ ≤ (L₁ / 2) * ‖discreteGrad1DCLM m h₁ (eU (j - 2 * N))‖ :=
        norm_le_domain_mul_discreteGrad1DCLM hL₁ hmh (eU (j - 2 * N))
      have h_sqrt : ‖discreteGrad1DCLM m h₁ (eU (j - 2 * N))‖ ≤
          Real.sqrt (‖eV (j - 2 * N)‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU (j - 2 * N))‖ ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      calc ‖eU (j - 2 * N)‖
          ≤ (L₁ / 2) * (C_prev * (t (j - 2 * N) ^ β * h₁ ^ 2 +
              localErrorMRepaired τ γ β N (p - 1) (j - 2 * N))) :=
            h_norm.trans (mul_le_mul_of_nonneg_left (h_sqrt.trans h_ih) (by positivity))
        _ ≤ (L₁ / 2) * C_prev * (t n ^ β * h₁ ^ 2 + g_err j) := by
            rw [mul_assoc, hg_eq]
            gcongr
  have hstep_nn : 0 ≤ Real.Gamma (2 - β) * l1Step t n ^ β :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.rpow_nonneg (l1Step_pos ht_Ici (by omega)).le _)
  have hsumG := sum_l1CompKernelG_symGraded_le hτ hγ hβ0 hβ1 hN h2N1_n
  have hsum_bd : Real.Gamma (2 - β) * l1Step t n ^ β * ∑ j ∈ Finset.Icc (2 * N + 1) n,
        l1CompKernelG t β (2 * N) n j * ‖eU (j - 2 * N)‖ ≤
      ((L₁ / 2) * (((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) * C_prev) * (t n ^ β * h₁ ^ 2) +
        ((L₁ / 2) * C_prev) * B_err n := by
    have hsplit : ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * ‖eU (j - 2 * N)‖ ≤
        ((L₁ / 2) * C_prev * (t n ^ β * h₁ ^ 2)) *
            ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j +
          ((L₁ / 2) * C_prev) *
            ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * g_err j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      calc l1CompKernelG t β (2 * N) n j * ‖eU (j - 2 * N)‖
          ≤ l1CompKernelG t β (2 * N) n j * ((L₁ / 2) * C_prev * (t n ^ β * h₁ ^ 2 + g_err j)) :=
            mul_le_mul_of_nonneg_left (hpt j hj) (hG_nn n j)
        _ = _ := by ring
    have hBn_eq : B_err n = Real.Gamma (2 - β) * l1Step t n ^ β *
        ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j * g_err j := by
      dsimp [B_err]; rw [ite_eq_right (by omega)]
    calc Real.Gamma (2 - β) * l1Step t n ^ β * ∑ j ∈ Finset.Icc (2 * N + 1) n,
            l1CompKernelG t β (2 * N) n j * ‖eU (j - 2 * N)‖
        ≤ ((L₁ / 2) * C_prev * (t n ^ β * h₁ ^ 2)) *
              (Real.Gamma (2 - β) * l1Step t n ^ β *
                ∑ j ∈ Finset.Icc (2 * N + 1) n, l1CompKernelG t β (2 * N) n j) +
            ((L₁ / 2) * C_prev) * B_err n := by
          rw [hBn_eq]
          exact (mul_le_mul_of_nonneg_left hsplit hstep_nn).trans_eq (by ring)
      _ ≤ ((L₁ / 2) * C_prev * (t n ^ β * h₁ ^ 2)) * (t n ^ β / Real.Gamma (1 + β)) +
            ((L₁ / 2) * C_prev) * B_err n := by
          gcongr
      _ = ((L₁ / 2) * (t n ^ β / Real.Gamma (1 + β)) * C_prev) * (t n ^ β * h₁ ^ 2) +
            ((L₁ / 2) * C_prev) * B_err n := by ring
      _ ≤ ((L₁ / 2) * (((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) * C_prev) * (t n ^ β * h₁ ^ 2) +
            ((L₁ / 2) * C_prev) * B_err n := by
          gcongr
  exact ⟨hsum_bd, hB0, hB_nn, hB_diff⟩

end StepAndInduction

end Papers.arxiv_2609_33406
