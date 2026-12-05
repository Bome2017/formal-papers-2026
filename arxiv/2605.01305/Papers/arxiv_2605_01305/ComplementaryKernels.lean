module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_01305.KernelEstimates

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complementary Discrete Grönwall Kernels and Volterra Inversion

Formalization of the complementary discrete convolution kernels $\mathsf{C}^{(k-n,k)}$
(`\eqref{p_des2}`), discrete Volterra inversion, telescoping identity, and global sum bounds
from Sections 2.2.2–2.2.3 of Himanshu Kumar Dwivedi, Matthias Ehrhardt, and Rajeev,
*Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on
Nonuniform Meshes* (`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>).

## Main declarations

* `Papers.«arxiv-2605.01305».complementaryKernel`, `complementaryKernel_diag`,
  `complementaryKernel_offDiag`, `complementaryKernel_pos`.
* `Papers.«arxiv-2605.01305».sum_complementaryKernel_mul_alikhanovKernel`,
  `Papers.«arxiv-2605.01305».sum_complementaryKernel_mul_difference`.
* `Papers.«arxiv-2605.01305».sum_complementaryKernel_le`,
  `Papers.«arxiv-2605.01305».sum_complementaryKernel_le_gamma_two_sub`,
  `Papers.«arxiv-2605.01305».sum_complementaryKernel_le_gamma_one_sub`,
  `Papers.«arxiv-2605.01305».complementaryKernel_mul_diag_le_one`,
  `Papers.«arxiv-2605.01305».complementaryKernel_first_le`,
  `Papers.«arxiv-2605.01305».sum_complementaryKernel_mul_timeLevel_rpow_neg_le`,
  `Papers.«arxiv-2605.01305».benchmarkGradedGrid_kernels`.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3 (`\eqref{p_des2}`).
-/

namespace Papers.arxiv_2605_01305

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### 5. Complementary Kernels and Discrete Volterra Inversion -/

section ComplementaryKernels

/-- Recursive auxiliary function computing $\mathsf{C}^{(k-n,k)}$ by downward offset $d = k - n$. -/
noncomputable def complementaryKernelAux {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℕ → ℝ
  | 0 => 1 / alikhanovKernel G α k k hk1 hkK hk1 le_rfl
  | d + 1 =>
      if hdk : d + 1 < k then
        let n := k - (d + 1)
        have hn1 : 1 ≤ n := by omega
        have hnK : n ≤ K := (by omega : n ≤ k).trans hkK
        (1 / alikhanovKernel G α n n hn1 hnK hn1 le_rfl) *
          ∑ j ∈ (Finset.range (d + 1)).attach,
            let i := k - j.1
            have hj : j.1 < d + 1 := Finset.mem_range.mp j.2
            have hi1 : 1 ≤ i := by omega
            have hiK : i ≤ K := (by omega : i ≤ k).trans hkK
            have hni1 : n + 1 ≤ i := by omega
            (alikhanovKernel G α i (n + 1) hi1 hiK (Nat.le_add_left 1 n) hni1 -
              alikhanovKernel G α i n hi1 hiK hn1 (by omega)) *
              complementaryKernelAux G α k hk1 hkK j.1
      else 0
termination_by d => d
decreasing_by
  simp_wf
  have := Finset.mem_range.mp j.2
  omega

/-- Complementary discrete Alikhanov kernel $\mathsf{C}^{(k-n,k)}$ defined recursively by
$\mathsf{C}^{(0,k)} = (\mathcal{D}^{(0,k)})^{-1}$ and
$\mathsf{C}^{(k-n,k)} = (\mathcal{D}^{(0,n)})^{-1} \sum_{i=n+1}^k
(\mathcal{D}^{(i-n-1,i)} - \mathcal{D}^{(i-n,i)}) \mathsf{C}^{(k-i,k)}$ for $1 \le n < k$. -/
noncomputable def complementaryKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (_hn1 : 1 ≤ n) (_hnk : n ≤ k) : ℝ :=
  complementaryKernelAux G α k hk1 hkK (k - n)

/-- Proof-irrelevance congruence for `complementaryKernel`. -/
theorem complementaryKernel_congr {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    {k k' n n' : ℕ} (hk : k = k') (hn : n = n')
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k)
    (hk1' : 1 ≤ k') (hkK' : k' ≤ K) (hn1' : 1 ≤ n') (hnk' : n' ≤ k') :
    complementaryKernel G α k n hk1 hkK hn1 hnk =
      complementaryKernel G α k' n' hk1' hkK' hn1' hnk' := by
  subst hk
  subst hn
  rfl

/-- Diagonal complementary kernel formula $\mathsf{C}^{(0,k)} = (\mathcal{D}^{(0,k)})^{-1}$. -/
theorem complementaryKernel_diag {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    complementaryKernel G α k k hk1 hkK hk1 le_rfl =
      1 / alikhanovKernel G α k k hk1 hkK hk1 le_rfl := by
  rw [complementaryKernel, Nat.sub_self, complementaryKernelAux]

/-- Off-diagonal complementary kernel recurrence `\eqref{p_des2}`:
$\mathsf{C}^{(k-n,k)} = \frac{1}{\mathcal{D}^{(0,n)}} \sum_{i=n+1}^k
(\mathcal{D}^{(i-n-1,i)} - \mathcal{D}^{(i-n,i)}) \mathsf{C}^{(k-i,k)}$ for $1 \le n \le k - 1$. -/
theorem complementaryKernel_offDiag {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k) :
    complementaryKernel G α k n hk1 hkK hn1 (Nat.le_of_succ_le hnk) =
      (1 / alikhanovKernel G α n n hn1 ((Nat.le_of_succ_le hnk).trans hkK) hn1 le_rfl) *
        ∑ i ∈ (Finset.Icc (n + 1) k).attach,
          (alikhanovKernel G α i.1 (n + 1) (by have := (Finset.mem_Icc.mp i.2).1; omega)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 n)
              (Finset.mem_Icc.mp i.2).1 -
            alikhanovKernel G α i.1 n (by have := (Finset.mem_Icc.mp i.2).1; omega)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) hn1
              (by have := (Finset.mem_Icc.mp i.2).1; omega)) *
            complementaryKernel G α k i.1 hk1 hkK
              (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2 := by
  let d := k - n - 1
  have hkn_eq : k - n = d + 1 := by omega
  have hdk : d + 1 < k := by omega
  have hknd : k - (d + 1) = n := by omega
  rw [complementaryKernel, hkn_eq, complementaryKernelAux]
  simp only [hdk, ↓reduceDIte]
  have hD_congr : alikhanovKernel G α (k - (d + 1)) (k - (d + 1)) (by omega)
      ((by omega : k - (d + 1) ≤ k).trans hkK) (by omega) le_rfl =
      alikhanovKernel G α n n hn1 ((Nat.le_of_succ_le hnk).trans hkK) hn1 le_rfl :=
    alikhanovKernel_congr G α hknd hknd _ _ _ _ _ _ _ _
  rw [hD_congr]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ ⟨k - j.1, Finset.mem_Icc.mpr
      ⟨by have := Finset.mem_range.mp j.2; omega, Nat.sub_le k j.1⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun j₁ _ j₂ _ h ↦ by
      have h1 := Finset.mem_range.mp j₁.2
      have h2 := Finset.mem_range.mp j₂.2
      have hv : k - j₁.1 = k - j₂.1 := congrArg Subtype.val h
      ext
      omega)
    (fun i _ ↦ ⟨⟨k - i.1, Finset.mem_range.mpr
        (by have := (Finset.mem_Icc.mp i.2).1; omega)⟩,
      Finset.mem_attach _ _,
      Subtype.ext (Nat.sub_sub_self (Finset.mem_Icc.mp i.2).2)⟩)
    (fun j _ ↦ ?_)
  have hj := Finset.mem_range.mp j.2
  have hD1 := alikhanovKernel_congr G α rfl (by omega : k - (d + 1) + 1 = n + 1)
    (by omega : 1 ≤ k - j.1) ((Nat.sub_le k j.1).trans hkK)
    (by omega : 1 ≤ k - (d + 1) + 1) (by omega : k - (d + 1) + 1 ≤ k - j.1)
    (by omega : 1 ≤ k - j.1) ((Nat.sub_le k j.1).trans hkK)
    (Nat.le_add_left 1 n) (by omega : n + 1 ≤ k - j.1)
  have hD2 := alikhanovKernel_congr G α rfl hknd
    (by omega : 1 ≤ k - j.1) ((Nat.sub_le k j.1).trans hkK)
    (by omega : 1 ≤ k - (d + 1)) (by omega : k - (d + 1) ≤ k - j.1)
    (by omega : 1 ≤ k - j.1) ((Nat.sub_le k j.1).trans hkK)
    hn1 (by omega : n ≤ k - j.1)
  have hC : complementaryKernelAux G α k hk1 hkK j.1 =
      complementaryKernel G α k (k - j.1) hk1 hkK
        (by omega : 1 ≤ k - j.1) (Nat.sub_le k j.1) := by
    rw [complementaryKernel]
    congr 1
    omega
  rw [hD1, hD2, hC]

/-- Strict positivity of the complementary kernel $\mathsf{C}^{(k-n,k)} > 0$ for all
$1 \le n \le k \le K$ under **M1** and $0 < \alpha < 1$. -/
theorem complementaryKernel_pos {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    0 < complementaryKernel G α k n hk1 hkK hn1 hnk := by
  obtain ⟨d, hd⟩ : ∃ d, k - n = d := ⟨k - n, rfl⟩
  induction d using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    rcases eq_or_lt_of_le hnk with rfl | hnk_lt
    · rw [complementaryKernel_diag G α n hn1 hkK]
      exact one_div_pos.mpr (alikhanovKernel_pos G hM1 hα0 hα1 n n hn1 hkK hn1 le_rfl)
    · rw [complementaryKernel_offDiag G α k n hk1 hkK hn1 hnk_lt]
      refine mul_pos (one_div_pos.mpr (alikhanovKernel_pos G hM1 hα0 hα1 n n hn1
        ((Nat.le_of_succ_le hnk_lt).trans hkK) hn1 le_rfl)) ?_
      refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨k, Finset.mem_Icc.mpr ⟨hnk_lt, le_rfl⟩⟩,
        Finset.mem_attach _ _⟩
      have hi := Finset.mem_Icc.mp i.2
      have hdiff_pos : 0 <
          alikhanovKernel G α i.1 (n + 1) (by omega) (hi.2.trans hkK)
            (Nat.le_add_left 1 n) hi.1 -
          alikhanovKernel G α i.1 n (by omega) (hi.2.trans hkK) hn1 (by omega) := by
        have hlt := alikhanovKernel_strictMono_step hM1 hα0 hα1 i.1 n
          (by omega) (hi.2.trans hkK) hn1 hi.1
        have h1 := alikhanovKernel_congr G α rfl rfl (by omega) (hi.2.trans hkK) hn1
          (Nat.le_of_succ_le hi.1) (by omega) (hi.2.trans hkK) hn1 (by omega)
        have h2 := alikhanovKernel_congr G α rfl rfl (by omega) (hi.2.trans hkK)
          (Nat.le_add_left 1 n) hi.1 (by omega) (hi.2.trans hkK) (Nat.le_add_left 1 n) hi.1
        linarith
      have hC_pos := ih (k - i.1) (by omega) i.1 (by omega) hi.2 rfl
      exact mul_pos hdiff_pos hC_pos

/-- Discrete Volterra inversion identity: for any $1 \le j \le k \le K$ under **M1** and
$0 < \alpha < 1$, $\sum_{i=j}^k \mathsf{C}^{(k-i,k)} \mathcal{D}^{(i-j,i)} = 1$. -/
theorem sum_complementaryKernel_mul_alikhanovKernel {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (hM1 : MeshStepRatioBound G)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k j : ℕ) (hkK : k ≤ K) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∑ i ∈ (Finset.Icc j k).attach,
      complementaryKernel G α k i.1 (hj1.trans hjk) hkK
        (hj1.trans (Finset.mem_Icc.mp i.2).1) (Finset.mem_Icc.mp i.2).2 *
      alikhanovKernel G α i.1 j (hj1.trans (Finset.mem_Icc.mp i.2).1)
        ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1 (Finset.mem_Icc.mp i.2).1 = 1 := by
  have hk1 : 1 ≤ k := hj1.trans hjk
  obtain ⟨d, hd⟩ : ∃ d, k - j = d := ⟨k - j, rfl⟩
  induction d using Nat.strong_induction_on generalizing j with
  | ind d ih =>
    rcases eq_or_lt_of_le hjk with rfl | hjk_lt
    · have h_single : (∑ i ∈ (Finset.Icc j j).attach,
          complementaryKernel G α j i.1 hk1 hkK
            (hj1.trans (Finset.mem_Icc.mp i.2).1) (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α i.1 j (hj1.trans (Finset.mem_Icc.mp i.2).1)
            ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1 (Finset.mem_Icc.mp i.2).1) =
          complementaryKernel G α j j hk1 hkK hk1 le_rfl *
            alikhanovKernel G α j j hk1 hkK hk1 le_rfl := by
        have hmem : ∀ i ∈ (Finset.Icc j j).attach,
            i = ⟨j, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ := fun i _ ↦
          Subtype.ext (le_antisymm (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp i.2).1)
        rw [Finset.sum_eq_single ⟨j, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
          (fun i hi hne ↦ absurd (hmem i hi) hne) (fun h ↦ absurd (Finset.mem_attach _ _) h)]
      rw [h_single, complementaryKernel_diag G α j hk1 hkK]
      exact one_div_mul_cancel
        (alikhanovKernel_pos G hM1 hα0 hα1 j j hk1 hkK hk1 le_rfl).ne'
    · have hD_pos := alikhanovKernel_pos G hM1 hα0 hα1 j j hj1 (hjk.trans hkK) hj1 le_rfl
      have hoff := complementaryKernel_offDiag G α k j hk1 hkK hj1 hjk_lt
      have hfirst : complementaryKernel G α k j hk1 hkK hj1 hjk *
          alikhanovKernel G α j j hj1 (hjk.trans hkK) hj1 le_rfl =
          ∑ i ∈ (Finset.Icc (j + 1) k).attach,
            (alikhanovKernel G α i.1 (j + 1) (by have := (Finset.mem_Icc.mp i.2).1; omega)
                ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 j)
                (Finset.mem_Icc.mp i.2).1 -
              alikhanovKernel G α i.1 j (by have := (Finset.mem_Icc.mp i.2).1; omega)
                ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1
                (by have := (Finset.mem_Icc.mp i.2).1; omega)) *
              complementaryKernel G α k i.1 hk1 hkK
                (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2 := by
        rw [hoff, div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ hD_pos.ne']
      have hsplit : (∑ i ∈ (Finset.Icc j k).attach,
          complementaryKernel G α k i.1 hk1 hkK
            (hj1.trans (Finset.mem_Icc.mp i.2).1) (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α i.1 j (hj1.trans (Finset.mem_Icc.mp i.2).1)
            ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1 (Finset.mem_Icc.mp i.2).1) =
          complementaryKernel G α k j hk1 hkK hj1 hjk *
            alikhanovKernel G α j j hj1 (hjk.trans hkK) hj1 le_rfl +
          ∑ i ∈ (Finset.Icc (j + 1) k).attach,
            complementaryKernel G α k i.1 hk1 hkK
              (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2 *
            alikhanovKernel G α i.1 j (by have := (Finset.mem_Icc.mp i.2).1; omega)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1
              (by have := (Finset.mem_Icc.mp i.2).1; omega) := by
        let F : ℕ → ℝ := fun i ↦
          if h : j ≤ i ∧ i ≤ k then
            complementaryKernel G α k i hk1 hkK (hj1.trans h.1) h.2 *
              alikhanovKernel G α i j (hj1.trans h.1) (h.2.trans hkK) hj1 h.1
          else 0
        have h1 : (∑ i ∈ (Finset.Icc j k).attach,
            complementaryKernel G α k i.1 hk1 hkK
              (hj1.trans (Finset.mem_Icc.mp i.2).1) (Finset.mem_Icc.mp i.2).2 *
            alikhanovKernel G α i.1 j (hj1.trans (Finset.mem_Icc.mp i.2).1)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1 (Finset.mem_Icc.mp i.2).1) =
            ∑ i ∈ Finset.Icc j k, F i := by
          rw [← Finset.sum_attach (Finset.Icc j k) F]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := Finset.mem_Icc.mp i.2
          simp [F, hi]
        have h2 : (∑ i ∈ (Finset.Icc (j + 1) k).attach,
            complementaryKernel G α k i.1 hk1 hkK
              (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2 *
            alikhanovKernel G α i.1 j (by have := (Finset.mem_Icc.mp i.2).1; omega)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1
              (by have := (Finset.mem_Icc.mp i.2).1; omega)) =
            ∑ i ∈ Finset.Icc (j + 1) k, F i := by
          rw [← Finset.sum_attach (Finset.Icc (j + 1) k) F]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := Finset.mem_Icc.mp i.2
          have hj_le : j ≤ i.1 := by omega
          simp [F, hj_le, hi.2]
        have hIcc1 : Finset.Icc j k = Finset.Ico j (k + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        have hIcc2 : Finset.Icc (j + 1) k = Finset.Ico (j + 1) (k + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        rw [h1, h2, hIcc1, hIcc2, Finset.sum_eq_sum_Ico_succ_bot (by omega : j < k + 1)]
        simp [F, hjk]
      rw [hsplit, hfirst, ← Finset.sum_add_distrib]
      have hcancel : (∑ i ∈ (Finset.Icc (j + 1) k).attach,
          ((alikhanovKernel G α i.1 (j + 1) (by have := (Finset.mem_Icc.mp i.2).1; omega)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 j)
              (Finset.mem_Icc.mp i.2).1 -
            alikhanovKernel G α i.1 j (by have := (Finset.mem_Icc.mp i.2).1; omega)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1
              (by have := (Finset.mem_Icc.mp i.2).1; omega)) *
            complementaryKernel G α k i.1 hk1 hkK
              (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2 +
          complementaryKernel G α k i.1 hk1 hkK
            (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α i.1 j (by have := (Finset.mem_Icc.mp i.2).1; omega)
            ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1
            (by have := (Finset.mem_Icc.mp i.2).1; omega))) =
          ∑ i ∈ (Finset.Icc (j + 1) k).attach,
            complementaryKernel G α k i.1 hk1 hkK
              ((Nat.le_add_left 1 j).trans (Finset.mem_Icc.mp i.2).1)
              (Finset.mem_Icc.mp i.2).2 *
            alikhanovKernel G α i.1 (j + 1)
              ((Nat.le_add_left 1 j).trans (Finset.mem_Icc.mp i.2).1)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 j)
              (Finset.mem_Icc.mp i.2).1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hC := complementaryKernel_congr G α rfl rfl hk1 hkK
          (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2
          hk1 hkK ((Nat.le_add_left 1 j).trans (Finset.mem_Icc.mp i.2).1)
          (Finset.mem_Icc.mp i.2).2
        have hD := alikhanovKernel_congr G α rfl rfl
          (by have := (Finset.mem_Icc.mp i.2).1; omega)
          ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 j)
          (Finset.mem_Icc.mp i.2).1
          ((Nat.le_add_left 1 j).trans (Finset.mem_Icc.mp i.2).1)
          ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 j)
          (Finset.mem_Icc.mp i.2).1
        rw [hC, hD]
        ring
      rw [hcancel]
      exact ih (k - (j + 1)) (by omega) (j + 1) (Nat.le_add_left 1 j) hjk_lt rfl

/-- Telescoping identity for complementary kernels against kernel differences:
$\sum_{i=1}^k \mathsf{C}^{(k-i,k)} \sum_{n=1}^{i-1} (\mathcal{D}^{(i-n-1,i)} -
\mathcal{D}^{(i-n,i)}) g(n) = \sum_{n=1}^{k-1} \mathsf{C}^{(k-n,k)} \mathcal{D}^{(0,n)} g(n)$.
-/
theorem sum_complementaryKernel_mul_difference {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (hM1 : MeshStepRatioBound G)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (g : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
      ∑ n ∈ (Finset.Icc 1 (i.1 - 1)).attach,
        (alikhanovKernel G α i.1 (n.1 + 1) (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 n.1)
            (by have h1 := (Finset.mem_Icc.mp i.2).1
                have h2 := (Finset.mem_Icc.mp n.2).2
                omega) -
          alikhanovKernel G α i.1 n.1 (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp n.2).1
            ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i.1 1))) * g n.1 =
      ∑ n ∈ (Finset.Icc 1 (k - 1)).attach,
        complementaryKernel G α k n.1 hk1 hkK
          (Finset.mem_Icc.mp n.2).1 ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)) *
        alikhanovKernel G α n.1 n.1 (Finset.mem_Icc.mp n.2).1
          (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK)
          (Finset.mem_Icc.mp n.2).1 le_rfl * g n.1 := by
  classical
  let f : ℕ → ℕ → ℝ := fun i n ↦
    if h : 1 ≤ n ∧ n + 1 ≤ i ∧ i ≤ k then
      complementaryKernel G α k i hk1 hkK (by omega) h.2.2 *
        (alikhanovKernel G α i (n + 1) (by omega) (h.2.2.trans hkK) (Nat.le_add_left 1 n) h.2.1 -
          alikhanovKernel G α i n (by omega) (h.2.2.trans hkK) h.1 (Nat.le_of_succ_le h.2.1)) *
        g n
    else 0
  have hlhs : (∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
      ∑ n ∈ (Finset.Icc 1 (i.1 - 1)).attach,
        (alikhanovKernel G α i.1 (n.1 + 1) (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 n.1)
            (by have h1 := (Finset.mem_Icc.mp i.2).1
                have h2 := (Finset.mem_Icc.mp n.2).2
                omega) -
          alikhanovKernel G α i.1 n.1 (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp n.2).1
            ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i.1 1))) * g n.1) =
      ∑ i ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 (i - 1), f i n := by
    rw [← Finset.sum_attach (Finset.Icc 1 k) (fun i ↦ ∑ n ∈ Finset.Icc 1 (i - 1), f i n)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 (i.1 - 1)) (fun n ↦ f i.1 n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hi := Finset.mem_Icc.mp i.2
    have hn := Finset.mem_Icc.mp n.2
    have hni : n.1 + 1 ≤ i.1 := by omega
    simp only [f, hn.1, hni, hi.2, and_self, ↓reduceDIte]
    ring
  have hswap : (∑ i ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 (i - 1), f i n) =
      ∑ n ∈ Finset.Icc 1 (k - 1), ∑ i ∈ Finset.Icc (n + 1) k, f i n := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by
        have hp' := Finset.mem_sigma.mp hp
        have hp1 := Finset.mem_Icc.mp hp'.1
        have hp2 := Finset.mem_Icc.mp hp'.2
        refine Finset.mem_sigma.mpr ?_
        dsimp only
        exact ⟨Finset.mem_Icc.mpr ⟨hp2.1, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hp1.2⟩⟩)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; simp_all)
      (fun q hq ↦ by
        have hq' := Finset.mem_sigma.mp hq
        have hq1 := Finset.mem_Icc.mp hq'.1
        have hq2 := Finset.mem_Icc.mp hq'.2
        refine ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ?_, rfl⟩
        dsimp only
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, hq2.2⟩, Finset.mem_Icc.mpr ⟨hq1.1, by omega⟩⟩)
      (fun _ _ ↦ rfl)
  have hrhs : (∑ n ∈ Finset.Icc 1 (k - 1), ∑ i ∈ Finset.Icc (n + 1) k, f i n) =
      ∑ n ∈ (Finset.Icc 1 (k - 1)).attach,
        complementaryKernel G α k n.1 hk1 hkK
          (Finset.mem_Icc.mp n.2).1 ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)) *
        alikhanovKernel G α n.1 n.1 (Finset.mem_Icc.mp n.2).1
          (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK)
          (Finset.mem_Icc.mp n.2).1 le_rfl * g n.1 := by
    rw [← Finset.sum_attach (Finset.Icc 1 (k - 1))
      (fun n ↦ ∑ i ∈ Finset.Icc (n + 1) k, f i n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn := Finset.mem_Icc.mp n.2
    have hnk : n.1 + 1 ≤ k := by omega
    rw [← Finset.sum_attach (Finset.Icc (n.1 + 1) k) (fun i ↦ f i n.1)]
    have hsum_eq : (∑ i ∈ (Finset.Icc (n.1 + 1) k).attach, f i.1 n.1) =
        (∑ i ∈ (Finset.Icc (n.1 + 1) k).attach,
          (alikhanovKernel G α i.1 (n.1 + 1) (by have := (Finset.mem_Icc.mp i.2).1; omega)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 n.1)
              (Finset.mem_Icc.mp i.2).1 -
            alikhanovKernel G α i.1 n.1 (by have := (Finset.mem_Icc.mp i.2).1; omega)
              ((Finset.mem_Icc.mp i.2).2.trans hkK) hn.1
              (by have := (Finset.mem_Icc.mp i.2).1; omega)) *
            complementaryKernel G α k i.1 hk1 hkK
              (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2) *
          g n.1 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := Finset.mem_Icc.mp i.2
      simp only [f, hn.1, hi.1, hi.2, and_self, ↓reduceDIte]
      ring
    rw [hsum_eq]
    have hD0_congr : alikhanovKernel G α n.1 n.1 hn.1
        ((hn.2.trans (Nat.sub_le k 1)).trans hkK) hn.1 le_rfl =
        alikhanovKernel G α n.1 n.1 hn.1 ((Nat.le_of_succ_le hnk).trans hkK) hn.1 le_rfl :=
      alikhanovKernel_congr G α rfl rfl hn.1 ((hn.2.trans (Nat.sub_le k 1)).trans hkK) hn.1 le_rfl
        hn.1 ((Nat.le_of_succ_le hnk).trans hkK) hn.1 le_rfl
    have hC_congr : complementaryKernel G α k n.1 hk1 hkK hn.1 (hn.2.trans (Nat.sub_le k 1)) =
        complementaryKernel G α k n.1 hk1 hkK hn.1 (Nat.le_of_succ_le hnk) :=
      complementaryKernel_congr G α rfl rfl hk1 hkK hn.1 (hn.2.trans (Nat.sub_le k 1))
        hk1 hkK hn.1 (Nat.le_of_succ_le hnk)
    rw [hD0_congr, hC_congr]
    have hoff := complementaryKernel_offDiag G α k n.1 hk1 hkK hn.1 hnk
    have hD0 : alikhanovKernel G α n.1 n.1 hn.1 ((Nat.le_of_succ_le hnk).trans hkK) hn.1 le_rfl ≠
        0 :=
      (alikhanovKernel_pos G hM1 hα0 hα1 n.1 n.1 hn.1
        ((Nat.le_of_succ_le hnk).trans hkK) hn.1 le_rfl).ne'
    have h_eq : (∑ i ∈ (Finset.Icc (n.1 + 1) k).attach,
        (alikhanovKernel G α i.1 (n.1 + 1) (by have := (Finset.mem_Icc.mp i.2).1; omega)
            ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 n.1)
            (Finset.mem_Icc.mp i.2).1 -
          alikhanovKernel G α i.1 n.1 (by have := (Finset.mem_Icc.mp i.2).1; omega)
            ((Finset.mem_Icc.mp i.2).2.trans hkK) hn.1
            (by have := (Finset.mem_Icc.mp i.2).1; omega)) *
          complementaryKernel G α k i.1 hk1 hkK
            (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2) =
        complementaryKernel G α k n.1 hk1 hkK hn.1 (Nat.le_of_succ_le hnk) *
          alikhanovKernel G α n.1 n.1 hn.1 ((Nat.le_of_succ_le hnk).trans hkK) hn.1 le_rfl := by
      rw [hoff, div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ hD0]
    rw [h_eq]
  exact hlhs.trans (hswap.trans hrhs)

private lemma sin_pi_mul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.sin (Real.pi * α) ≤ (11 * Real.pi / 8) * α * (1 - α) := by
  wlog hα_half : α ≤ 1 / 2
  · have h1 := this (sub_pos.mpr hα1) (sub_lt_self 1 hα0) (by linarith)
    have hsin : Real.sin (Real.pi * (1 - α)) = Real.sin (Real.pi * α) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [hsin] at h1
    linarith
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  rcases le_total α (3 / 11) with h1 | h1
  · have hsin := Real.sin_le (mul_nonneg Real.pi_pos.le hα0.le)
    have hpoly : Real.pi * α ≤ (11 * Real.pi / 8) * α * (1 - α) := by
      have h11 : 1 ≤ (11 / 8 : ℝ) * (1 - α) := by linarith
      calc Real.pi * α = Real.pi * α * 1 := by ring
        _ ≤ Real.pi * α * ((11 / 8 : ℝ) * (1 - α)) :=
            mul_le_mul_of_nonneg_left h11 (by positivity)
        _ = _ := by ring
    exact hsin.trans hpoly
  · rcases le_total α (31 / 100) with h2 | h2
    · have hx_le : |Real.pi * α| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith
      have hbound := (abs_sub_le_iff.mp (Real.sin_bound hx_le)).1
      rw [abs_of_nonneg (by positivity)] at hbound
      have hsin_le : Real.sin (Real.pi * α) ≤
          Real.pi * α - (47 / 300 : ℝ) * (Real.pi * α) ^ 3 := by
        have h5 : (Real.pi * α) ^ 5 ≤ (Real.pi * α) ^ 3 := by
          have hx0 : 0 ≤ Real.pi * α := by positivity
          have hx1 : Real.pi * α ≤ 1 := by nlinarith
          have hsq1 : (Real.pi * α) ^ 2 ≤ 1 := by nlinarith
          calc (Real.pi * α) ^ 5 = (Real.pi * α) ^ 3 * (Real.pi * α) ^ 2 := by ring
            _ ≤ (Real.pi * α) ^ 3 * 1 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
            _ = _ := by ring
        linarith
      have hpoly : Real.pi * α - (47 / 300 : ℝ) * (Real.pi * α) ^ 3 ≤
          (11 * Real.pi / 8) * α * (1 - α) := by
        have hpi2 : 9.85 ≤ Real.pi ^ 2 := by nlinarith
        have hα2 : 9 / 121 ≤ α ^ 2 := by nlinarith
        have h1 : (11 / 8 : ℝ) * α - 3 / 8 ≤ (47 / 300 : ℝ) * Real.pi ^ 2 * α ^ 2 := by nlinarith
        have h2_mul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi * α)
        linarith
      exact hsin_le.trans hpoly
    · rcases le_total α (37 / 100) with h3 | h3
      · have hsin_mono : Real.sin (Real.pi * α) ≤ Real.sin (Real.pi * (37 / 100)) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
        have hcos_eq : Real.sin (Real.pi * (37 / 100)) =
            Real.cos (Real.pi * (13 / 100)) := by
          rw [← Real.sin_pi_div_two_sub]
          congr 1
          ring
        have hy_le : |Real.pi * (13 / 100)| ≤ 1 := by
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        have hcos_bound := (abs_sub_le_iff.mp (Real.cos_bound hy_le)).1
        rw [abs_of_nonneg (by positivity)] at hcos_bound
        have hcos_num : 1 - (Real.pi * (13 / 100)) ^ 2 / 2 +
            (Real.pi * (13 / 100)) ^ 4 * (5 / 96) ≤ 92 / 100 := by
          have h1 : (0.408 : ℝ) ≤ Real.pi * (13 / 100) := by nlinarith
          have h2 : Real.pi * (13 / 100) ≤ 0.41 := by nlinarith
          have hsq : (0.408 : ℝ) ^ 2 ≤ (Real.pi * (13 / 100)) ^ 2 := by nlinarith
          have h4 : (Real.pi * (13 / 100)) ^ 4 ≤ (0.41 : ℝ) ^ 4 := by
            have h3 : (Real.pi * (13 / 100)) ^ 2 ≤ (0.41 : ℝ) ^ 2 := by nlinarith
            nlinarith
          linarith
        have hrhs_num : 92 / 100 ≤ (11 * Real.pi / 8) * α * (1 - α) := by
          have hquad : (31 / 100 : ℝ) * (69 / 100) ≤ α * (1 - α) := by nlinarith
          nlinarith
        linarith
      · have hsin1 := Real.sin_le_one (Real.pi * α)
        have hrhs1 : 1 ≤ (11 * Real.pi / 8) * α * (1 - α) := by
          have hquad : (37 / 100 : ℝ) * (63 / 100) ≤ α * (1 - α) := by nlinarith
          nlinarith
        exact hsin1.trans hrhs1

private lemma integral_rpow_sub {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) (ha : 0 ≤ a) :
    IntervalIntegrable (fun s : ℝ ↦ α * s ^ (α - 1)) volume a b ∧
      ∫ s in a..b, α * s ^ (α - 1) = b ^ α - a ^ α := by
  let F : ℝ → ℝ := fun s ↦ s ^ α
  have hcont : Continuous F := continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt F (α * x ^ (α - 1)) x := by
    intro x hx
    simpa using (hasDerivAt_id x).rpow_const (Or.inl (ha.trans_lt hx.1).ne')
  have hderiv_uIoo : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt F (α * x ^ (α - 1)) x := by
    simpa [min_eq_left hab, max_eq_right hab] using hderiv
  have hnonneg : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ α * x ^ (α - 1) := by
    intro x hx
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact mul_nonneg hα.le (Real.rpow_nonneg (ha.trans hx.1.le) _)
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg
    hcont.continuousOn hderiv_uIoo hnonneg
  exact ⟨hint,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont.continuousOn hderiv hint⟩

private lemma integral_rpow_mul_sub_rpow {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, s ^ (α - 1) * (t - s) ^ (-α) = Real.Gamma α * Real.Gamma (1 - α) := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ s ^ (α - 1) * (t - s) ^ (-α)) ht.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hint_unit : (∫ x in (0 : ℝ)..1, (t * x) ^ (α - 1) * (t - t * x) ^ (-α)) =
      t⁻¹ * ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (-α) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : (t * x) ^ (α - 1) = t ^ (α - 1) * x ^ (α - 1) := Real.mul_rpow ht.le hx.1
    have h2 : (t - t * x) ^ (-α) = t ^ (-α) * (1 - x) ^ (-α) := by
      have hsub : t - t * x = t * (1 - x) := by ring
      rw [hsub, Real.mul_rpow ht.le (sub_nonneg.mpr hx.2)]
    have ht_pow : t ^ (α - 1) * t ^ (-α) = t⁻¹ := by
      rw [← Real.rpow_add ht, ← Real.rpow_neg_one]
      congr 1
      ring
    rw [h1, h2]
    calc (t ^ (α - 1) * x ^ (α - 1)) * (t ^ (-α) * (1 - x) ^ (-α))
        = (t ^ (α - 1) * t ^ (-α)) * (x ^ (α - 1) * (1 - x) ^ (-α)) := by ring
      _ = t⁻¹ * (x ^ (α - 1) * (1 - x) ^ (-α)) := by rw [ht_pow]
  have hreal_eq : t * (t⁻¹ * ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (-α)) =
      ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (-α) := by
    field_simp [ht.ne']
  have h_all : (∫ s in (0 : ℝ)..t, s ^ (α - 1) * (t - s) ^ (-α)) =
      ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (-α) := by
    have h1 := congr_arg (t * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h1
    rw [← h1, hint_unit, hreal_eq]
  rw [h_all]
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (α : ℂ) ((1 - α : ℝ) : ℂ)
    (by simpa using hα0) (by simpa using sub_pos.mpr hα1)
  have hsum : (α : ℂ) + ((1 - α : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one]
  rw [hsum, Complex.Gamma_one, div_one, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul] at hbeta
  have hbeta_eq : (↑(∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (-α)) : ℂ) =
      Complex.betaIntegral (α : ℂ) ((1 - α : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : ((x ^ (α - 1) : ℝ) : ℂ) = (x : ℂ) ^ ((α : ℂ) - 1) := by
      rw [Complex.ofReal_cpow hx.1]
      push_cast
      rfl
    have h2 : (((1 - x) ^ (-α) : ℝ) : ℂ) = (1 - (x : ℂ)) ^ (((1 - α : ℝ) : ℂ) - 1) := by
      rw [Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
      push_cast
      ring_nf
    rw [Complex.ofReal_mul, h1, h2]
  exact Complex.ofReal_injective (hbeta_eq.trans hbeta)

private lemma chebyshev_rlKernel_mul_rpow {α a b t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hab : a < b) (hbt : b ≤ t) :
    ∫ s in a..b, rlKernel (1 - α) (t - s) * (α * s ^ (α - 1)) ≤
      ((1 / (b - a)) * ∫ s in a..b, rlKernel (1 - α) (t - s)) * (b ^ α - a ^ α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hta : 0 < t - a := sub_pos.mpr (hab.trans_le hbt)
  have hG_pos := Real.Gamma_pos_of_pos h1α
  have hG2_pos := Real.Gamma_pos_of_pos (sub_pos.mpr (by linarith : α < 2))
  let f : ℝ → ℝ := fun s ↦ rlKernel (1 - α) (t - s)
  let h : ℝ → ℝ := fun s ↦ α * s ^ (α - 1)
  let fbar : ℝ := (1 / (b - a)) * ∫ s in a..b, f s
  have hfbar_eq : fbar = ((t - a) ^ (1 - α) - (t - b) ^ (1 - α)) /
      ((b - a) * Real.Gamma (2 - α)) := by
    simp only [fbar, f, integral_rlKernel_sub hα1 hab.le hbt]
    field_simp [hba.ne', hG2_pos.ne']
  have hfbar_pos : 0 < fbar := by
    rw [hfbar_eq]
    exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow (sub_nonneg.mpr hbt)
      (sub_lt_sub_left hab t) h1α)) (mul_pos hba hG2_pos)
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    have h2α : (2 - α : ℝ) = (1 - α) + 1 := by ring
    rw [h2α, Real.Gamma_add_one h1α.ne']
  have hfa_lt : f a < fbar := by
    have hu : -1 ≤ -((b - a) / (t - a)) := by
      rw [neg_le_neg_iff, div_le_one hta]
      linarith
    have hu0 : -((b - a) / (t - a)) ≠ 0 := neg_ne_zero.mpr (div_pos hba hta).ne'
    have hrpow := rpow_one_add_lt_one_add_mul_self hu hu0 h1α (by linarith)
    have h1u : 1 + -((b - a) / (t - a)) = (t - b) / (t - a) := by
      field_simp [hta.ne']
      ring
    rw [h1u, Real.div_rpow (sub_nonneg.mpr hbt) hta.le] at hrpow
    have hrpow_mul : (t - b) ^ (1 - α) <
        (t - a) ^ (1 - α) - (1 - α) * (b - a) * (t - a) ^ (-α) := by
      have hmul := mul_lt_mul_of_pos_right hrpow (Real.rpow_pos_of_pos hta (1 - α))
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hta (1 - α)).ne'] at hmul
      have hpow : (t - a) ^ (1 - α) / (t - a) = (t - a) ^ (-α) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hta]
        congr 1
        ring
      have hr1 : (1 + (1 - α) * -((b - a) / (t - a))) * (t - a) ^ (1 - α) =
          (t - a) ^ (1 - α) - (1 - α) * (b - a) * (t - a) ^ (-α) := by
        calc (1 + (1 - α) * -((b - a) / (t - a))) * (t - a) ^ (1 - α)
            = (t - a) ^ (1 - α) - (1 - α) * (b - a) * ((t - a) ^ (1 - α) / (t - a)) := by
              field_simp [hta.ne']
              ring
          _ = (t - a) ^ (1 - α) - (1 - α) * (b - a) * (t - a) ^ (-α) := by rw [hpow]
      exact hmul.trans_eq hr1
    have hfa_eq : f a = (t - a) ^ (-α) / Real.Gamma (1 - α) := by
      simp only [f, rlKernel_def]
      congr 2
      ring
    rw [hfa_eq, hfbar_eq, hG2, div_lt_div_iff₀ hG_pos (by positivity)]
    have h1 : (t - a) ^ (-α) * ((b - a) * ((1 - α) * Real.Gamma (1 - α))) =
        ((1 - α) * (b - a) * (t - a) ^ (-α)) * Real.Gamma (1 - α) := by ring
    rw [h1]
    exact mul_lt_mul_of_pos_right (by linarith) hG_pos
  have hc_lt_b : t - (fbar * Real.Gamma (1 - α)) ^ (-(1 / α)) < b := by
    rcases eq_or_lt_of_le hbt with rfl | hbt_lt
    · have hpos : 0 < (fbar * Real.Gamma (1 - α)) ^ (-(1 / α)) :=
        Real.rpow_pos_of_pos (mul_pos hfbar_pos hG_pos) _
      linarith
    · have htb : 0 < t - b := sub_pos.mpr hbt_lt
      have hv : -1 ≤ (b - a) / (t - b) := by linarith [div_nonneg hba.le htb.le]
      have hv0 : (b - a) / (t - b) ≠ 0 := (div_pos hba htb).ne'
      have hrpow := rpow_one_add_lt_one_add_mul_self hv hv0 h1α (by linarith)
      have h1v : 1 + (b - a) / (t - b) = (t - a) / (t - b) := by
        field_simp [htb.ne']
        ring
      rw [h1v, Real.div_rpow hta.le htb.le] at hrpow
      have hmul := mul_lt_mul_of_pos_right hrpow (Real.rpow_pos_of_pos htb (1 - α))
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos htb (1 - α)).ne'] at hmul
      have hpow : (t - b) ^ (1 - α) / (t - b) = (t - b) ^ (-α) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add htb]
        congr 1
        ring
      have hr1 : (1 + (1 - α) * ((b - a) / (t - b))) * (t - b) ^ (1 - α) =
          (t - b) ^ (1 - α) + (1 - α) * (b - a) * (t - b) ^ (-α) := by
        calc (1 + (1 - α) * ((b - a) / (t - b))) * (t - b) ^ (1 - α)
            = (t - b) ^ (1 - α) + (1 - α) * (b - a) * ((t - b) ^ (1 - α) / (t - b)) := by
              field_simp [htb.ne']
          _ = (t - b) ^ (1 - α) + (1 - α) * (b - a) * (t - b) ^ (-α) := by rw [hpow]
      rw [hr1] at hmul
      have hfbar_lt_fb : fbar * Real.Gamma (1 - α) < (t - b) ^ (-α) := by
        rw [hfbar_eq, hG2]
        have h1 : ((t - a) ^ (1 - α) - (t - b) ^ (1 - α)) /
            ((b - a) * ((1 - α) * Real.Gamma (1 - α))) * Real.Gamma (1 - α) =
            ((t - a) ^ (1 - α) - (t - b) ^ (1 - α)) / ((1 - α) * (b - a)) := by
          field_simp [hG_pos.ne', hba.ne', h1α.ne']
        rw [h1, div_lt_iff₀ (by positivity)]
        linarith
      have hrpow_c : ((t - b) ^ (-α)) ^ (-(1 / α)) <
          (fbar * Real.Gamma (1 - α)) ^ (-(1 / α)) :=
        Real.rpow_lt_rpow_of_neg (mul_pos hfbar_pos hG_pos) hfbar_lt_fb
          (neg_lt_zero.mpr (one_div_pos.mpr hα0))
      have htb_eq : ((t - b) ^ (-α)) ^ (-(1 / α)) = t - b := by
        rw [← Real.rpow_mul htb.le]
        have hexp : -α * -(1 / α) = 1 := by field_simp [hα0.ne']
        rw [hexp, Real.rpow_one]
      linarith
  let c : ℝ := t - (fbar * Real.Gamma (1 - α)) ^ (-(1 / α))
  have ha_lt_c : a < c := by
    have hexp : (1 - α : ℝ) - 1 = -α := by ring
    have hfa_eq : f a * Real.Gamma (1 - α) = (t - a) ^ (-α) := by
      simp only [f, rlKernel_def, hexp]
      field_simp [hG_pos.ne']
    have hlt1 : f a * Real.Gamma (1 - α) < fbar * Real.Gamma (1 - α) :=
      mul_lt_mul_of_pos_right hfa_lt hG_pos
    have hrpow_c := Real.rpow_lt_rpow_of_neg
      (by rw [hfa_eq]; exact Real.rpow_pos_of_pos hta _) hlt1
      (neg_lt_zero.mpr (one_div_pos.mpr hα0))
    have hta_eq : (f a * Real.Gamma (1 - α)) ^ (-(1 / α)) = t - a := by
      rw [hfa_eq, ← Real.rpow_mul hta.le]
      have hexp1 : -α * -(1 / α) = 1 := by field_simp [hα0.ne']
      rw [hexp1, Real.rpow_one]
    linarith
  have hc_pos : 0 < c := ha.trans_lt ha_lt_c
  have hct : c < t := by
    have hpos : 0 < (fbar * Real.Gamma (1 - α)) ^ (-(1 / α)) :=
      Real.rpow_pos_of_pos (mul_pos hfbar_pos hG_pos) _
    linarith
  have hfc : f c = fbar := by
    simp only [f, rlKernel_def]
    have htc : t - c = (fbar * Real.Gamma (1 - α)) ^ (-(1 / α)) := by
      simp only [c]
      ring
    rw [htc, ← Real.rpow_mul (by positivity)]
    have hexp : -(1 / α) * ((1 - α) - 1) = 1 := by
      field_simp [hα0.ne']
      ring
    rw [hexp, Real.rpow_one]
    field_simp [hG_pos.ne']
  have hint_f_ac := intervalIntegrable_rlKernel_sub hα1 ha_lt_c.le hct.le
  have hint_f_cb := intervalIntegrable_rlKernel_sub hα1 hc_lt_b.le hbt
  have hint_h_ac := (integral_rpow_sub hα0 ha_lt_c.le ha).1
  have hint_h_cb := (integral_rpow_sub hα0 hc_lt_b.le hc_pos.le).1
  have hint_fh_ac : IntervalIntegrable (fun s ↦ f s * h s) volume a c := by
    have hf_cont : ContinuousOn f (Icc a c) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ (hs : _ ∈ Icc a c) ↦
        Or.inl (sub_pos.mpr (hs.2.trans_lt hct)).ne').div_const _
    rw [← uIcc_of_le ha_lt_c.le] at hf_cont
    exact hint_h_ac.continuousOn_mul hf_cont
  have hint_fh_cb : IntervalIntegrable (fun s ↦ f s * h s) volume c b := by
    have hh_cont : ContinuousOn h (Icc c b) :=
      (continuousOn_id.rpow_const fun _ (hs : _ ∈ Icc c b) ↦
        Or.inl (hc_pos.trans_le hs.1).ne').const_mul _
    rw [← uIcc_of_le hc_lt_b.le] at hh_cont
    exact hint_f_cb.mul_continuousOn hh_cont
  have hint_fh : IntervalIntegrable (fun s ↦ f s * h s) volume a b :=
    hint_fh_ac.trans hint_fh_cb
  have hint_f := intervalIntegrable_rlKernel_sub hα1 hab.le hbt
  have hint_h := (integral_rpow_sub hα0 hab.le ha).1
  have hint_rhs : IntervalIntegrable
      (fun s ↦ f s * h c + fbar * h s - fbar * h c) volume a b :=
    ((hint_f.mul_const (h c)).add (hint_h.const_mul fbar)).sub intervalIntegrable_const
  have hmono : ∫ s in a..b, f s * h s ≤
      ∫ s in a..b, f s * h c + fbar * h s - fbar * h c := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le hint_fh hint_rhs ?_
    rintro s ⟨hsa, hsb⟩
    have hs_pos : 0 < s := ha.trans_lt hsa
    have hst : s < t := hsb.trans_le hbt
    rcases le_total s c with hsc | hcs
    · have hf_le : f s ≤ f c := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hct) (sub_le_sub_left hsc t) (by linarith))
        hG_pos.le
      have hh_le : h c ≤ h s := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs_pos hsc (by linarith)) hα0.le
      rw [hfc] at hf_le
      nlinarith
    · have hf_le : f c ≤ f s := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hst) (sub_le_sub_left hcs t) (by linarith))
        hG_pos.le
      have hh_le : h s ≤ h c := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hc_pos hcs (by linarith)) hα0.le
      rw [hfc] at hf_le
      nlinarith
  have hrhs_eq : ∫ s in a..b, (f s * h c + fbar * h s - fbar * h c) =
      fbar * (b ^ α - a ^ α) := by
    rw [intervalIntegral.integral_sub ((hint_f.mul_const (h c)).add (hint_h.const_mul fbar))
        intervalIntegrable_const,
      intervalIntegral.integral_add (hint_f.mul_const (h c)) (hint_h.const_mul fbar),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, (integral_rpow_sub hα0 hab.le ha).2]
    have hf_int : ∫ s in a..b, f s = (b - a) * fbar := by
      simp only [fbar]
      field_simp [hba.ne']
    rw [hf_int]
    ring
  exact hmono.trans_eq hrhs_eq

private lemma abel_sum_eq {i : ℕ} (hi1 : 1 ≤ i) (D T : ℕ → ℝ) (hT0 : T 0 = 0) :
    ∑ n ∈ Finset.Icc 1 i, D n * (T n - T (n - 1)) =
      D i * T i - ∑ n ∈ Finset.Icc 1 (i - 1), (D (n + 1) - D n) * T n := by
  induction i, hi1 using Nat.le_induction with
  | base => simp [hT0]
  | succ m hm1 ih =>
    have hIcc : Finset.Icc 1 m = Finset.Icc 1 ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm1]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.add_sub_cancel, hIcc,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1), Nat.sub_add_cancel hm1]
    ring

private lemma inv_gamma_one_add_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (2 : ℝ) / Real.Gamma (1 + α) ≤ (11 / 4 : ℝ) * Real.Gamma (2 - α) := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub α
  have hsin_pos : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hG1_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by positivity)
  have hG1_eq : Real.Gamma (1 + α) = α * Real.Gamma α := by
    rw [add_comm, Real.Gamma_add_one hα0.ne']
  have hG2_eq : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    have h2α : (2 - α : ℝ) = (1 - α) + 1 := by ring
    rw [h2α, Real.Gamma_add_one (sub_pos.mpr hα1).ne']
  have hprod : Real.Gamma (1 + α) * Real.Gamma (2 - α) =
      (α * (1 - α) * Real.pi) / Real.sin (Real.pi * α) := by
    calc Real.Gamma (1 + α) * Real.Gamma (2 - α)
        = α * (1 - α) * (Real.Gamma α * Real.Gamma (1 - α)) := by
          rw [hG1_eq, hG2_eq]
          ring
      _ = (α * (1 - α) * Real.pi) / Real.sin (Real.pi * α) := by
          rw [hrefl]
          ring
  have hsin_le := sin_pi_mul_le hα0 hα1
  rw [div_le_iff₀ hG1_pos]
  calc (2 : ℝ) ≤ (11 / 4 : ℝ) * ((α * (1 - α) * Real.pi) / Real.sin (Real.pi * α)) := by
        rw [mul_div_assoc', le_div_iff₀ hsin_pos]
        linarith
    _ = (11 / 4 : ℝ) * (Real.Gamma (1 + α) * Real.Gamma (2 - α)) := by rw [hprod]
    _ = (11 / 4 : ℝ) * Real.Gamma (2 - α) * Real.Gamma (1 + α) := by ring

private lemma integral_piecewise_rlKernel_mul_rpow {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : ℕ) (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    (∑ n ∈ (Finset.Icc 1 i).attach,
        ∫ s in (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
            ((Finset.mem_Icc.mp n.2).2.trans hiK)))..
          (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hiK)),
          rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1))) =
      Real.Gamma (1 + α) := by
  classical
  have hti_pos := G.timeLevel_pos hi1 hiK
  have h_eval : ∫ s in (0 : ℝ)..(G.timeLevel i hiK),
      rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1)) = Real.Gamma (1 + α) := by
    have h_eq : (fun s : ℝ ↦
        rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1))) =
        fun s : ℝ ↦ (α / Real.Gamma (1 - α)) *
          (s ^ (α - 1) * (G.timeLevel i hiK - s) ^ (-α)) := by
      ext s; simp only [rlKernel_def]
      rw [show (1 - α : ℝ) - 1 = -α by ring]; ring
    have hG1 : Real.Gamma (1 + α) = α * Real.Gamma α := by
      rw [add_comm, Real.Gamma_add_one hα0.ne']
    rw [h_eq, intervalIntegral.integral_const_mul,
      integral_rpow_mul_sub_rpow hα0 hα1 hti_pos, hG1]
    have hG_ne := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    field_simp [hG_ne]
  rw [← h_eval]
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · rw [Finset.sum_eq_single ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
      (fun x _ hx ↦ absurd (Subtype.ext
        (le_antisymm (Finset.mem_Icc.mp x.2).2 (Finset.mem_Icc.mp x.2).1)) hx)
      (fun h ↦ absurd (Finset.mem_attach _ _) h)]
    congr 1; exact G.timeLevel_zero
  have hint_pieces : ∀ n (hn : n ∈ Finset.Icc 1 i),
      IntervalIntegrable
        (fun s : ℝ ↦ rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1)))
        volume
        (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Finset.mem_Icc.mp hn).2.trans hiK)))
        (G.timeLevel n ((Finset.mem_Icc.mp hn).2.trans hiK)) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hnK : n ≤ K := hn'.2.trans hiK
    have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
    have ha := G.timeLevel_nonneg (n - 1) hnm1K
    have hab := G.timeLevel_strictMono hnm1K hnK (Nat.sub_lt hn'.1 Nat.zero_lt_one)
    have hbt := G.timeLevel_mono hnK hiK hn'.2
    rcases eq_or_lt_of_le hn'.1 with rfl | hn2
    · have h1_lt : G.timeLevel 1 hnK < G.timeLevel i hiK :=
        G.timeLevel_strictMono hnK hiK hi2
      have hf_cont : ContinuousOn
          (fun s : ℝ ↦ rlKernel (1 - α) (G.timeLevel i hiK - s))
          (Icc (G.timeLevel 0 hnm1K) (G.timeLevel 1 hnK)) :=
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _
            (hs : _ ∈ Icc (G.timeLevel 0 hnm1K) (G.timeLevel 1 hnK)) ↦
          Or.inl (sub_pos.mpr (hs.2.trans_lt h1_lt)).ne').div_const _
      rw [← uIcc_of_le hab.le] at hf_cont
      exact (integral_rpow_sub hα0 hab.le ha).1.continuousOn_mul hf_cont
    · have ha_pos := G.timeLevel_pos (k := n - 1) (by omega) hnm1K
      have hh_cont : ContinuousOn (fun s : ℝ ↦ α * s ^ (α - 1))
          (Icc (G.timeLevel (n - 1) hnm1K) (G.timeLevel n hnK)) :=
        (continuousOn_id.rpow_const fun _
            (hs : _ ∈ Icc (G.timeLevel (n - 1) hnm1K) (G.timeLevel n hnK)) ↦
          Or.inl (ha_pos.trans_le hs.1).ne').const_mul _
      rw [← uIcc_of_le hab.le] at hh_cont
      exact (intervalIntegrable_rlKernel_sub hα1 hab.le hbt).mul_continuousOn hh_cont
  let I : ℕ → ℝ := fun m ↦
    if hm : m ≤ K then
      ∫ s in (0 : ℝ)..(G.timeLevel m hm),
        rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1))
    else 0
  have h_tele : ∀ m, 1 ≤ m → m ≤ i →
      (∑ n ∈ Finset.Icc 1 m,
        if hn : 1 ≤ n ∧ n ≤ i then
          ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hn.2.trans hiK)))..
            (G.timeLevel n (hn.2.trans hiK)),
            rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1))
        else 0) = I m := by
    intro m hm1 hmi
    induction m, hm1 using Nat.le_induction with
    | base =>
      have h1K : 1 ≤ K := hmi.trans hiK
      simp only [Finset.Icc_self, Finset.sum_singleton, le_rfl, hmi, and_self, ↓reduceDIte, I, h1K]
      congr 1; exact G.timeLevel_zero
    | succ m hm1 ihm =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ihm (by omega)]
      have hmK : m ≤ K := (by omega : m ≤ i).trans hiK
      have hm1K : m + 1 ≤ K := hmi.trans hiK
      simp only [I, hmK, hm1K, ↓reduceDIte, Nat.le_add_left 1 m, hmi, and_self, Nat.add_sub_cancel]
      exact intervalIntegral.integral_add_adjacent_intervals
        (by
          have hsub : ∀ p (hp1 : 1 ≤ p) (hpm : p ≤ m),
              IntervalIntegrable
                (fun s : ℝ ↦ rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1)))
                volume
                (G.timeLevel (p - 1) ((Nat.sub_le p 1).trans (hpm.trans hmK)))
                (G.timeLevel p (hpm.trans hmK)) :=
            fun p hp1 hpm ↦ hint_pieces p (Finset.mem_Icc.mpr ⟨hp1, by omega⟩)
          clear ihm
          induction m, hm1 using Nat.le_induction with
          | base =>
            have h0 := hsub 1 le_rfl le_rfl
            have hz : G.timeLevel (1 - 1) ((Nat.sub_le 1 1).trans (le_rfl.trans hmK)) = 0 :=
              G.timeLevel_zero
            rwa [hz] at h0
          | succ q hq1 ihq =>
            exact (ihq (by omega) (by omega) (by omega)
              (fun p hp1 hpq ↦ hsub p hp1 (by omega))).trans
              (by simpa using hsub (q + 1) (by omega) le_rfl))
        (hint_pieces (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmi⟩))
  rw [show ∫ s in (0 : ℝ)..(G.timeLevel i hiK),
      rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1)) = I i by
    simp only [I, hiK, ↓reduceDIte], ← h_tele i hi1 le_rfl, ← Finset.sum_attach (Finset.Icc 1 i) _]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn := Finset.mem_Icc.mp n.2
  simp [hn.1, hn.2]

/-- Global complementary-kernel sum estimate: under **M1** and $0 < \alpha < 1$,
$\sum_{i=1}^k \mathsf{C}^{(k-i,k)} \le \frac{11}{4}\Gamma(2 - \alpha) t_k^\alpha \le
\frac{11}{4}\Gamma(1 - \alpha) t_k^\alpha$ for all $1 \le k \le K$. -/
theorem sum_complementaryKernel_le {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2) ≤
        (11 / 4 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α ∧
      (11 / 4 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α ≤
        (11 / 4 : ℝ) * Real.Gamma (1 - α) * (G.timeLevel k hkK) ^ α := by
  classical
  let tPow : ℕ → ℝ := fun n ↦ if h : n ≤ K then (G.timeLevel n h) ^ α else 0
  have ht0 : tPow 0 = 0 := by
    simp only [tPow, Nat.zero_le K, ↓reduceDIte, G.timeLevel_zero, Real.zero_rpow hα0.ne']
  let rowDiff : ℕ → ℝ := fun i ↦
    if hi : 1 ≤ i ∧ i ≤ k then
      alikhanovKernel G α i i hi.1 (hi.2.trans hkK) hi.1 le_rfl * tPow i -
        ∑ n ∈ (Finset.Icc 1 (i - 1)).attach,
          (alikhanovKernel G α i (n.1 + 1) hi.1 (hi.2.trans hkK) (Nat.le_add_left 1 n.1)
              (by have := (Finset.mem_Icc.mp n.2).2; omega) -
            alikhanovKernel G α i n.1 hi.1 (hi.2.trans hkK) (Finset.mem_Icc.mp n.2).1
              ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i 1))) * tPow n.1
    else 0
  have h_row_lower : ∀ i (hi1 : 1 ≤ i) (hik : i ≤ k),
      (1 / 2 : ℝ) * Real.Gamma (1 + α) ≤ rowDiff i := by
    intro i hi1 hik
    have hiK : i ≤ K := hik.trans hkK
    let Di : ℕ → ℝ := fun n ↦
      if h : 1 ≤ n ∧ n ≤ i then alikhanovKernel G α i n hi1 hiK h.1 h.2 else 0
    have habel := abel_sum_eq hi1 Di tPow ht0
    have hrhs_eq : Di i * tPow i -
        ∑ n ∈ Finset.Icc 1 (i - 1), (Di (n + 1) - Di n) * tPow n = rowDiff i := by
      have hDi : Di i = alikhanovKernel G α i i hi1 hiK hi1 le_rfl := by simp [Di, hi1]
      have hsum : (∑ n ∈ (Finset.Icc 1 (i - 1)).attach,
          (alikhanovKernel G α i (n.1 + 1) hi1 hiK (Nat.le_add_left 1 n.1)
              (by have := (Finset.mem_Icc.mp n.2).2; omega) -
            alikhanovKernel G α i n.1 hi1 hiK (Finset.mem_Icc.mp n.2).1
              ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i 1))) * tPow n.1) =
          ∑ n ∈ Finset.Icc 1 (i - 1), (Di (n + 1) - Di n) * tPow n := by
        rw [← Finset.sum_attach (Finset.Icc 1 (i - 1))
          (fun n ↦ (Di (n + 1) - Di n) * tPow n)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hn := Finset.mem_Icc.mp n.2
        have hn1 : n.1 + 1 ≤ i := by omega
        have hn_le : n.1 ≤ i := by omega
        simp [Di, hn.1, hn1, hn_le]
      simp only [rowDiff, hi1, hik, and_self, ↓reduceDIte]
      rw [hDi, hsum]
    rw [← hrhs_eq, ← habel]
    have hterm_ge : ∀ n (hn : n ∈ Finset.Icc 1 i),
        (1 / 2 : ℝ) * ∫ s in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans
            ((Finset.mem_Icc.mp hn).2.trans hiK)))..
          (G.timeLevel n ((Finset.mem_Icc.mp hn).2.trans hiK)),
          rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1)) ≤
        Di n * (tPow n - tPow (n - 1)) := by
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hnK : n ≤ K := hn'.2.trans hiK
      have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
      have ha := G.timeLevel_nonneg (n - 1) hnm1K
      have hab := G.timeLevel_strictMono hnm1K hnK (Nat.sub_lt hn'.1 Nat.zero_lt_one)
      have hbt := G.timeLevel_mono hnK hiK hn'.2
      have hcheb := chebyshev_rlKernel_mul_rpow hα0 hα1 ha hab hbt
      have hhalf := half_integral_rlKernel_le_alikhanovKernel G hM1 hα0 hα1 i n
        hi1 hiK hn'.1 hn'.2
      have hdiff_eq : tPow n - tPow (n - 1) =
          (G.timeLevel n hnK) ^ α - (G.timeLevel (n - 1) hnm1K) ^ α := by
        simp [tPow, hnK, hnm1K]
      have hdiff_pos : 0 < tPow n - tPow (n - 1) := by
        rw [hdiff_eq]
        exact sub_pos.mpr (Real.rpow_lt_rpow ha hab hα0)
      have hDi_eq : Di n = alikhanovKernel G α i n hi1 hiK hn'.1 hn'.2 := by
        simp [Di, hn'.1, hn'.2]
      rw [hDi_eq]
      have hτ_eq : G.localStep n hn'.1 hnK = G.timeLevel n hnK - G.timeLevel (n - 1) hnm1K :=
        G.localStep_def n hn'.1 hnK
      calc (1 / 2 : ℝ) * ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
            rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1))
          ≤ (1 / 2 : ℝ) * (((1 / G.localStep n hn'.1 hnK) *
              ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
                rlKernel (1 - α) (G.timeLevel i hiK - s)) *
              (tPow n - tPow (n - 1))) := by
            rw [hτ_eq, hdiff_eq]
            exact mul_le_mul_of_nonneg_left hcheb (by norm_num)
        _ = (((1 : ℝ) / (2 * G.localStep n hn'.1 hnK)) *
              ∫ s in (G.timeLevel (n - 1) hnm1K)..(G.timeLevel n hnK),
                rlKernel (1 - α) (G.timeLevel i hiK - s)) *
              (tPow n - tPow (n - 1)) := by ring
        _ ≤ alikhanovKernel G α i n hi1 hiK hn'.1 hn'.2 * (tPow n - tPow (n - 1)) :=
            mul_le_mul_of_nonneg_right hhalf hdiff_pos.le
    have hsum_ge : (1 / 2 : ℝ) * ∑ n ∈ (Finset.Icc 1 i).attach,
        ∫ s in (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
            ((Finset.mem_Icc.mp n.2).2.trans hiK)))..
          (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hiK)),
          rlKernel (1 - α) (G.timeLevel i hiK - s) * (α * s ^ (α - 1)) ≤
        ∑ n ∈ Finset.Icc 1 i, Di n * (tPow n - tPow (n - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 i)
        (fun n ↦ Di n * (tPow n - tPow (n - 1)))]
      exact Finset.sum_le_sum fun n _ ↦ hterm_ge n.1 n.2
    rw [integral_piecewise_rlKernel_mul_rpow G hα0 hα1 i hi1 hiK] at hsum_ge
    exact hsum_ge
  have hG1_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by positivity)
  have hsum_weighted : ((1 / 2 : ℝ) * Real.Gamma (1 + α)) *
      (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2) ≤
      (G.timeLevel k hkK) ^ α := by
    rw [Finset.mul_sum]
    have hle : (∑ i ∈ (Finset.Icc 1 k).attach,
        ((1 / 2 : ℝ) * Real.Gamma (1 + α)) *
          complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2) ≤
        ∑ i ∈ (Finset.Icc 1 k).attach,
          complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 * rowDiff i.1 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := Finset.mem_Icc.mp i.2
      have hC_pos := complementaryKernel_pos G hM1 hα0 hα1 k i.1 hk1 hkK hi.1 hi.2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (h_row_lower i.1 hi.1 hi.2) hC_pos.le
    have hsplit_sum : (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 * rowDiff i.1) =
        (∑ i ∈ (Finset.Icc 1 k).attach,
          complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp i.2).1 le_rfl * tPow i.1) -
        ∑ i ∈ (Finset.Icc 1 k).attach,
          complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          ∑ n ∈ (Finset.Icc 1 (i.1 - 1)).attach,
            (alikhanovKernel G α i.1 (n.1 + 1) (Finset.mem_Icc.mp i.2).1
                ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 n.1)
                (by have h1 := (Finset.mem_Icc.mp i.2).1
                    have h2 := (Finset.mem_Icc.mp n.2).2
                    omega) -
              alikhanovKernel G α i.1 n.1 (Finset.mem_Icc.mp i.2).1
                ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp n.2).1
                ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i.1 1))) * tPow n.1 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := Finset.mem_Icc.mp i.2
      simp only [rowDiff, hi.1, hi.2, and_self, ↓reduceDIte]
      ring
    have htele := sum_complementaryKernel_mul_difference G hM1 hα0 hα1 tPow k hk1 hkK
    have hdiag_cancel : (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp i.2).1 le_rfl * tPow i.1) -
        (∑ n ∈ (Finset.Icc 1 (k - 1)).attach,
          complementaryKernel G α k n.1 hk1 hkK
            (Finset.mem_Icc.mp n.2).1 ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)) *
          alikhanovKernel G α n.1 n.1 (Finset.mem_Icc.mp n.2).1
            (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK)
            (Finset.mem_Icc.mp n.2).1 le_rfl * tPow n.1) =
        (G.timeLevel k hkK) ^ α := by
      let H : ℕ → ℝ := fun n ↦
        if h : 1 ≤ n ∧ n ≤ k then
          complementaryKernel G α k n hk1 hkK h.1 h.2 *
            alikhanovKernel G α n n h.1 (h.2.trans hkK) h.1 le_rfl * tPow n
        else 0
      have h1 : (∑ i ∈ (Finset.Icc 1 k).attach,
          complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp i.2).1 le_rfl * tPow i.1) =
          ∑ i ∈ Finset.Icc 1 k, H i := by
        rw [← Finset.sum_attach (Finset.Icc 1 k) H]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := Finset.mem_Icc.mp i.2
        simp [H, hi]
      have h2 : (∑ n ∈ (Finset.Icc 1 (k - 1)).attach,
          complementaryKernel G α k n.1 hk1 hkK
            (Finset.mem_Icc.mp n.2).1 ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)) *
          alikhanovKernel G α n.1 n.1 (Finset.mem_Icc.mp n.2).1
            (((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le k 1)).trans hkK)
            (Finset.mem_Icc.mp n.2).1 le_rfl * tPow n.1) =
          ∑ n ∈ Finset.Icc 1 (k - 1), H n := by
        rw [← Finset.sum_attach (Finset.Icc 1 (k - 1)) H]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hn := Finset.mem_Icc.mp n.2
        have hnk : n.1 ≤ k := hn.2.trans (Nat.sub_le k 1)
        simp [H, hn.1, hnk]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [h1, h2, Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        add_sub_cancel_left]
      simp only [H, hk1, le_rfl, and_self, ↓reduceDIte,
        complementaryKernel_diag G α (m + 1) hk1 hkK]
      have hD_ne := (alikhanovKernel_pos G hM1 hα0 hα1 (m + 1) (m + 1) hk1 hkK hk1 le_rfl).ne'
      rw [one_div_mul_cancel hD_ne, one_mul]
      simp [tPow, hkK]
    rw [hsplit_sum, htele, hdiag_cancel] at hle
    exact hle
  have h_inv_gamma := inv_gamma_one_add_le hα0 hα1
  have h1 : (∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2) ≤
      (11 / 4 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α := by
    have hmul := mul_le_mul_of_nonneg_left hsum_weighted
      (by positivity : 0 ≤ (2 : ℝ) / Real.Gamma (1 + α))
    have hcancel : (2 : ℝ) / Real.Gamma (1 + α) * ((1 / 2 : ℝ) * Real.Gamma (1 + α)) = 1 := by
      field_simp [hG1_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right h_inv_gamma
      (Real.rpow_nonneg (G.timeLevel_nonneg k hkK) _))
  have h2 : (11 / 4 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α ≤
      (11 / 4 : ℝ) * Real.Gamma (1 - α) * (G.timeLevel k hkK) ^ α := by
    have hG2_eq : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
      have h2α : (2 - α : ℝ) = (1 - α) + 1 := by ring
      rw [h2α, Real.Gamma_add_one (sub_pos.mpr hα1).ne']
    have hG1m_pos := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
    have hG_le : Real.Gamma (2 - α) ≤ Real.Gamma (1 - α) := by
      rw [hG2_eq]
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_le (by norm_num))
      (Real.rpow_nonneg (G.timeLevel_nonneg k hkK) _)
  exact ⟨h1, h2⟩

/-- Complementary kernel sum bound in terms of $\Gamma(2 - \alpha)$. -/
theorem sum_complementaryKernel_le_gamma_two_sub {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2) ≤
      (11 / 4 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α :=
  (sum_complementaryKernel_le G hM1 hα0 hα1 k hk1 hkK).1

/-- Complementary kernel sum bound in terms of $\Gamma(1 - \alpha)$. -/
theorem sum_complementaryKernel_le_gamma_one_sub {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2) ≤
      (11 / 4 : ℝ) * Real.Gamma (1 - α) * (G.timeLevel k hkK) ^ α :=
  (sum_complementaryKernel_le G hM1 hα0 hα1 k hk1 hkK).1.trans
    (sum_complementaryKernel_le G hM1 hα0 hα1 k hk1 hkK).2

/-- Single-term Volterra inversion bound: for all $1 \le j \le k \le K$ under **M1** and
$0 < \alpha < 1$, $\mathsf{C}^{(k-j,k)} \mathcal{D}^{(0,j)} \le 1$. -/
theorem complementaryKernel_mul_diag_le_one {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k j : ℕ) (hkK : k ≤ K) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    complementaryKernel G α k j (hj1.trans hjk) hkK hj1 hjk *
        alikhanovKernel G α j j hj1 (hjk.trans hkK) hj1 le_rfl ≤ 1 := by
  have hsum := sum_complementaryKernel_mul_alikhanovKernel G hM1 hα0 hα1 k j hkK hj1 hjk
  rw [← hsum]
  let f : {i // i ∈ Finset.Icc j k} → ℝ := fun i ↦
    complementaryKernel G α k i.1 (hj1.trans hjk) hkK
      (hj1.trans (Finset.mem_Icc.mp i.2).1) (Finset.mem_Icc.mp i.2).2 *
    alikhanovKernel G α i.1 j (hj1.trans (Finset.mem_Icc.mp i.2).1)
      ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1 (Finset.mem_Icc.mp i.2).1
  have hmem : (⟨j, Finset.mem_Icc.mpr ⟨le_rfl, hjk⟩⟩ : {i // i ∈ Finset.Icc j k}) ∈
      (Finset.Icc j k).attach :=
    Finset.mem_attach _ _
  exact Finset.single_le_sum (f := f)
    (fun i _ ↦ mul_nonneg
      (complementaryKernel_pos G hM1 hα0 hα1 k i.1 (hj1.trans hjk) hkK
        (hj1.trans (Finset.mem_Icc.mp i.2).1) (Finset.mem_Icc.mp i.2).2).le
      (alikhanovKernel_pos G hM1 hα0 hα1 i.1 j (hj1.trans (Finset.mem_Icc.mp i.2).1)
        ((Finset.mem_Icc.mp i.2).2.trans hkK) hj1 (Finset.mem_Icc.mp i.2).1).le)
    hmem

/-- First-step complementary kernel upper bound: for $1 \le k \le K$ under **M1** and
$0 < \alpha < 1$, $\mathsf{C}^{(k-1,k)} \le 2 \Gamma(2 - \alpha) \tau_1^\alpha$. -/
theorem complementaryKernel_first_le {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    complementaryKernel G α k 1 hk1 hkK le_rfl hk1 ≤
      2 * Real.Gamma (2 - α) * (G.localStep 1 le_rfl (hk1.trans hkK)) ^ α := by
  have h1K : 1 ≤ K := hk1.trans hkK
  have hprod := complementaryKernel_mul_diag_le_one G hM1 hα0 hα1 k 1 hkK le_rfl hk1
  have hτ_pos := G.localStep_pos 1 le_rfl h1K
  have hG_pos := Real.Gamma_pos_of_pos (sub_pos.mpr (by linarith : α < 2))
  have hC_pos := complementaryKernel_pos G hM1 hα0 hα1 k 1 hk1 hkK le_rfl hk1
  have hhalf_le : (1 / 2 : ℝ) ≤ (1 - α / 2) ^ (1 - α) := by
    have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h2 : (1 / 2 : ℝ) ^ (1 - α) ≤ (1 - α / 2) ^ (1 - α) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (sub_pos.mpr hα1).le
    simpa using h1.trans h2
  have hD1_ge : (1 / (2 * Real.Gamma (2 - α))) * (G.localStep 1 le_rfl h1K) ^ (-α) ≤
      alikhanovKernel G α 1 1 le_rfl h1K le_rfl le_rfl := by
    rw [alikhanovKernel_one G α h1K, alikhanovA_zero_eq G hα0 hα1 1 le_rfl h1K]
    have hlhs : (1 / (2 * Real.Gamma (2 - α))) * (G.localStep 1 le_rfl h1K) ^ (-α) =
        ((1 / 2 : ℝ) * (G.localStep 1 le_rfl h1K) ^ (-α)) / Real.Gamma (2 - α) := by ring
    rw [hlhs]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhalf_le (Real.rpow_nonneg hτ_pos.le _)) hG_pos.le
  have hmul_le : complementaryKernel G α k 1 hk1 hkK le_rfl hk1 *
      ((1 / (2 * Real.Gamma (2 - α))) * (G.localStep 1 le_rfl h1K) ^ (-α)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hD1_ge hC_pos.le).trans hprod
  have hfactor_pos : 0 < 2 * Real.Gamma (2 - α) * (G.localStep 1 le_rfl h1K) ^ α :=
    mul_pos (mul_pos zero_lt_two hG_pos) (Real.rpow_pos_of_pos hτ_pos α)
  have hinv_cancel : ((1 / (2 * Real.Gamma (2 - α))) * (G.localStep 1 le_rfl h1K) ^ (-α)) *
      (2 * Real.Gamma (2 - α) * (G.localStep 1 le_rfl h1K) ^ α) = 1 := by
    have hpow : (G.localStep 1 le_rfl h1K) ^ (-α) * (G.localStep 1 le_rfl h1K) ^ α = 1 := by
      rw [← Real.rpow_add hτ_pos, neg_add_cancel, Real.rpow_zero]
    calc ((1 / (2 * Real.Gamma (2 - α))) * (G.localStep 1 le_rfl h1K) ^ (-α)) *
          (2 * Real.Gamma (2 - α) * (G.localStep 1 le_rfl h1K) ^ α)
        = ((1 / (2 * Real.Gamma (2 - α))) * (2 * Real.Gamma (2 - α))) *
            ((G.localStep 1 le_rfl h1K) ^ (-α) * (G.localStep 1 le_rfl h1K) ^ α) := by ring
      _ = 1 * 1 := by rw [one_div_mul_cancel (by positivity), hpow]
      _ = 1 := one_mul 1
  have hfinal := mul_le_mul_of_nonneg_right hmul_le hfactor_pos.le
  rw [mul_assoc, hinv_cancel, mul_one, one_mul] at hfinal
  exact hfinal

/-- Negative-power time-level weighted complementary kernel sum estimate: for $1 \le k \le K$
under **M1** and $0 < \alpha < 1$,
$\sum_{i=1}^k \mathsf{C}^{(k-i,k)} t_i^{-\alpha} \le \frac{11}{4} \Gamma(1 - \alpha)$. -/
theorem sum_complementaryKernel_mul_timeLevel_rpow_neg_le {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (hM1 : MeshStepRatioBound G)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (∑ i ∈ Finset.Ico 1 (k + 1),
        if hi : 1 ≤ i ∧ i ≤ k then
          complementaryKernel G α k i hk1 hkK hi.1 hi.2 *
            (G.timeLevel i (hi.2.trans hkK)) ^ (-α)
        else 0) ≤
      (11 / 4 : ℝ) * Real.Gamma (1 - α) := by
  have hG_pos := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hvol := sum_complementaryKernel_mul_alikhanovKernel G hM1 hα0 hα1 k 1 hkK le_rfl hk1
  have h_sum_eq : (∑ i ∈ Finset.Ico 1 (k + 1),
      if hi : 1 ≤ i ∧ i ≤ k then
        complementaryKernel G α k i hk1 hkK hi.1 hi.2 *
          (G.timeLevel i (hi.2.trans hkK)) ^ (-α)
      else 0) =
      ∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        (G.timeLevel i.1 ((Finset.mem_Icc.mp i.2).2.trans hkK)) ^ (-α) := by
    have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hIco, ← Finset.sum_attach (Finset.Icc 1 k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := Finset.mem_Icc.mp i.2
    simp [hi.1, hi.2]
  rw [h_sum_eq]
  have hterm : ∀ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        (G.timeLevel i.1 ((Finset.mem_Icc.mp i.2).2.trans hkK)) ^ (-α) ≤
      (11 / 4 : ℝ) * Real.Gamma (1 - α) *
        (complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α i.1 1 (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK) le_rfl (Finset.mem_Icc.mp i.2).1) := by
    intro i _
    have hi := Finset.mem_Icc.mp i.2
    have hiK : i.1 ≤ K := hi.2.trans hkK
    have h1K : 1 ≤ K := hi.1.trans hiK
    have hτ1_pos := G.localStep_pos 1 le_rfl h1K
    have hlow := lemma21_a_lower G hM1 hα0 hα1 i.1 1 hi.1 hiK le_rfl hi.1
    have hab := G.timeLevel_mono (Nat.zero_le K) h1K (Nat.zero_le 1)
    have hbt := G.timeLevel_mono h1K hiK hi.1
    have hint_ge : G.localStep 1 le_rfl h1K *
        ((G.timeLevel i.1 hiK) ^ (-α) / Real.Gamma (1 - α)) ≤
        ∫ s in (G.timeLevel 0 (Nat.zero_le K))..(G.timeLevel 1 h1K),
          rlKernel (1 - α) (G.timeLevel i.1 hiK - s) := by
      have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab
        (continuous_const.intervalIntegrable _ _)
        (intervalIntegrable_rlKernel_sub hα1 hab hbt)
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := by
            simpa only [G.timeLevel_zero] using hs.1.le
          have hts_pos : 0 < G.timeLevel i.1 hiK - s := sub_pos.mpr (hs.2.trans_le hbt)
          have hts_le : G.timeLevel i.1 hiK - s ≤ G.timeLevel i.1 hiK := by linarith
          simp only [rlKernel_def]
          have hexp : (1 - α : ℝ) - 1 = -α := by ring
          rw [hexp]
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hts_pos hts_le (by linarith)) hG_pos.le)
      rw [intervalIntegral.integral_const, smul_eq_mul, ← G.localStep_def 1 le_rfl h1K] at hmono
      exact hmono
    have hD_ge : (4 / (11 * Real.Gamma (1 - α))) * (G.timeLevel i.1 hiK) ^ (-α) ≤
        alikhanovKernel G α i.1 1 hi.1 hiK le_rfl hi.1 := by
      have h1 := mul_le_mul_of_nonneg_left hint_ge
        (by positivity : 0 ≤ (4 : ℝ) / (11 * G.localStep 1 le_rfl h1K))
      have hlhs : ((4 : ℝ) / (11 * G.localStep 1 le_rfl h1K)) *
          (G.localStep 1 le_rfl h1K *
            ((G.timeLevel i.1 hiK) ^ (-α) / Real.Gamma (1 - α))) =
          (4 / (11 * Real.Gamma (1 - α))) * (G.timeLevel i.1 hiK) ^ (-α) := by
        field_simp [hτ1_pos.ne', hG_pos.ne']
      rw [hlhs] at h1
      exact h1.trans hlow
    have hC_pos := complementaryKernel_pos G hM1 hα0 hα1 k i.1 hk1 hkK hi.1 hi.2
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hD_ge hC_pos.le)
      (by positivity : 0 ≤ (11 / 4 : ℝ) * Real.Gamma (1 - α))
    have hlhs : (11 / 4 : ℝ) * Real.Gamma (1 - α) *
        (complementaryKernel G α k i.1 hk1 hkK hi.1 hi.2 *
          ((4 / (11 * Real.Gamma (1 - α))) * (G.timeLevel i.1 hiK) ^ (-α))) =
        complementaryKernel G α k i.1 hk1 hkK hi.1 hi.2 *
          (G.timeLevel i.1 hiK) ^ (-α) := by
      field_simp [hG_pos.ne']
    rwa [hlhs] at hmul
  calc _ ≤ ∑ i ∈ (Finset.Icc 1 k).attach,
        (11 / 4 : ℝ) * Real.Gamma (1 - α) *
          (complementaryKernel G α k i.1 hk1 hkK
              (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
            alikhanovKernel G α i.1 1 (Finset.mem_Icc.mp i.2).1
              ((Finset.mem_Icc.mp i.2).2.trans hkK) le_rfl (Finset.mem_Icc.mp i.2).1) :=
        Finset.sum_le_sum hterm
    _ = (11 / 4 : ℝ) * Real.Gamma (1 - α) *
        ∑ i ∈ (Finset.Icc 1 k).attach,
          complementaryKernel G α k i.1 hk1 hkK
              (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
            alikhanovKernel G α i.1 1 (Finset.mem_Icc.mp i.2).1
              ((Finset.mem_Icc.mp i.2).2.trans hkK) le_rfl (Finset.mem_Icc.mp i.2).1 := by
        rw [← Finset.mul_sum]
    _ = (11 / 4 : ℝ) * Real.Gamma (1 - α) := by rw [hvol, mul_one]

/-- Benchmark instantiation on `benchmarkGradedGrid` ($T = 1, K = 8, \alpha = 1/2, \gamma = 4$)
verifying strict positivity and monotonicity of the discrete kernels $\mathcal{D}^{(8-n,8)}$,
positivity of the complementary kernels $\mathsf{C}^{(8-n,8)}$, discrete Volterra inversion at
$j = 1$, and the global sum bound $\sum_{i=1}^8 \mathsf{C}^{(8-i,8)} \le
\frac{11}{4}\Gamma(3/2) \le \frac{11}{4}\Gamma(1/2)$. -/
theorem benchmarkGradedGrid_kernels :
    (∀ n (hn1 : 1 ≤ n) (hn8 : n ≤ 8),
      0 < alikhanovKernel benchmarkGradedGrid (1 / 2) 8 n (by decide) le_rfl hn1 hn8) ∧
    (∀ n (hn1 : 1 ≤ n) (hn8 : n + 1 ≤ 8),
      alikhanovKernel benchmarkGradedGrid (1 / 2) 8 n (by decide) le_rfl hn1
        (Nat.le_of_succ_le hn8) <
      alikhanovKernel benchmarkGradedGrid (1 / 2) 8 (n + 1) (by decide) le_rfl
        (Nat.le_add_left 1 n) hn8) ∧
    (∀ n (hn1 : 1 ≤ n) (hn8 : n ≤ 8),
      0 < complementaryKernel benchmarkGradedGrid (1 / 2) 8 n (by decide) le_rfl hn1 hn8) ∧
    (∑ i ∈ (Finset.Icc 1 8).attach,
      complementaryKernel benchmarkGradedGrid (1 / 2) 8 i.1 (by decide) le_rfl
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
      alikhanovKernel benchmarkGradedGrid (1 / 2) i.1 1 (Finset.mem_Icc.mp i.2).1
        (Finset.mem_Icc.mp i.2).2 le_rfl (Finset.mem_Icc.mp i.2).1 = 1) ∧
    (∑ i ∈ (Finset.Icc 1 8).attach,
      complementaryKernel benchmarkGradedGrid (1 / 2) 8 i.1 (by decide) le_rfl
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2) ≤
      (11 / 4 : ℝ) * Real.Gamma (1 / 2) := by
  have hM1 := benchmarkGradedGrid_satisfies_M1
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨fun n hn1 hn8 ↦ alikhanovKernel_pos benchmarkGradedGrid hM1 hα0 hα1 8 n
      (by decide) le_rfl hn1 hn8,
    fun n hn1 hn8 ↦ alikhanovKernel_strictMono_step hM1 hα0 hα1 8 n
      (by decide) le_rfl hn1 hn8,
    fun n hn1 hn8 ↦ complementaryKernel_pos benchmarkGradedGrid hM1 hα0 hα1 8 n
      (by decide) le_rfl hn1 hn8,
    sum_complementaryKernel_mul_alikhanovKernel benchmarkGradedGrid hM1 hα0 hα1 8 1
      le_rfl le_rfl (by decide), ?_⟩
  have h := sum_complementaryKernel_le_gamma_one_sub benchmarkGradedGrid hM1 hα0 hα1
    8 (by decide) le_rfl
  have hlast : benchmarkGradedGrid.timeLevel 8 le_rfl = 1 :=
    benchmarkGradedGrid.timeLevel_last
  have hexp : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hlast, Real.one_rpow, mul_one, hexp] at h
  exact h

end ComplementaryKernels

end

end Papers.arxiv_2605_01305
