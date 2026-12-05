module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Qin Li, Matthew J. Colbrook,
   Hanbaek Lyu, "Finding Koopman Invariant Subspaces via Personalized PageRank",
   arXiv:2605.24666, https://arxiv.org/abs/2605.24666. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24666.FiniteSampleConcentration
public import Papers.arxiv_2605_24666.PageRankDetection
public import Papers.arxiv_2605_24666.UnconditionalLeakage

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# End-to-End PageRank Perturbation, Sample Complexity, and Finite-Sample Leakage

Formalization of the end-to-end PageRank/Personalized PageRank (PPR) `ℓ¹` perturbation theorem,
sample-complexity bounds, and finite-sample multi-step leakage guarantees under standard Lean
axioms:

1. **End-to-end PPR/PR perturbation**: `pprVec_edmd_sub_zeroTopRight_l1Norm_le` and
   `end_to_end_ppr_l1_error`.
2. **Sample complexity and finite-sample leakage**: `ppr_sample_complexity`,
   `pr_sample_complexity`, `finite_sample_discountedLeakage_le`, and
   `finite_sample_discountedLeakage_le_of_zeroBottomLeft`.

## Source correspondence

- `neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`), Section
  `\label{subsec:end-to-end}` and Appendix `\label{sec:proofs-finite}`–`\label{app:finite-sample}`:
  - `\label{thm:end-to-end}`: `end_to_end_ppr_l1_error`.
  - `\label{cor:sample-complexity}`: `ppr_sample_complexity`.
  - `\label{cor:pr-sample-complexity}`: `pr_sample_complexity`.
  - `\label{cor:finite-sample-leakage}`: `finite_sample_discountedLeakage_le`,
    `finite_sample_discountedLeakage_le_of_zeroBottomLeft`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2605_24666

/-! ### 3. End-to-End PageRank / Personalized PageRank Perturbation Bound -/

section EndToEndPerturbation

open scoped Matrix.Norms.Operator

private lemma rowSumAbs_zeroBottomLeft_le {R : Type*} [SeminormedAddCommGroup R]
    {N Ntilde : ℕ} (A : Matrix (Fin Ntilde) (Fin Ntilde) R) (i : Fin Ntilde) :
    rowSumAbs (zeroBottomLeft N A)ᵀ i ≤ rowSumAbs Aᵀ i := by
  simp only [rowSumAbs_def, Matrix.transpose_apply, zeroBottomLeft_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> simp

private lemma pos_top_rowNorm_of_zeroBottomLeft_pos {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    (K : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    (hr0 : 0 < Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N K)ᵀ)) (i : Fin N) :
    0 < ∑ j : Fin N, rowNorm Kᵀ (i.castLE hN_lt.le) (j.castLE hN_lt.le) := by
  have hK_pos : 0 < rowSumAbs Kᵀ (i.castLE hN_lt.le) :=
    hr0.trans_le ((Finset.inf'_le _ (Finset.mem_univ _)).trans
      (rowSumAbs_zeroBottomLeft_le K _))
  have hsum_top : (∑ j : Fin N, rowNorm Kᵀ (i.castLE hN_lt.le) (j.castLE hN_lt.le)) =
      rowSumAbs (zeroBottomLeft N K)ᵀ (i.castLE hN_lt.le) /
        rowSumAbs Kᵀ (i.castLE hN_lt.le) := by
    simp only [rowNorm_apply, Matrix.transpose_apply, ← Finset.sum_div]
    congr 1
    rw [rowSumAbs_def]
    have hsplit : (∑ l : Fin Ntilde, ‖(zeroBottomLeft N K)ᵀ (i.castLE hN_lt.le) l‖) =
        (∑ j : Fin N, ‖(zeroBottomLeft N K)ᵀ (i.castLE hN_lt.le) (j.castLE hN_lt.le)‖) +
          ∑ k : Fin (Ntilde - N),
            ‖(zeroBottomLeft N K)ᵀ (i.castLE hN_lt.le) ⟨N + k.val, by omega⟩‖ := by
      rw [← Equiv.sum_comp (finCongr (Nat.add_sub_cancel' hN_lt.le)), Fin.sum_univ_add]
      rfl
    rw [hsplit]
    have hbot0 : (∑ k : Fin (Ntilde - N),
        ‖(zeroBottomLeft N K)ᵀ (i.castLE hN_lt.le) ⟨N + k.val, by omega⟩‖) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hkN : N ≤ (⟨N + k.val, by omega⟩ : Fin Ntilde).val := by simp
        simp [Matrix.transpose_apply, zeroBottomLeft_apply, hkN]
    rw [hbot0, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjN : ¬ N ≤ j.val := Nat.not_le.mpr j.isLt
    simp [Matrix.transpose_apply, zeroBottomLeft_apply, hjN]
  rw [hsum_top]
  exact div_pos (hr0.trans_le (Finset.inf'_le _ (Finset.mem_univ _))) hK_pos

private lemma linfty_opNorm_topRight_rowNorm_le {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    (K : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    {r0Min : ℝ} (hr0 : 0 < r0Min)
    (hr0_eq : r0Min = Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N K)ᵀ)) :
    let P := rowNorm Kᵀ
    let eps0 := ‖(zeroBottomLeft N K)ᵀ - Kᵀ‖
    ‖topRightBlock hN_lt.le P‖ ≤ eps0 / r0Min := by
  intro P eps0
  have heps0_nn : 0 ≤ eps0 := norm_nonneg _
  refine linfty_opNorm_le_of_rowSumAbs_le (div_nonneg heps0_nn hr0.le) fun i ↦ ?_
  rw [rowSumAbs_def]
  have hsum_num : (∑ j : Fin (Ntilde - N), ‖topRightBlock hN_lt.le P i j‖) =
      (∑ j : Fin (Ntilde - N), ‖K ⟨N + j.val, by omega⟩ (i.castLE hN_lt.le)‖) /
        rowSumAbs Kᵀ (i.castLE hN_lt.le) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden_nn : 0 ≤ rowSumAbs Kᵀ (i.castLE hN_lt.le) := by
      rw [rowSumAbs_def]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [topRightBlock_apply, show P = rowNorm Kᵀ from rfl, rowNorm_apply, Matrix.transpose_apply,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hden_nn)]
  have hnum_le : (∑ j : Fin (Ntilde - N), ‖K ⟨N + j.val, by omega⟩ (i.castLE hN_lt.le)‖) ≤
      eps0 := by
    have hrow : (∑ j : Fin (Ntilde - N), ‖K ⟨N + j.val, by omega⟩ (i.castLE hN_lt.le)‖) ≤
        rowSumAbs ((zeroBottomLeft N K)ᵀ - Kᵀ) (i.castLE hN_lt.le) := by
      rw [rowSumAbs_def]
      let f : Fin (Ntilde - N) ↪ Fin Ntilde :=
        ⟨fun j ↦ ⟨N + j.val, by omega⟩, fun a b hab ↦ Fin.ext (by
          have h := congrArg Fin.val hab
          simp only at h
          omega)⟩
      calc
        (∑ j : Fin (Ntilde - N), ‖K ⟨N + j.val, by omega⟩ (i.castLE hN_lt.le)‖)
            = ∑ j : Fin (Ntilde - N),
                ‖((zeroBottomLeft N K)ᵀ - Kᵀ) (i.castLE hN_lt.le) (f j)‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hjN : N ≤ (f j).val := Nat.le_add_right N j.val
              have hiN : (i.castLE hN_lt.le).val < N := i.isLt
              have hsub : ((zeroBottomLeft N K)ᵀ - Kᵀ) (i.castLE hN_lt.le) (f j) =
                  -K ⟨N + j.val, by omega⟩ (i.castLE hN_lt.le) := by
                simp only [Matrix.sub_apply, Matrix.transpose_apply, zeroBottomLeft_apply,
                  hjN, hiN, and_self, ↓reduceIte, zero_sub]
                rfl
              rw [hsub, norm_neg]
        _ = ∑ l ∈ Finset.univ.map f, ‖((zeroBottomLeft N K)ᵀ - Kᵀ) (i.castLE hN_lt.le) l‖ :=
              (Finset.sum_map Finset.univ f
                (fun l ↦ ‖((zeroBottomLeft N K)ᵀ - Kᵀ) (i.castLE hN_lt.le) l‖)).symm
        _ ≤ ∑ l : Fin Ntilde, ‖((zeroBottomLeft N K)ᵀ - Kᵀ) (i.castLE hN_lt.le) l‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ norm_nonneg _
    exact hrow.trans (rowSumAbs_le_linfty_opNorm _ _)
  have hden_ge : r0Min ≤ rowSumAbs Kᵀ (i.castLE hN_lt.le) := by
    calc
      r0Min ≤ rowSumAbs (zeroBottomLeft N K)ᵀ (i.castLE hN_lt.le) := by
            rw [hr0_eq]
            exact Finset.inf'_le _ (Finset.mem_univ _)
      _ ≤ rowSumAbs Kᵀ (i.castLE hN_lt.le) := rowSumAbs_zeroBottomLeft_le K _
  rw [hsum_num]
  exact div_le_div₀ heps0_nn hnum_le hr0 hden_ge

/-- Deterministic `ℓ¹` PageRank / Personalized PageRank perturbation bound from EDMD matrix
error `‖(K_hat - K_pop)ᵀ‖_∞`. -/
theorem pprVec_edmd_sub_zeroTopRight_l1Norm_le {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    (K_hat K_pop : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    {s : Fin Ntilde → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hr0 : 0 < Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N K_pop)ᵀ)) :
    let hNtilde : 0 < Ntilde := by omega
    let P_hat := rowNorm K_hatᵀ
    let P_pop := rowNorm K_popᵀ
    let P0_pop := zeroTopRightAndRenorm hN_lt.le P_pop
    let r0Min := Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N K_pop)ᵀ)
    let eps0 := ‖(zeroBottomLeft N K_pop)ᵀ - K_popᵀ‖
    Matrix.l1Norm (pprVec P_hat s α - pprVec P0_pop s α) ≤
      2 * α * (eps0 + ‖K_hatᵀ - K_popᵀ‖) / ((1 - α) * r0Min) := by
  intro hNtilde P_hat P_pop P0_pop r0Min eps0
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hK_pos : ∀ i : Fin Ntilde, 0 < rowSumAbs K_popᵀ i := fun i ↦ by
    calc
      (0 : ℝ) < r0Min := hr0
      _ ≤ rowSumAbs (zeroBottomLeft N K_pop)ᵀ i := Finset.inf'_le _ (Finset.mem_univ i)
      _ ≤ rowSumAbs K_popᵀ i := rowSumAbs_zeroBottomLeft_le K_pop i
  have hrMin_ge : r0Min ≤ Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩ (rowSumAbs K_popᵀ) :=
    Finset.le_inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩ _ fun i _ ↦
      (Finset.inf'_le _ (Finset.mem_univ i)).trans (rowSumAbs_zeroBottomLeft_le K_pop i)
  have hP_pop_sto : P_pop ∈ Matrix.rowStochastic ℝ (Fin Ntilde) :=
    rowNorm_mem_rowStochastic K_popᵀ hK_pos
  have hpos_top : ∀ i : Fin N,
      0 < ∑ j : Fin N, P_pop (i.castLE hN_lt.le) (j.castLE hN_lt.le) :=
    pos_top_rowNorm_of_zeroBottomLeft_pos hN_lt K_pop hr0
  have hpop_err : Matrix.l1Norm (pprVec P_pop s α - pprVec P0_pop s α) ≤
      2 * α * eps0 / ((1 - α) * r0Min) := by
    have h1 := l1Norm_pprVec_sub_zeroTopRight_le hN_lt hP_pop_sto hpos_top hs_nn hs_sum hα0 hα1
    have htr := linfty_opNorm_topRight_rowNorm_le hN_lt K_pop hr0 rfl
    have hid : (2 * α / (1 - α)) * (eps0 / r0Min) = 2 * α * eps0 / ((1 - α) * r0Min) := by
      field_simp [h1α_ne, hr0.ne']
    exact (calc
      Matrix.l1Norm (pprVec P_pop s α - pprVec P0_pop s α)
          ≤ (2 * α / (1 - α)) * ‖topRightBlock hN_lt.le P_pop‖ := h1
      _ ≤ (2 * α / (1 - α)) * (eps0 / r0Min) :=
            mul_le_mul_of_nonneg_left htr (div_nonneg (by linarith) (by linarith))).trans_eq hid
  have hsamp_err : Matrix.l1Norm (pprVec P_hat s α - pprVec P_pop s α) ≤
      2 * α * ‖K_hatᵀ - K_popᵀ‖ / ((1 - α) * r0Min) := by
    have h1 := l1Norm_pprVec_sub_le (linfty_opNorm_rowNorm_le_one K_hatᵀ)
      (linfty_opNorm_rowNorm_le_one K_popᵀ) hα0 hα1 hs_nn hs_sum
    have h2 := linfty_opNorm_rowNorm_sub_le_of_pos_left hNtilde K_popᵀ K_hatᵀ hK_pos
    rw [norm_sub_rev (rowNorm K_popᵀ) (rowNorm K_hatᵀ), norm_sub_rev K_popᵀ K_hatᵀ] at h2
    have h2' : ‖P_hat - P_pop‖ ≤ (2 / r0Min) * ‖K_hatᵀ - K_popᵀ‖ :=
      h2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_two hr0 hrMin_ge) (norm_nonneg _))
    calc
      Matrix.l1Norm (pprVec P_hat s α - pprVec P_pop s α)
          ≤ (α / (1 - α)) * ‖P_hat - P_pop‖ := h1
      _ ≤ (α / (1 - α)) * ((2 / r0Min) * ‖K_hatᵀ - K_popᵀ‖) :=
            mul_le_mul_of_nonneg_left h2' (div_nonneg hα0 (by linarith))
      _ = 2 * α * ‖K_hatᵀ - K_popᵀ‖ / ((1 - α) * r0Min) := by
            field_simp [h1α_ne, hr0.ne']
  calc
    Matrix.l1Norm (pprVec P_hat s α - pprVec P0_pop s α)
        = Matrix.l1Norm ((pprVec P_hat s α - pprVec P_pop s α) +
            (pprVec P_pop s α - pprVec P0_pop s α)) := by
          congr 1
          abel
    _ ≤ Matrix.l1Norm (pprVec P_hat s α - pprVec P_pop s α) +
          Matrix.l1Norm (pprVec P_pop s α - pprVec P0_pop s α) :=
          Matrix.l1Norm_add_le _ _
    _ ≤ 2 * α * ‖K_hatᵀ - K_popᵀ‖ / ((1 - α) * r0Min) +
          2 * α * eps0 / ((1 - α) * r0Min) :=
          add_le_add hsamp_err hpop_err
    _ = 2 * α * (eps0 + ‖K_hatᵀ - K_popᵀ‖) / ((1 - α) * r0Min) := by ring

/-- **End-to-end PR/PPR perturbation theorem**: under the sample-size condition of
`edmd_concentration`, with probability at least `1 - 2 * ρ` the empirical PageRank/PPR vector
`π_m = pprVec (rowNorm K_{Ntilde, m}ᵀ) s α` satisfies
`‖π_m - π_pop^(0)‖₁ ≤ 2 * α * (ε₀ + ε_m) / ((1 - α) * r_min^(0))`. -/
theorem end_to_end_ppr_l1_error {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    (ψ : Fin Ntilde → M → ℂ) (hψ_meas : ∀ i, Measurable (ψ i))
    {D : ℝ} (hD : 0 < D) (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D)
    (hψF_bdd : ∀ i x, ‖ψ i (F x)‖ ≤ D)
    (hlin : LinearIndependent ℂ (dictLp μ ψ hψ_meas hψ_bdd))
    {s : Fin Ntilde → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {m : ℕ} (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ)
    (hm : (32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
        (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega)) ^ 2) *
        Real.log (2 * Ntilde / rho) ≤ m)
    (hr0 : 0 < Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N
        (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ)) :
    let hNtilde : 0 < Ntilde := by omega
    let ψL2 := dictLp μ ψ hψ_meas hψ_bdd
    let lamMin := popGramMinEig μ ψL2 hNtilde
    let G := popGramMatrix μ ψL2
    let K_pop := popEdmdMatrix μ ψL2 (koopmanOp F hF hC hmap)
    let P_pop := rowNorm K_popᵀ
    let P0_pop := zeroTopRightAndRenorm hN_lt.le P_pop
    let r0Min := Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N K_pop)ᵀ)
    let eps0 := ‖(zeroBottomLeft N K_pop)ᵀ - K_popᵀ‖
    let epsM := edmdConcConst Ntilde D lamMin (l2OpNorm G) *
      Real.sqrt (2 * Real.log (2 * Ntilde / rho) / m)
    1 - 2 * rho ≤
      P_prob.real {ω | Function.Injective (evalMatrix ψ (fun k ↦ X k ω)).mulVec ∧
        Matrix.l1Norm (pprVec (rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ) s α -
          pprVec P0_pop s α) ≤ 2 * α * (eps0 + epsM) / ((1 - α) * r0Min)} := by
  intro hNtilde ψL2 lamMin G K_pop P_pop P0_pop r0Min eps0 epsM
  refine (edmd_concentration μ F hF hC hmap hNtilde ψ hψ_meas hD hψ_bdd hψF_bdd
    hlin hrho0 hrho1 P_prob X hX_ind hX_meas hX_dist hm).trans (measureReal_mono ?_)
  rintro ω ⟨hinj, hconc⟩
  refine ⟨hinj, ?_⟩
  have hdet := pprVec_edmd_sub_zeroTopRight_l1Norm_le hN_lt
    (edmdMatrix ψ F (fun k ↦ X k ω)) K_pop hs_nn hs_sum hα0 hα1 hr0
  have hconc' : ‖(edmdMatrix ψ F (fun k ↦ X k ω))ᵀ - K_popᵀ‖ ≤ epsM := by
    rw [linftyOpNorm_eq_norm, Matrix.transpose_sub] at hconc
    exact hconc
  refine hdet.trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hconc') (by linarith))
    (mul_nonneg (by linarith) hr0.le)

end EndToEndPerturbation

/-! ### 4. Sample Complexity and Finite-Sample Multi-Step Leakage Corollaries -/

section SampleComplexityAndLeakage

open scoped Matrix.Norms.Operator

private lemma vecGap_pos_of_l1Norm_sub_lt_half {N Ntilde : ℕ} (hN_pos : 0 < N)
    (hN_lt : N < Ntilde) {π π0 : Fin Ntilde → ℝ}
    (hl1 : Matrix.l1Norm (π - π0) < vecGap hN_pos hN_lt π0 / 2) :
    0 < vecGap hN_pos hN_lt π := by
  let Δ := vecGap hN_pos hN_lt π0
  rw [vecGap_pos_iff]
  intro i j
  have hΔij : Δ ≤ π0 (i.castLE hN_lt.le) - π0 ⟨N + j.val, by omega⟩ :=
    (le_vecGap_iff hN_pos hN_lt π0 Δ).mp le_rfl i j
  have hcoord : ∀ k : Fin Ntilde, |π k - π0 k| ≤ Matrix.l1Norm (π - π0) := fun k ↦ by
    rw [Matrix.l1Norm_def]
    exact Finset.single_le_sum (f := fun m ↦ |(π - π0) m|)
      (fun m _ ↦ abs_nonneg _) (Finset.mem_univ k)
  have hi_abs := abs_le.mp (hcoord (i.castLE hN_lt.le))
  have hj_abs := abs_le.mp (hcoord ⟨N + j.val, by omega⟩)
  linarith

private lemma sample_complexity_general_aux {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (ψ : Fin Ntilde → M → ℂ) (hψ_meas : ∀ i, Measurable (ψ i))
    {D : ℝ} (hD : 0 < D) (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D)
    (hψF_bdd : ∀ i x, ‖ψ i (F x)‖ ≤ D)
    (hlin : LinearIndependent ℂ (dictLp μ ψ hψ_meas hψ_bdd))
    {s : Fin Ntilde → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {m : ℕ} (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ)
    (hr0 : 0 < Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N
        (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ))
    (hP12 : ‖topRightBlock hN_lt.le
        (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ)‖ <
      (1 - α) * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (rowSumAbs (zeroBottomLeft N
          (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ)) *
        vecGap hN_pos hN_lt
          (pprVec (zeroTopRightAndRenorm hN_lt.le
            (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
              (koopmanOp F hF hC hmap))ᵀ)) s α) /
        (4 * α * ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖))
    (hm : max
      ((32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
        (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega)) ^ 2) *
        Real.log (2 * Ntilde / rho))
      (32 * α ^ 2 * Real.log (2 * Ntilde / rho) *
        edmdConcConst Ntilde D
          (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega))
          (l2OpNorm (popGramMatrix μ (dictLp μ ψ hψ_meas hψ_bdd))) ^ 2 /
        ((1 - α) ^ 2 * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (rowSumAbs (zeroBottomLeft N
            (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ)) ^ 2 *
          (vecGap hN_pos hN_lt
            (pprVec (zeroTopRightAndRenorm hN_lt.le
              (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                (koopmanOp F hF hC hmap))ᵀ)) s α) -
            4 * α * ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖ *
              ‖topRightBlock hN_lt.le
                (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                  (koopmanOp F hF hC hmap))ᵀ)‖ /
              ((1 - α) * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (rowSumAbs (zeroBottomLeft N
                  (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                    (koopmanOp F hF hC hmap)))ᵀ)))) ^ 2)) ≤ (m : ℝ)) :
    1 - 2 * rho ≤
      P_prob.real {ω | Function.Injective (evalMatrix ψ (fun k ↦ X k ω)).mulVec ∧
        0 < vecGap hN_pos hN_lt
          (pprVec (rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ) s α)} := by
  have hm1 : (32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
      (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega)) ^ 2) *
      Real.log (2 * Ntilde / rho) ≤ m := le_of_max_le_left hm
  have hm2 := le_of_max_le_right hm
  refine (edmd_concentration_lt μ F hF hC hmap (by omega) ψ hψ_meas hD hψ_bdd hψF_bdd
    hlin hrho0 hrho1 P_prob X hX_ind hX_meas hX_dist hm1).trans (measureReal_mono ?_)
  rintro ω ⟨hinj, hconc_lt⟩
  refine ⟨hinj, ?_⟩
  let hNtilde : 0 < Ntilde := by omega
  let ψL2 := dictLp μ ψ hψ_meas hψ_bdd
  let lamMin := popGramMinEig μ ψL2 hNtilde
  let G := popGramMatrix μ ψL2
  let K_pop := popEdmdMatrix μ ψL2 (koopmanOp F hF hC hmap)
  let P_pop := rowNorm K_popᵀ
  let P0_pop := zeroTopRightAndRenorm hN_lt.le P_pop
  let P_hat := rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ
  let r0Min := Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩
    (rowSumAbs (zeroBottomLeft N K_pop)ᵀ)
  let rMax := ‖K_popᵀ‖
  let Δ0 := vecGap hN_pos hN_lt (pprVec P0_pop s α)
  let cEdmd := edmdConcConst Ntilde D lamMin (l2OpNorm G)
  let epsM := cEdmd * Real.sqrt (2 * Real.log (2 * Ntilde / rho) / m)
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hr0_le_rMax : r0Min ≤ rMax := by
    calc
      r0Min ≤ rowSumAbs (zeroBottomLeft N K_pop)ᵀ ⟨0, hNtilde⟩ :=
            Finset.inf'_le _ (Finset.mem_univ _)
      _ ≤ rowSumAbs K_popᵀ ⟨0, hNtilde⟩ := rowSumAbs_zeroBottomLeft_le K_pop _
      _ ≤ rMax := rowSumAbs_le_linfty_opNorm K_popᵀ _
  have hrMax_pos : 0 < rMax := hr0.trans_le hr0_le_rMax
  have hK_pos : ∀ i : Fin Ntilde, 0 < rowSumAbs K_popᵀ i := fun i ↦
    hr0.trans_le ((Finset.inf'_le _ (Finset.mem_univ i)).trans
      (rowSumAbs_zeroBottomLeft_le K_pop i))
  have hP_pop_sto : P_pop ∈ Matrix.rowStochastic ℝ (Fin Ntilde) :=
    rowNorm_mem_rowStochastic K_popᵀ hK_pos
  have hpos_top : ∀ i : Fin N,
      0 < ∑ j : Fin N, P_pop (i.castLE hN_lt.le) (j.castLE hN_lt.le) :=
    pos_top_rowNorm_of_zeroBottomLeft_pos hN_lt K_pop hr0
  have hpop_err : Matrix.l1Norm (pprVec P_pop s α - pprVec P0_pop s α) ≤
      (2 * α * rMax / ((1 - α) * r0Min)) * ‖topRightBlock hN_lt.le P_pop‖ := by
    have h1 := l1Norm_pprVec_sub_zeroTopRight_le hN_lt hP_pop_sto hpos_top hs_nn hs_sum hα0.le hα1
    have h1_le : 1 ≤ rMax / r0Min := (one_le_div hr0).mpr hr0_le_rMax
    calc
      Matrix.l1Norm (pprVec P_pop s α - pprVec P0_pop s α)
          ≤ (2 * α / (1 - α)) * ‖topRightBlock hN_lt.le P_pop‖ := h1
      _ = (2 * α * 1 / (1 - α)) * ‖topRightBlock hN_lt.le P_pop‖ := by ring
      _ ≤ (2 * α * (rMax / r0Min) / (1 - α)) * ‖topRightBlock hN_lt.le P_pop‖ := by
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1_le (by linarith)) (by linarith))
              (norm_nonneg _)
      _ = (2 * α * rMax / ((1 - α) * r0Min)) * ‖topRightBlock hN_lt.le P_pop‖ := by
            field_simp [h1α_ne, hr0.ne']
  have hsamp_err : Matrix.l1Norm (pprVec P_hat s α - pprVec P_pop s α) <
      (2 * α / ((1 - α) * r0Min)) * epsM := by
    have h1 := l1Norm_pprVec_sub_le (linfty_opNorm_rowNorm_le_one (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ)
      (linfty_opNorm_rowNorm_le_one K_popᵀ) hα0.le hα1 hs_nn hs_sum
    have h2 := linfty_opNorm_rowNorm_sub_le_of_pos_left hNtilde K_popᵀ
      (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ hK_pos
    rw [norm_sub_rev (rowNorm K_popᵀ) (rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ),
      norm_sub_rev K_popᵀ (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ] at h2
    have hconc_lt' : ‖(edmdMatrix ψ F (fun k ↦ X k ω))ᵀ - K_popᵀ‖ < epsM := by
      rw [linftyOpNorm_eq_norm, Matrix.transpose_sub] at hconc_lt
      exact hconc_lt
    have hrMin_ge : r0Min ≤ Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩ (rowSumAbs K_popᵀ) :=
      Finset.le_inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩ _ fun i _ ↦
        (Finset.inf'_le _ (Finset.mem_univ i)).trans (rowSumAbs_zeroBottomLeft_le K_pop i)
    have h2' : ‖P_hat - P_pop‖ ≤ (2 / r0Min) * ‖(edmdMatrix ψ F (fun k ↦ X k ω))ᵀ - K_popᵀ‖ :=
      h2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_two hr0 hrMin_ge) (norm_nonneg _))
    have hcoeff_pos : 0 < (α / (1 - α)) * (2 / r0Min) :=
      mul_pos (div_pos hα0 (by linarith)) (div_pos zero_lt_two hr0)
    calc
      Matrix.l1Norm (pprVec P_hat s α - pprVec P_pop s α)
          ≤ (α / (1 - α)) * ‖P_hat - P_pop‖ := h1
      _ ≤ (α / (1 - α)) * ((2 / r0Min) * ‖(edmdMatrix ψ F (fun k ↦ X k ω))ᵀ - K_popᵀ‖) :=
            mul_le_mul_of_nonneg_left h2' (div_nonneg hα0.le (by linarith))
      _ = ((α / (1 - α)) * (2 / r0Min)) * ‖(edmdMatrix ψ F (fun k ↦ X k ω))ᵀ - K_popᵀ‖ := by ring
      _ < ((α / (1 - α)) * (2 / r0Min)) * epsM := mul_lt_mul_of_pos_left hconc_lt' hcoeff_pos
      _ = (2 * α / ((1 - α) * r0Min)) * epsM := by field_simp [h1α_ne, hr0.ne']
  let Δeff : ℝ := Δ0 - 4 * α * rMax * ‖topRightBlock hN_lt.le P_pop‖ / ((1 - α) * r0Min)
  have hΔeff_pos : 0 < Δeff := by
    have hlt' : 4 * α * rMax * ‖topRightBlock hN_lt.le P_pop‖ / ((1 - α) * r0Min) < Δ0 := by
      rw [div_lt_iff₀ (mul_pos (by linarith) hr0)]
      have hP12' : ‖topRightBlock hN_lt.le P_pop‖ * (4 * α * rMax) <
          (1 - α) * r0Min * Δ0 :=
        (lt_div_iff₀ (mul_pos (by positivity) hrMax_pos)).mp hP12
      linarith
    exact sub_pos.mpr hlt'
  have hL_pos : 0 < Real.log (2 * Ntilde / rho) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hrho0]
    have : (1 : ℝ) ≤ Ntilde := Nat.one_le_cast.mpr hNtilde
    linarith
  have hepsM_le : epsM ≤ (1 - α) * r0Min * Δeff / (4 * α) := by
    have hcEdmd_pos : 0 < cEdmd := by
      have hlam : 0 < lamMin := popGramMinEig_pos μ ψL2 hNtilde hlin
      have hG_nn : 0 ≤ l2OpNorm G := by
        rw [l2OpNorm_def]
        exact norm_nonneg _
      exact edmdConcConst_pos hNtilde hD hlam hG_nn
    refine (sq_le_sq₀ (mul_nonneg hcEdmd_pos.le (Real.sqrt_nonneg _)) (by positivity)).mp ?_
    change (cEdmd * Real.sqrt (2 * Real.log (2 * Ntilde / rho) / m)) ^ 2 ≤ _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hm2' : 32 * α ^ 2 * Real.log (2 * Ntilde / rho) * cEdmd ^ 2 /
        ((1 - α) ^ 2 * r0Min ^ 2 * Δeff ^ 2) ≤ m := hm2
    calc
      cEdmd ^ 2 * (2 * Real.log (2 * Ntilde / rho) / m)
          ≤ cEdmd ^ 2 * (2 * Real.log (2 * Ntilde / rho) /
              (32 * α ^ 2 * Real.log (2 * Ntilde / rho) * cEdmd ^ 2 /
                ((1 - α) ^ 2 * r0Min ^ 2 * Δeff ^ 2))) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hm2') (sq_nonneg _)
      _ = ((1 - α) * r0Min * Δeff / (4 * α)) ^ 2 := by
            have hr0_ne : r0Min ≠ 0 := hr0.ne'
            field_simp [hcEdmd_pos.ne', hL_pos.ne', hα0.ne', h1α_ne, hr0_ne, hΔeff_pos.ne']
            ring
  have hl1_lt : Matrix.l1Norm (pprVec P_hat s α - pprVec P0_pop s α) < Δ0 / 2 := by
    have htri : Matrix.l1Norm (pprVec P_hat s α - pprVec P0_pop s α) ≤
        Matrix.l1Norm (pprVec P_hat s α - pprVec P_pop s α) +
          Matrix.l1Norm (pprVec P_pop s α - pprVec P0_pop s α) := by
      have hid : pprVec P_hat s α - pprVec P0_pop s α =
          (pprVec P_hat s α - pprVec P_pop s α) + (pprVec P_pop s α - pprVec P0_pop s α) := by
        abel
      rw [hid]
      exact Matrix.l1Norm_add_le _ _
    have hbound : (2 * α / ((1 - α) * r0Min)) * epsM +
        (2 * α * rMax / ((1 - α) * r0Min)) * ‖topRightBlock hN_lt.le P_pop‖ ≤ Δ0 / 2 := by
      have hr0_ne : r0Min ≠ 0 := hr0.ne'
      calc
        (2 * α / ((1 - α) * r0Min)) * epsM +
            (2 * α * rMax / ((1 - α) * r0Min)) * ‖topRightBlock hN_lt.le P_pop‖
            ≤ (2 * α / ((1 - α) * r0Min)) * ((1 - α) * r0Min * Δeff / (4 * α)) +
                (2 * α * rMax / ((1 - α) * r0Min)) * ‖topRightBlock hN_lt.le P_pop‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hepsM_le (by positivity)) le_rfl
        _ = Δ0 / 2 := by
              have hdiv : (2 * α / ((1 - α) * r0Min)) * ((1 - α) * r0Min * Δeff / (4 * α)) =
                  Δeff / 2 := by
                field_simp [hα0.ne', h1α_ne, hr0_ne]
                ring
              rw [hdiv]
              change (Δ0 - 4 * α * rMax * ‖topRightBlock hN_lt.le P_pop‖ / ((1 - α) * r0Min)) / 2 +
                  2 * α * rMax / ((1 - α) * r0Min) * ‖topRightBlock hN_lt.le P_pop‖ = Δ0 / 2
              field_simp [h1α_ne, hr0_ne]
              ring
    linarith
  exact vecGap_pos_of_l1Norm_sub_lt_half hN_pos hN_lt hl1_lt

/-- **Sample complexity for multi-seed PPR detection with `α = 1 / 2`**: if
`‖P_pop^{12}‖_∞ < r_min^(0) * Δ_{PPR}^(0) / (4 * r_max)` (which in particular implies
`0 < Δ_{PPR}^(0)`), then with probability at least `1 - 2 * ρ` the empirical EDMD design matrix has
full column rank and `0 < Δ_{PPR}` whenever `m` satisfies the explicit sample-complexity
threshold. -/
theorem ppr_sample_complexity {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (ψ : Fin Ntilde → M → ℂ) (hψ_meas : ∀ i, Measurable (ψ i))
    {D : ℝ} (hD : 0 < D) (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D)
    (hψF_bdd : ∀ i x, ‖ψ i (F x)‖ ≤ D)
    (hlin : LinearIndependent ℂ (dictLp μ ψ hψ_meas hψ_bdd))
    (S : Finset (Fin N)) (hS : S.Nonempty)
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {m : ℕ} (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ)
    (hr0 : 0 < Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N
        (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ))
    (hP12 : ‖topRightBlock hN_lt.le
        (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ)‖ <
      (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (rowSumAbs (zeroBottomLeft N
          (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ)) *
        pprGap N Ntilde hN_pos hN_lt
          (zeroTopRightAndRenorm hN_lt.le
            (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ))
          (liftSeed hN_lt.le S) (1 / 2) /
        (4 * ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖))
    (hm : max
      ((32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
        (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega)) ^ 2) *
        Real.log (2 * Ntilde / rho))
      (32 * Real.log (2 * Ntilde / rho) *
        edmdConcConst Ntilde D
          (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega))
          (l2OpNorm (popGramMatrix μ (dictLp μ ψ hψ_meas hψ_bdd))) ^ 2 /
        ((Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (rowSumAbs (zeroBottomLeft N
            (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ)) ^ 2 *
          (pprGap N Ntilde hN_pos hN_lt
            (zeroTopRightAndRenorm hN_lt.le
              (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                (koopmanOp F hF hC hmap))ᵀ))
            (liftSeed hN_lt.le S) (1 / 2) -
            4 * ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖ *
              ‖topRightBlock hN_lt.le
                (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                  (koopmanOp F hF hC hmap))ᵀ)‖ /
              (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (rowSumAbs (zeroBottomLeft N
                  (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                    (koopmanOp F hF hC hmap)))ᵀ))) ^ 2)) ≤ (m : ℝ)) :
    1 - 2 * rho ≤
      P_prob.real {ω | Function.Injective (evalMatrix ψ (fun k ↦ X k ω)).mulVec ∧
        0 < pprGap N Ntilde hN_pos hN_lt
          (rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ) (liftSeed hN_lt.le S) (1 / 2)} := by
  have hs_nn : ∀ i : Fin Ntilde, 0 ≤ seedPrefVec (liftSeed hN_lt.le S) i := fun i ↦ by
    rw [seedPrefVec_apply]
    split_ifs <;> positivity
  have hs_sum : ∑ i : Fin Ntilde, seedPrefVec (liftSeed hN_lt.le S) i = 1 := by
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hcard_map : ((liftSeed hN_lt.le S).card : ℝ) = S.card := by
      rw [card_liftSeed hN_lt.le S]
    simp only [seedPrefVec_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, hcard_map]
    exact mul_inv_cancel₀ hcard_pos.ne'
  rw [pprGap_def, multiSeedPprVec_def] at hP12 hm
  have hP12' : ‖topRightBlock hN_lt.le
      (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ)‖ <
      (1 - (1 / 2 : ℝ)) * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (rowSumAbs (zeroBottomLeft N
          (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ)) *
        vecGap hN_pos hN_lt
          (pprVec (zeroTopRightAndRenorm hN_lt.le
            (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ))
            (seedPrefVec (liftSeed hN_lt.le S)) (1 / 2)) /
        (4 * (1 / 2 : ℝ) *
          ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖) := by
    refine hP12.trans_eq ?_
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf]
    have hmul : ∀ (a b c : ℝ),
        a * b / (4 * c) = (1 / 2 : ℝ) * a * b / (4 * (1 / 2 : ℝ) * c) := fun a b c ↦ by
      rw [show (1 / 2 : ℝ) * a * b = (1 / 2 : ℝ) * (a * b) by ring,
        show 4 * (1 / 2 : ℝ) * c = (1 / 2 : ℝ) * (4 * c) by ring,
        mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact hmul _ _ _
  have hm' : max
      ((32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
        (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega)) ^ 2) *
        Real.log (2 * Ntilde / rho))
      (32 * (1 / 2 : ℝ) ^ 2 * Real.log (2 * Ntilde / rho) *
        edmdConcConst Ntilde D
          (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega))
          (l2OpNorm (popGramMatrix μ (dictLp μ ψ hψ_meas hψ_bdd))) ^ 2 /
        ((1 - (1 / 2 : ℝ)) ^ 2 * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (rowSumAbs (zeroBottomLeft N
            (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ)) ^ 2 *
          (vecGap hN_pos hN_lt
            (pprVec (zeroTopRightAndRenorm hN_lt.le
              (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                (koopmanOp F hF hC hmap))ᵀ)) (seedPrefVec (liftSeed hN_lt.le S)) (1 / 2)) -
            4 * (1 / 2 : ℝ) *
              ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖ *
              ‖topRightBlock hN_lt.le
                (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                  (koopmanOp F hF hC hmap))ᵀ)‖ /
              ((1 - (1 / 2 : ℝ)) * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (rowSumAbs (zeroBottomLeft N
                  (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                    (koopmanOp F hF hC hmap)))ᵀ)))) ^ 2)) ≤ (m : ℝ) := by
    refine le_of_eq_of_le ?_ hm
    congr 1
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf]
    have h4' : ∀ (a b c d : ℝ),
        32 * (1 / 2 : ℝ) ^ 2 * a * b / ((1 / 2 : ℝ) ^ 2 * c * d) = 32 * a * b / (c * d) :=
      fun a b c d ↦ by
        rw [show 32 * (1 / 2 : ℝ) ^ 2 * a * b = (1 / 2 : ℝ) ^ 2 * (32 * a * b) by ring,
          show (1 / 2 : ℝ) ^ 2 * c * d = (1 / 2 : ℝ) ^ 2 * (c * d) by ring,
          mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ^ 2 ≠ 0)]
    have h4 : ∀ (x y z : ℝ),
        4 * (1 / 2 : ℝ) * x * y / ((1 / 2 : ℝ) * z) = 4 * x * y / z := fun x y z ↦ by
      rw [show 4 * (1 / 2 : ℝ) * x * y = (1 / 2 : ℝ) * (4 * x * y) by ring,
        mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [h4]
    exact h4' _ _ _ _
  exact sample_complexity_general_aux μ F hF hC hmap hN_pos hN_lt ψ hψ_meas hD hψ_bdd hψF_bdd
    hlin hs_nn hs_sum (by norm_num) (by norm_num) hrho0 hrho1 P_prob X hX_ind hX_meas hX_dist
    hr0 hP12' hm'

/-- **Sample complexity for standard PR detection**: for general `α ∈ (0, 1)`, if
`‖P_pop^{12}‖_∞ < (1 - α) * r_min^(0) * Δ_{PR}^(0) / (4 * α * r_max)` (which in particular implies
`0 < Δ_{PR}^(0)`), then with probability at least `1 - 2 * ρ` the empirical EDMD design matrix has
full column rank and `0 < Δ_{PR}` whenever `m` satisfies the explicit sample-complexity
threshold. -/
theorem pr_sample_complexity {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (ψ : Fin Ntilde → M → ℂ) (hψ_meas : ∀ i, Measurable (ψ i))
    {D : ℝ} (hD : 0 < D) (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D)
    (hψF_bdd : ∀ i x, ‖ψ i (F x)‖ ≤ D)
    (hlin : LinearIndependent ℂ (dictLp μ ψ hψ_meas hψ_bdd))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {m : ℕ} (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ)
    (hr0 : 0 < Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N
        (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ))
    (hP12 : ‖topRightBlock hN_lt.le
        (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ)‖ <
      (1 - α) * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (rowSumAbs (zeroBottomLeft N
          (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ)) *
        prGap N Ntilde hN_pos hN_lt
          (zeroTopRightAndRenorm hN_lt.le
            (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ)) α /
        (4 * α * ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖))
    (hm : max
      ((32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
        (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega)) ^ 2) *
        Real.log (2 * Ntilde / rho))
      (32 * α ^ 2 * Real.log (2 * Ntilde / rho) *
        edmdConcConst Ntilde D
          (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega))
          (l2OpNorm (popGramMatrix μ (dictLp μ ψ hψ_meas hψ_bdd))) ^ 2 /
        ((1 - α) ^ 2 * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (rowSumAbs (zeroBottomLeft N
            (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ)) ^ 2 *
          (prGap N Ntilde hN_pos hN_lt
            (zeroTopRightAndRenorm hN_lt.le
              (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                (koopmanOp F hF hC hmap))ᵀ)) α -
            4 * α * ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖ *
              ‖topRightBlock hN_lt.le
                (rowNorm (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                  (koopmanOp F hF hC hmap))ᵀ)‖ /
              ((1 - α) * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (rowSumAbs (zeroBottomLeft N
                  (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd)
                    (koopmanOp F hF hC hmap)))ᵀ)))) ^ 2)) ≤ (m : ℝ)) :
    1 - 2 * rho ≤
      P_prob.real {ω | Function.Injective (evalMatrix ψ (fun k ↦ X k ω)).mulVec ∧
        0 < prGap N Ntilde hN_pos hN_lt
          (rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ) α} := by
  have hNtilde_pos_r : (0 : ℝ) < Ntilde := Nat.cast_pos.mpr (by omega)
  have hs_nn : ∀ i : Fin Ntilde, 0 ≤ prPrefVec Ntilde i := fun _ ↦
    inv_nonneg.mpr hNtilde_pos_r.le
  have hs_sum : ∑ i : Fin Ntilde, prPrefVec Ntilde i = 1 := by
    simp [prPrefVec_apply, hNtilde_pos_r.ne']
  exact sample_complexity_general_aux μ F hF hC hmap hN_pos hN_lt ψ hψ_meas hD hψ_bdd hψF_bdd
    hlin hs_nn hs_sum hα0 hα1 hrho0 hrho1 P_prob X hX_ind hX_meas hX_dist hr0 hP12 hm

/-- **Finite-sample multi-step leakage bound**: for any preference vector `s` supported on `S_N`,
`0 ≤ α < 1` with `α < ‖K_popᵀ‖_∞`, and `γ = α / ‖K_popᵀ‖_∞`, with probability at least `1 - 2 * ρ`
the empirical design matrix has full column rank and the population `γ`-discounted multi-step
leakage `discountedLeakage K_pop S_N s γ` is bounded in terms of the empirical PPR mass
`∑ j ∈ S_N, π_{s, m}(j)` and `ε_m`. -/
theorem finite_sample_discountedLeakage_le {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    {Ntilde : ℕ} (hNtilde : 0 < Ntilde) (ψ : Fin Ntilde → M → ℂ)
    (hψ_meas : ∀ i, Measurable (ψ i)) {D : ℝ} (hD : 0 < D)
    (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D) (hψF_bdd : ∀ i x, ‖ψ i (F x)‖ ≤ D)
    (hlin : LinearIndependent ℂ (dictLp μ ψ hψ_meas hψ_bdd))
    (S_N : Finset (Fin Ntilde)) (s : Fin Ntilde → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1) (hs_supp : ∀ i ∉ S_N, s i = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {m : ℕ} (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ)
    (hm : (32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
        (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) hNtilde) ^ 2) *
        Real.log (2 * Ntilde / rho) ≤ m)
    (hrMin : 0 < Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩
      (rowSumAbs (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ))
    (hαr : α < ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖) :
    let ψL2 := dictLp μ ψ hψ_meas hψ_bdd
    let lamMin := popGramMinEig μ ψL2 hNtilde
    let G := popGramMatrix μ ψL2
    let K_pop := popEdmdMatrix μ ψL2 (koopmanOp F hF hC hmap)
    let rMin := Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩ (rowSumAbs K_popᵀ)
    let γ := α / ‖K_popᵀ‖
    let epsM := edmdConcConst Ntilde D lamMin (l2OpNorm G) *
      Real.sqrt (2 * Real.log (2 * Ntilde / rho) / m)
    1 - 2 * rho ≤
      P_prob.real {ω | Function.Injective (evalMatrix ψ (fun k ↦ X k ω)).mulVec ∧
        discountedLeakage K_pop S_N s γ ≤
          ((1 - γ) / (1 - α)) *
            (1 - ∑ j ∈ S_N, pprVec (rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ) s α j +
              2 * α * epsM / ((1 - α) * rMin))} := by
  intro ψL2 lamMin G K_pop rMin γ epsM
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hK_pos : ∀ i : Fin Ntilde, 0 < rowSumAbs K_popᵀ i := fun i ↦
    hrMin.trans_le (Finset.inf'_le _ (Finset.mem_univ i))
  have hleak : discountedLeakage K_pop S_N s γ ≤
      ((1 - γ) / (1 - α)) * (1 - ∑ j ∈ S_N, pprVec (rowNorm K_popᵀ) s α j) :=
    discountedLeakage_le K_pop hK_pos S_N s hs_nn hs_sum hs_supp hα0 hα1 hαr
  have hr_pos : 0 < ‖K_popᵀ‖ := hα0.trans_lt hαr
  have hγ_lt : γ < 1 := (div_lt_one hr_pos).mpr hαr
  have hpref_nn : 0 ≤ (1 - γ) / (1 - α) := div_nonneg (by linarith) (by linarith)
  refine (edmd_concentration μ F hF hC hmap hNtilde ψ hψ_meas hD hψ_bdd hψF_bdd
    hlin hrho0 hrho1 P_prob X hX_ind hX_meas hX_dist hm).trans (measureReal_mono ?_)
  rintro ω ⟨hinj, hconc⟩
  refine ⟨hinj, ?_⟩
  let P_hat := rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ
  let P_pop := rowNorm K_popᵀ
  have h1 := l1Norm_pprVec_sub_le (linfty_opNorm_rowNorm_le_one (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ)
    (linfty_opNorm_rowNorm_le_one K_popᵀ) hα0 hα1 hs_nn hs_sum
  have h2 := linfty_opNorm_rowNorm_sub_le_of_pos_left hNtilde K_popᵀ
    (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ hK_pos
  rw [norm_sub_rev (rowNorm K_popᵀ) (rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ),
    norm_sub_rev K_popᵀ (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ] at h2
  have hconc' : ‖(edmdMatrix ψ F (fun k ↦ X k ω))ᵀ - K_popᵀ‖ ≤ epsM := by
    rw [linftyOpNorm_eq_norm, Matrix.transpose_sub] at hconc
    exact hconc
  have hl1 : Matrix.l1Norm (pprVec P_hat s α - pprVec P_pop s α) ≤
      2 * α * epsM / ((1 - α) * rMin) := by
    calc
      Matrix.l1Norm (pprVec P_hat s α - pprVec P_pop s α)
          ≤ (α / (1 - α)) * ‖P_hat - P_pop‖ := h1
      _ ≤ (α / (1 - α)) * ((2 / rMin) * ‖(edmdMatrix ψ F (fun k ↦ X k ω))ᵀ - K_popᵀ‖) :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg hα0 (by linarith))
      _ ≤ (α / (1 - α)) * ((2 / rMin) * epsM) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hconc' (div_nonneg zero_le_two hrMin.le))
              (div_nonneg hα0 (by linarith))
      _ = 2 * α * epsM / ((1 - α) * rMin) := by field_simp [h1α_ne, hrMin.ne']
  have hsum_diff : (∑ j ∈ S_N, pprVec P_hat s α j) - (∑ j ∈ S_N, pprVec P_pop s α j) ≤
      2 * α * epsM / ((1 - α) * rMin) := by
    calc
      (∑ j ∈ S_N, pprVec P_hat s α j) - (∑ j ∈ S_N, pprVec P_pop s α j)
          = ∑ j ∈ S_N, (pprVec P_hat s α j - pprVec P_pop s α j) := by
            rw [Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ S_N, |pprVec P_hat s α j - pprVec P_pop s α j| :=
            Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ j : Fin Ntilde, |(pprVec P_hat s α - pprVec P_pop s α) j| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_N)
              fun _ _ _ ↦ abs_nonneg _
      _ = Matrix.l1Norm (pprVec P_hat s α - pprVec P_pop s α) := (Matrix.l1Norm_def _).symm
      _ ≤ 2 * α * epsM / ((1 - α) * rMin) := hl1
  have hinner : 1 - ∑ j ∈ S_N, pprVec P_pop s α j ≤
      1 - ∑ j ∈ S_N, pprVec P_hat s α j + 2 * α * epsM / ((1 - α) * rMin) := by
    linarith
  exact hleak.trans (mul_le_mul_of_nonneg_left hinner hpref_nn)

/-- **Finite-sample multi-step leakage bound** using the block-triangular minimum row sum
`r_min^(0)`. -/
theorem finite_sample_discountedLeakage_le_of_zeroBottomLeft {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    {N Ntilde : ℕ} (hN_lt : N < Ntilde) (ψ : Fin Ntilde → M → ℂ)
    (hψ_meas : ∀ i, Measurable (ψ i)) {D : ℝ} (hD : 0 < D)
    (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D) (hψF_bdd : ∀ i x, ‖ψ i (F x)‖ ≤ D)
    (hlin : LinearIndependent ℂ (dictLp μ ψ hψ_meas hψ_bdd))
    (S_N : Finset (Fin Ntilde)) (s : Fin Ntilde → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1) (hs_supp : ∀ i ∉ S_N, s i = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {m : ℕ} (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ)
    (hm : (32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
        (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) (by omega)) ^ 2) *
        Real.log (2 * Ntilde / rho) ≤ m)
    (hr0 : 0 < Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N
        (popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap)))ᵀ))
    (hαr : α < ‖(popEdmdMatrix μ (dictLp μ ψ hψ_meas hψ_bdd) (koopmanOp F hF hC hmap))ᵀ‖) :
    let hNtilde : 0 < Ntilde := by omega
    let ψL2 := dictLp μ ψ hψ_meas hψ_bdd
    let lamMin := popGramMinEig μ ψL2 hNtilde
    let G := popGramMatrix μ ψL2
    let K_pop := popEdmdMatrix μ ψL2 (koopmanOp F hF hC hmap)
    let r0Min := Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩
      (rowSumAbs (zeroBottomLeft N K_pop)ᵀ)
    let γ := α / ‖K_popᵀ‖
    let epsM := edmdConcConst Ntilde D lamMin (l2OpNorm G) *
      Real.sqrt (2 * Real.log (2 * Ntilde / rho) / m)
    1 - 2 * rho ≤
      P_prob.real {ω | Function.Injective (evalMatrix ψ (fun k ↦ X k ω)).mulVec ∧
        discountedLeakage K_pop S_N s γ ≤
          ((1 - γ) / (1 - α)) *
            (1 - ∑ j ∈ S_N, pprVec (rowNorm (edmdMatrix ψ F (fun k ↦ X k ω))ᵀ) s α j +
              2 * α * epsM / ((1 - α) * r0Min))} := by
  intro hNtilde ψL2 lamMin G K_pop r0Min γ epsM
  let rMin := Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩ (rowSumAbs K_popᵀ)
  have hrMin_ge : r0Min ≤ rMin :=
    Finset.le_inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩ _ fun i _ ↦
      (Finset.inf'_le _ (Finset.mem_univ i)).trans (rowSumAbs_zeroBottomLeft_le K_pop i)
  have hrMin_pos : 0 < rMin := hr0.trans_le hrMin_ge
  have hr_pos : 0 < ‖K_popᵀ‖ := hα0.trans_lt hαr
  have hγ_lt : γ < 1 := (div_lt_one hr_pos).mpr hαr
  have hpref_nn : 0 ≤ (1 - γ) / (1 - α) := div_nonneg (by linarith) (by linarith)
  have hepsM_nn : 0 ≤ epsM := by
    have hlam : 0 < lamMin := popGramMinEig_pos μ ψL2 hNtilde hlin
    have hG_nn : 0 ≤ l2OpNorm G := by
      rw [l2OpNorm_def]
      exact norm_nonneg _
    exact mul_nonneg (edmdConcConst_nonneg hlam hG_nn) (Real.sqrt_nonneg _)
  refine (finite_sample_discountedLeakage_le μ F hF hC hmap hNtilde ψ hψ_meas hD hψ_bdd hψF_bdd
    hlin S_N s hs_nn hs_sum hs_supp hα0 hα1 hrho0 hrho1 P_prob X hX_ind hX_meas hX_dist hm
    hrMin_pos hαr).trans (measureReal_mono ?_)
  rintro ω ⟨hinj, hleak⟩
  refine ⟨hinj, hleak.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hpref_nn)⟩
  exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) hepsM_nn)
    (mul_pos (by linarith) hr0) (mul_le_mul_of_nonneg_left hrMin_ge (by linarith))

end SampleComplexityAndLeakage

end Papers.arxiv_2605_24666
