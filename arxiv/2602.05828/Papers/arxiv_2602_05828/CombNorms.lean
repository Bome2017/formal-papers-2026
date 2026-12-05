module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Ziao Tang, Guocheng Zhen,
   Yinan Li, Ge Bai, Xin Wang, "Simulation of Adjoints and Petz Recovery Maps for Unknown
   Quantum Channels", arXiv:2602.05828v1, https://arxiv.org/abs/2602.05828v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05828.CombDefs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Monoid

/-!
# Base Norm Equals Diamond Norm for `n`-Slot Virtual Combs (`arXiv:2602.05828`, Lemma 2 & App. A)

This module formalizes **Lemma 2** (restated in Appendix A as **Lemma 5**,
`lemma:basenorm=diamondnorm`, `main.tex:322-324, 541-583`):
for every `n`-slot virtual comb `C̃`, its base norm `‖C̃‖_blacklozenge` with respect to the set
`Comb_n` of `n`-slot quantum combs equals its comb diamond norm `‖C̃‖_Diamond` (the maximum
trace norm over all `n`-slot quantum testers `Ξ^{(n)}`).

The proof establishes SDP strong duality directly via `geometric_hahn_banach_open` (under
standard Lean axioms), proves attainment of the diamond-norm maximum by a compact primal SDP
formulation, and bridges the `n = 1` specialization to `IsQuantumComb1` and `baseNorm1`.

## Main definitions

* `Papers.«arxiv-2602.05828».oneSlotSys`: canonical 4-register system family `(A', A, B, B')`
  for `n = 1`.
* `Papers.«arxiv-2602.05828».oneSlotEquiv`: equivalence `((α × α) × (β × β)) ≃ CombIdx`.

## Main results

* `Papers.«arxiv-2602.05828».combBaseNorm_eq_combDiamondNorm`: **Lemma 2**
  (`lemma:basenorm=diamondnorm`, `main.tex:322-324, 541-583`), proving
  `combBaseNorm Sys C = combDiamondNorm Sys C` for every `n`-slot virtual comb `C`.
* `Papers.«arxiv-2602.05828».combDiamondNorm_attained`: attainment of the diamond-norm maximum
  by an `n`-slot quantum tester.
* `Papers.«arxiv-2602.05828».isQuantumComb1_iff_isQuantumComb`,
  `Papers.«arxiv-2602.05828».baseNorm1_eq_combBaseNorm`: exact agreement between the 1-slot
  `IsQuantumComb1`/`baseNorm1` and the `n = 1` instance of `IsQuantumComb`/`combBaseNorm`.
-/

public section

namespace Papers.arxiv_2602_05828

open scoped Matrix Kronecker MatrixOrder ComplexOrder

section Lemma1

open scoped Matrix.Norms.Elementwise

private lemma isOpen_posDef_selfAdjoint {ι : Type*} [Finite ι] :
    IsOpen {A : selfAdjoint (Matrix ι ι ℂ) | A.val.PosDef} := by
  classical
  have := Fintype.ofFinite ι
  change @IsOpen _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
  rw [Metric.isOpen_iff]
  intro A hA
  by_cases hne : Nonempty ι
  · let hH := hA.isHermitian
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
    let lmin : ℝ := hH.eigenvalues i₀
    have hlpos : 0 < lmin := hA.eigenvalues_pos i₀
    let ε : ℝ := lmin / (2 * (Fintype.card ι : ℝ))
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, fun B hB ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hB
    have hB_herm : B.val.IsHermitian := by
      have := B.prop; rwa [selfAdjoint.mem_iff] at this
    change B.val.PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hB_herm, fun v hv ↦ ?_⟩
    have hB_eq :
        star v ⬝ᵥ B.val *ᵥ v = star v ⬝ᵥ A.val *ᵥ v + star v ⬝ᵥ (B.val - A.val) *ᵥ v := by
      rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    have hre_A : lmin * (∑ i : ι, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ A.val *ᵥ v).re := by
      let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
      let w : ι → ℂ := Uᴴ *ᵥ v
      have hspec' : A.val = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
          using hH.spectral_theorem
      have hquad :
          star v ⬝ᵥ A.val *ᵥ v = ∑ i : ι, ((hH.eigenvalues i : ℝ) : ℂ) * (star (w i) * w i) := by
        refine (congrArg (fun M ↦ star v ⬝ᵥ M *ᵥ v) hspec').trans ?_
        have h1 : (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) *ᵥ v =
            U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) := by
          simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have hsw : star v ᵥ* U = star w := by
          simp [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        rw [h1, Matrix.dotProduct_mulVec, hsw]
        change star w ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) = _
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change star (w i) * (((hH.eigenvalues i : ℝ) : ℂ) * w i) = _
        ring
      have hnorm : ∑ i : ι, ‖w i‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
        have h1 : star w ⬝ᵥ w = star v ⬝ᵥ v := by
          have hUU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
          calc
            star w ⬝ᵥ w = (star v ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ v) := by
              simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
            _ = star v ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ v)) := (Matrix.dotProduct_mulVec (star v) U (Uᴴ *ᵥ v)).symm
            _ = star v ⬝ᵥ ((U * Uᴴ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
            _ = star v ⬝ᵥ v := by rw [hUU', Matrix.one_mulVec]
        have hre := congrArg Complex.re h1
        have hrew : ∀ u : ι → ℂ, (star u ⬝ᵥ u).re = ∑ i : ι, ‖u i‖ ^ 2 := fun u ↦ by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        rwa [hrew w, hrew v] at hre
      rw [hquad, Complex.re_sum, ← hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hterm : (((hH.eigenvalues i : ℝ) : ℂ) * (star (w i) * w i)).re =
          hH.eigenvalues i * ‖w i‖ ^ 2 := by
        rw [mul_comm (star (w i)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)
    have hdiff_bound : |(star v ⬝ᵥ (B.val - A.val) *ᵥ v).re| ≤
        ε * (Fintype.card ι : ℝ) * (∑ i : ι, ‖v i‖ ^ 2) := by
      have hentry : ∀ i j : ι, ‖(B.val - A.val) i j‖ ≤ ε := fun i j ↦ by
        have h1 : ‖(B.val - A.val) i j‖ ≤ ‖B - A‖ := by
          have hle1 : ‖(B.val - A.val) i j‖ ≤ ‖(B.val - A.val) i‖ := norm_le_pi_norm _ j
          have hle2 : ‖(B.val - A.val) i‖ ≤ ‖B.val - A.val‖ := norm_le_pi_norm _ i
          exact hle1.trans hle2
        exact h1.trans hB.le
      have habs : |(star v ⬝ᵥ (B.val - A.val) *ᵥ v).re| ≤ ‖star v ⬝ᵥ (B.val - A.val) *ᵥ v‖ :=
        Complex.abs_re_le_norm _
      refine habs.trans ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      calc
        ‖∑ i : ι, star (v i) * ∑ j : ι, (B.val - A.val) i j * v j‖
            ≤ ∑ i : ι, ‖star (v i) * ∑ j : ι, (B.val - A.val) i j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ i : ι, ‖v i‖ * ∑ j : ι, ε * ‖v j‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_mul, norm_star]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hentry i j) (norm_nonneg _)
        _ = ε * (∑ i : ι, ‖v i‖) ^ 2 := by
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ε * ((Fintype.card ι : ℝ) * ∑ i : ι, ‖v i‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hε.le
              have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (‖v i‖ - ‖v j‖) ^ 2 :=
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have hexp : (∑ i : ι, ∑ j : ι, (‖v i‖ - ‖v j‖) ^ 2) =
                  2 * ((Fintype.card ι : ℝ) * ∑ i : ι, ‖v i‖ ^ 2) -
                    2 * (∑ i : ι, ‖v i‖) ^ 2 := by
                have h1 : ∀ i j : ι,
                    (‖v i‖ - ‖v j‖) ^ 2 = ‖v i‖ ^ 2 + ‖v j‖ ^ 2 - 2 * (‖v i‖ * ‖v j‖) :=
                  fun _ _ ↦ by ring
                simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
                rw [sq]; ring
              linarith
        _ = ε * (Fintype.card ι : ℝ) * ∑ i : ι, ‖v i‖ ^ 2 := by ring
    have hv_pos : 0 < ∑ i : ι, ‖v i‖ ^ 2 := by
      have hex : ∃ i : ι, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      rcases hex with ⟨i, hi⟩
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i,
        sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have hre_pos : 0 < (star v ⬝ᵥ B.val *ᵥ v).re := by
      rw [hB_eq, Complex.add_re]
      have hlow := (abs_le.mp hdiff_bound).1
      have hε_eq : ε * (Fintype.card ι : ℝ) = lmin / 2 := by
        simp only [ε]; field_simp [hcard.ne']
      rw [hε_eq] at hlow
      nlinarith
    have him0 : (star v ⬝ᵥ B.val *ᵥ v).im = 0 := by
      have hst : star (star v ⬝ᵥ B.val *ᵥ v) = star v ⬝ᵥ B.val *ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum,
          star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hji : star (B.val j i) = B.val i j := by
          have := congrFun (congrFun hB_herm.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hji]; ring
      have him := congrArg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    exact lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨hre_pos.le, him0.symm⟩) fun h0 ↦
      hre_pos.ne' (by simpa using congrArg Complex.re h0.symm)
  · refine ⟨1, zero_lt_one, fun B _ ↦ ?_⟩
    have hB_herm : B.val.IsHermitian := by
      have := B.prop; rwa [selfAdjoint.mem_iff] at this
    change B.val.PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hB_herm, fun v hv ↦ ?_⟩
    have : IsEmpty ι := not_nonempty_iff.mp hne
    exact absurd (funext fun i ↦ isEmptyElim i) hv

variable {n : ℕ} (Sys : Fin (2 * n + 2) → Type*)

/-- **Lemma 2** (`lemma:basenorm=diamondnorm`, `main.tex:322-324, 541-583`):
for every `n`-slot virtual comb `C̃`, its base norm equals its comb diamond norm:
`‖C̃‖_blacklozenge = ‖C̃‖_Diamond`. -/
theorem combBaseNorm_eq_combDiamondNorm [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] {C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ}
    (hC : IsVirtualComb Sys C) :
    combBaseNorm Sys C = combDiamondNorm Sys C := by
  have ⟨hcomb, htrC⟩ := (isVirtualComb_iff Sys C).mp hC
  have heven_pos : (0 : ℝ) < evenDim Sys := Nat.cast_pos.mpr (evenDim_pos Sys)
  have hodd_pos : (0 : ℝ) < oddDim Sys := Nat.cast_pos.mpr (oddDim_pos Sys)
  have hD_pos : (0 : ℝ) < Fintype.card (CombIdx Sys) := Nat.cast_pos.mpr Fintype.card_pos
  have hD_eq : (evenDim Sys : ℝ) * (oddDim Sys : ℝ) = Fintype.card (CombIdx Sys) := by
    exact_mod_cast evenDim_mul_oddDim Sys
  let baseSet : Set ℝ := { r : ℝ | ∃ (α₁ α₂ : ℝ) (C₁ C₂ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ),
    0 ≤ α₁ ∧ 0 ≤ α₂ ∧ IsQuantumComb Sys C₁ ∧ IsQuantumComb Sys C₂ ∧
      C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂ ∧ r = α₁ + α₂ }
  let sdpSet : Set ℝ := { p : ℝ | ∃ S : Matrix (CombIdx Sys) (CombIdx Sys) ℂ,
    InCombSubspace Sys S ∧ (S - C).PosSemidef ∧ (S + C).PosSemidef ∧
      p = S.trace.re / (evenDim Sys : ℝ) }
  have hbase_eq_sdp : baseSet = sdpSet := by
    ext r
    constructor
    · rintro ⟨α₁, α₂, C₁, C₂, hα₁, hα₂, hC₁, hC₂, hEq, rfl⟩
      let S : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := (α₁ : ℂ) • C₁ + (α₂ : ℂ) • C₂
      refine ⟨S, ⟨?_, fun k ↦ ?_⟩, ?_, ?_, ?_⟩
      · have h1 : ((α₁ : ℂ) • C₁).IsHermitian := by
          simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hC₁.causal.1.eq]
        have h2 : ((α₂ : ℂ) • C₂).IsHermitian := by
          simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hC₂.causal.1.eq]
        exact h1.add h2
      · simp only [S]
        rw [replaceFrom_add, replaceFrom_smul, replaceFrom_smul, replaceFrom_add,
          replaceFrom_smul, replaceFrom_smul, hC₁.causal.2 k, hC₂.causal.2 k]
      · have hSC : S - C = ((2 * α₂ : ℝ) : ℂ) • C₂ := by
          rw [hEq]; ext x y; simp [S]; ring
        rw [hSC]
        have hnn : (0 : ℂ) ≤ ((2 * α₂ : ℝ) : ℂ) :=
          Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_im]⟩
        exact hC₂.posSemidef.smul hnn
      · have hSC : S + C = ((2 * α₁ : ℝ) : ℂ) • C₁ := by
          rw [hEq]; ext x y; simp [S]; ring
        rw [hSC]
        have hnn : (0 : ℂ) ≤ ((2 * α₁ : ℝ) : ℂ) :=
          Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_im]⟩
        exact hC₁.posSemidef.smul hnn
      · simp only [S, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hC₁.trace_eq, hC₂.trace_eq,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
          Complex.natCast_im, mul_zero, sub_zero]
        field_simp [heven_pos.ne']
    · rintro ⟨S, hS_comb, hSC_sub, hSC_add, rfl⟩
      let p : ℝ := S.trace.re / (evenDim Sys : ℝ)
      have hS_tr_im : S.trace.im = 0 := by
        have hst : star S.trace = S.trace := by
          rw [← Matrix.trace_conjTranspose, hS_comb.1.eq]
        have him := congrArg Complex.im hst
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      have hS_tr : S.trace = (p : ℂ) * (evenDim Sys : ℂ) := by
        apply Complex.ext
        · simp only [p, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re, Complex.ofReal_im,
            Complex.natCast_im, mul_zero, sub_zero]
          field_simp [heven_pos.ne']
        · simp [hS_tr_im]
      have hp_ge1 : 1 ≤ p := by
        have hdiff : 0 ≤ (S - C).trace.re := posSemidef_trace_re_nonneg hSC_sub
        rw [Matrix.trace_sub, htrC, Complex.sub_re, Complex.natCast_re] at hdiff
        simp only [p]
        rw [le_div_iff₀ heven_pos]
        linarith
      rcases eq_or_lt_of_le hp_ge1 with hp1 | hp_gt1
      · have hSC0 : S - C = 0 := by
          apply posSemidef_eq_zero_of_trace_re_eq_zero hSC_sub
          rw [Matrix.trace_sub, hS_tr, htrC, ← hp1]
          simp
        have hC_pos : C.PosSemidef := by
          have : S = C := sub_eq_zero.mp hSC0
          have h2C : (2 : ℂ) • C = S + C := by
            rw [this]; ext x y; simp; ring
          have hnn : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) :=
            Complex.nonneg_iff.mpr
              ⟨by rw [Complex.ofReal_re]; norm_num, by rw [Complex.ofReal_im]⟩
          have hCeq : C = ((2⁻¹ : ℝ) : ℂ) • (S + C) := by
            rw [← h2C]; ext x y; simp
          rw [hCeq]
          exact hSC_add.smul hnn
        have hC_comb : IsQuantumComb Sys C := ⟨hC_pos, hcomb, htrC⟩
        refine ⟨1, 0, C, C, zero_le_one, le_refl 0, hC_comb, hC_comb, by simp, ?_⟩
        linarith
      · let α₁ : ℝ := (p + 1) / 2
        let α₂ : ℝ := (p - 1) / 2
        have hα₁ : 0 < α₁ := by simp only [α₁]; linarith
        have hα₂ : 0 < α₂ := by simp only [α₂]; linarith
        let C₁ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := (((2 * α₁)⁻¹ : ℝ) : ℂ) • (S + C)
        let C₂ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := (((2 * α₂)⁻¹ : ℝ) : ℂ) • (S - C)
        refine ⟨α₁, α₂, C₁, C₂, hα₁.le, hα₂.le, ?_, ?_, ?_, by simp only [α₁, α₂]; ring⟩
        · refine ⟨?_, ⟨?_, fun k ↦ ?_⟩, ?_⟩
          · have hnn : (0 : ℂ) ≤ (((2 * α₁)⁻¹ : ℝ) : ℂ) :=
              Complex.nonneg_iff.mpr
                ⟨by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_im]⟩
            exact hSC_add.smul hnn
          · simp [C₁, Matrix.IsHermitian, Matrix.conjTranspose_smul, hS_comb.1.eq, hcomb.1.eq]
          · simp only [C₁]
            rw [replaceFrom_smul, replaceFrom_add, replaceFrom_smul, replaceFrom_add,
              hS_comb.2 k, hcomb.2 k]
          · simp only [C₁, Matrix.trace_smul, Matrix.trace_add, hS_tr, htrC, smul_eq_mul]
            have hne : (2 * α₁ : ℂ) ≠ 0 := by exact_mod_cast (show 2 * α₁ ≠ 0 by linarith)
            have hnum : (p : ℂ) * (evenDim Sys : ℂ) + (evenDim Sys : ℂ) =
                (2 * α₁ : ℂ) * (evenDim Sys : ℂ) := by simp only [α₁]; push_cast; ring
            rw [hnum, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
              inv_mul_cancel₀ hne, one_mul]
        · refine ⟨?_, ⟨?_, fun k ↦ ?_⟩, ?_⟩
          · have hnn : (0 : ℂ) ≤ (((2 * α₂)⁻¹ : ℝ) : ℂ) :=
              Complex.nonneg_iff.mpr
                ⟨by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_im]⟩
            exact hSC_sub.smul hnn
          · simp [C₂, Matrix.IsHermitian, Matrix.conjTranspose_smul, hS_comb.1.eq, hcomb.1.eq]
          · simp only [C₂]
            rw [replaceFrom_smul, replaceFrom_sub, replaceFrom_smul, replaceFrom_sub,
              hS_comb.2 k, hcomb.2 k]
          · simp only [C₂, Matrix.trace_smul, Matrix.trace_sub, hS_tr, htrC, smul_eq_mul]
            have hne : (2 * α₂ : ℂ) ≠ 0 := by exact_mod_cast (show 2 * α₂ ≠ 0 by linarith)
            have hnum : (p : ℂ) * (evenDim Sys : ℂ) - (evenDim Sys : ℂ) =
                (2 * α₂ : ℂ) * (evenDim Sys : ℂ) := by simp only [α₂]; push_cast; ring
            rw [hnum, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
              inv_mul_cancel₀ hne, one_mul]
        · ext x y
          simp only [C₁, C₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
            Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
          have h1 : (α₁ : ℂ) ≠ 0 := by exact_mod_cast hα₁.ne'
          have h2 : (α₂ : ℂ) ≠ 0 := by exact_mod_cast hα₂.ne'
          field_simp [h1, h2]
          ring
  have hbase_ne : baseSet.Nonempty := by
    rcases (isVirtualComb_iff_decomp Sys C).mp hC with ⟨α₁, α₂, C₁, C₂, hα₁, hα₂, _, hC₁, hC₂, hEq⟩
    exact ⟨α₁ + α₂, α₁, α₂, C₁, C₂, hα₁, hα₂, hC₁, hC₂, hEq, rfl⟩
  have hbase_bdd : BddBelow baseSet := by
    refine ⟨0, ?_⟩
    rintro r ⟨α₁, α₂, _, _, hα₁, hα₂, _, _, _, rfl⟩
    linarith
  let diaSet : Set ℝ := { r : ℝ | ∃ T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ,
    IsQuantumTester Sys T ∧ r = (CFC.sqrt T * C * CFC.sqrt T).traceNorm }
  have hdia_ne : diaSet.Nonempty :=
    ⟨_, _, isQuantumTester_maximallyMixed Sys, rfl⟩
  have hweak : ∀ d ∈ diaSet, ∀ b ∈ baseSet, d ≤ b := by
    rintro d ⟨T, hT, rfl⟩ b hb
    rw [hbase_eq_sdp] at hb
    rcases hb with ⟨S, hS_comb, hSC_sub, hSC_add, rfl⟩
    obtain ⟨T₀, T₁, hT₀, hT₁, hTsum, hTeq⟩ :=
      exists_tester_decomp_eq_traceNorm hT.posSemidef hcomb.1
    rw [← hTeq]
    have h1 := posSemidef_trace_mul_re_nonneg hT₀ hSC_sub
    have h2 := posSemidef_trace_mul_re_nonneg hT₁ hSC_add
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h1
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at h2
    have hpair : (T * S).trace.re = S.trace.re / (evenDim Sys : ℝ) := by
      rw [Matrix.trace_mul_comm, trace_mul_comb_tester Sys hS_comb hT.causal, hT.trace_eq]
      have hS_im : S.trace.im = 0 := by
        have hst : star S.trace = S.trace := by rw [← Matrix.trace_conjTranspose, hS_comb.1.eq]
        have him := congrArg Complex.im hst
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      have hS_eq : S.trace = (S.trace.re : ℂ) := Complex.ext rfl (by simp [hS_im])
      rw [hS_eq]
      simp only [Complex.mul_re, Complex.inv_re, Complex.natCast_re, Complex.natCast_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_natCast, mul_zero, sub_zero]
      rw [← hD_eq]
      field_simp [heven_pos.ne', hodd_pos.ne']
    rw [sub_mul, Matrix.trace_sub, Complex.sub_re]
    rw [← hTsum, add_mul, Matrix.trace_add, Complex.add_re] at hpair
    linarith
  have hdia_bdd : BddAbove diaSet := by
    obtain ⟨b, hb⟩ := hbase_ne
    exact ⟨b, fun d hd ↦ hweak d hd b hb⟩
  have hle : combDiamondNorm Sys C ≤ combBaseNorm Sys C := by
    rw [combDiamondNorm_eq_sSup, combBaseNorm_eq_sInf]
    exact csSup_le hdia_ne fun d hd ↦ le_csInf hbase_ne fun b hb ↦ hweak d hd b hb
  let μ : ℝ := combBaseNorm Sys C
  have hμ_eq : μ = sInf baseSet := combBaseNorm_eq_sInf Sys C
  have hμ_ge1 : 1 ≤ μ := by
    rw [hμ_eq]
    refine le_csInf hbase_ne fun r hr ↦ ?_
    rw [hbase_eq_sdp] at hr
    rcases hr with ⟨S, _, hSC_sub, _, rfl⟩
    have hdiff : 0 ≤ (S - C).trace.re := posSemidef_trace_re_nonneg hSC_sub
    rw [Matrix.trace_sub, htrC, Complex.sub_re, Complex.natCast_re] at hdiff
    rw [le_div_iff₀ heven_pos]
    linarith
  let H := selfAdjoint (Matrix (CombIdx Sys) (CombIdx Sys) ℂ)
  let K₁ : Set (H × H) := { p | p.1.val.PosDef ∧ p.2.val.PosDef }
  let C_sa : H := ⟨C, by rw [selfAdjoint.mem_iff]; exact hcomb.1.eq⟩
  let K₂ : Set (H × H) := { p | ∃ S : H, InCombSubspace Sys S.val ∧
    S.val.trace.re ≤ μ * (evenDim Sys : ℝ) ∧ p = (S - C_sa, S + C_sa) }
  have hK₁_open : IsOpen K₁ :=
    (isOpen_posDef_selfAdjoint.preimage continuous_fst).inter
      (isOpen_posDef_selfAdjoint.preimage continuous_snd)
  have hK₁_conv : Convex ℝ K₁ := by
    rintro ⟨A₁, B₁⟩ ⟨hA₁, hB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hB₂⟩ a b ha hb hab
    have hpd_comb : ∀ {X Y : Matrix (CombIdx Sys) (CombIdx Sys) ℂ},
        X.PosDef → Y.PosDef → ((a : ℂ) • X + (b : ℂ) • Y).PosDef := fun hX hY ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hY
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          simpa [ha1] using hX
        · have haC : (0 : ℂ) < (a : ℂ) :=
            lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨by simp [ha_pos.le], by simp⟩)
              (by intro h; have := congrArg Complex.re h.symm; simp at this; linarith)
          have hbC : (0 : ℂ) < (b : ℂ) :=
            lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨by simp [hb_pos.le], by simp⟩)
              (by intro h; have := congrArg Complex.re h.symm; simp at this; linarith)
          exact (hX.smul haC).add (hY.smul hbC)
    exact ⟨hpd_comb hA₁ hA₂, hpd_comb hB₁ hB₂⟩
  have hK₂_conv : Convex ℝ K₂ := by
    rintro _ ⟨S₁, hS₁c, hS₁t, rfl⟩ _ ⟨S₂, hS₂c, hS₂t, rfl⟩ a b ha hb hab
    refine ⟨a • S₁ + b • S₂, ⟨?_, fun k ↦ ?_⟩, ?_, ?_⟩
    · have h := (a • S₁ + b • S₂).prop
      rwa [selfAdjoint.mem_iff] at h
    · change replaceFrom Sys (2 * k.1 + 1) ((a : ℂ) • S₁.val + (b : ℂ) • S₂.val) =
        replaceFrom Sys (2 * k.1) ((a : ℂ) • S₁.val + (b : ℂ) • S₂.val)
      rw [replaceFrom_add, replaceFrom_smul, replaceFrom_smul, replaceFrom_add,
        replaceFrom_smul, replaceFrom_smul, hS₁c.2 k, hS₂c.2 k]
    · change ((a : ℂ) • S₁.val + (b : ℂ) • S₂.val).trace.re ≤ μ * (evenDim Sys : ℝ)
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc
        a * S₁.val.trace.re + b * S₂.val.trace.re ≤
            a * (μ * (evenDim Sys : ℝ)) + b * (μ * (evenDim Sys : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hS₁t ha) (mul_le_mul_of_nonneg_left hS₂t hb)
        _ = μ * (evenDim Sys : ℝ) := by linear_combination (μ * (evenDim Sys : ℝ)) * hab
    · have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (a : ℂ) • (S₁.val - C_sa.val) + (b : ℂ) • (S₂.val - C_sa.val) =
            ((a : ℂ) • S₁.val + (b : ℂ) • S₂.val) - C_sa.val
        ext x y
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        calc
          (a : ℂ) * (S₁.val x y - C_sa.val x y) + (b : ℂ) * (S₂.val x y - C_sa.val x y)
              = (a : ℂ) * S₁.val x y + (b : ℂ) * S₂.val x y -
                  ((a : ℂ) + (b : ℂ)) * C_sa.val x y := by ring
          _ = _ := by rw [habC, one_mul]
      · change (a : ℂ) • (S₁.val + C_sa.val) + (b : ℂ) • (S₂.val + C_sa.val) =
            ((a : ℂ) • S₁.val + (b : ℂ) • S₂.val) + C_sa.val
        ext x y
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        calc
          (a : ℂ) * (S₁.val x y + C_sa.val x y) + (b : ℂ) * (S₂.val x y + C_sa.val x y)
              = (a : ℂ) * S₁.val x y + (b : ℂ) * S₂.val x y +
                  ((a : ℂ) + (b : ℂ)) * C_sa.val x y := by ring
          _ = _ := by rw [habC, one_mul]
  have hdisj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    rintro ⟨A, B⟩ ⟨hA, hB⟩ ⟨S, hSc, hStr, hEq⟩
    have hA_eq : A = S - C_sa := congrArg Prod.fst hEq
    have hB_eq : B = S + C_sa := congrArg Prod.snd hEq
    have hSA_pd : (S.val - C).PosDef := by simpa [hA_eq, C_sa] using hA
    have hSB_pd : (S.val + C).PosDef := by simpa [hB_eq, C_sa] using hB
    let I_sa : H := ⟨1, by rw [selfAdjoint.mem_iff]; exact Matrix.conjTranspose_one⟩
    have hmem₁ : S - C_sa ∈ {X : H | X.val.PosDef} := hSA_pd
    have hmem₂ : S + C_sa ∈ {X : H | X.val.PosDef} := hSB_pd
    have hopen₁ := Metric.isOpen_iff.mp isOpen_posDef_selfAdjoint _ hmem₁
    have hopen₂ := Metric.isOpen_iff.mp isOpen_posDef_selfAdjoint _ hmem₂
    rcases hopen₁ with ⟨r₁, hr₁, hball₁⟩
    rcases hopen₂ with ⟨r₂, hr₂, hball₂⟩
    let δ : ℝ := min r₁ r₂ / (2 * (‖I_sa‖ + 1))
    have hδ : 0 < δ := by positivity
    let S' : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := S.val - (δ : ℂ) • 1
    have hnorm_δ : ‖δ • I_sa‖ < min r₁ r₂ := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      have h1 : 0 < ‖I_sa‖ + 1 := by positivity
      have h2 : ‖I_sa‖ < ‖I_sa‖ + 1 := lt_add_one _
      have h3 : 0 < min r₁ r₂ := lt_min hr₁ hr₂
      calc
        δ * ‖I_sa‖ ≤ δ * (‖I_sa‖ + 1) := mul_le_mul_of_nonneg_left h2.le hδ.le
        _ = min r₁ r₂ / 2 := by simp only [δ]; field_simp [h1.ne']
        _ < min r₁ r₂ := half_lt_self h3
    have hS'_sub : (S' - C).PosSemidef := by
      have hmem : S - δ • I_sa - C_sa ∈ Metric.ball (S - C_sa) r₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : S - δ • I_sa - C_sa - (S - C_sa) = -(δ • I_sa) := by abel
        rw [heq, norm_neg]
        exact hnorm_δ.trans_le (min_le_left _ _)
      exact (hball₁ hmem).posSemidef
    have hS'_add : (S' + C).PosSemidef := by
      have hmem : S - δ • I_sa + C_sa ∈ Metric.ball (S + C_sa) r₂ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : S - δ • I_sa + C_sa - (S + C_sa) = -(δ • I_sa) := by abel
        rw [heq, norm_neg]
        exact hnorm_δ.trans_le (min_le_right _ _)
      exact (hball₂ hmem).posSemidef
    have hS'_comb : InCombSubspace Sys S' := by
      refine ⟨?_, fun k ↦ ?_⟩
      · have hI : ((δ : ℂ) • (1 : Matrix (CombIdx Sys) (CombIdx Sys) ℂ)).IsHermitian := by
          simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
        exact hSc.1.sub hI
      · simp only [S']
        rw [replaceFrom_sub, replaceFrom_smul, replaceFrom_one,
          replaceFrom_sub, replaceFrom_smul, replaceFrom_one, hSc.2 k]
    have hS'_mem : S'.trace.re / (evenDim Sys : ℝ) ∈ baseSet := by
      rw [hbase_eq_sdp]
      exact ⟨S', hS'_comb, hS'_sub, hS'_add, rfl⟩
    have hμ_le : μ ≤ S'.trace.re / (evenDim Sys : ℝ) := by
      rw [hμ_eq]; exact csInf_le hbase_bdd hS'_mem
    have hS'_tr : S'.trace.re = S.val.trace.re - δ * (Fintype.card (CombIdx Sys) : ℝ) := by
      simp only [S', Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
        Complex.natCast_im, mul_zero, sub_zero]
    rw [hS'_tr, le_div_iff₀ heven_pos] at hμ_le
    nlinarith
  have : ContinuousSMul ℝ H := ⟨by
    refine Continuous.subtype_mk ?_ _
    exact continuous_smul.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨f, u, hf₁, hf₂⟩ := geometric_hahn_banach_open hK₁_conv hK₁_open hK₂_conv hdisj
  let f₀ : H →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ H H)
  let f₁ : H →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inr ℝ H H)
  obtain ⟨T₀', hT₀'_herm, hT₀'_eq⟩ := exists_hermitian_repr_linearMap (-f₀)
  obtain ⟨T₁', hT₁'_herm, hT₁'_eq⟩ := exists_hermitian_repr_linearMap (-f₁)
  have hf_eq : ∀ (A B : H), -f (A, B) = (T₀' * A.val).trace.re + (T₁' * B.val).trace.re := by
    intro A B
    have hsplit : (A, B) = LinearMap.inl ℝ H H A + LinearMap.inr ℝ H H B := by
      ext <;> simp
    have h1 := hT₀'_eq A
    have h2 := hT₁'_eq B
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, f₀, f₁]
      at h1 h2
    calc
      -f (A, B) = -f (LinearMap.inl ℝ H H A + LinearMap.inr ℝ H H B) := by rw [← hsplit]
      _ = -f (LinearMap.inl ℝ H H A) + -f (LinearMap.inr ℝ H H B) := by rw [map_add]; ring
      _ = (T₀' * A.val).trace.re + (T₁' * B.val).trace.re := by rw [← h1, ← h2]
  have hgt_neg : ∀ (A B : H), A.val.PosDef → B.val.PosDef →
      -u < (T₀' * A.val).trace.re + (T₁' * B.val).trace.re := fun A B hA hB ↦ by
    rw [← hf_eq A B]
    linarith [hf₁ (A, B) ⟨hA, hB⟩]
  have hle_neg : ∀ (S : H), InCombSubspace Sys S.val → S.val.trace.re ≤ μ * (evenDim Sys : ℝ) →
      (T₀' * (S.val - C)).trace.re + (T₁' * (S.val + C)).trace.re ≤ -u := fun S hSc hStr ↦ by
    have h := hf₂ (S - C_sa, S + C_sa) ⟨S, hSc, hStr, rfl⟩
    have heq := hf_eq (S - C_sa) (S + C_sa)
    change -f (S - C_sa, S + C_sa) =
      (T₀' * (S.val - C)).trace.re + (T₁' * (S.val + C)).trace.re at heq
    linarith
  let I_sa : H := ⟨1, by rw [selfAdjoint.mem_iff]; exact Matrix.conjTranspose_one⟩
  have hu_nonneg : 0 ≤ u := by
    by_contra hneg
    push Not at hneg
    have hpos : 0 < -u := by linarith
    let c : ℝ := (T₀' * 1).trace.re + (T₁' * 1).trace.re
    let t : ℝ := (-u) / (2 * (|c| + 1))
    have ht : 0 < t := by positivity
    have hpd : (t • I_sa).val.PosDef := by
      change ((t : ℂ) • (1 : Matrix (CombIdx Sys) (CombIdx Sys) ℂ)).PosDef
      have htC : (0 : ℂ) < (t : ℂ) :=
        lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨by simp [ht.le], by simp⟩)
          (by intro h; have := congrArg Complex.re h.symm; simp at this; linarith)
      exact Matrix.PosDef.one.smul htC
    have hgt := hgt_neg (t • I_sa) (t • I_sa) hpd hpd
    have hscale :
        (T₀' * (t • I_sa).val).trace.re + (T₁' * (t • I_sa).val).trace.re = t * c := by
      change (T₀' * ((t : ℂ) • 1)).trace.re + (T₁' * ((t : ℂ) • 1)).trace.re = t * c
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, c]
      ring
    rw [hscale] at hgt
    have hle_tc : t * c ≤ (-u) / 2 := by
      have h1 : c ≤ |c| + 1 := by linarith [le_abs_self c]
      have h2 : 0 < |c| + 1 := by positivity
      calc
        t * c ≤ t * (|c| + 1) := mul_le_mul_of_nonneg_left h1 ht.le
        _ = (-u) / 2 := by simp only [t]; field_simp [h2.ne']
    linarith
  have hT₀'_pos : T₀'.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hT₀'_herm, fun v ↦ ?_⟩
    have him0 : (star v ⬝ᵥ T₀' *ᵥ v).im = 0 := by
      have hst : star (star v ⬝ᵥ T₀' *ᵥ v) = star v ⬝ᵥ T₀' *ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum,
          star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hji : star (T₀' j i) = T₀' i j := by
          have := congrFun (congrFun hT₀'_herm.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hji]; ring
      have him := congrArg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    apply Complex.nonneg_iff.mpr
    refine ⟨?_, him0.symm⟩
    by_contra hlt
    push Not at hlt
    let P : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := Matrix.vecMulVec v (star v)
    have hP_pos : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
    have hP_tr : (T₀' * P).trace.re = (star v ⬝ᵥ T₀' *ᵥ v).re := by
      have heq : (T₀' * P).trace = star v ⬝ᵥ T₀' *ᵥ v := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.vecMulVec_apply,
          Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [heq]
    let d : ℝ := (T₀' * P).trace.re
    have hd_neg : d < 0 := by simp only [d]; rwa [hP_tr]
    let c₀ : ℝ := (T₀' * 1).trace.re + (T₁' * 1).trace.re
    let t : ℝ := (|c₀| + |u| + 1) / (-d)
    have hnd : 0 < -d := by linarith
    have ht_pos : 0 < t := by positivity
    let A : H := ⟨(t : ℂ) • P + 1, by
      rw [selfAdjoint.mem_iff]
      change ((t : ℂ) • P + 1)ᴴ = (t : ℂ) • P + 1
      simp [Matrix.conjTranspose_smul, hP_pos.isHermitian.eq]⟩
    have hA_pd : A.val.PosDef := by
      have hnn : (0 : ℂ) ≤ (t : ℂ) :=
        Complex.nonneg_iff.mpr
          ⟨by rw [Complex.ofReal_re]; exact ht_pos.le, by rw [Complex.ofReal_im]⟩
      change ((t : ℂ) • P + 1).PosDef
      rw [add_comm]
      exact Matrix.PosDef.one.add_posSemidef (hP_pos.smul hnn)
    have hgt := hgt_neg A I_sa hA_pd Matrix.PosDef.one
    have hval : (T₀' * A.val).trace.re + (T₁' * I_sa.val).trace.re = t * d + c₀ := by
      change (T₀' * ((t : ℂ) • P + 1)).trace.re + (T₁' * 1).trace.re = t * d + c₀
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        d, c₀]
      ring
    rw [hval] at hgt
    have htd : t * d = -(|c₀| + |u| + 1) := by
      simp only [t]
      have hd_ne : d ≠ 0 := hd_neg.ne
      field_simp [hd_ne]
    have hc₀_le : c₀ ≤ |c₀| := le_abs_self c₀
    have hu_le : u ≤ |u| := le_abs_self u
    linarith
  have hT₁'_pos : T₁'.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hT₁'_herm, fun v ↦ ?_⟩
    have him0 : (star v ⬝ᵥ T₁' *ᵥ v).im = 0 := by
      have hst : star (star v ⬝ᵥ T₁' *ᵥ v) = star v ⬝ᵥ T₁' *ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum,
          star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hji : star (T₁' j i) = T₁' i j := by
          have := congrFun (congrFun hT₁'_herm.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hji]; ring
      have him := congrArg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    apply Complex.nonneg_iff.mpr
    refine ⟨?_, him0.symm⟩
    by_contra hlt
    push Not at hlt
    let P : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := Matrix.vecMulVec v (star v)
    have hP_pos : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
    have hP_tr : (T₁' * P).trace.re = (star v ⬝ᵥ T₁' *ᵥ v).re := by
      have heq : (T₁' * P).trace = star v ⬝ᵥ T₁' *ᵥ v := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.vecMulVec_apply,
          Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [heq]
    let d : ℝ := (T₁' * P).trace.re
    have hd_neg : d < 0 := by simp only [d]; rwa [hP_tr]
    let c₀ : ℝ := (T₀' * 1).trace.re + (T₁' * 1).trace.re
    let t : ℝ := (|c₀| + |u| + 1) / (-d)
    have hnd : 0 < -d := by linarith
    have ht_pos : 0 < t := by positivity
    let B : H := ⟨(t : ℂ) • P + 1, by
      rw [selfAdjoint.mem_iff]
      change ((t : ℂ) • P + 1)ᴴ = (t : ℂ) • P + 1
      simp [Matrix.conjTranspose_smul, hP_pos.isHermitian.eq]⟩
    have hB_pd : B.val.PosDef := by
      have hnn : (0 : ℂ) ≤ (t : ℂ) :=
        Complex.nonneg_iff.mpr
          ⟨by rw [Complex.ofReal_re]; exact ht_pos.le, by rw [Complex.ofReal_im]⟩
      change ((t : ℂ) • P + 1).PosDef
      rw [add_comm]
      exact Matrix.PosDef.one.add_posSemidef (hP_pos.smul hnn)
    have hgt := hgt_neg I_sa B Matrix.PosDef.one hB_pd
    have hval : (T₀' * I_sa.val).trace.re + (T₁' * B.val).trace.re = t * d + c₀ := by
      change (T₀' * 1).trace.re + (T₁' * ((t : ℂ) • P + 1)).trace.re = t * d + c₀
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        d, c₀]
      ring
    rw [hval] at hgt
    have htd : t * d = -(|c₀| + |u| + 1) := by
      simp only [t]
      have hd_ne : d ≠ 0 := hd_neg.ne
      field_simp [hd_ne]
    have hc₀_le : c₀ ≤ |c₀| := le_abs_self c₀
    have hu_le : u ≤ |u| := le_abs_self u
    linarith
  let T' : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := T₀' + T₁'
  have hT'_pos : T'.PosSemidef := hT₀'_pos.add hT₁'_pos
  have hT'_in : InTesterSubspace Sys T' := by
    refine inTesterSubspace_of_orth_comb Sys hT'_pos.isHermitian fun W hWc hWtr ↦ ?_
    let W_sa : H := ⟨W, by rw [selfAdjoint.mem_iff]; exact hWc.1.eq⟩
    have hbound : ∀ t : ℝ, t * (W * T').trace.re ≤ ((T₀' - T₁') * C).trace.re := by
      intro t
      have hcomb_t : InCombSubspace Sys (t • W_sa).val := by
        refine ⟨?_, fun k ↦ ?_⟩
        · have := (t • W_sa).prop; rwa [selfAdjoint.mem_iff] at this
        · change replaceFrom Sys (2 * k.1 + 1) ((t : ℂ) • W) =
            replaceFrom Sys (2 * k.1) ((t : ℂ) • W)
          rw [replaceFrom_smul, replaceFrom_smul, hWc.2 k]
      have htr_t : (t • W_sa).val.trace.re ≤ μ * (evenDim Sys : ℝ) := by
        change ((t : ℂ) • W).trace.re ≤ _
        rw [Matrix.trace_smul, hWtr, smul_zero, Complex.zero_re]
        nlinarith
      have hle' := hle_neg (t • W_sa) hcomb_t htr_t
      have heq : (T₀' * ((t : ℂ) • W - C)).trace.re + (T₁' * ((t : ℂ) • W + C)).trace.re =
          t * (W * T').trace.re - ((T₀' - T₁') * C).trace.re := by
        have h1 : T₀' * ((t : ℂ) • W - C) + T₁' * ((t : ℂ) • W + C) =
            (t : ℂ) • (T' * W) - (T₀' - T₁') * C := by
          simp only [T', Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
            Matrix.sub_mul, smul_add]
          ext x y; simp; ring
        rw [← Complex.add_re, ← Matrix.trace_add, h1, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_comm T' W, Complex.sub_re, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change (T₀' * ((t : ℂ) • W - C)).trace.re + (T₁' * ((t : ℂ) • W + C)).trace.re ≤ -u at hle'
      rw [heq] at hle'
      linarith
    by_contra hne
    have := hbound ((((T₀' - T₁') * C).trace.re + 1) / (W * T').trace.re)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  let S₀ : H := ⟨((μ / (oddDim Sys : ℝ) : ℝ) : ℂ) • 1, by
    rw [selfAdjoint.mem_iff]
    change (((μ / (oddDim Sys : ℝ) : ℝ) : ℂ) • (1 : Matrix (CombIdx Sys) (CombIdx Sys) ℂ))ᴴ = _
    simp [Matrix.conjTranspose_smul]⟩
  have hS₀_comb : InCombSubspace Sys S₀.val := by
    refine ⟨?_, fun k ↦ by
      change replaceFrom Sys (2 * k.1 + 1) (((μ / (oddDim Sys : ℝ) : ℝ) : ℂ) • 1) =
        replaceFrom Sys (2 * k.1) (((μ / (oddDim Sys : ℝ) : ℝ) : ℂ) • 1)
      rw [replaceFrom_smul, replaceFrom_one, replaceFrom_smul, replaceFrom_one]⟩
    have := S₀.prop; rwa [selfAdjoint.mem_iff] at this
  have hS₀_tr : S₀.val.trace.re = μ * (evenDim Sys : ℝ) := by
    simp only [S₀, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero, ← hD_eq]
    field_simp [hodd_pos.ne']
  have hT'_tr_pos : 0 < T'.trace.re := by
    have hnn := posSemidef_trace_re_nonneg hT'_pos
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hT'0 : T' = 0 := posSemidef_eq_zero_of_trace_re_eq_zero hT'_pos h0.symm
      have h0le0 : T₀'.trace.re + T₁'.trace.re = 0 := by
        rw [← Complex.add_re, ← Matrix.trace_add]
        simp [T', hT'0]
      have hT₀0 : T₀' = 0 := posSemidef_eq_zero_of_trace_re_eq_zero hT₀'_pos
        (by linarith [posSemidef_trace_re_nonneg hT₀'_pos, posSemidef_trace_re_nonneg hT₁'_pos])
      have hT₁0 : T₁' = 0 := posSemidef_eq_zero_of_trace_re_eq_zero hT₁'_pos
        (by linarith [posSemidef_trace_re_nonneg hT₀'_pos, posSemidef_trace_re_nonneg hT₁'_pos])
      have hgt := hgt_neg I_sa I_sa Matrix.PosDef.one Matrix.PosDef.one
      have hle0 := hle_neg S₀ hS₀_comb hS₀_tr.le
      simp only [hT₀0, hT₁0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, add_zero]
        at hgt hle0
      linarith
    · exact hpos
  have hineq := hle_neg S₀ hS₀_comb hS₀_tr.le
  have hrew : (T₀' * (S₀.val - C)).trace.re + (T₁' * (S₀.val + C)).trace.re =
      (μ / (oddDim Sys : ℝ)) * T'.trace.re - ((T₀' - T₁') * C).trace.re := by
    have h1 : T₀' * (S₀.val - C) + T₁' * (S₀.val + C) =
        ((μ / (oddDim Sys : ℝ) : ℝ) : ℂ) • T' - (T₀' - T₁') * C := by
      simp only [S₀, T', Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.sub_mul, smul_add]
      ext x y; simp; ring
    rw [← Complex.add_re, ← Matrix.trace_add, h1, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hrew] at hineq
  let scale : ℝ := (oddDim Sys : ℝ) / T'.trace.re
  have hscale_pos : 0 < scale := by positivity
  have hscale_nn : (0 : ℂ) ≤ (scale : ℂ) :=
    Complex.nonneg_iff.mpr
      ⟨by rw [Complex.ofReal_re]; exact hscale_pos.le, by rw [Complex.ofReal_im]⟩
  let T₀ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := (scale : ℂ) • T₀'
  let T₁ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := (scale : ℂ) • T₁'
  let T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := (scale : ℂ) • T'
  have hT_valid : IsQuantumTester Sys T := by
    refine ⟨hT'_pos.smul hscale_nn, ⟨?_, fun k ↦ ?_⟩, ?_⟩
    · simp [T, Matrix.IsHermitian, Matrix.conjTranspose_smul, hT'_in.1.eq]
    · simp only [T]; rw [replaceFrom_smul, replaceFrom_smul, hT'_in.2 k]
    · have him : T'.trace.im = 0 := by
        have hst : star T'.trace = T'.trace := by rw [← Matrix.trace_conjTranspose, hT'_in.1.eq]
        have h := congrArg Complex.im hst
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      apply Complex.ext
      · simp only [T, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re, scale]
        field_simp [hT'_tr_pos.ne']
      · simp [T, Matrix.trace_smul, him]
  have hTsum : T₀ + T₁ = T := by simp [T₀, T₁, T, T', smul_add]
  have hμ_le_T : μ ≤ ((T₀ - T₁) * C).trace.re := by
    have h1 : ((T₀ - T₁) * C).trace.re = scale * ((T₀' - T₁') * C).trace.re := by
      simp only [T₀, T₁, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1]
    have h2 : (μ / (oddDim Sys : ℝ)) * T'.trace.re ≤ ((T₀' - T₁') * C).trace.re := by linarith
    have h3 : scale * ((μ / (oddDim Sys : ℝ)) * T'.trace.re) ≤
        scale * ((T₀' - T₁') * C).trace.re :=
      mul_le_mul_of_nonneg_left h2 hscale_pos.le
    have h4 : scale * ((μ / (oddDim Sys : ℝ)) * T'.trace.re) = μ := by
      simp only [scale]
      field_simp [hodd_pos.ne', hT'_tr_pos.ne']
    linarith
  have hT_le_norm : ((T₀ - T₁) * C).trace.re ≤ (CFC.sqrt T * C * CFC.sqrt T).traceNorm :=
    re_trace_sub_le_sqrt_traceNorm hT_valid.posSemidef (hT₀'_pos.smul hscale_nn)
      (hT₁'_pos.smul hscale_nn) hTsum hcomb.1
  have hnorm_le_sup : (CFC.sqrt T * C * CFC.sqrt T).traceNorm ≤ combDiamondNorm Sys C := by
    rw [combDiamondNorm_eq_sSup]
    exact le_csSup hdia_bdd ⟨T, hT_valid, rfl⟩
  exact le_antisymm (hμ_le_T.trans (hT_le_norm.trans hnorm_le_sup)) hle

private lemma continuous_finset_sum' {X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Attainment of the comb diamond norm maximum by an `n`-slot quantum tester. -/
theorem combDiamondNorm_attained [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] {C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ}
    (hC : IsVirtualComb Sys C) :
    ∃ T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ,
      IsQuantumTester Sys T ∧
        (CFC.sqrt T * C * CFC.sqrt T).traceNorm = combDiamondNorm Sys C := by
  let Tset : Set (Matrix (CombIdx Sys) (CombIdx Sys) ℂ) := { T | IsQuantumTester Sys T }
  have hTset_closed : IsClosed Tset := by
    have h1 : IsClosed { T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ | T.PosSemidef } :=
      isClosed_setOfPred_posSemidef
    have hcont_rep : ∀ m : ℕ, Continuous (replaceFrom Sys m) := fun m ↦ by
      refine continuous_pi fun x ↦ continuous_pi fun y ↦ ?_
      simp only [replaceFrom_apply]
      split_ifs
      · refine continuous_const.mul (continuous_finset_sum' _ _ fun z _ ↦ ?_)
        exact (continuous_apply _).comp (continuous_apply _)
      · exact continuous_const
    have h3 : IsClosed { T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ |
        ∀ k : Fin (n + 1),
          replaceFrom Sys (2 * k.1 + 2) T = replaceFrom Sys (2 * k.1 + 1) T } := by
      rw [show { T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ |
          ∀ k : Fin (n + 1),
            replaceFrom Sys (2 * k.1 + 2) T = replaceFrom Sys (2 * k.1 + 1) T } =
          ⋂ k : Fin (n + 1),
            { T | replaceFrom Sys (2 * k.1 + 2) T = replaceFrom Sys (2 * k.1 + 1) T }
        by ext T; simp]
      exact isClosed_iInter fun k ↦ isClosed_eq (hcont_rep _) (hcont_rep _)
    have h4 : IsClosed { T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ |
        T.trace = (oddDim Sys : ℂ) } := by
      have hcont_tr : Continuous (Matrix.trace : Matrix (CombIdx Sys) (CombIdx Sys) ℂ → ℂ) :=
        continuous_finset_sum' _ _ fun x _ ↦ (continuous_apply x).comp (continuous_apply x)
      exact isClosed_eq hcont_tr continuous_const
    have hTset_eq : Tset =
        { T | T.PosSemidef } ∩
        ({ T | ∀ k : Fin (n + 1),
          replaceFrom Sys (2 * k.1 + 2) T = replaceFrom Sys (2 * k.1 + 1) T } ∩
         { T | T.trace = (oddDim Sys : ℂ) }) := by
      ext T
      constructor
      · intro hT; exact ⟨hT.posSemidef, hT.causal.2, hT.trace_eq⟩
      · rintro ⟨hp, hc, ht⟩; exact ⟨hp, ⟨hp.isHermitian, hc⟩, ht⟩
    rw [hTset_eq]
    exact h1.inter (h3.inter h4)
  let Pset : Set (Matrix (CombIdx Sys) (CombIdx Sys) ℂ × Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :=
    { p | p.1.PosSemidef ∧ p.2.PosSemidef ∧ p.1 + p.2 ∈ Tset }
  have hPset_ne : Pset.Nonempty :=
    ⟨(_, 0), (isQuantumTester_maximallyMixed Sys).posSemidef, Matrix.PosSemidef.zero,
      by simpa [Tset] using isQuantumTester_maximallyMixed Sys⟩
  have hPset_closed : IsClosed Pset :=
    (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter
      ((isClosed_setOfPred_posSemidef.preimage continuous_snd).inter
        (hTset_closed.preimage (continuous_fst.add continuous_snd)))
  have hPset_bdd : Bornology.IsBounded Pset := by
    rw [Metric.isBounded_iff_subset_closedBall (0, 0)]
    refine ⟨(oddDim Sys : ℝ), fun ⟨T₀, T₁⟩ ⟨hT₀, hT₁, hsum⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right]
    have hbound_psd : ∀ X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ,
        X.PosSemidef → (T₀ + T₁ - X).PosSemidef → ‖X‖ ≤ (oddDim Sys : ℝ) := fun X hX hTX ↦ by
      have hX_tr : X.trace.re ≤ (oddDim Sys : ℝ) := by
        have h1 := posSemidef_trace_re_nonneg hTX
        rw [Matrix.trace_sub, hsum.trace_eq, Complex.sub_re, Complex.natCast_re] at h1
        linarith
      rw [Matrix.norm_le_iff (Nat.cast_nonneg _)]
      intro x y
      have hdiag_nn : ∀ z, 0 ≤ (X z z).re := fun z ↦ by
        have h := hX.dotProduct_mulVec_nonneg (Pi.single z 1)
        have heq : star (Pi.single z (1 : ℂ)) ⬝ᵥ X *ᵥ Pi.single z 1 = X z z := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [heq] at h; exact (Complex.nonneg_iff.mp h).1
      have hdiag_le : ∀ z, (X z z).re ≤ (oddDim Sys : ℝ) := fun z ↦ by
        have hsum_re : ∑ w, (X w w).re = X.trace.re := by simp [Matrix.trace, Matrix.diag]
        have h1 : (X z z).re ≤ ∑ w, (X w w).re :=
          Finset.single_le_sum (f := fun w ↦ (X w w).re) (fun w _ ↦ hdiag_nn w) (Finset.mem_univ z)
        linarith
      have hle_sum : 2 * ‖X x y‖ ≤ (X x x).re + (X y y).re := by
        by_cases h0 : X x y = 0
        · simp [h0]; linarith [hdiag_nn x, hdiag_nn y]
        · let α : ℂ := -X x y / (‖X x y‖ : ℂ)
          have hα_norm : ‖α‖ = 1 := by
            simp [α, norm_neg, div_self (norm_pos_iff.mpr h0).ne']
          let v : CombIdx Sys → ℂ := fun z ↦
            if z = x then α else if z = y then 1 else 0
          by_cases hxy : x = y
          · subst hxy
            have him : (X x x).im = 0 := by
              have := congrFun (congrFun hX.isHermitian.eq x) x
              have h := congrArg Complex.im this
              simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
              linarith
            have hn : ‖X x x‖ = (X x x).re := by
              have hre : X x x = ((X x x).re : ℂ) := Complex.ext rfl (by simp [him])
              conv_lhs => rw [hre]
              rw [Complex.norm_real, Real.norm_of_nonneg (hdiag_nn x)]
            linarith
          · have hquad := hX.dotProduct_mulVec_nonneg v
            have hsum2 : ∀ g : CombIdx Sys → ℂ, (∀ z, z ≠ x → z ≠ y → g z = 0) →
                ∑ z : CombIdx Sys, g z = g x + g y := fun g hg ↦ by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
              have hy_mem : y ∈ Finset.univ.erase x :=
                Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hy_mem]
              have hr : ∑ z ∈ (Finset.univ.erase x).erase y, g z = 0 :=
                Finset.sum_eq_zero fun z hz ↦ by
                  simp only [Finset.mem_erase] at hz
                  exact hg z hz.2.1 hz.1
              rw [hr, add_zero]
            have heval : (star v ⬝ᵥ X *ᵥ v).re = (X x x).re + (X y y).re - 2 * ‖X x y‖ := by
              have h1 : star v ⬝ᵥ X *ᵥ v =
                  star α * X x x * α + star α * X x y + X y x * α + X y y := by
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
                rw [hsum2 _ (fun z h1 h2 ↦ by simp [v, h1, h2])]
                rw [hsum2 _ (fun z h1 h2 ↦ by simp [v, h1, h2])]
                rw [hsum2 _ (fun z h1 h2 ↦ by simp [v, h1, h2])]
                simp only [v, ↓reduceIte, Ne.symm hxy, star_one, one_mul, mul_one]
                ring
              have hαsq : star α * α = 1 := by
                rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  hα_norm, one_pow, Complex.ofReal_one]
              have hαX : star α * X x y = -((‖X x y‖ : ℝ) : ℂ) := by
                simp only [α, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]
                rw [neg_div, neg_mul, div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) (X x y)),
                  Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
                have hn : (‖X x y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h0).ne'
                field_simp [hn]
              have hXα : X y x * α = -((‖X x y‖ : ℝ) : ℂ) := by
                have hTyx : X y x = star (X x y) := by
                  have := congrFun (congrFun hX.isHermitian.eq y) x
                  simpa [Matrix.conjTranspose_apply] using this.symm
                rw [hTyx]
                simp only [α, neg_div, mul_neg, mul_div_assoc', Complex.star_def]
                rw [mul_comm ((starRingEnd ℂ) (X x y)), Complex.mul_conj,
                  Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
                have hn : (‖X x y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h0).ne'
                field_simp [hn]
              have hfirst : star α * X x x * α = X x x := by
                calc
                  star α * X x x * α = (star α * α) * X x x := by ring
                  _ = X x x := by rw [hαsq, one_mul]
              rw [h1, hfirst, hαX, hXα]
              simp
              ring
            have hre := (Complex.nonneg_iff.mp hquad).1
            rw [heval] at hre
            linarith
      linarith [hdiag_le x, hdiag_le y]
    exact max_le (hbound_psd T₀ hT₀ (by rw [add_sub_cancel_left]; exact hT₁))
      (hbound_psd T₁ hT₁ (by rw [add_sub_cancel_right]; exact hT₀))
  have hPset_compact : IsCompact Pset :=
    Metric.isCompact_of_isClosed_isBounded hPset_closed hPset_bdd
  let obj : Matrix (CombIdx Sys) (CombIdx Sys) ℂ × Matrix (CombIdx Sys) (CombIdx Sys) ℂ → ℝ :=
    fun p ↦ ((p.1 - p.2) * C).trace.re
  have hobj_cont : Continuous obj := by
    have hcont_tr : Continuous (Matrix.trace : Matrix (CombIdx Sys) (CombIdx Sys) ℂ → ℂ) :=
      continuous_finset_sum' _ _ fun x _ ↦ (continuous_apply x).comp (continuous_apply x)
    have hcont_mul : Continuous (fun M : Matrix (CombIdx Sys) (CombIdx Sys) ℂ ↦ M * C) :=
      continuous_pi fun x ↦ continuous_pi fun y ↦ by
        simp only [Matrix.mul_apply]
        refine continuous_finset_sum' _ _ fun z _ ↦ ?_
        exact Continuous.mul (f := fun a : Matrix (CombIdx Sys) (CombIdx Sys) ℂ ↦ a x z)
          ((continuous_apply z).comp (continuous_apply x)) continuous_const
    exact Complex.continuous_re.comp (hcont_tr.comp (hcont_mul.comp
      (continuous_fst.sub continuous_snd)))
  obtain ⟨⟨T₀, T₁⟩, ⟨hT₀, hT₁, hTmem⟩, hmax⟩ :=
    hPset_compact.exists_isMaxOn hPset_ne hobj_cont.continuousOn
  refine ⟨T₀ + T₁, hTmem, ?_⟩
  have hC_herm : C.IsHermitian := ((isVirtualComb_iff Sys C).mp hC).1.1
  have hle_obj : ∀ T' : Matrix (CombIdx Sys) (CombIdx Sys) ℂ, IsQuantumTester Sys T' →
      (CFC.sqrt T' * C * CFC.sqrt T').traceNorm ≤ obj (T₀, T₁) := fun T' hT' ↦ by
    obtain ⟨A₀, A₁, hA₀, hA₁, hAsum, hAeq⟩ :=
      exists_tester_decomp_eq_traceNorm hT'.posSemidef hC_herm
    have hmem : (A₀, A₁) ∈ Pset := ⟨hA₀, hA₁, by rw [hAsum]; exact hT'⟩
    have hstep : obj (A₀, A₁) ≤ obj (T₀, T₁) := hmax hmem
    simpa [obj, hAeq] using hstep
  have hdia_bdd : BddAbove { r : ℝ | ∃ T, IsQuantumTester Sys T ∧
      r = (CFC.sqrt T * C * CFC.sqrt T).traceNorm } := by
    refine ⟨obj (T₀, T₁), ?_⟩
    rintro r ⟨T', hT', rfl⟩
    exact hle_obj T' hT'
  have hle1 : (CFC.sqrt (T₀ + T₁) * C * CFC.sqrt (T₀ + T₁)).traceNorm ≤ combDiamondNorm Sys C := by
    rw [combDiamondNorm_eq_sSup]
    exact le_csSup hdia_bdd ⟨T₀ + T₁, hTmem, rfl⟩
  have hle2 : combDiamondNorm Sys C ≤ (CFC.sqrt (T₀ + T₁) * C * CFC.sqrt (T₀ + T₁)).traceNorm := by
    have h1 : combDiamondNorm Sys C ≤ obj (T₀, T₁) := by
      rw [combDiamondNorm_eq_sSup]
      refine csSup_le ⟨_, _, isQuantumTester_maximallyMixed Sys, rfl⟩ ?_
      rintro r ⟨T', hT', rfl⟩
      exact hle_obj T' hT'
    exact h1.trans (re_trace_sub_le_sqrt_traceNorm hTmem.posSemidef hT₀ hT₁ rfl hC_herm)
  exact le_antisymm hle1 hle2

end Lemma1

section OneSlotBridge

universe u

variable {α β : Type u}

/-- Canonical `n = 1` system family `(A', A, B, B')` (`Fin 4 → Type _`). -/
@[expose] def oneSlotSys (α β : Type u) : Fin (2 * 1 + 2) → Type u
  | ⟨0, _⟩ => α
  | ⟨1, _⟩ => α
  | ⟨2, _⟩ => β
  | ⟨3, _⟩ => β

instance instFintypeOneSlotSys [Fintype α] [Fintype β] :
    ∀ i : Fin 4, Fintype (oneSlotSys α β i)
  | ⟨0, _⟩ => ‹Fintype α›
  | ⟨1, _⟩ => ‹Fintype α›
  | ⟨2, _⟩ => ‹Fintype β›
  | ⟨3, _⟩ => ‹Fintype β›

instance instDecidableEqOneSlotSys [DecidableEq α] [DecidableEq β] :
    ∀ i : Fin 4, DecidableEq (oneSlotSys α β i)
  | ⟨0, _⟩ => ‹DecidableEq α›
  | ⟨1, _⟩ => ‹DecidableEq α›
  | ⟨2, _⟩ => ‹DecidableEq β›
  | ⟨3, _⟩ => ‹DecidableEq β›

instance instNonemptyOneSlotSys [Nonempty α] [Nonempty β] :
    ∀ i : Fin 4, Nonempty (oneSlotSys α β i)
  | ⟨0, _⟩ => ‹Nonempty α›
  | ⟨1, _⟩ => ‹Nonempty α›
  | ⟨2, _⟩ => ‹Nonempty β›
  | ⟨3, _⟩ => ‹Nonempty β›

/-- Equivalence between `((α × α) × (β × β))` and `CombIdx (oneSlotSys α β)`. -/
def oneSlotEquiv (α β : Type u) : ((α × α) × (β × β)) ≃ CombIdx (oneSlotSys α β) where
  toFun p i :=
    match i with
    | ⟨0, _⟩ => p.1.1
    | ⟨1, _⟩ => p.1.2
    | ⟨2, _⟩ => p.2.1
    | ⟨3, _⟩ => p.2.2
  invFun f := ((f ⟨0, by omega⟩, f ⟨1, by omega⟩), (f ⟨2, by omega⟩, f ⟨3, by omega⟩))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun f ↦ by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl

/-- `IsQuantumComb1` coincides with the `n = 1` specialization of `IsQuantumComb`. -/
theorem isQuantumComb1_iff_isQuantumComb [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    IsQuantumComb1 C ↔
      IsQuantumComb (oneSlotSys α β)
        (Matrix.reindex (oneSlotEquiv α β) (oneSlotEquiv α β) C) := by
  let e := oneSlotEquiv α β
  let C' := Matrix.reindex e e C
  have hdA : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdB : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_idx : (Fintype.card (CombIdx (oneSlotSys α β)) : ℂ) =
      (Fintype.card α : ℂ) * (Fintype.card α : ℂ) * (Fintype.card β : ℂ) *
        (Fintype.card β : ℂ) := by
    rw [← Fintype.card_congr e]
    simp [Fintype.card_prod]
    ring
  have heven :
      (evenDim (oneSlotSys α β) : ℂ) = (Fintype.card α : ℂ) * (Fintype.card β : ℂ) := by
    rw [evenDim_eq_prod]
    simp [Fin.prod_univ_two, oneSlotSys]
  have hrep3 : ∀ p q : (α × α) × (β × β),
      replaceFrom (oneSlotSys α β) 3 C' (e p) (e q) =
        if p.2.2 = q.2.2 then
          ((Fintype.card β : ℂ)⁻¹) * partialTraceB' C (p.1, p.2.1) (q.1, q.2.1)
        else 0 := fun ⟨⟨a'₁, a₁⟩, ⟨b₁, b'₁⟩⟩ ⟨⟨a'₂, a₂⟩, ⟨b₂, b'₂⟩⟩ ↦ by
    rw [replaceFrom_apply]
    have hcond :
        (∀ i : Fin 4, 3 ≤ i.1 → e ((a'₁, a₁), (b₁, b'₁)) i = e ((a'₂, a₂), (b₂, b'₂)) i) ↔
          b'₁ = b'₂ := by
      constructor
      · intro h; exact h ⟨3, by omega⟩ le_rfl
      · intro h i hi; fin_cases i <;> simp_all [e, oneSlotEquiv]; rfl
    have hsp3 : ∀ p q : (α × α) × (β × β),
        e.symm (combSplice (oneSlotSys α β) 3 (e p) (e q)) = (p.1, (p.2.1, q.2.2)) := fun p q ↦ by
      simp only [e, oneSlotEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      rw [combSplice_lt _ _ _ (show (⟨0, by omega⟩ : Fin 4).1 < 3 by decide),
        combSplice_lt _ _ _ (show (⟨1, by omega⟩ : Fin 4).1 < 3 by decide),
        combSplice_lt _ _ _ (show (⟨2, by omega⟩ : Fin 4).1 < 3 by decide),
        combSplice_ge _ _ _ (show 3 ≤ (⟨3, by omega⟩ : Fin 4).1 by decide)]
    simp only [hcond]
    split_ifs with hb'
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [C', Matrix.reindex_apply, Matrix.submatrix_apply, hsp3]
      have hsum : (∑ _x : α × α, ∑ y : β × β,
          C ((a'₁, a₁), (b₁, y.2)) ((a'₂, a₂), (b₂, y.2))) =
          ((Fintype.card α : ℂ) * (Fintype.card α : ℂ) * (Fintype.card β : ℂ)) *
            partialTraceB' C ((a'₁, a₁), b₁) ((a'₂, a₂), b₂) := by
        simp only [Fintype.sum_prod_type, partialTraceB'_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
        ring
      rw [hsum, hcard_idx]
      field_simp [hdA, hdB]
    · rfl
  have hrep2 : ∀ p q : (α × α) × (β × β),
      replaceFrom (oneSlotSys α β) 2 C' (e p) (e q) =
        if p.2 = q.2 then
          (((Fintype.card β : ℂ) * (Fintype.card β : ℂ))⁻¹) * C.partialTraceRight p.1 q.1
        else 0 := fun ⟨⟨a'₁, a₁⟩, ⟨b₁, b'₁⟩⟩ ⟨⟨a'₂, a₂⟩, ⟨b₂, b'₂⟩⟩ ↦ by
    rw [replaceFrom_apply]
    have hcond :
        (∀ i : Fin 4, 2 ≤ i.1 → e ((a'₁, a₁), (b₁, b'₁)) i = e ((a'₂, a₂), (b₂, b'₂)) i) ↔
          (b₁, b'₁) = (b₂, b'₂) := by
      constructor
      · intro h
        exact Prod.ext (h ⟨2, by omega⟩ le_rfl)
          (h ⟨3, by omega⟩ (show 2 ≤ (⟨3, by omega⟩ : Fin 4).1 by decide))
      · intro h i hi
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        fin_cases i <;> simp_all [e, oneSlotEquiv] <;> rfl
    have hsp2 : ∀ p q : (α × α) × (β × β),
        e.symm (combSplice (oneSlotSys α β) 2 (e p) (e q)) = (p.1, q.2) := fun p q ↦ by
      simp only [e, oneSlotEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      rw [combSplice_lt _ _ _ (show (⟨0, by omega⟩ : Fin 4).1 < 2 by decide),
        combSplice_lt _ _ _ (show (⟨1, by omega⟩ : Fin 4).1 < 2 by decide),
        combSplice_ge _ _ _ (show 2 ≤ (⟨2, by omega⟩ : Fin 4).1 by decide),
        combSplice_ge _ _ _ (show 2 ≤ (⟨3, by omega⟩ : Fin 4).1 by decide)]
    simp only [hcond]
    split_ifs with hb
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [C', Matrix.reindex_apply, Matrix.submatrix_apply, hsp2]
      have hsum : (∑ _x : α × α, ∑ y : β × β, C ((a'₁, a₁), y) ((a'₂, a₂), y)) =
          ((Fintype.card α : ℂ) * (Fintype.card α : ℂ)) *
            C.partialTraceRight (a'₁, a₁) (a'₂, a₂) := by
        simp only [Matrix.partialTraceRight_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
      rw [hsum, hcard_idx]
      field_simp [hdA, hdB]
    · rfl
  have hrep1 : ∀ p q : (α × α) × (β × β),
      replaceFrom (oneSlotSys α β) 1 C' (e p) (e q) =
        if p.1.2 = q.1.2 ∧ p.2 = q.2 then
          (((Fintype.card α : ℂ) * (Fintype.card β : ℂ) * (Fintype.card β : ℂ))⁻¹) *
            ∑ a : α, ∑ b : β, ∑ b' : β, C ((p.1.1, a), (b, b')) ((q.1.1, a), (b, b'))
        else 0 := fun ⟨⟨a'₁, a₁⟩, ⟨b₁, b'₁⟩⟩ ⟨⟨a'₂, a₂⟩, ⟨b₂, b'₂⟩⟩ ↦ by
    rw [replaceFrom_apply]
    have hcond :
        (∀ i : Fin 4, 1 ≤ i.1 → e ((a'₁, a₁), (b₁, b'₁)) i = e ((a'₂, a₂), (b₂, b'₂)) i) ↔
          a₁ = a₂ ∧ (b₁, b'₁) = (b₂, b'₂) := by
      constructor
      · intro h
        exact ⟨h ⟨1, by omega⟩ le_rfl,
          Prod.ext (h ⟨2, by omega⟩ (show 1 ≤ (⟨2, by omega⟩ : Fin 4).1 by decide))
            (h ⟨3, by omega⟩ (show 1 ≤ (⟨3, by omega⟩ : Fin 4).1 by decide))⟩
      · rintro ⟨ha, hb⟩ i hi
        have h1 := congrArg Prod.fst hb
        have h2 := congrArg Prod.snd hb
        fin_cases i <;> simp_all [e, oneSlotEquiv] <;> rfl
    have hsp1 : ∀ p q : (α × α) × (β × β),
        e.symm (combSplice (oneSlotSys α β) 1 (e p) (e q)) = ((p.1.1, q.1.2), q.2) := fun p q ↦ by
      simp only [e, oneSlotEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      rw [combSplice_lt _ _ _ (show (⟨0, by omega⟩ : Fin 4).1 < 1 by decide),
        combSplice_ge _ _ _ (show 1 ≤ (⟨1, by omega⟩ : Fin 4).1 by decide),
        combSplice_ge _ _ _ (show 1 ≤ (⟨2, by omega⟩ : Fin 4).1 by decide),
        combSplice_ge _ _ _ (show 1 ≤ (⟨3, by omega⟩ : Fin 4).1 by decide)]
    simp only [hcond]
    split_ifs with h
    · rw [← Equiv.sum_comp e]
      simp only [C', Matrix.reindex_apply, Matrix.submatrix_apply, hsp1, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hcard_idx]
      field_simp [hdA, hdB]
    · rfl
  constructor
  · intro hC
    have hpos' : C'.PosSemidef := hC.posSemidef.submatrix e.symm
    have htr' : C'.trace = (evenDim (oneSlotSys α β) : ℂ) := by
      rw [heven]
      have htr_eq : C'.trace = C.trace := by
        simp only [C', Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp e.symm (fun p ↦ C p p)
      rw [htr_eq, hC.trace_eq]
    refine ⟨hpos', ⟨hpos'.isHermitian, fun k ↦ ?_⟩, htr'⟩
    fin_cases k
    · ext f g
      obtain ⟨p, rfl⟩ := e.surjective f
      obtain ⟨q, rfl⟩ := e.surjective g
      change replaceFrom (oneSlotSys α β) 1 C' (e p) (e q) =
        replaceFrom (oneSlotSys α β) 0 C' (e p) (e q)
      rw [hrep1, replaceFrom_zero, htr', heven]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, e.injective.eq_iff]
      have hsum_ab : (∑ a : α, ∑ b : β, ∑ b' : β, C ((p.1.1, a), (b, b')) ((q.1.1, a), (b, b'))) =
          if p.1.1 = q.1.1 then (Fintype.card β : ℂ) else 0 := by
        have hswap : (∑ a : α, ∑ b : β, ∑ b' : β, C ((p.1.1, a), (b, b')) ((q.1.1, a), (b, b'))) =
            ∑ b : β, partialTraceAB' C (p.1.1, b) (q.1.1, b) := by
          simp only [partialTraceAB'_apply]
          rw [Finset.sum_comm]
        rw [hswap, hC.norm]
        simp only [Matrix.one_apply]
        by_cases hpa : p.1.1 = q.1.1 <;> simp [hpa]
      rw [hsum_ab, hcard_idx]
      by_cases h1 : p.1.2 = q.1.2 ∧ p.2 = q.2
      · by_cases h0 : p.1.1 = q.1.1
        · have hpq : p = q := Prod.ext (Prod.ext h0 h1.1) h1.2
          subst hpq
          simp only [and_self, ↓reduceIte, mul_one]
          field_simp [hdA, hdB]
        · have hpq : p ≠ q := fun h ↦ h0 (by rw [h])
          simp [h1, h0, hpq]
      · have hpq : p ≠ q := fun h ↦ h1 (by rw [h]; exact ⟨rfl, rfl⟩)
        simp [h1, hpq]
    · ext f g
      obtain ⟨p, rfl⟩ := e.surjective f
      obtain ⟨q, rfl⟩ := e.surjective g
      change replaceFrom (oneSlotSys α β) 3 C' (e p) (e q) =
        replaceFrom (oneSlotSys α β) 2 C' (e p) (e q)
      rw [hrep3, hrep2]
      have hc := congrFun (congrFun hC.causal (p.1, p.2.1)) (q.1, q.2.1)
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hc
      rw [hc]
      by_cases hb' : p.2.2 = q.2.2 <;> by_cases hb : p.2.1 = q.2.1
      · have hp2 : p.2 = q.2 := Prod.ext hb hb'
        simp only [hp2, ↓reduceIte, mul_one]
        field_simp [hdB]
      · have hp2 : p.2 ≠ q.2 := fun h ↦ hb (congrArg Prod.fst h)
        simp [hb', hb, hp2]
      · have hp2 : p.2 ≠ q.2 := fun h ↦ hb' (congrArg Prod.snd h)
        simp [hb', hp2]
      · have hp2 : p.2 ≠ q.2 := fun h ↦ hb' (congrArg Prod.snd h)
        simp [hb', hp2]
  · intro hC'
    have hpos : C.PosSemidef := by
      have hsub : C = Matrix.submatrix C' e e := by
        ext p q; simp [C']
      rw [hsub]
      exact hC'.posSemidef.submatrix e
    have hcausal : partialTraceB' C =
        C.partialTraceRight ⊗ₖ (((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ)) := by
      obtain ⟨b'₀⟩ := ‹Nonempty β›
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have h := congrFun (congrFun (hC'.causal.2 ⟨1, by omega⟩)
        (e (a₁, (b₁, b'₀)))) (e (a₂, (b₂, b'₀)))
      change replaceFrom (oneSlotSys α β) 3 C' (e (a₁, (b₁, b'₀))) (e (a₂, (b₂, b'₀))) =
        replaceFrom (oneSlotSys α β) 2 C' (e (a₁, (b₁, b'₀))) (e (a₂, (b₂, b'₀))) at h
      rw [hrep3, hrep2] at h
      simp only [↓reduceIte, Prod.mk.injEq, and_true] at h
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hb : b₁ = b₂
      · simp only [hb, ↓reduceIte, mul_one] at h ⊢
        have hmul := congrArg (fun z : ℂ ↦ (Fintype.card β : ℂ) * z) h
        field_simp [hdB] at hmul ⊢
        linear_combination hmul
      · simp only [hb, ↓reduceIte, mul_zero] at h ⊢
        exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hdB)
    have hnorm : partialTraceAB' C = 1 := by
      obtain ⟨a₀⟩ := ‹Nonempty α›
      obtain ⟨b₀⟩ := ‹Nonempty β›
      have hptAB : ∀ a'₁ a'₂ b₁ b₂,
          partialTraceAB' C (a'₁, b₁) (a'₂, b₂) =
            if b₁ = b₂ then
              ((Fintype.card β : ℂ)⁻¹) *
                ∑ a : α, ∑ b : β, ∑ b' : β, C ((a'₁, a), (b, b')) ((a'₂, a), (b, b'))
            else 0 := fun a'₁ a'₂ b₁ b₂ ↦ by
        have h1 : partialTraceAB' C (a'₁, b₁) (a'₂, b₂) =
            ∑ a : α, partialTraceB' C ((a'₁, a), b₁) ((a'₂, a), b₂) := by
          simp [partialTraceAB'_apply, partialTraceB'_apply]
        rw [h1, hcausal]
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.partialTraceRight_apply, Fintype.sum_prod_type]
        by_cases hb : b₁ = b₂
        · simp only [hb, ↓reduceIte, mul_one]
          rw [← Finset.sum_mul, mul_comm]
        · simp [hb]
      ext ⟨a'₁, b₁⟩ ⟨a'₂, b₂⟩
      rw [hptAB, Matrix.one_apply]
      have h0 := congrFun (congrFun (hC'.causal.2 ⟨0, by omega⟩)
        (e ((a'₁, a₀), (b₀, b₀)))) (e ((a'₂, a₀), (b₀, b₀)))
      change
        replaceFrom (oneSlotSys α β) 1 C' (e ((a'₁, a₀), (b₀, b₀))) (e ((a'₂, a₀), (b₀, b₀))) =
        replaceFrom (oneSlotSys α β) 0 C' (e ((a'₁, a₀), (b₀, b₀))) (e ((a'₂, a₀), (b₀, b₀))) at h0
      rw [hrep1, replaceFrom_zero, hC'.trace_eq, heven, hcard_idx] at h0
      simp only [and_self, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        e.injective.eq_iff, Prod.mk.injEq, and_true] at h0
      by_cases hb : b₁ = b₂
      · by_cases ha : a'₁ = a'₂
        · simp only [hb, ha, ↓reduceIte, mul_one] at h0 ⊢
          have hmul :=
            congrArg (fun z : ℂ ↦ (Fintype.card α : ℂ) * (Fintype.card β : ℂ) * z) h0
          field_simp [hdA, hdB] at hmul ⊢
          linear_combination hmul
        · simp only [hb, ha, ↓reduceIte, mul_zero] at h0 ⊢
          have hne :
              ((Fintype.card α : ℂ) * (Fintype.card β : ℂ) * (Fintype.card β : ℂ))⁻¹ ≠ 0 :=
            inv_ne_zero (mul_ne_zero (mul_ne_zero hdA hdB) hdB)
          rw [(mul_eq_zero.mp h0).resolve_left hne, mul_zero]
          simp [ha]
      · simp [hb]
    exact ⟨hpos, hcausal, hnorm⟩

/-- Exact equivalence between the 1-slot `baseNorm1` and the `n = 1` specialization of
`combBaseNorm`. -/
theorem baseNorm1_eq_combBaseNorm [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    baseNorm1 C =
      combBaseNorm (oneSlotSys α β)
        (Matrix.reindex (oneSlotEquiv α β) (oneSlotEquiv α β) C) := by
  let e := oneSlotEquiv α β
  rw [baseNorm1_eq_sInf, combBaseNorm_eq_sInf]
  congr 1
  ext r
  constructor
  · rintro ⟨α₁, α₂, C₁, C₂, hα₁, hα₂, hC₁, hC₂, hEq, rfl⟩
    refine ⟨α₁, α₂, Matrix.reindex e e C₁, Matrix.reindex e e C₂, hα₁, hα₂,
      (isQuantumComb1_iff_isQuantumComb C₁).mp hC₁,
      (isQuantumComb1_iff_isQuantumComb C₂).mp hC₂, ?_, rfl⟩
    rw [hEq]
    ext f g
    simp [e]
  · rintro ⟨α₁, α₂, C₁', C₂', hα₁, hα₂, hC₁', hC₂', hEq, rfl⟩
    let C₁ := Matrix.reindex e.symm e.symm C₁'
    let C₂ := Matrix.reindex e.symm e.symm C₂'
    have hre₁ : Matrix.reindex e e C₁ = C₁' := by ext f g; simp [C₁]
    have hre₂ : Matrix.reindex e e C₂ = C₂' := by ext f g; simp [C₂]
    refine ⟨α₁, α₂, C₁, C₂, hα₁, hα₂,
      (isQuantumComb1_iff_isQuantumComb C₁).mpr (by rwa [hre₁]),
      (isQuantumComb1_iff_isQuantumComb C₂).mpr (by rwa [hre₂]), ?_, rfl⟩
    ext p q
    have h := congrFun (congrFun hEq (e p)) (e q)
    simpa [C₁, C₂, e] using h

/-- Concrete non-degenerate witness for Lemma 2 on a 1-slot qubit comb (`Fin 2`, `Fin 2`). -/
theorem combBaseNorm_eq_combDiamondNorm_nonvacuity :
    let Sys := oneSlotSys (Fin 2) (Fin 2)
    let C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ :=
      ((oddDim Sys : ℂ)⁻¹) • (1 : Matrix (CombIdx Sys) (CombIdx Sys) ℂ)
    IsVirtualComb Sys C ∧ combBaseNorm Sys C = combDiamondNorm Sys C := by
  let Sys := oneSlotSys (Fin 2) (Fin 2)
  let C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ :=
    ((oddDim Sys : ℂ)⁻¹) • (1 : Matrix (CombIdx Sys) (CombIdx Sys) ℂ)
  have hQ : IsQuantumComb Sys C := isQuantumComb_maximallyMixed Sys
  have hV : IsVirtualComb Sys C :=
    (isVirtualComb_iff_decomp Sys C).mpr
      ⟨1, 0, C, C, zero_le_one, le_refl 0, by norm_num, hQ, hQ, by simp⟩
  exact ⟨hV, combBaseNorm_eq_combDiamondNorm Sys hV⟩

end OneSlotBridge

end Papers.arxiv_2602_05828
