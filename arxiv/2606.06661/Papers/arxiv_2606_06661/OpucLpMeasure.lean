module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Denisov, "Convergence of sparse
   square-summable NLFT", arXiv:2606.06661 (2026-06-08), https://arxiv.org/abs/2606.06661.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06661.OpucBridge

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Absolute Continuity of Sparse OPUC Measures and $L^p(\mathbb{T}, m)$ Convergence

Weak-$L^2(\mathbb{T}, m)$ sequential compactness of Bernstein–Szegő densities, moment-matching
identification of the orthogonality measure `σ` as `circleHaar.withDensity (ENNReal.ofReal ∘ w)`,
$L^p(\mathbb{T}, m)$ regularity of `w`, and $L^p(\mathbb{T}, m)$ convergence of $\phi_n^*(z,\sigma)$
and $\Phi_n^*(z,\sigma)$ for arbitrary $p \in [2, \infty)$ from Sergey A. Denisov,
*Convergence of sparse square-summable NLFT* (`arXiv:2606.06661`,
`NLFT-sparse-corrected.tex`).

## Main declarations

* `opuc_star_tendsto_eLpNorm_circle`: $L^p(\mathrm{Circle}, \mathrm{circleHaar})$ convergence
  (`2 ≤ p < ∞`) of `(opucOrthonormalStar σ k).eval` and `(opucPhiStar σ k).eval`.
* `opuc_sparse_ac_measure_and_lp_tendsto`, `opuc_sparse_ac_measure_and_lp_tendsto_of_pos`:
  Final Theorem (`lines 445–463`), establishing `dσ = w dm` with `0 ≤ w` and
  `w ∈ L^p(circleHaar)` for all `p ∈ [2, ∞)`, together with
  $L^p(\mathrm{Circle}, \mathrm{circleHaar})$ convergence of $\{\phi_n^*\}$ and $\{\Phi_n^*\}$.

## Source correspondence

* `NLFT-sparse-corrected.tex`:
  - Final Theorem (`lines 445–446`, proved `lines 452–463`):
    `opuc_star_tendsto_eLpNorm_circle`, `opuc_sparse_ac_measure_and_lp_tendsto`,
    `opuc_sparse_ac_measure_and_lp_tendsto_of_pos`.
-/

public section

namespace Papers.arxiv_2606_06661

open Filter MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal Finset NNReal Real Topology

variable {n : ℕ → ℕ} {q : ℝ}

/-! ### Section 1: $L^p(\mathbb{T}, m)$ Convergence of Reversed Sparse OPUC -/

section OpucLpConvergence

/-- $L^p(\mathrm{Circle}, \mathrm{circleHaar})$ convergence (`2 ≤ p < ∞`) of the reversed
orthonormal polynomials `(opucOrthonormalStar σ k).eval` and reversed monic polynomials
`(opucPhiStar σ k).eval` under the sparse $\ell^2$ Verblunsky hypothesis (`lines 445–463`). -/
theorem opuc_star_tendsto_eLpNorm_circle (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1)
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hγ_on : ∀ j : ℕ, opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0)
    {p : ℝ} (hp : 2 ≤ p) :
    (∃ phiStarLim : Circle → ℂ,
      MemLp phiStarLim (ENNReal.ofReal p) circleHaar ∧
      Tendsto (fun k : ℕ ↦
          eLpNorm (fun z : Circle ↦ (opucOrthonormalStar σ k).eval (z : ℂ) - phiStarLim z)
            (ENNReal.ofReal p) circleHaar)
        atTop (𝓝 0)) ∧
    (∃ monicStarLim : Circle → ℂ,
      MemLp monicStarLim (ENNReal.ofReal p) circleHaar ∧
      Tendsto (fun k : ℕ ↦
          eLpNorm (fun z : Circle ↦ (opucPhiStar σ k).eval (z : ℂ) - monicStarLim z)
            (ENNReal.ofReal p) circleHaar)
        atTop (𝓝 0)) := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he_eq : (e : UnitAddCircle → Circle) = AddCircle.toCircle :=
    funext fun x ↦ AddCircle.homeomorphCircle_apply one_ne_zero x
  have hmp : MeasurePreserving (AddCircle.toCircle (T := 1)) AddCircle.haarAddCircle circleHaar :=
    measurePreserving_toCircle_circleHaar
  have hemb : MeasurableEmbedding (AddCircle.toCircle (T := 1)) := by
    rw [← he_eq]
    exact e.toMeasurableEquiv.measurableEmbedding
  have hδ_le_one : ∀ j : ℕ, ‖δ j‖ ≤ 1 := fun j ↦ (hδ_lt j).le
  obtain ⟨ha_mem, hb_mem, ha_conv, hb_conv⟩ :=
    unnormAStar_unnormB_tendsto_eLpNorm (ε := 1) (by norm_num) hn hδ_l2 hδ_le_one hp
  simp only [Complex.ofReal_one] at ha_mem hb_mem ha_conv hb_conv
  let aLim : Circle → ℂ := fun z ↦ limFunA 1 n δ (e.symm z)
  let bLim : Circle → ℂ := fun z ↦ limFunB 1 n δ (e.symm z)
  have ha_comp : aLim ∘ AddCircle.toCircle = limFunA 1 n δ := by
    ext x
    have hsymm : e.symm (AddCircle.toCircle x) = x := by
      rw [← he_eq]
      exact e.symm_apply_apply x
    simp [aLim, hsymm]
  have hb_comp : bLim ∘ AddCircle.toCircle = limFunB 1 n δ := by
    ext x
    have hsymm : e.symm (AddCircle.toCircle x) = x := by
      rw [← he_eq]
      exact e.symm_apply_apply x
    simp [bLim, hsymm]
  have haLim_mem : MemLp aLim (ENNReal.ofReal p) circleHaar := by
    rw [← hmp.map_eq, hemb.memLp_map_measure_iff, ha_comp]
    exact ha_mem
  have hbLim_mem : MemLp bLim (ENNReal.ofReal p) circleHaar := by
    rw [← hmp.map_eq, hemb.memLp_map_measure_iff, hb_comp]
    exact hb_mem
  have hcontA (k : ℕ) : Continuous (fun z : Circle ↦ unnormAStar 1 (sparseSeq n δ) k (z : ℂ)) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hconst : (fun z : Circle ↦ unnormAStar 1 (sparseSeq n δ) ((0 : ℕ) : ℤ) (z : ℂ)) =
          fun _ ↦ (1 : ℂ) := by
        ext z
        rw [Nat.cast_zero, unnormAStar_circle, unnormA_def, unnormTransfer_le_zero _ _ le_rfl]
        simp
      rw [hconst]
      exact continuous_const
    · let j := lacunaryIdx n k
      have heq : (fun z : Circle ↦ unnormAStar 1 (sparseSeq n δ) k (z : ℂ)) =
          fun z : Circle ↦ (alphaPoly 1 n δ j).eval (z : ℂ) := by
        ext z
        have htr := unnormTransfer_sparseSeq_eq_lacunaryIdx hn (1 : ℂ) δ
          (Nat.pos_of_ne_zero hk0) (z : ℂ)
        have hA : unnormAStar 1 (sparseSeq n δ) (k : ℤ) (z : ℂ) =
            unnormAStar 1 (sparseSeq n δ) (n j) (z : ℂ) := by
          rw [unnormAStar_circle, unnormAStar_circle, unnormA_def, unnormA_def, htr]
        have heval := eval_alphaPoly_circle (ε := (1 : ℝ)) (by norm_num) hn δ j z
        simp only [Complex.ofReal_one] at heval
        rw [hA, heval]
      rw [heq]
      exact (alphaPoly 1 n δ j).continuous.comp continuous_subtype_val
  have hcontB (k : ℕ) : Continuous (fun z : Circle ↦ unnormB 1 (sparseSeq n δ) k (z : ℂ)) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hconst : (fun z : Circle ↦ unnormB 1 (sparseSeq n δ) ((0 : ℕ) : ℤ) (z : ℂ)) =
          fun _ ↦ (0 : ℂ) := by
        ext z
        rw [Nat.cast_zero, unnormB_def, unnormTransfer_le_zero _ _ le_rfl]
        simp
      rw [hconst]
      exact continuous_const
    · let j := lacunaryIdx n k
      have heq : (fun z : Circle ↦ unnormB 1 (sparseSeq n δ) k (z : ℂ)) =
          fun z : Circle ↦ (betaPoly 1 n δ j).eval (z : ℂ) := by
        ext z
        have htr := unnormTransfer_sparseSeq_eq_lacunaryIdx hn (1 : ℂ) δ
          (Nat.pos_of_ne_zero hk0) (z : ℂ)
        have hB : unnormB 1 (sparseSeq n δ) (k : ℤ) (z : ℂ) =
            unnormB 1 (sparseSeq n δ) (n j) (z : ℂ) := by
          rw [unnormB_def, unnormB_def, htr]
        have heval := eval_betaPoly_circle (ε := (1 : ℝ)) (by norm_num) hn δ j z
        simp only [Complex.ofReal_one] at heval
        rw [hB, heval]
      rw [heq]
      exact (betaPoly 1 n δ j).continuous.comp continuous_subtype_val
  have ha_conv_c : Tendsto (fun k : ℕ ↦
      eLpNorm (fun z : Circle ↦ unnormAStar 1 (sparseSeq n δ) k (z : ℂ) - aLim z)
        (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) := by
    refine ha_conv.congr fun k ↦ ?_
    rw [← hmp.map_eq]
    rw [eLpNorm_map_measure _ hemb.measurable.aemeasurable]
    · congr 1
      ext x
      have hsymm : e.symm (AddCircle.toCircle x) = x := by
        rw [← he_eq]
        exact e.symm_apply_apply x
      simp [aLim, hsymm]
    · rw [hmp.map_eq]
      exact (hcontA k).aestronglyMeasurable.sub haLim_mem.aestronglyMeasurable
  have hb_conv_c : Tendsto (fun k : ℕ ↦
      eLpNorm (fun z : Circle ↦ unnormB 1 (sparseSeq n δ) k (z : ℂ) - bLim z)
        (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) := by
    refine hb_conv.congr fun k ↦ ?_
    rw [← hmp.map_eq]
    rw [eLpNorm_map_measure _ hemb.measurable.aemeasurable]
    · congr 1
      ext x
      have hsymm : e.symm (AddCircle.toCircle x) = x := by
        rw [← he_eq]
        exact e.symm_apply_apply x
      simp [bLim, hsymm]
    · rw [hmp.map_eq]
      exact (hcontB k).aestronglyMeasurable.sub hbLim_mem.aestronglyMeasurable
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcoe_meas : AEStronglyMeasurable (fun z : Circle ↦ (z : ℂ)) circleHaar :=
    (continuous_subtype_val : Continuous fun z : Circle ↦ (z : ℂ)).aestronglyMeasurable
  let monicLim : Circle → ℂ := fun z ↦ aLim z - (z : ℂ) * bLim z
  have hzb_mem : MemLp (fun z : Circle ↦ (z : ℂ) * bLim z) (ENNReal.ofReal p) circleHaar := by
    rw [MemLp]
    have heq_norm :
        eLpNorm (fun z : Circle ↦ (z : ℂ) * bLim z) (ENNReal.ofReal p) circleHaar =
          eLpNorm bLim (ENNReal.ofReal p) circleHaar :=
      eLpNorm_congr_norm_ae
        (hcoe_meas.mul hbLim_mem.aestronglyMeasurable)
        hbLim_mem.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ by simp [Circle.norm_coe])
    rw [heq_norm]
    exact hbLim_mem.eLpNorm_lt_top
  have hmonic_mem : MemLp monicLim (ENNReal.ofReal p) circleHaar := haLim_mem.sub hzb_mem
  have hmonic_succ_conv : Tendsto (fun k : ℕ ↦
      eLpNorm (fun z : Circle ↦ (opucPhiStar σ (k + 1)).eval (z : ℂ) - monicLim z)
        (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k : ℕ ↦
        eLpNorm (fun z : Circle ↦ unnormAStar 1 (sparseSeq n δ) k (z : ℂ) - aLim z)
          (ENNReal.ofReal p) circleHaar +
        eLpNorm (fun z : Circle ↦ unnormB 1 (sparseSeq n δ) k (z : ℂ) - bLim z)
          (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) := by
      simpa only [zero_add] using ha_conv_c.add hb_conv_c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall fun k ↦ ?_)
    have heq :
        (fun z : Circle ↦ (opucPhiStar σ (k + 1)).eval (z : ℂ) - monicLim z) =
        (fun z : Circle ↦ unnormAStar 1 (sparseSeq n δ) k (z : ℂ) - aLim z) +
        (fun z : Circle ↦ -((z : ℂ) * (unnormB 1 (sparseSeq n δ) k (z : ℂ) - bLim z))) := by
      ext z
      dsimp only [Pi.add_apply, monicLim]
      rw [opucPhiStar_succ_eval_eq hn δ hsupp hγ_on hγ_off k z]
      ring
    have hneg_z :
        eLpNorm (fun z : Circle ↦ -((z : ℂ) * (unnormB 1 (sparseSeq n δ) k (z : ℂ) - bLim z)))
          (ENNReal.ofReal p) circleHaar =
        eLpNorm (fun z : Circle ↦ unnormB 1 (sparseSeq n δ) k (z : ℂ) - bLim z)
          (ENNReal.ofReal p) circleHaar :=
      eLpNorm_congr_norm_ae
        ((hcoe_meas.mul
          ((hcontB k).aestronglyMeasurable.sub hbLim_mem.aestronglyMeasurable)).neg)
        ((hcontB k).aestronglyMeasurable.sub hbLim_mem.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z ↦ by simp [Circle.norm_coe])
    rw [heq]
    exact (eLpNorm_add_le hp_ge1).trans_eq (by rw [hneg_z])
  have hmonic_conv : Tendsto (fun k : ℕ ↦
      eLpNorm (fun z : Circle ↦ (opucPhiStar σ k).eval (z : ℂ) - monicLim z)
        (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hmonic_succ_conv
  obtain ⟨C, _, hC⟩ := tendsto_su11NormProd hn hδ_l2 hδ_lt
  have hC_complex : Tendsto (fun k : ℕ ↦ (su11NormProd (sparseSeq n δ) k : ℂ)) atTop (𝓝 (C : ℂ)) :=
    (Complex.continuous_ofReal.tendsto C).comp hC
  let phiLim : Circle → ℂ := fun z ↦ (C : ℂ) * monicLim z
  have hphi_mem : MemLp phiLim (ENNReal.ofReal p) circleHaar := hmonic_mem.const_mul (C : ℂ)
  have hphi_succ_conv : Tendsto (fun k : ℕ ↦
      eLpNorm (fun z : Circle ↦ (opucOrthonormalStar σ (k + 1)).eval (z : ℂ) - phiLim z)
        (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun k : ℕ ↦
        eLpNorm (fun z : Circle ↦ (su11NormProd (sparseSeq n δ) k : ℂ) *
          ((opucPhiStar σ (k + 1)).eval (z : ℂ) - monicLim z))
          (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) := by
      have hnorm_C : Tendsto (fun k : ℕ ↦ ‖(su11NormProd (sparseSeq n δ) k : ℂ)‖ₑ) atTop
          (𝓝 ‖(C : ℂ)‖ₑ) :=
        (continuous_eNorm.tendsto (C : ℂ)).comp hC_complex
      have hmul := ENNReal.Tendsto.mul hnorm_C (Or.inr ENNReal.zero_ne_top) hmonic_succ_conv
        (Or.inr eNorm_ne_top)
      rw [mul_zero] at hmul
      refine hmul.congr fun k ↦ ?_
      have hsmul : (fun z : Circle ↦ (su11NormProd (sparseSeq n δ) k : ℂ) *
          ((opucPhiStar σ (k + 1)).eval (z : ℂ) - monicLim z)) =
          (su11NormProd (sparseSeq n δ) k : ℂ) •
            fun z : Circle ↦ (opucPhiStar σ (k + 1)).eval (z : ℂ) - monicLim z := rfl
      rw [hsmul, eLpNorm_const_smul]
    have hterm2 : Tendsto (fun k : ℕ ↦
        eLpNorm (fun z : Circle ↦ ((su11NormProd (sparseSeq n δ) k : ℂ) - (C : ℂ)) * monicLim z)
          (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) := by
      have hdiff_tendsto : Tendsto (fun k : ℕ ↦ (su11NormProd (sparseSeq n δ) k : ℂ) - (C : ℂ))
          atTop (𝓝 0) := sub_self (C : ℂ) ▸ hC_complex.sub tendsto_const_nhds
      have hnorm_diff : Tendsto (fun k : ℕ ↦ ‖(su11NormProd (sparseSeq n δ) k : ℂ) - (C : ℂ)‖ₑ)
          atTop (𝓝 0) := by
        have h0 : ‖(0 : ℂ)‖ₑ = 0 := eNorm_zero
        exact h0 ▸ (continuous_eNorm.tendsto (0 : ℂ)).comp hdiff_tendsto
      have hmul := ENNReal.Tendsto.mul hnorm_diff (Or.inr hmonic_mem.eLpNorm_ne_top)
        tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
      rw [zero_mul] at hmul
      refine hmul.congr fun k ↦ ?_
      have hsmul :
          (fun z : Circle ↦ ((su11NormProd (sparseSeq n δ) k : ℂ) - (C : ℂ)) * monicLim z) =
            ((su11NormProd (sparseSeq n δ) k : ℂ) - (C : ℂ)) • monicLim := rfl
      rw [hsmul, eLpNorm_const_smul]
    have hsum : Tendsto (fun k : ℕ ↦
        eLpNorm (fun z : Circle ↦ (su11NormProd (sparseSeq n δ) k : ℂ) *
          ((opucPhiStar σ (k + 1)).eval (z : ℂ) - monicLim z))
          (ENNReal.ofReal p) circleHaar +
        eLpNorm (fun z : Circle ↦ ((su11NormProd (sparseSeq n δ) k : ℂ) - (C : ℂ)) * monicLim z)
          (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) := by
      simpa only [zero_add] using hterm1.add hterm2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall fun k ↦ ?_)
    have heq :
        (fun z : Circle ↦ (opucOrthonormalStar σ (k + 1)).eval (z : ℂ) - phiLim z) =
        (fun z : Circle ↦ (su11NormProd (sparseSeq n δ) k : ℂ) *
          ((opucPhiStar σ (k + 1)).eval (z : ℂ) - monicLim z)) +
        (fun z : Circle ↦ ((su11NormProd (sparseSeq n δ) k : ℂ) - (C : ℂ)) * monicLim z) := by
      ext z
      dsimp only [Pi.add_apply, phiLim, monicLim]
      rw [opucOrthonormalStar_succ_eval_eq hn δ hsupp hγ_on hγ_off k z,
        opucPhiStar_succ_eval_eq hn δ hsupp hγ_on hγ_off k z]
      ring
    rw [heq]
    exact eLpNorm_add_le hp_ge1
  have hphi_conv : Tendsto (fun k : ℕ ↦
      eLpNorm (fun z : Circle ↦ (opucOrthonormalStar σ k).eval (z : ℂ) - phiLim z)
        (ENNReal.ofReal p) circleHaar) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hphi_succ_conv
  exact ⟨⟨phiLim, hphi_mem, hphi_conv⟩, ⟨monicLim, hmonic_mem, hmonic_conv⟩⟩

end OpucLpConvergence

/-! ### Section 2: Absolute Continuity of `σ` and Final Theorem (`lines 445–463`) -/

section FinalTheorem

private theorem exists_weakL2_limit_bernsteinSzegoDensity
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hbdd : ∀ p : ℝ, 1 ≤ p → ∃ M : ℝ≥0, ∀ k : ℕ,
      eLpNorm (fun z : Circle ↦ bernsteinSzegoDensity σ (k + 1) (z : ℂ))
        (ENNReal.ofReal p) circleHaar ≤ M) :
    ∃ (wLp : Lp ℝ 2 circleHaar) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ g : Lp ℝ 2 circleHaar,
        Tendsto (fun m : ℕ ↦ inner ℝ
          ((bernsteinSzegoDensity_memLp hsupp (φ m + 1) 2).toLp
            (fun z : Circle ↦ bernsteinSzegoDensity σ (φ m + 1) (z : ℂ))) g)
          atTop (𝓝 (inner ℝ wLp g))) ∧
      (∀ᵐ z : Circle ∂circleHaar, 0 ≤ (wLp : Circle → ℝ) z) := by
  let H := Lp ℝ 2 circleHaar
  let f : ℕ → H := fun k ↦
    (bernsteinSzegoDensity_memLp hsupp (k + 1) 2).toLp
      (fun z : Circle ↦ bernsteinSzegoDensity σ (k + 1) (z : ℂ))
  let M : Submodule ℝ (Lp ℝ 2 circleHaar) := (Submodule.span ℝ (Set.range f)).topologicalClosure
  have : IsClosed (M : Set (Lp ℝ 2 circleHaar)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : TopologicalSpace.SeparableSpace M :=
    ((Set.countable_range f).isSeparable.span.closure).separableSpace
  let fM : ℕ → M := fun k ↦
    ⟨f k, Submodule.le_topologicalClosure (Submodule.span ℝ (Set.range f))
      (Submodule.subset_span ⟨k, rfl⟩)⟩
  obtain ⟨M₂, hM₂⟩ := hbdd 2 (by norm_num)
  have hf_norm : ∀ k : ℕ, ‖fM k‖ ≤ (M₂ : ℝ) := fun k ↦ by
    change ‖f k‖ ≤ (M₂ : ℝ)
    rw [Lp.norm_toLp]
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    have hle := hM₂ k
    rw [h2] at hle
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.coe_toReal (r := M₂))
  let y : ℕ → WeakDual ℝ M :=
    fun k ↦ WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ M (fM k))
  have hy_mem : ∀ k : ℕ,
      y k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ M) (M₂ : ℝ) :=
    fun k ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      change ‖WeakDual.toStrongDual (y k)‖ ≤ (M₂ : ℝ)
      have hto : WeakDual.toStrongDual (y k) = InnerProductSpace.toDual ℝ M (fM k) :=
        LinearEquiv.apply_symm_apply _ _
      rw [hto, LinearIsometryEquiv.norm_map]
      exact hf_norm k
  obtain ⟨y_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ M (0 : StrongDual ℝ M) (M₂ : ℝ) hy_mem
  let wM : M := (InnerProductSpace.toDual ℝ M).symm (WeakDual.toStrongDual y_lim)
  let wLp : H := (wM : H)
  have hweak_inner : ∀ g : H,
      Tendsto (fun m : ℕ ↦ inner ℝ (f (φ m)) g) atTop (𝓝 (inner ℝ wLp g)) := fun g ↦ by
    let gM : M := M.orthogonalProjectionOnto g
    have hproj (x : M) : inner ℝ (x : H) g = inner ℝ x gM := by
      have horth : inner ℝ (x : H) (g - M.starProjection g) = 0 :=
        Submodule.inner_right_of_mem_orthogonal x.2 (Submodule.sub_starProjection_mem_orthogonal g)
      have hsub : (gM : H) = M.starProjection g := rfl
      rw [← sub_add_cancel g (gM : H), inner_add_right, hsub, horth, zero_add]
      rfl
    have hev : Tendsto (fun m : ℕ ↦ y (φ m) gM) atTop (𝓝 (y_lim gM)) :=
      ((WeakBilin.eval_continuous _ gM).tendsto y_lim).comp hφ_lim
    have hlim_eq : inner ℝ wLp g = y_lim gM := by
      rw [hproj wM]
      change inner ℝ wM gM = (WeakDual.toStrongDual y_lim) gM
      have hto : WeakDual.toStrongDual y_lim = InnerProductSpace.toDual ℝ M wM :=
        (LinearIsometryEquiv.apply_symm_apply _ _).symm
      rw [hto, InnerProductSpace.toDual_apply_apply]
    rw [hlim_eq]
    refine hev.congr fun m ↦ ?_
    rw [hproj (fM (φ m))]
    change (WeakDual.toStrongDual (y (φ m))) gM = inner ℝ (fM (φ m)) gM
    have hto : WeakDual.toStrongDual (y (φ m)) = InnerProductSpace.toDual ℝ M (fM (φ m)) :=
      LinearEquiv.apply_symm_apply _ _
    rw [hto, InnerProductSpace.toDual_apply_apply]
  have hwLp_nonneg : ∀ᵐ z : Circle ∂circleHaar, 0 ≤ (wLp : Circle → ℝ) z := by
    let s_neg : Set Circle := {z : Circle | (wLp : Circle → ℝ) z < 0}
    have hs_neg : MeasurableSet s_neg :=
      measurableSet_lt (Lp.stronglyMeasurable wLp).measurable measurable_const
    let g_neg : H := indicatorConstLp 2 hs_neg (measure_ne_top circleHaar s_neg) (1 : ℝ)
    have hlim_neg :
        Tendsto (fun m : ℕ ↦ inner ℝ g_neg (f (φ m))) atTop (𝓝 (inner ℝ g_neg wLp)) := by
      rw [real_inner_comm]
      exact (hweak_inner g_neg).congr fun m ↦ real_inner_comm _ _
    have hinner_f (m : ℕ) : 0 ≤ inner ℝ g_neg (f (φ m)) := by
      rw [MeasureTheory.L2.inner_indicatorConstLp_one hs_neg (measure_ne_top circleHaar s_neg)]
      have hae : (f (φ m) : Circle → ℝ) =ᵐ[circleHaar.restrict s_neg]
          fun z : Circle ↦ bernsteinSzegoDensity σ (φ m + 1) (z : ℂ) :=
        ae_restrict_of_ae ((bernsteinSzegoDensity_memLp hsupp (φ m + 1) 2).coeFn_toLp)
      rw [integral_congr_ae hae]
      refine setIntegral_nonneg hs_neg fun z _ ↦ ?_
      rw [bernsteinSzegoDensity_def]; positivity
    have hset_ge : 0 ≤ ∫ z in s_neg, (wLp : Circle → ℝ) z ∂circleHaar := by
      rw [← MeasureTheory.L2.inner_indicatorConstLp_one hs_neg (measure_ne_top circleHaar s_neg)]
      exact ge_of_tendsto' hlim_neg hinner_f
    have hset_le : ∫ z in s_neg, (wLp : Circle → ℝ) z ∂circleHaar ≤ 0 :=
      setIntegral_nonpos hs_neg fun z hz ↦ (le_of_lt hz)
    have hset_eq0 : ∫ z in s_neg, -(wLp : Circle → ℝ) z ∂circleHaar = 0 := by
      rw [integral_neg]; linarith
    have hint_neg_on : IntegrableOn (fun z : Circle ↦ -(wLp : Circle → ℝ) z) s_neg circleHaar :=
      (((Lp.memLp wLp).integrable (by norm_num)).neg).integrableOn
    have hae_zero : (fun z : Circle ↦ -(wLp : Circle → ℝ) z) =ᵐ[circleHaar.restrict s_neg] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem hs_neg fun z hz ↦ by
          have hlt : (wLp : Circle → ℝ) z < 0 := hz
          dsimp only [Pi.zero_apply]
          linarith)
        hint_neg_on).mp hset_eq0
    rw [EventuallyEq, ae_restrict_iff' hs_neg] at hae_zero
    filter_upwards [hae_zero] with z hz
    by_contra hnot
    push Not at hnot
    have h0 := hz hnot
    dsimp only [Pi.zero_apply] at h0
    linarith
  exact ⟨wLp, φ, hφ_mono, hweak_inner, hwLp_nonneg⟩

private theorem exists_ac_density_of_bddAbove_bernsteinSzegoDensity
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hbdd : ∀ p : ℝ, 1 ≤ p → ∃ M : ℝ≥0, ∀ k : ℕ,
      eLpNorm (fun z : Circle ↦ bernsteinSzegoDensity σ (k + 1) (z : ℂ))
        (ENNReal.ofReal p) circleHaar ≤ M) :
    ∃ w : Circle → ℝ,
      (∀ z : Circle, 0 ≤ w z) ∧
      σ = circleHaar.withDensity (fun z ↦ ENNReal.ofReal (w z)) ∧
      ∀ p : ℝ, 2 ≤ p → MemLp w (ENNReal.ofReal p) circleHaar := by
  let H := Lp ℝ 2 circleHaar
  let f : ℕ → H := fun k ↦
    (bernsteinSzegoDensity_memLp hsupp (k + 1) 2).toLp
      (fun z : Circle ↦ bernsteinSzegoDensity σ (k + 1) (z : ℂ))
  obtain ⟨wLp, φ, hφ_mono, hweak_inner, hwLp_nonneg⟩ :=
    exists_weakL2_limit_bernsteinSzegoDensity hsupp hbdd
  have hweak_int : ∀ g : H,
      Tendsto (fun m : ℕ ↦
        ∫ z : Circle, bernsteinSzegoDensity σ (φ m + 1) (z : ℂ) * (g : Circle → ℝ) z ∂circleHaar)
        atTop (𝓝 (∫ z : Circle, (wLp : Circle → ℝ) z * (g : Circle → ℝ) z ∂circleHaar)) :=
      fun g ↦ by
    have hin := hweak_inner g
    have hlim_eq : (∫ z : Circle, (wLp : Circle → ℝ) z * (g : Circle → ℝ) z ∂circleHaar) =
        inner ℝ wLp g := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hlim_eq]
    refine hin.congr fun m ↦ ?_
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(bernsteinSzegoDensity_memLp hsupp (φ m + 1) 2).coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  let w : Circle → ℝ := fun z ↦ max ((wLp : Circle → ℝ) z) 0
  have hw_nonneg : ∀ z : Circle, 0 ≤ w z := fun z ↦ le_max_right _ _
  have hw_ae : w =ᵐ[circleHaar] (wLp : Circle → ℝ) := by
    filter_upwards [hwLp_nonneg] with z hz
    exact max_eq_left hz
  have hw_meas : Measurable w :=
    (Lp.stronglyMeasurable wLp).measurable.max measurable_const
  have hw_mem2 : MemLp w 2 circleHaar := (Lp.memLp wLp).ae_eq hw_ae.symm
  have hw_int : Integrable w circleHaar := hw_mem2.integrable (by norm_num)
  let μw : Measure Circle := circleHaar.withDensity (fun z ↦ ENNReal.ofReal (w z))
  have hfin_μw : IsFiniteMeasure μw := isFiniteMeasure_withDensity_ofReal hw_int.2
  have hmeas_eq : σ = μw := by
    refine Measure.ext_of_forall_integral_zpow_eq fun k ↦ ?_
    have hcont_k : Continuous (fun z : Circle ↦ (z : ℂ) ^ k) :=
      (continuous_subtype_val : Continuous fun z : Circle ↦ (z : ℂ)).zpow₀ k fun z ↦
        Or.inl (by
          have h := Circle.norm_coe z
          intro hz
          simp [hz] at h)
    let f_k : C(Circle, ℂ) := ⟨fun z : Circle ↦ (z : ℂ) ^ k, hcont_k⟩
    let ψ_re : C(Circle, ℝ) :=
      ⟨fun z : Circle ↦ ((z : ℂ) ^ k).re, Complex.continuous_re.comp hcont_k⟩
    let ψ_im : C(Circle, ℝ) :=
      ⟨fun z : Circle ↦ ((z : ℂ) ^ k).im, Complex.continuous_im.comp hcont_k⟩
    have hlim_bs :
        Tendsto (fun m : ℕ ↦ ∫ z : Circle, (z : ℂ) ^ k ∂bernsteinSzegoMeasure σ (φ m + 1))
          atTop (𝓝 (∫ z : Circle, (z : ℂ) ^ k ∂σ)) :=
      (tendsto_integral_bernsteinSzegoMeasure_continuous hsupp f_k).comp
        ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
    have hlim_re :
        Tendsto (fun m : ℕ ↦
            ∫ z : Circle, bernsteinSzegoDensity σ (φ m + 1) (z : ℂ) * ((z : ℂ) ^ k).re ∂circleHaar)
          atTop (𝓝 (∫ z : Circle, w z * ((z : ℂ) ^ k).re ∂circleHaar)) := by
      have h1 := hweak_int (ContinuousMap.toLp 2 circleHaar ℝ ψ_re)
      have hlim_eq : (∫ z : Circle, w z * ((z : ℂ) ^ k).re ∂circleHaar) =
          ∫ z : Circle, (wLp : Circle → ℝ) z *
            (ContinuousMap.toLp 2 circleHaar ℝ ψ_re : Circle → ℝ) z ∂circleHaar := by
        refine integral_congr_ae ?_
        filter_upwards [hw_ae,
          ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := circleHaar) ψ_re] with z hzw hz
        rw [hzw, hz]; rfl
      rw [hlim_eq]
      refine h1.congr fun m ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [
        ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := circleHaar) ψ_re] with z hz
      rw [hz]; rfl
    have hlim_im :
        Tendsto (fun m : ℕ ↦
            ∫ z : Circle, bernsteinSzegoDensity σ (φ m + 1) (z : ℂ) * ((z : ℂ) ^ k).im ∂circleHaar)
          atTop (𝓝 (∫ z : Circle, w z * ((z : ℂ) ^ k).im ∂circleHaar)) := by
      have h1 := hweak_int (ContinuousMap.toLp 2 circleHaar ℝ ψ_im)
      have hlim_eq : (∫ z : Circle, w z * ((z : ℂ) ^ k).im ∂circleHaar) =
          ∫ z : Circle, (wLp : Circle → ℝ) z *
            (ContinuousMap.toLp 2 circleHaar ℝ ψ_im : Circle → ℝ) z ∂circleHaar := by
        refine integral_congr_ae ?_
        filter_upwards [hw_ae,
          ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := circleHaar) ψ_im] with z hzw hz
        rw [hzw, hz]; rfl
      rw [hlim_eq]
      refine h1.congr fun m ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [
        ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := circleHaar) ψ_im] with z hz
      rw [hz]; rfl
    have hsplit_c (g0 : Circle → ℝ) (hg0 : Integrable g0 circleHaar) :
        (∫ z : Circle, g0 z • (z : ℂ) ^ k ∂circleHaar) =
          (↑(∫ z : Circle, g0 z * ((z : ℂ) ^ k).re ∂circleHaar) : ℂ) +
            (↑(∫ z : Circle, g0 z * ((z : ℂ) ^ k).im ∂circleHaar) : ℂ) * Complex.I := by
      have haesm : AEStronglyMeasurable (fun z : Circle ↦ g0 z • (z : ℂ) ^ k) circleHaar :=
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hg0.aestronglyMeasurable).mul
          hcont_k.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun z ↦ by
            dsimp only [Pi.mul_apply]
            rw [Complex.real_smul])
      have hint_c : Integrable (fun z : Circle ↦ g0 z • (z : ℂ) ^ k) circleHaar :=
        hg0.norm.mono' haesm (Filter.Eventually.of_forall fun z ↦ by
          rw [norm_smul, norm_zpow, Circle.norm_coe, one_zpow, mul_one])
      rw [← Complex.re_add_im (∫ z : Circle, g0 z • (z : ℂ) ^ k ∂circleHaar)]
      congr 1
      · refine congrArg Complex.ofReal ((Complex.reCLM.integral_comp_comm hint_c).symm.trans ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp [Complex.real_smul]
      · refine congrArg (· * Complex.I)
          (congrArg Complex.ofReal ((Complex.imCLM.integral_comp_comm hint_c).symm.trans ?_))
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp [Complex.real_smul]
    have hlim_c :
        Tendsto (fun m : ℕ ↦
            ∫ z : Circle, bernsteinSzegoDensity σ (φ m + 1) (z : ℂ) • (z : ℂ) ^ k ∂circleHaar)
          atTop (𝓝 (∫ z : Circle, w z • (z : ℂ) ^ k ∂circleHaar)) := by
      have hcomb := ((Complex.continuous_ofReal.tendsto _).comp hlim_re).add
        (((Complex.continuous_ofReal.tendsto _).comp hlim_im).mul
          (tendsto_const_nhds (x := Complex.I)))
      rw [hsplit_c w hw_int]
      refine hcomb.congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      have hdens_int :
          Integrable (fun z : Circle ↦ bernsteinSzegoDensity σ (φ m + 1) (z : ℂ)) circleHaar :=
        (bernsteinSzegoDensity_memLp hsupp (φ m + 1) 2).integrable (by norm_num)
      exact (hsplit_c _ hdens_int).symm
    have hlim_bs' :
        Tendsto (fun m : ℕ ↦
            ∫ z : Circle, bernsteinSzegoDensity σ (φ m + 1) (z : ℂ) • (z : ℂ) ^ k ∂circleHaar)
          atTop (𝓝 (∫ z : Circle, (z : ℂ) ^ k ∂σ)) := by
      refine hlim_bs.congr fun m ↦ ?_
      have hcontOn :
          ContinuousOn (bernsteinSzegoDensity σ (φ m + 1)) (Metric.sphere (0 : ℂ) 1) := by
        have heq_fn : bernsteinSzegoDensity σ (φ m + 1) =
            fun z : ℂ ↦ (‖(opucOrthonormal σ (φ m + 1)).eval z‖ ^ 2)⁻¹ :=
          funext fun z ↦ bernsteinSzegoDensity_def σ (φ m + 1) z
        rw [heq_fn]
        refine ((opucOrthonormal σ (φ m + 1)).continuous.norm.pow 2).continuousOn.inv₀
          fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
            (opucOrthonormal_eval_ne_zero_of_one_le_norm hsupp (φ m + 1)
              (mem_sphere_zero_iff_norm.mp hz).ge))
      have hnonneg : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
          0 ≤ bernsteinSzegoDensity σ (φ m + 1) z := fun _ _ ↦ by
        rw [bernsteinSzegoDensity_def]; positivity
      let d_m : Circle → ℝ := fun z : Circle ↦ bernsteinSzegoDensity σ (φ m + 1) (z : ℂ)
      have hd_m_meas : Measurable d_m :=
        (hcontOn.comp_continuous continuous_subtype_val
          fun z ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)).measurable
      rw [bernsteinSzegoMeasure_def, circleDensityMeasure_eq_withDensity hcontOn hnonneg]
      change ∫ z : Circle, (z : ℂ) ^ k ∂circleHaar.withDensity (ENNReal.ofReal ∘ d_m) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (ENNReal.continuous_ofReal.measurable.comp hd_m_meas)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [Function.comp_apply, d_m]
      rw [ENNReal.toReal_ofReal (hnonneg (z : ℂ)
        (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)))]
    have hμw_mom : ∫ z : Circle, (z : ℂ) ^ k ∂μw = ∫ z : Circle, w z • (z : ℂ) ^ k ∂circleHaar := by
      change ∫ z : Circle, (z : ℂ) ^ k ∂circleHaar.withDensity (ENNReal.ofReal ∘ w) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (ENNReal.continuous_ofReal.measurable.comp hw_meas)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (hw_nonneg z)]
    rw [hμw_mom]
    exact tendsto_nhds_unique hlim_bs' hlim_c
  refine ⟨w, hw_nonneg, hmeas_eq, fun p hp ↦ ?_⟩
  obtain ⟨Mp, hMp⟩ := hbdd p (by linarith)
  let u : ℕ → H := fun m ↦ f (φ m)
  have hu_weak : Tendsto (fun m ↦ toWeakSpace ℝ H (u m)) atTop (𝓝 (toWeakSpace ℝ H wLp)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro L
    let g : H := (InnerProductSpace.toDual ℝ (Lp ℝ 2 circleHaar)).symm L
    have h1 := hweak_inner g
    have hlim_eq : L wLp = inner ℝ wLp g := by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hlim_eq]
    refine h1.congr fun m ↦ ?_
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨s, c, hc_nn, hc_sum, hmazur⟩ := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hu_weak
  let gLp : ℕ → H := fun m ↦ ∑ i ∈ s m, c m i • u (m + i)
  have htin : TendstoInMeasure circleHaar (fun m z ↦ (gLp m : Circle → ℝ) z) atTop
      (wLp : Circle → ℝ) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_Lp hmazur
  obtain ⟨ψ, _, hψ_ae⟩ := htin.exists_seq_tendsto_ae
  have hg_bound (m : ℕ) : eLpNorm (gLp m : Circle → ℝ) (ENNReal.ofReal p) circleHaar ≤ Mp := by
    have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hsum_fn : (gLp m : Circle → ℝ) =ᵐ[circleHaar]
        ∑ i ∈ s m, c m i • (u (m + i) : Circle → ℝ) := by
      generalize hs : s m = t
      dsimp only [gLp]
      rw [hs]
      clear hs
      induction t using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℝ 2 circleHaar
      | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (c m a • u (m + a)) (∑ i ∈ t, c m i • u (m + i)),
            Lp.coeFn_smul (c m a) (u (m + a)), ih] with z hadd h1 h2
          rw [hadd, Pi.add_apply, h1, h2]
          rfl
    rw [eLpNorm_congr_ae hsum_fn]
    calc eLpNorm (∑ i ∈ s m, c m i • (u (m + i) : Circle → ℝ)) (ENNReal.ofReal p) circleHaar
        ≤ ∑ i ∈ s m, eLpNorm (c m i • (u (m + i) : Circle → ℝ)) (ENNReal.ofReal p) circleHaar :=
          eLpNorm_sum_le hp_ge1
      _ = ∑ i ∈ s m,
          (‖c m i‖ₑ * eLpNorm (u (m + i) : Circle → ℝ) (ENNReal.ofReal p) circleHaar) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [eLpNorm_const_smul]
      _ ≤ ∑ i ∈ s m, (ENNReal.ofReal (c m i) * Mp) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Real.eNorm_eq_ofReal (hc_nn m i hi)]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [eLpNorm_congr_ae ((bernsteinSzegoDensity_memLp hsupp (φ (m + i) + 1) 2).coeFn_toLp)]
          exact hMp (φ (m + i))
      _ = (∑ i ∈ s m, ENNReal.ofReal (c m i)) * Mp := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (∑ i ∈ s m, c m i) * Mp := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ hc_nn m i hi]
      _ = Mp := by rw [hc_sum m, ENNReal.ofReal_one, one_mul]
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [MemLp, eLpNorm_congr_ae hw_ae,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_top,
    ENNReal.toReal_ofReal hp_pos.le]
  · have hliminf : ∀ᵐ z : Circle ∂circleHaar,
        ‖(wLp : Circle → ℝ) z‖ₑ ^ p ≤
          Filter.liminf (fun m : ℕ ↦ ‖(gLp (ψ m) : Circle → ℝ) z‖ₑ ^ p) atTop := by
      filter_upwards [hψ_ae] with z hz
      have hcont : Continuous (fun r : ℝ ↦ ‖r‖ₑ ^ p) :=
        (ENNReal.continuous_rpow_const (y := p)).comp continuous_eNorm
      exact ((hcont.tendsto ((wLp : Circle → ℝ) z)).comp hz).liminf_eq.ge
    have hfatou :
        (∫⁻ z : Circle, ‖(wLp : Circle → ℝ) z‖ₑ ^ p ∂circleHaar) ≤
          Filter.liminf
            (fun m : ℕ ↦ ∫⁻ z : Circle, ‖(gLp (ψ m) : Circle → ℝ) z‖ₑ ^ p ∂circleHaar) atTop :=
      (lintegral_mono_ae hliminf).trans
        (lintegral_liminf_le' fun m ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const p)
    have hlint_m (m : ℕ) :
        (∫⁻ z : Circle, ‖(gLp (ψ m) : Circle → ℝ) z‖ₑ ^ p ∂circleHaar) ≤ (Mp : ℝ≥0∞) ^ p := by
      have hbd := hg_bound (ψ m)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top (Lp.aestronglyMeasurable _),
        ENNReal.toReal_ofReal hp_pos.le] at hbd
      have hpow := ENNReal.rpow_le_rpow hbd hp_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    have hliminf_le :
        Filter.liminf (fun m : ℕ ↦ ∫⁻ z : Circle, ‖(gLp (ψ m) : Circle → ℝ) z‖ₑ ^ p ∂circleHaar)
          atTop ≤ (Mp : ℝ≥0∞) ^ p :=
      Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hlint_m).frequently
    exact (hfatou.trans hliminf_le).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.coe_ne_top)
  · exact Lp.aestronglyMeasurable wLp

/-- **Final Theorem (`lines 445–463`)**: under the sparse $\ell^2$ Verblunsky hypothesis of
Corollary `\label{c1}`, the orthogonality measure `σ` is absolutely continuous with respect to
`circleHaar` (`σ = circleHaar.withDensity (fun z ↦ ENNReal.ofReal (w z))` with `0 ≤ w`) and its
Radon–Nikodym derivative `w` belongs to `L^p(circleHaar)` for every `p ∈ [2, ∞)`. Moreover, the
reversed orthonormal polynomials `(opucOrthonormalStar σ k).eval` and reversed monic polynomials
`(opucPhiStar σ k).eval` converge in `L^p(circleHaar)` for every `p ∈ [2, ∞)`. -/
theorem opuc_sparse_ac_measure_and_lp_tendsto (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1)
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hγ_on : ∀ j : ℕ, opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0) :
    (∃ w : Circle → ℝ,
      (∀ z : Circle, 0 ≤ w z) ∧
      σ = circleHaar.withDensity (fun z ↦ ENNReal.ofReal (w z)) ∧
      ∀ p : ℝ, 2 ≤ p → MemLp w (ENNReal.ofReal p) circleHaar) ∧
    (∀ p : ℝ, 2 ≤ p →
      ∃ phiStarLim : Circle → ℂ,
        MemLp phiStarLim (ENNReal.ofReal p) circleHaar ∧
        Tendsto (fun k : ℕ ↦
            eLpNorm (fun z : Circle ↦ (opucOrthonormalStar σ k).eval (z : ℂ) - phiStarLim z)
              (ENNReal.ofReal p) circleHaar)
          atTop (𝓝 0)) ∧
    (∀ p : ℝ, 2 ≤ p →
      ∃ monicStarLim : Circle → ℂ,
        MemLp monicStarLim (ENNReal.ofReal p) circleHaar ∧
        Tendsto (fun k : ℕ ↦
            eLpNorm (fun z : Circle ↦ (opucPhiStar σ k).eval (z : ℂ) - monicStarLim z)
              (ENNReal.ofReal p) circleHaar)
          atTop (𝓝 0)) :=
  ⟨exists_ac_density_of_bddAbove_bernsteinSzegoDensity hsupp fun _ hp ↦
      bddAbove_eLpNorm_bernsteinSzegoDensity hn hδ_l2 hδ_lt hsupp hγ_on hγ_off hp,
    fun _ hp ↦ (opuc_star_tendsto_eLpNorm_circle hn hδ_l2 hδ_lt hsupp hγ_on hγ_off hp).1,
    fun _ hp ↦ (opuc_star_tendsto_eLpNorm_circle hn hδ_l2 hδ_lt hsupp hγ_on hγ_off hp).2⟩

/-- **Final Theorem (`lines 445–463`, indexed over `j ≥ 1`)**: the same conclusions when
`opucGamma σ (n j) = δ j` is prescribed for `j ≥ 1` and `opucGamma σ k = 0` otherwise. -/
theorem opuc_sparse_ac_measure_and_lp_tendsto_of_pos (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1)
    {σ : Measure Circle} [IsProbabilityMeasure σ] (hsupp : σ.support.Infinite)
    (hγ_on : ∀ j : ℕ, 1 ≤ j → opucGamma σ (n j) = δ j)
    (hγ_off : ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → n j ≠ k) → opucGamma σ k = 0) :
    (∃ w : Circle → ℝ,
      (∀ z : Circle, 0 ≤ w z) ∧
      σ = circleHaar.withDensity (fun z ↦ ENNReal.ofReal (w z)) ∧
      ∀ p : ℝ, 2 ≤ p → MemLp w (ENNReal.ofReal p) circleHaar) ∧
    (∀ p : ℝ, 2 ≤ p →
      ∃ phiStarLim : Circle → ℂ,
        MemLp phiStarLim (ENNReal.ofReal p) circleHaar ∧
        Tendsto (fun k : ℕ ↦
            eLpNorm (fun z : Circle ↦ (opucOrthonormalStar σ k).eval (z : ℂ) - phiStarLim z)
              (ENNReal.ofReal p) circleHaar)
          atTop (𝓝 0)) ∧
    (∀ p : ℝ, 2 ≤ p →
      ∃ monicStarLim : Circle → ℂ,
        MemLp monicStarLim (ENNReal.ofReal p) circleHaar ∧
        Tendsto (fun k : ℕ ↦
            eLpNorm (fun z : Circle ↦ (opucPhiStar σ k).eval (z : ℂ) - monicStarLim z)
              (ENNReal.ofReal p) circleHaar)
          atTop (𝓝 0)) := by
  let δ' : ℕ → ℂ := fun j ↦ if j = 0 then 0 else δ j
  have hδ'_l2 : Summable (fun j ↦ ‖δ' j‖ ^ 2) :=
    hδ_l2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ by
      dsimp [δ']; split_ifs <;> simp
  have hδ'_lt : ∀ j, ‖δ' j‖ < 1 := fun j ↦ by
    dsimp [δ']; split_ifs
    · simp
    · exact hδ_lt j
  have hγ_on' : ∀ j : ℕ, opucGamma σ (n j) = δ' j := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [δ', hγ_off (n 0) (fun r hr h0 ↦ (by omega : r ≠ 0) (hn.injective h0))]
    · simp [δ', hj.ne', hγ_on j hj]
  have hγ_off' : ∀ k : ℕ, (∀ j : ℕ, n j ≠ k) → opucGamma σ k = 0 := fun k hk ↦
    hγ_off k (fun j _ ↦ hk j)
  exact opuc_sparse_ac_measure_and_lp_tendsto hn hδ'_l2 hδ'_lt hsupp hγ_on' hγ_off'

end FinalTheorem

end Papers.arxiv_2606_06661
