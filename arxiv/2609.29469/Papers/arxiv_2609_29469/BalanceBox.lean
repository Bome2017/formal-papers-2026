module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import Papers.arxiv_2609_29469.Balance
public import Papers.arxiv_2609_29469.ThetaEquiv
public import Papers.arxiv_2609_29469.UnitDeviation
public import TauCeti.NumberTheory.NumberField.TotallyPositive

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Balanced Units in Prescribed-Shape Boxes

Formalization of Section 5 (`lem.BalanceBox`, `\eqref{eqn.ZetaDef}`, `\eqref{eqn.LDef}`,
`\eqref{eqn.BoxVol}`, and `\eqref{eqn.BoxConc}`) from Dhanda, Flynn, and Haynes,
*A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.isTotallyPositive_iff_realIdx`: characterization of total positivity
  on a real number field `K ⊆ ℝ` via the identity place and `sigmaConj hdim (realIdx hdim k)`.
* `Papers.arxiv_2609_29469.gammaIndexEquiv_inr_val`: index shift compatibility between
  `gammaIndexEquiv` and `thetaIndexEquiv`.
* `Papers.arxiv_2609_29469.zetaVec`: logarithmic-angular conjugate vector
  `ζ(u) ∈ traceZeroSpace hdim` for a totally positive unit `u ∈ Z_Λˣ`, with
  `Papers.arxiv_2609_29469.zetaVec_exp_eq` and
  `Papers.arxiv_2609_29469.unitDeviation_eq_exp_zetaVec_sub_one`.
* `Papers.arxiv_2609_29469.exists_balanced_unit_box_of_bound` and
  `Papers.arxiv_2609_29469.exists_balanced_unit_box`: Minkowski balanced-unit existence in boxes
  of prescribed shape under any linear isomorphism
  `Y : traceZeroSpace hdim ≃ₗ[ℝ] (Fin (d - 1) → ℝ)`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 5 (lines 407–416, `\eqref{eqn.ZetaDef}`):
  `isTotallyPositive_iff_realIdx`, `zetaVec`, `zetaVec_exp_eq`,
  `unitDeviation_eq_exp_zetaVec_sub_one`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 5 (`lem.BalanceBox`, lines 418–458,
  `\eqref{eqn.LDef}`, `\eqref{eqn.BoxVol}`, `\eqref{eqn.BoxConc}`):
  `exists_balanced_unit_box_of_bound`, `exists_balanced_unit_box`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Module NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2609_29469

section TotalPositivity

/-- An element `x : K` of a real number field `K ⊆ ℝ` of degree `d + 1` is totally positive iff
`(x : ℝ) > 0` and `(sigmaConj hdim (realIdx hdim k) x).re > 0` for every non-identity real
place `k`. -/
theorem isTotallyPositive_iff_realIdx {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (x : K) :
    NumberField.IsTotallyPositive x ↔
      (0 : ℝ) < (x : ℝ) ∧
        ∀ k : Fin (nrRealPlaces K - 1), 0 < (sigmaConj hdim (realIdx hdim k) x).re := by
  rw [NumberField.isTotallyPositive_iff]
  constructor
  · intro h
    refine ⟨?_, fun k ↦ ?_⟩
    · simpa [embedding_of_isReal_realPlace] using h (realPlace K) (isReal_realPlace K)
    · have hk := h (otherRealEquiv K k).1 (otherRealEquiv K k).2.1
      have hre : (sigmaConj hdim (realIdx hdim k) x).re =
          embedding_of_isReal (otherRealEquiv K k).2.1 x := by
        rw [sigmaConj_real]
        exact (congrArg Complex.re (embedding_of_isReal_apply (otherRealEquiv K k).2.1 x)).symm
      rwa [hre]
  · rintro ⟨hx0, hxk⟩ w hw
    by_cases h : w = realPlace K
    · subst h
      simpa [embedding_of_isReal_realPlace] using hx0
    · let k := (otherRealEquiv K).symm ⟨w, hw, h⟩
      have hk : (otherRealEquiv K k).1 = w :=
        congrArg Subtype.val ((otherRealEquiv K).apply_symm_apply ⟨w, hw, h⟩)
      have hre : embedding_of_isReal hw x = (sigmaConj hdim (realIdx hdim k) x).re := by
        have heq : ((embedding_of_isReal hw x : ℝ) : ℂ) =
            sigmaConj hdim (realIdx hdim k) x := by
          rw [embedding_of_isReal_apply hw x, sigmaConj_real, hk]
        exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re heq)
      rw [hre]
      exact hxk k

end TotalPositivity

/-- Compatibility between `gammaIndexEquiv` on `Sum.inr` and `thetaIndexEquiv`. -/
theorem gammaIndexEquiv_inr_val {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (x : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) ⊕ Fin (nrComplexPlaces K)) :
    (gammaIndexEquiv hd hdim (Sum.inr x)).val = 1 + (thetaIndexEquiv hd hdim x).val := by
  have := one_le_rank_places hd hdim
  rcases x with k | j
  · simp
  · simp; omega


section ZetaVec

private noncomputable def buildZetaVec {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) ⊕ Fin (nrComplexPlaces K)) → ℂ
  | Sum.inl k => (lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) k) : ℂ)
  | Sum.inr (Sum.inl j) =>
      ⟨lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j),
        Complex.arg (sigmaConj hdim (complexPosIdx hdim j) (u : K))⟩
  | Sum.inr (Sum.inr j) =>
      ⟨lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j),
        -Complex.arg (sigmaConj hdim (complexPosIdx hdim j) (u : K))⟩

private lemma buildZetaVec_mem {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    (fun i : Fin d ↦ buildZetaVec hdim u ((sigmaTailEquiv hdim).symm i)) ∈
      conjugateSpace hdim := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · dsimp only
    rw [← sigmaTailEquiv_inl hdim k, Equiv.symm_apply_apply]
    rfl
  · dsimp only
    rw [← sigmaTailEquiv_inr_inl hdim j, ← sigmaTailEquiv_inr_inr hdim j,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    apply Complex.ext <;> simp [buildZetaVec]

private lemma buildZetaVec_sum_zero {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) :
    ∑ i : Fin d, buildZetaVec hdim u ((sigmaTailEquiv hdim).symm i) = 0 := by
  classical
  rw [← Equiv.sum_comp (sigmaTailEquiv hdim), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, buildZetaVec]
  rw [← Finset.sum_add_distrib]
  have hcomplex : ∀ j : Fin (nrComplexPlaces K),
      (⟨lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j),
          Complex.arg (sigmaConj hdim (complexPosIdx hdim j) (u : K))⟩ : ℂ) +
        (⟨lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j),
          -Complex.arg (sigmaConj hdim (complexPosIdx hdim j) (u : K))⟩ : ℂ) =
      ((2 * lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j) : ℝ) : ℂ) := fun j ↦ by
    apply Complex.ext <;> simp [two_mul]
  simp_rw [hcomplex]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Complex.ofReal_add,
    sum_lambdaCoord_eq_zero hd hdim u, Complex.ofReal_zero]

/-- The logarithmic-angular conjugate vector `ζ(u) ∈ H` of a unit `u ∈ Z_Λˣ`,
having `ζ_k(u) = λ_k(u)` at real places and `ζ_{r+j}(u) = λ_{r+j}(u) + i Arg σ_{r+j}(u)` at
complex places. -/
noncomputable def zetaVec {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    traceZeroSpace hdim :=
  ⟨⟨fun i ↦ buildZetaVec hdim u ((sigmaTailEquiv hdim).symm i), buildZetaVec_mem hdim u⟩,
    buildZetaVec_sum_zero hd hdim u⟩

@[simp]
theorem zetaVec_apply_realIdx {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ)
    (k : Fin (nrRealPlaces K - 1)) :
    ((zetaVec hd hdim u : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim k) =
      (lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) k) : ℂ) := by
  dsimp [zetaVec]
  rw [← sigmaTailEquiv_inl hdim k, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem zetaVec_apply_complexPosIdx {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) (j : Fin (nrComplexPlaces K)) :
    ((zetaVec hd hdim u : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j) =
      ⟨lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j),
        Complex.arg (sigmaConj hdim (complexPosIdx hdim j) (u : K))⟩ := by
  dsimp [zetaVec]
  conv_lhs => rw [← sigmaTailEquiv_inr_inl hdim j, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem zetaVec_apply_complexConjIdx {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) (j : Fin (nrComplexPlaces K)) :
    ((zetaVec hd hdim u : conjugateSpace hdim) : Fin d → ℂ) (complexConjIdx hdim j) =
      ⟨lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j),
        -Complex.arg (sigmaConj hdim (complexPosIdx hdim j) (u : K))⟩ := by
  dsimp [zetaVec]
  conv_lhs => rw [← sigmaTailEquiv_inr_inr hdim j, Equiv.symm_apply_apply]
  rfl

/-- Coordinate evaluation of `(thetaEquiv hd hdim).symm (zetaVec hd hdim u)` at `Sum.inl a`. -/
theorem thetaEquiv_symm_zetaVec_inl {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ)
    (a : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) :
    (thetaEquiv hd hdim).symm (zetaVec hd hdim u) (thetaIndexEquiv hd hdim (Sum.inl a)) =
      lambdaCoord hdim u
        (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) a.castSucc) := by
  rw [thetaEquiv_symm_apply_inl]
  split_ifs with ha
  · rw [zetaVec_apply_realIdx, Complex.ofReal_re]
    congr 1
  · rw [zetaVec_apply_complexPosIdx]
    dsimp only
    congr 1
    ext; simp; omega

/-- Coordinate evaluation of `(thetaEquiv hd hdim).symm (zetaVec hd hdim u)` at `Sum.inr j`. -/
theorem thetaEquiv_symm_zetaVec_inr {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) (j : Fin (nrComplexPlaces K)) :
    (thetaEquiv hd hdim).symm (zetaVec hd hdim u) (thetaIndexEquiv hd hdim (Sum.inr j)) =
      Complex.arg (sigmaConj hdim (complexPosIdx hdim j) (u : K)) := by
  simp

private lemma zetaVec_exp_complexPos {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) (hu : NumberField.IsTotallyPositive (u : K))
    (j : Fin (nrComplexPlaces K)) :
    ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) *
        sigmaConj hdim (complexPosIdx hdim j) (u : K) =
      Complex.exp (((zetaVec hd hdim u : conjugateSpace hdim) : Fin d → ℂ)
        (complexPosIdx hdim j)) := by
  have hu_pos : (0 : ℝ) < (u : K) := ((isTotallyPositive_iff_realIdx hdim (u : K)).mp hu).1
  have hu_rpow : ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) =
      Complex.exp (((1 / (d : ℝ)) * Real.log ((u : K) : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hu_pos, Complex.ofReal_exp]
    congr 2; ring
  let w : ℂ := sigmaConj hdim (complexPosIdx hdim j) (u : K)
  have hw_pos : 0 < ‖w‖ :=
    norm_pos_iff.mpr ((map_ne_zero _).mpr (multiplierRing_unit_coe_ne_zero u))
  have hw_eq :
      w = Complex.exp ((Real.log ‖w‖ : ℝ) : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) := by
    calc w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I w).symm
      _ = Complex.exp ((Real.log ‖w‖ : ℝ) : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) := by
          rw [← Complex.ofReal_exp, Real.exp_log hw_pos]
  rw [hu_rpow, show sigmaConj hdim (complexPosIdx hdim j) (u : K) = w from rfl, hw_eq,
    ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, zetaVec_apply_complexPosIdx]
  congr 1
  apply Complex.ext
  · simp [lambdaCoord_natAdd, w]; ring
  · simp [w]

/-- **Equation `\eqref{eqn.ZetaDef}` (exponential form)**: for any totally positive unit
`u ∈ Z_Λˣ`, `u^{1/d} σ_k(u) = exp(ζ_k(u))` for all `k`. -/
theorem zetaVec_exp_eq {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ)
    (hu : NumberField.IsTotallyPositive (u : K)) (k : Fin d) :
    ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) * sigmaConj hdim k (u : K) =
      Complex.exp (((zetaVec hd hdim u : conjugateSpace hdim) : Fin d → ℂ) k) := by
  have htp := (isTotallyPositive_iff_realIdx hdim (u : K)).mp hu
  have hu_pos : (0 : ℝ) < (u : K) := htp.1
  have hu_rpow : ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) =
      Complex.exp (((1 / (d : ℝ)) * Real.log ((u : K) : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hu_pos, Complex.ofReal_exp]
    congr 2; ring
  obtain ⟨s, rfl⟩ := (sigmaTailEquiv hdim).surjective k
  rcases s with m | (j | j)
  · rw [sigmaTailEquiv_inl, zetaVec_apply_realIdx]
    have hm_pos : 0 < (sigmaConj hdim (realIdx hdim m) (u : K)).re := htp.2 m
    have hσ_real : sigmaConj hdim (realIdx hdim m) (u : K) =
        ((sigmaConj hdim (realIdx hdim m) (u : K)).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp (congrArg (fun φ : K →+* ℂ ↦ φ (u : K))
        (ComplexEmbedding.isReal_iff.mp (isReal_sigmaConj_real hdim m)))).symm
    have hnorm_eq : ‖sigmaConj hdim (realIdx hdim m) (u : K)‖ =
        (sigmaConj hdim (realIdx hdim m) (u : K)).re := by
      conv_lhs => rw [hσ_real, Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
    have hσ_exp : sigmaConj hdim (realIdx hdim m) (u : K) =
        Complex.exp ((Real.log ‖sigmaConj hdim (realIdx hdim m) (u : K)‖ : ℝ) : ℂ) := by
      rw [hnorm_eq, ← Complex.ofReal_exp, Real.exp_log hm_pos]
      exact hσ_real
    rw [hu_rpow, hσ_exp, ← Complex.exp_add, lambdaCoord_castAdd]
    push_cast; ring_nf
  · rw [sigmaTailEquiv_inr_inl]
    exact zetaVec_exp_complexPos hd hdim u hu j
  · rw [sigmaTailEquiv_inr_inr, sigmaConj_conj, ComplexEmbedding.conjugate_coe_eq]
    have hstar : ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) *
          starRingEnd ℂ (sigmaConj hdim (complexPosIdx hdim j) (u : K)) =
        starRingEnd ℂ (((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) *
          sigmaConj hdim (complexPosIdx hdim j) (u : K)) := by
      simp
    rw [hstar, zetaVec_exp_complexPos hd hdim u hu j, ← Complex.exp_conj]
    congr 1
    rw [zetaVec_apply_complexPosIdx, zetaVec_apply_complexConjIdx]
    apply Complex.ext <;> simp

/-- **Equation `\eqref{eqn.ZetaDef}`**: `ε_k(u) = exp(ζ_k(u)) - 1` for every totally positive
unit `u ∈ Z_Λˣ`. -/
theorem unitDeviation_eq_exp_zetaVec_sub_one {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) (hu : NumberField.IsTotallyPositive (u : K)) (k : Fin d) :
    (unitDeviation hdim u : Fin d → ℂ) k =
      Complex.exp (((zetaVec hd hdim u : conjugateSpace hdim) : Fin d → ℂ) k) - 1 := by
  rw [coe_unitDeviation_apply, zetaVec_exp_eq hd hdim u hu]

end ZetaVec

section BalanceBox

private noncomputable def finSuccFunEquiv {d : ℕ} (hd : 0 < d) :
    (Fin ((d - 1) + 1) → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.sub_add_cancel hd)).symm

private lemma finSuccFunEquiv_apply_zero {d : ℕ} (hd : 0 < d) (y : Fin ((d - 1) + 1) → ℝ) :
    finSuccFunEquiv hd y ⟨0, hd⟩ = y 0 := by
  dsimp [finSuccFunEquiv]

private lemma finSuccFunEquiv_apply_succ {d : ℕ} (hd : 0 < d) (y : Fin ((d - 1) + 1) → ℝ)
    (i : Fin (d - 1)) :
    finSuccFunEquiv hd y ⟨i.val + 1, by omega⟩ = y i.succ := by
  dsimp [finSuccFunEquiv]
  congr 1

private noncomputable def consLinearEquiv {n : ℕ} (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun y := Fin.cons (y 0) (A (Fin.tail y))
  map_add' y₁ y₂ := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [Pi.add_apply, Fin.cons_succ]
      rw [show Fin.tail (y₁ + y₂) = Fin.tail y₁ + Fin.tail y₂ from rfl, map_add, Pi.add_apply]
  map_smul' c y := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.cons_succ]
      rw [show Fin.tail (c • y) = c • Fin.tail y from rfl, map_smul, Pi.smul_apply, smul_eq_mul]
  invFun z := Fin.cons (z 0) (A.symm (Fin.tail z))
  left_inv y := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Fin.tail]
  right_inv z := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Fin.tail]

private lemma det_consLinearEquiv {n : ℕ} (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    LinearMap.det (consLinearEquiv A : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  let b := Pi.basisFun ℝ (Fin (n + 1))
  let bn := Pi.basisFun ℝ (Fin n)
  let M := LinearMap.toMatrix b b (consLinearEquiv A : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))
  let N := LinearMap.toMatrix bn bn (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix bn]
  change M.det = N.det
  have hM00 : M 0 0 = 1 := by
    simp [M, b, consLinearEquiv]
  have hMi0 : ∀ i : Fin n, M i.succ 0 = 0 := fun i ↦ by
    have htail : Fin.tail (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) = 0 := by
      ext j; simp [Fin.tail]
    simp [M, b, consLinearEquiv, htail]
  have hMsub : M.submatrix Fin.succ Fin.succ = N := by
    ext i j
    have htail : Fin.tail (Pi.single j.succ (1 : ℝ) : Fin (n + 1) → ℝ) = Pi.single j 1 := by
      ext k; simp [Fin.tail, Pi.single_apply]
    simp [M, N, b, bn, consLinearEquiv, htail]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hzero : (∑ i : Fin n, (-1 : ℝ) ^ (i.succ : ℕ) * M i.succ 0 *
      (M.submatrix i.succ.succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hMi0 i, mul_zero, zero_mul]
  rw [hzero, add_zero]
  simpa [hM00] using congrArg Matrix.det hMsub

private noncomputable def blockLiftEquiv {d : ℕ} (hd : 0 < d)
    (A : (Fin (d - 1) → ℝ) ≃ₗ[ℝ] (Fin (d - 1) → ℝ)) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  (finSuccFunEquiv hd).symm.trans ((consLinearEquiv A).trans (finSuccFunEquiv hd))

private lemma det_blockLiftEquiv {d : ℕ} (hd : 0 < d)
    (A : (Fin (d - 1) → ℝ) ≃ₗ[ℝ] (Fin (d - 1) → ℝ)) :
    LinearMap.det (blockLiftEquiv hd A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      LinearMap.det (A : (Fin (d - 1) → ℝ) →ₗ[ℝ] (Fin (d - 1) → ℝ)) := by
  have hcomp : (blockLiftEquiv hd A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      (finSuccFunEquiv hd : (Fin ((d - 1) + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ
        (consLinearEquiv A : (Fin ((d - 1) + 1) → ℝ) →ₗ[ℝ] (Fin ((d - 1) + 1) → ℝ)) ∘ₗ
          ((finSuccFunEquiv hd).symm : (Fin d → ℝ) →ₗ[ℝ] (Fin ((d - 1) + 1) → ℝ)) := rfl
  rw [hcomp, LinearMap.det_conj, det_consLinearEquiv]

private lemma blockLiftEquiv_apply_zero {d : ℕ} (hd : 0 < d)
    (A : (Fin (d - 1) → ℝ) ≃ₗ[ℝ] (Fin (d - 1) → ℝ)) (x : Fin d → ℝ) :
    blockLiftEquiv hd A x ⟨0, hd⟩ = x ⟨0, hd⟩ := by
  dsimp [blockLiftEquiv]
  rw [finSuccFunEquiv_apply_zero]
  simp only [consLinearEquiv, LinearEquiv.coe_mk]
  rfl

private lemma blockLiftEquiv_apply_succ {d : ℕ} (hd : 0 < d)
    (A : (Fin (d - 1) → ℝ) ≃ₗ[ℝ] (Fin (d - 1) → ℝ)) (x : Fin d → ℝ) (i : Fin (d - 1)) :
    blockLiftEquiv hd A x ⟨i.val + 1, by omega⟩ =
      A (fun m : Fin (d - 1) ↦ x ⟨m.val + 1, by omega⟩) i := by
  dsimp [blockLiftEquiv]
  rw [finSuccFunEquiv_apply_succ]
  simp only [consLinearEquiv, LinearEquiv.coe_mk]
  congr 1

private lemma angle_eq_two_mul_of_exp_sq {θ : ℝ} (hθ : |θ| ≤ 1 / 4) {z : ℂ} (hz : z ≠ 0)
    (hexp : Complex.exp ((θ : ℂ) * Complex.I) = z / ‖z‖) :
    Complex.arg (z ^ 2) = 2 * θ := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hnorm2 : (‖z ^ 2‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz2
  have hexp1 : Complex.exp ((Complex.arg (z ^ 2) : ℂ) * Complex.I) = z ^ 2 / ‖z ^ 2‖ := by
    rw [eq_div_iff hnorm2, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hexp2 : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) = z ^ 2 / ‖z ^ 2‖ := by
    rw [show ((2 * θ : ℝ) : ℂ) * Complex.I = (2 : ℕ) * ((θ : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, hexp, div_pow, Complex.norm_pow]
    push_cast; rfl
  have hdiff_exp : Complex.exp (((Complex.arg (z ^ 2) - 2 * θ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp1, hexp2, div_self]
    exact div_ne_zero hz2 hnorm2
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have harg_abs : |Complex.arg (z ^ 2)| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hdiff_lt : |Complex.arg (z ^ 2) - 2 * θ| < 2 * Real.pi := by
    calc |Complex.arg (z ^ 2) - 2 * θ|
        ≤ |Complex.arg (z ^ 2)| + |2 * θ| := abs_sub _ _
      _ = |Complex.arg (z ^ 2)| + 2 * |θ| := by
          rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ Real.pi + 2 * (1 / 4) := by linarith
      _ < 2 * Real.pi := by linarith
  exact sub_eq_zero.mp (angle_eq_zero_of_exp_eq_one hdiff_lt hdiff_exp)

/-- **Lemma (`lem.BalanceBox`, explicit bound version)**: given a linear isomorphism
`Y : H ≃ₗ[ℝ] ℝ^{d-1}` and a constant `L > 0` satisfying `\eqref{eqn.LDef}`, there exists `J > 0`
such that for all `T > 1` and `η₂, ..., η_d > 0` satisfying `\eqref{eqn.BoxVol}`, there is a
totally positive unit `u ∈ Z_Λˣ` with `1 < u ≤ T` satisfying `\eqref{eqn.BoxConc}`. -/
theorem exists_balanced_unit_box_of_bound {d : ℕ} (hd : 2 ≤ d)
    {K : IntermediateField ℚ ℝ} [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    (Y : traceZeroSpace hdim ≃ₗ[ℝ] (Fin (d - 1) → ℝ))
    {L : ℝ} (hL_pos : 0 < L)
    (hL : ∀ p : Fin (d - 1) → ℝ,
      max ‖p‖ ‖((thetaEquiv (by omega : 0 < d) hdim p : conjugateSpace hdim) : Fin d → ℂ)‖ ≤
        L * ‖Y (thetaEquiv (by omega : 0 < d) hdim p)‖) :
    ∃ J > (0 : ℝ), ∀ {T : ℝ} (η : Fin (d - 1) → ℝ),
      1 < T → (∀ i, 0 < η i) → (∏ i, η i = J / Real.log T) → L * ‖η‖ ≤ 1 / 4 →
      ∃ u : (multiplierRing Λ)ˣ, NumberField.IsTotallyPositive (u : K) ∧
        (1 : ℝ) < (u : K) ∧ (u : K) ≤ T ∧
        (∀ i, |Y (zetaVec (by omega : 0 < d) hdim u) i| ≤ 2 * η i) ∧
        ‖((zetaVec (by omega : 0 < d) hdim u : conjugateSpace hdim) : Fin d → ℂ)‖ ≤
          2 * L * ‖η‖ ∧
        2 * L * ‖η‖ ≤ 1 / 2 := by
  have hd0 : 0 < d := by omega
  let A : (Fin (d - 1) → ℝ) ≃ₗ[ℝ] (Fin (d - 1) → ℝ) := (thetaEquiv hd0 hdim).trans Y
  let Φ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := blockLiftEquiv hd0 A
  let D : ℝ := |LinearMap.det (A : (Fin (d - 1) → ℝ) →ₗ[ℝ] (Fin (d - 1) → ℝ))|
  have hdetA_ne : LinearMap.det (A : (Fin (d - 1) → ℝ) →ₗ[ℝ] (Fin (d - 1) → ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  have hD_pos : 0 < D := abs_pos.mpr hdetA_ne
  let V : ℝ := ZLattice.covolume (gammaLattice hd0 hdim Λ)
  have hV_pos : 0 < V := ZLattice.covolume_pos (gammaLattice hd0 hdim Λ) volume
  let J : ℝ := 2 * D * V
  have hJ_pos : 0 < J := by positivity
  refine ⟨J, hJ_pos, fun {T} η hT hη_pos hη_prod hη_bound ↦ ?_⟩
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT
  let bVec : Fin d → ℝ := finSuccFunEquiv hd0 (Fin.cons ((1 / 2 : ℝ) * Real.log T) η)
  let boxSet : Set (Fin d → ℝ) := Set.Icc (-bVec) bVec
  let B : Set (Fin d → ℝ) := Φ ⁻¹' boxSet
  have hboxSet_symm : ∀ y ∈ boxSet, -y ∈ boxSet := fun y hy ↦ by
    simp only [boxSet, Set.mem_Icc, Pi.le_def, Pi.neg_apply] at hy ⊢
    exact ⟨fun k ↦ neg_le_neg (hy.2 k), fun k ↦ neg_le.mp (hy.1 k)⟩
  have hB_symm : ∀ x ∈ B, -x ∈ B := fun x hx ↦ by
    change Φ (-x) ∈ boxSet
    rw [map_neg]
    exact hboxSet_symm _ hx
  have hB_conv : Convex ℝ B :=
    (convex_Icc (-bVec) bVec).linear_preimage (Φ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
  have hB_comp : IsCompact B :=
    (Φ.toContinuousLinearEquiv.toHomeomorph).isCompact_preimage.mpr isCompact_Icc
  have hB_mem : ∀ x : Fin d → ℝ,
      x ∈ B ↔ |x ⟨0, hd0⟩| ≤ (1 / 2 : ℝ) * Real.log T ∧
        ∀ i : Fin (d - 1), |Y (thetaEquiv hd0 hdim (fun m ↦ x ⟨m.val + 1, by omega⟩)) i| ≤ η i := by
    intro x
    change Φ x ∈ Set.Icc (-bVec) bVec ↔ _
    simp only [Set.mem_Icc, Pi.le_def, Pi.neg_apply, ← forall_and]
    have hiff : (∀ k : Fin d, -bVec k ≤ Φ x k ∧ Φ x k ≤ bVec k) ↔
        ∀ k : Fin d, |Φ x k| ≤ bVec k := by
      refine forall_congr' fun k ↦ ?_
      rw [abs_le]
    rw [hiff, ← (finCongr (Nat.sub_add_cancel hd0)).forall_congr_right, Fin.forall_fin_succ]
    refine and_congr ?_ ?_
    · have h0 : finCongr (Nat.sub_add_cancel hd0) 0 = ⟨0, hd0⟩ := rfl
      have hb0 : bVec ⟨0, hd0⟩ = (1 / 2 : ℝ) * Real.log T := by
        dsimp [bVec]; rw [finSuccFunEquiv_apply_zero, Fin.cons_zero]
      rw [h0, blockLiftEquiv_apply_zero, hb0]
    · refine forall_congr' fun i ↦ ?_
      have hi : finCongr (Nat.sub_add_cancel hd0) i.succ = ⟨i.val + 1, by omega⟩ := by
        ext; simp
      have hbi : bVec ⟨i.val + 1, by omega⟩ = η i := by
        dsimp [bVec]; rw [finSuccFunEquiv_apply_succ, Fin.cons_succ]
      rw [hi, blockLiftEquiv_apply_succ, hbi]
      rfl
  let Γ := gammaLattice hd0 hdim Λ
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd0
  have : Nontrivial (Fin d → ℝ) := inferInstance
  have : Countable Γ.toAddSubgroup := inferInstanceAs (Countable Γ)
  have : DiscreteTopology Γ.toAddSubgroup := inferInstanceAs (DiscreteTopology Γ)
  let bΓ := Module.Free.chooseBasis ℤ Γ
  let F := ZSpan.fundamentalDomain (bΓ.ofZLatticeBasis ℝ Γ)
  have hfund : IsAddFundamentalDomain Γ.toAddSubgroup F volume :=
    ZLattice.isAddFundamentalDomain bΓ volume
  have hvolF : volume F = ENNReal.ofReal V := by
    have hcov := ZLattice.covolume_eq_measure_fundamentalDomain Γ volume hfund
    have hfin : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
    rw [measureReal_def] at hcov
    rw [← ENNReal.ofReal_toReal hfin, ← hcov]
  have hvol_boxSet : volume boxSet = ENNReal.ofReal (D * ((2 : ℝ) ^ d * V)) := by
    rw [show boxSet = Set.Icc (-bVec) bVec from rfl, Real.volume_Icc_pi]
    simp_rw [Pi.neg_apply]
    have hreidx : ∏ k : Fin d, ENNReal.ofReal (bVec k - -bVec k) =
        ENNReal.ofReal (2 * ((1 / 2 : ℝ) * Real.log T)) *
          ∏ i : Fin (d - 1), ENNReal.ofReal (2 * η i) := by
      rw [← Equiv.prod_comp (finCongr (Nat.sub_add_cancel hd0)), Fin.prod_univ_succ]
      congr 1
      · have h0 : finCongr (Nat.sub_add_cancel hd0) 0 = ⟨0, hd0⟩ := rfl
        have hb0 : bVec ⟨0, hd0⟩ = (1 / 2 : ℝ) * Real.log T := by
          dsimp [bVec]; rw [finSuccFunEquiv_apply_zero, Fin.cons_zero]
        rw [h0, hb0, sub_neg_eq_add, two_mul]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : finCongr (Nat.sub_add_cancel hd0) i.succ = ⟨i.val + 1, by omega⟩ := by
          ext; simp
        have hbi : bVec ⟨i.val + 1, by omega⟩ = η i := by
          dsimp [bVec]; rw [finSuccFunEquiv_apply_succ, Fin.cons_succ]
        rw [hi, hbi, sub_neg_eq_add, two_mul]
    rw [hreidx, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by linarith [hη_pos i])]
    have hprod_2η : ∏ i : Fin (d - 1), 2 * η i = (2 : ℝ) ^ (d - 1) * ∏ i, η i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [hprod_2η, hη_prod, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2d : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hd0, pow_succ]
    dsimp [J]
    rw [h2d]
    have hlog_ne : Real.log T ≠ 0 := hlogT_pos.ne'
    field_simp [hlog_ne]
  have hvol_B : volume B = ENNReal.ofReal ((2 : ℝ) ^ d * V) := by
    change volume (Φ ⁻¹' boxSet) = _
    rw [Measure.addHaar_preimage_linearEquiv volume Φ boxSet]
    have hdet_symm : |LinearMap.det (Φ.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| = D⁻¹ := by
      rw [LinearEquiv.det_coe_symm, det_blockLiftEquiv, abs_inv]
    rw [hdet_symm, hvol_boxSet, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← mul_assoc, inv_mul_cancel₀ hD_pos.ne', one_mul]
  have hbox_vol : volume F * 2 ^ finrank ℝ (Fin d → ℝ) ≤ volume B := by
    rw [hvolF, hvol_B, finrank_fintype_fun_eq_card, Fintype.card_fin]
    have h2pow : (2 : ENNReal) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by positivity)]
    rw [h2pow, ← ENNReal.ofReal_mul hV_pos.le, mul_comm V]
  obtain ⟨x, hx_nz, hx_box⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure hfund
      hB_symm hB_conv hB_comp hbox_vol
  let y : Fin d → ℝ := if x.1 (gammaIndexEquiv hd0 hdim (Sum.inl ())) < 0 then -x.1 else x.1
  have hy_mem : y ∈ Γ := by dsimp [y]; split_ifs; exacts [Γ.neg_mem x.2, x.2]
  have hy_nz : y ≠ 0 := by
    dsimp [y]; split_ifs
    · exact fun h ↦ hx_nz (Subtype.ext (neg_eq_zero.mp h))
    · exact Subtype.coe_ne_coe.mpr hx_nz
  have hy_box : y ∈ B := by
    dsimp [y]; split_ifs; exacts [hB_symm _ hx_box, hx_box]
  have hy0_nonneg : 0 ≤ y (gammaIndexEquiv hd0 hdim (Sum.inl ())) := by
    dsimp [y]; split_ifs with hlt
    · simpa using hlt.le
    · exact not_lt.mp hlt
  obtain ⟨v, hv, hv0, hv_lam, hvθ⟩ := (mem_gammaLattice hd0 hdim).mp hy_mem
  let p : Fin (d - 1) → ℝ := fun i ↦ y ⟨i.val + 1, by omega⟩
  have hyB := (hB_mem y).mp hy_box
  have hYp_le : ∀ i : Fin (d - 1), |Y (thetaEquiv hd0 hdim p) i| ≤ η i := hyB.2
  have hYp_norm : ‖Y (thetaEquiv hd0 hdim p)‖ ≤ ‖η‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg η)]
    intro i
    rw [Real.norm_eq_abs]
    refine (hYp_le i).trans ?_
    simpa [Real.norm_eq_abs, abs_of_pos (hη_pos i)] using norm_le_pi_norm η i
  have hp_bound : max ‖p‖ ‖((thetaEquiv hd0 hdim p : conjugateSpace hdim) : Fin d → ℂ)‖ ≤
      L * ‖η‖ :=
    (hL p).trans (mul_le_mul_of_nonneg_left hYp_norm hL_pos.le)
  have hp_norm_le : ‖p‖ ≤ L * ‖η‖ := (le_max_left _ _).trans hp_bound
  have hp_le_quarter : ‖p‖ ≤ 1 / 4 := hp_norm_le.trans hη_bound
  have hv_log_pos : 0 < Real.log ((v : K) : ℝ) := by
    refine lt_of_le_of_ne (hv0 ▸ hy0_nonneg) (fun h0 ↦ ?_)
    have hvpos : (0 : ℝ) < ((v : K) : ℝ) := mem_posMultiplierUnits.mp hv
    have hv1 : ((v : K) : ℝ) = 1 :=
      ((Real.log_eq_zero.mp h0.symm).resolve_left hvpos.ne').resolve_right (fun hm ↦ by linarith)
    have hv_eq_one : v = 1 :=
      multiplierRing_unit_coe_injective Λ
        (Subtype.ext (by simpa [multiplierRing_unit_coe_one] using hv1))
    subst hv_eq_one
    apply hy_nz
    ext i
    obtain ⟨s, rfl⟩ := (gammaIndexEquiv hd0 hdim).surjective i
    rcases s with ⟨⟩ | (a | j)
    · rw [hv0]; simp
    · rw [hv_lam a]; simp
    · have hidx : gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j)) =
          ⟨(thetaIndexEquiv hd0 hdim (Sum.inr j)).val + 1, by omega⟩ := by
        ext; rw [gammaIndexEquiv_inr_val]; simp; omega
      have hpj : |y (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j)))| ≤ 1 / 4 := by
        rw [hidx]
        simpa [p, Real.norm_eq_abs] using
          (norm_le_pi_norm p (thetaIndexEquiv hd0 hdim (Sum.inr j))).trans hp_le_quarter
      have hpi : 3 < Real.pi := Real.pi_gt_three
      exact angle_eq_zero_of_exp_eq_one (by linarith)
        (by simpa [multiplierRing_unit_coe_one] using hvθ j)
  have hv_gt_one : (1 : ℝ) < ((v : K) : ℝ) :=
    (Real.log_pos_iff (mem_posMultiplierUnits.mp hv).le).mp hv_log_pos
  have hv_log_le : Real.log ((v : K) : ℝ) ≤ (1 / 2 : ℝ) * Real.log T := by
    have h0_le : |y ⟨0, hd0⟩| ≤ (1 / 2 : ℝ) * Real.log T := hyB.1
    have hg0 : gammaIndexEquiv hd0 hdim (Sum.inl ()) = ⟨0, hd0⟩ := gammaIndexEquiv_inl hd0 hdim ()
    rw [← hg0, hv0, abs_of_pos hv_log_pos] at h0_le
    exact h0_le
  let u : (multiplierRing Λ)ˣ := v ^ 2
  have hu_coe : ((u : K) : ℝ) = ((v : K) : ℝ) ^ 2 := by
    have hu2 : (u : K) = (v : K) ^ (2 : ℤ) := by simp [u]
    rw [hu2, zpow_two, IntermediateField.coe_mul, sq]
  have hu_gt_one : (1 : ℝ) < ((u : K) : ℝ) := by rw [hu_coe]; nlinarith [hv_gt_one]
  have hu_pos : (0 : ℝ) < ((u : K) : ℝ) := zero_lt_one.trans hu_gt_one
  have hu_le_T : ((u : K) : ℝ) ≤ T := by
    rw [← Real.log_le_log_iff hu_pos hT_pos, hu_coe, Real.log_pow, Nat.cast_ofNat]
    linarith
  have hu_tp : NumberField.IsTotallyPositive (u : K) := by
    have hu2 : (u : K) = (v : K) ^ 2 := by
      have h : (u : K) = (v : K) ^ (2 : ℤ) := by simp [u]
      simpa using h
    rw [hu2]
    exact NumberField.isTotallyPositive_sq (multiplierRing_unit_coe_ne_zero v)
  have hzeta_eq : zetaVec hd0 hdim u = (2 : ℝ) • thetaEquiv hd0 hdim p := by
    apply (thetaEquiv hd0 hdim).symm.injective
    rw [map_smul, LinearEquiv.symm_apply_apply]
    ext idx
    obtain ⟨s, rfl⟩ := (thetaIndexEquiv hd0 hdim).surjective idx
    rcases s with a | j
    · rw [thetaEquiv_symm_zetaVec_inl, Pi.smul_apply, smul_eq_mul]
      have hu_zpow : u = v ^ (2 : ℤ) := rfl
      rw [hu_zpow, lambdaCoord_zpow, Int.cast_ofNat]
      have ha_idx : gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inl a)) =
          ⟨(thetaIndexEquiv hd0 hdim (Sum.inl a)).val + 1, by omega⟩ := by
        ext; rw [gammaIndexEquiv_inr_val]; simp; omega
      have hpa : p (thetaIndexEquiv hd0 hdim (Sum.inl a)) =
          y (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inl a))) := by
        rw [ha_idx]
      rw [hpa, hv_lam a]
    · rw [thetaEquiv_symm_zetaVec_inr, Pi.smul_apply, smul_eq_mul]
      have hj_idx : gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j)) =
          ⟨(thetaIndexEquiv hd0 hdim (Sum.inr j)).val + 1, by omega⟩ := by
        ext; rw [gammaIndexEquiv_inr_val]; simp; omega
      have hpj : p (thetaIndexEquiv hd0 hdim (Sum.inr j)) =
          y (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j))) := by
        rw [hj_idx]
      have hpj_abs : |p (thetaIndexEquiv hd0 hdim (Sum.inr j))| ≤ 1 / 4 := by
        simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm p (thetaIndexEquiv hd0 hdim (Sum.inr j))).trans hp_le_quarter
      have hz_ne : sigmaConj hdim (complexPosIdx hdim j) (v : K) ≠ 0 :=
        (map_ne_zero _).mpr (multiplierRing_unit_coe_ne_zero v)
      have hu_sq : sigmaConj hdim (complexPosIdx hdim j) (u : K) =
          (sigmaConj hdim (complexPosIdx hdim j) (v : K)) ^ 2 := by
        have h : (u : K) = (v : K) ^ (2 : ℤ) := by simp [u]
        rw [h, zpow_two, map_mul, sq]
      rw [hu_sq]
      exact angle_eq_two_mul_of_exp_sq hpj_abs hz_ne (hpj ▸ hvθ j)
  refine ⟨u, hu_tp, hu_gt_one, hu_le_T, fun i ↦ ?_, ?_, by linarith⟩
  · rw [hzeta_eq, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hYp_le i) (by positivity)
  · have hcoe : ((zetaVec hd0 hdim u : conjugateSpace hdim) : Fin d → ℂ) =
        (2 : ℝ) • ((thetaEquiv hd0 hdim p : conjugateSpace hdim) : Fin d → ℂ) := by
      rw [hzeta_eq]
      rfl
    rw [hcoe, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hp_bound) (by positivity)

/-- **Lemma (`lem.BalanceBox`)**: for `d ≥ 2` and any linear isomorphism `Y : H ≃ₗ[ℝ] ℝ^{d-1}`,
there exist constants `L > 0` and `J > 0` such that for all `T > 1` and `η₂, ..., η_d > 0`
satisfying `∏ i, η i = J / log T` and `L * max_i η_i ≤ 1 / 4`, there is a totally positive unit
`u ∈ Z_Λˣ` with `1 < u ≤ T`, `|Y_i(ζ(u))| ≤ 2 η_i`, and `‖ζ(u)‖ ≤ 2 L max_i η_i ≤ 1 / 2`. -/
theorem exists_balanced_unit_box {d : ℕ} (hd : 2 ≤ d)
    {K : IntermediateField ℚ ℝ} [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    (Y : traceZeroSpace hdim ≃ₗ[ℝ] (Fin (d - 1) → ℝ)) :
    ∃ L > (0 : ℝ), ∃ J > (0 : ℝ), ∀ {T : ℝ} (η : Fin (d - 1) → ℝ),
      1 < T → (∀ i, 0 < η i) → (∏ i, η i = J / Real.log T) → L * ‖η‖ ≤ 1 / 4 →
      ∃ u : (multiplierRing Λ)ˣ, NumberField.IsTotallyPositive (u : K) ∧
        (1 : ℝ) < (u : K) ∧ (u : K) ≤ T ∧
        (∀ i, |Y (zetaVec (by omega : 0 < d) hdim u) i| ≤ 2 * η i) ∧
        ‖((zetaVec (by omega : 0 < d) hdim u : conjugateSpace hdim) : Fin d → ℂ)‖ ≤
          2 * L * ‖η‖ ∧
        2 * L * ‖η‖ ≤ 1 / 2 := by
  have hd0 : 0 < d := by omega
  let A : (Fin (d - 1) → ℝ) ≃ₗ[ℝ] (Fin (d - 1) → ℝ) := (thetaEquiv hd0 hdim).trans Y
  let A_symm : (Fin (d - 1) → ℝ) →L[ℝ] (Fin (d - 1) → ℝ) := A.symm.toContinuousLinearEquiv
  let Y_symm : (Fin (d - 1) → ℝ) →L[ℝ] traceZeroSpace hdim := Y.symm.toContinuousLinearEquiv
  let L : ℝ := max 1 (max ‖A_symm‖ ‖Y_symm‖)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL : ∀ p : Fin (d - 1) → ℝ,
      max ‖p‖ ‖((thetaEquiv hd0 hdim p : conjugateSpace hdim) : Fin d → ℂ)‖ ≤
        L * ‖Y (thetaEquiv hd0 hdim p)‖ := fun p ↦ by
    have hp1 : ‖p‖ ≤ ‖A_symm‖ * ‖Y (thetaEquiv hd0 hdim p)‖ := by
      have hp_eq : p = A_symm (Y (thetaEquiv hd0 hdim p)) := by
        change p = A.symm (A p)
        simp
      conv_lhs => rw [hp_eq]
      exact A_symm.le_opNorm _
    have hp2 : ‖((thetaEquiv hd0 hdim p : conjugateSpace hdim) : Fin d → ℂ)‖ ≤
        ‖Y_symm‖ * ‖Y (thetaEquiv hd0 hdim p)‖ := by
      have hnorm_eq : ‖((thetaEquiv hd0 hdim p : conjugateSpace hdim) : Fin d → ℂ)‖ =
          ‖thetaEquiv hd0 hdim p‖ := rfl
      have hth_eq : thetaEquiv hd0 hdim p = Y_symm (Y (thetaEquiv hd0 hdim p)) := by
        change thetaEquiv hd0 hdim p = Y.symm (Y (thetaEquiv hd0 hdim p))
        simp
      rw [hnorm_eq]
      conv_lhs => rw [hth_eq]
      exact Y_symm.le_opNorm _
    refine max_le ?_ ?_
    · exact hp1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
    · exact hp2.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
  obtain ⟨J, hJ_pos, hJ⟩ := exists_balanced_unit_box_of_bound hd hdim Λ Y hL_pos hL
  exact ⟨L, hL_pos, J, hJ_pos, hJ⟩

end BalanceBox

end Papers.arxiv_2609_29469
