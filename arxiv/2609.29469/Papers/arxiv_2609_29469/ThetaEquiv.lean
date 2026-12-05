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

public import Papers.arxiv_2609_29469.ConjugateSpace

import Papers.arxiv_2609_29469.LambdaCoords

/-!
# Logarithmic-Angular Hyperplane Parameterization

This module constructs the coordinate partition `thetaIndexEquiv` of `Fin (d - 1)` into
`r + z - 1` real/complex logarithmic coordinates and `z` angular coordinates, together with the
canonical linear isomorphism `thetaEquiv : (Fin (d - 1) → ℝ) ≃ₗ[ℝ] traceZeroSpace hdim` from
Section 5 (`lem.BalanceBox`) of Dhanda, Flynn, and Haynes, *A geometric proof of Peck's theorem*
(`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.thetaIndexEquiv`: splitting of `Fin (d - 1)` into `r + z - 1`
  logarithmic coordinates and `z` angular coordinates.
* `Papers.arxiv_2609_29469.thetaEquiv`: linear isomorphism
  `(Fin (d - 1) → ℝ) ≃ₗ[ℝ] traceZeroSpace hdim` parametrized by `(λ₁, ..., λ_{r+z-1}, θ)` with
  dependent coordinate `λ_{r+z}` determined by `∑_k λ_k + 2 ∑_j λ_{r+j} = 0`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 5 (`lem.BalanceBox`, lines 430–439):
  `thetaIndexEquiv`, `thetaEquiv`, and coordinate/inverse evaluation lemmas.

## Formalization Notes

None.
-/

public section

open Module NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2609_29469

section ThetaEquiv

/-- Partition of `Fin (d - 1)` into `r + z - 1` independent logarithmic coordinates and `z`
angular coordinates. -/
noncomputable def thetaIndexEquiv {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) :
    Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) ⊕ Fin (nrComplexPlaces K) ≃
      Fin (d - 1) :=
  let hsum : ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) + nrComplexPlaces K = d - 1 := by
    have h1 := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
    have h2 := one_le_rank_places hd hdim
    omega
  finSumFinEquiv.trans (finCongr hsum)

@[simp]
theorem thetaIndexEquiv_inl_val {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) :
    (thetaIndexEquiv hd hdim (Sum.inl k)).val = k.val := by
  simp [thetaIndexEquiv, finSumFinEquiv_apply_left]

@[simp]
theorem thetaIndexEquiv_inr_val {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (j : Fin (nrComplexPlaces K)) :
    (thetaIndexEquiv hd hdim (Sum.inr j)).val =
      ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) + j.val := by
  simp [thetaIndexEquiv, finSumFinEquiv_apply_right]


private def lambdaWeight (r z : ℕ) (m : Fin (r + z)) : ℝ :=
  if m.val < r then 1 else 2

private lemma lambdaWeight_ne_zero (r z : ℕ) (m : Fin (r + z)) : lambdaWeight r z m ≠ 0 := by
  dsimp [lambdaWeight]
  split_ifs <;> norm_num

private lemma lambdaWeight_castAdd (r z : ℕ) (k : Fin r) :
    lambdaWeight r z (Fin.castAdd z k) = 1 := by
  simp [lambdaWeight, k.isLt]

private lemma lambdaWeight_natAdd (r z : ℕ) (j : Fin z) :
    lambdaWeight r z (Fin.natAdd r j) = 2 := by
  simp [lambdaWeight]

private lemma lambdaWeight_last {r z : ℕ} (hrz : 1 ≤ r + z) :
    lambdaWeight r z (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1))) =
      if z = 0 then 1 else 2 := by
  dsimp [lambdaWeight]
  by_cases hz : z = 0
  · have hlt : r - 1 < r := by omega
    simp [hz, hlt]
  · have hle : r ≤ r + z - 1 := by omega
    simp [hz, hle]

private noncomputable def extendLambda {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) :
    (Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ) →ₗ[ℝ]
      (Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) → ℝ) where
  toFun q m :=
    let r := nrRealPlaces K - 1
    let z := nrComplexPlaces K
    let hrz := one_le_rank_places hd hdim
    if hm : m.val < r + z - 1 then q ⟨m.val, hm⟩
    else -(∑ a : Fin (r + z - 1),
        lambdaWeight r z (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc) * q a) /
      lambdaWeight r z (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1)))
  map_add' q₁ q₂ := by
    ext m
    dsimp only [Pi.add_apply]
    split_ifs with hm
    · rfl
    · simp only [mul_add, Finset.sum_add_distrib, neg_add]
      ring
  map_smul' c q := by
    ext m
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with hm
    · rfl
    · simp only [mul_left_comm, ← Finset.mul_sum]
      ring

private lemma extendLambda_castSucc {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (q : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ)
    (a : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) :
    extendLambda hd hdim q
        (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) a.castSucc) = q a := by
  dsimp [extendLambda]
  split_ifs with hm
  · rfl
  · exact absurd (by simp) hm

private lemma extendLambda_last {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (q : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ) :
    extendLambda hd hdim q
        (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
          (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1))) =
      -(∑ a : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
          (if a.val < nrRealPlaces K - 1 then (1 : ℝ) else 2) * q a) /
        (if nrComplexPlaces K = 0 then (1 : ℝ) else 2) := by
  dsimp [extendLambda]
  simp only [lt_self_iff_false, ↓reduceDIte]
  rw [lambdaWeight_last (one_le_rank_places hd hdim)]
  congr 2

private lemma sum_lambdaWeight_mul_extendLambda {d : ℕ} (hd : 0 < d)
    {K : IntermediateField ℚ ℝ} [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (q : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ) :
    ∑ m : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K),
      lambdaWeight (nrRealPlaces K - 1) (nrComplexPlaces K) m * extendLambda hd hdim q m = 0 := by
  let r := nrRealPlaces K - 1
  let z := nrComplexPlaces K
  let hrz := one_le_rank_places hd hdim
  rw [← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hrz)), Fin.sum_univ_castSucc]
  have hcast : ∀ a : Fin (r + z - 1),
      extendLambda hd hdim q (finCongr (Nat.sub_add_cancel hrz) a.castSucc) = q a :=
    fun a ↦ extendLambda_castSucc hd hdim q a
  have hlast_eq : extendLambda hd hdim q
      (finCongr (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1))) =
      -(∑ a : Fin (r + z - 1),
          lambdaWeight r z (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc) * q a) /
        lambdaWeight r z (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1))) := by
    have hnot : ¬ (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1))).val < r + z - 1 := by
      simp
    change extendLambda hd hdim q (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1))) = _
    dsimp [extendLambda]
    split_ifs with hm
    · exact absurd hm hnot
    · rfl
  have hw0 := lambdaWeight_ne_zero r z (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1)))
  calc (∑ a : Fin (r + z - 1), lambdaWeight r z (finCongr (Nat.sub_add_cancel hrz) a.castSucc) *
          extendLambda hd hdim q (finCongr (Nat.sub_add_cancel hrz) a.castSucc)) +
        lambdaWeight r z (finCongr (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1))) *
          extendLambda hd hdim q (finCongr (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1)))
      = (∑ a : Fin (r + z - 1), lambdaWeight r z (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc) *
            q a) +
          lambdaWeight r z (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1))) *
            (-(∑ a : Fin (r + z - 1), lambdaWeight r z
                (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc) * q a) /
              lambdaWeight r z (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1)))) := by
        congr 1
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hcast a]; rfl
        · rw [hlast_eq]; rfl
    _ = 0 := by rw [mul_div_cancel₀ _ hw0, add_neg_cancel]

private lemma sum_real_add_two_complex_eq_sum_lambdaWeight (r z : ℕ) (f : Fin (r + z) → ℝ) :
    ∑ k : Fin r, f (Fin.castAdd z k) + 2 * ∑ j : Fin z, f (Fin.natAdd r j) =
      ∑ m : Fin (r + z), lambdaWeight r z m * f m := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := r) (n := z)), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    change f (Fin.castAdd z k) = lambdaWeight r z (Fin.castAdd z k) * f (Fin.castAdd z k)
    rw [lambdaWeight_castAdd, one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change 2 * f (Fin.natAdd r j) = lambdaWeight r z (Fin.natAdd r j) * f (Fin.natAdd r j)
    rw [lambdaWeight_natAdd]

private lemma eq_extendLambda_of_weighted_sum_zero {d : ℕ} (hd : 0 < d)
    {K : IntermediateField ℚ ℝ} [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (lam : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) → ℝ)
    (hsum : ∑ k : Fin (nrRealPlaces K - 1), lam (Fin.castAdd (nrComplexPlaces K) k) +
      2 * ∑ j : Fin (nrComplexPlaces K), lam (Fin.natAdd (nrRealPlaces K - 1) j) = 0) :
    lam = extendLambda hd hdim (fun a ↦ lam (Fin.cast (Nat.sub_add_cancel
      (one_le_rank_places hd hdim)) a.castSucc)) := by
  let r := nrRealPlaces K - 1
  let z := nrComplexPlaces K
  let hrz := one_le_rank_places hd hdim
  let q : Fin (r + z - 1) → ℝ := fun a ↦ lam (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc)
  have h1 : ∑ m : Fin (r + z), lambdaWeight r z m * lam m = 0 := by
    rw [← sum_real_add_two_complex_eq_sum_lambdaWeight]
    exact hsum
  have h2 : ∑ m : Fin (r + z), lambdaWeight r z m * extendLambda hd hdim q m = 0 :=
    sum_lambdaWeight_mul_extendLambda hd hdim q
  have hdiff : ∑ m : Fin (r + z), lambdaWeight r z m * (lam m - extendLambda hd hdim q m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  rw [← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hrz)), Fin.sum_univ_castSucc] at hdiff
  have hfirst : ∑ a : Fin (r + z - 1),
      lambdaWeight r z (finCongr (Nat.sub_add_cancel hrz) a.castSucc) *
        (lam (finCongr (Nat.sub_add_cancel hrz) a.castSucc) -
          extendLambda hd hdim q (finCongr (Nat.sub_add_cancel hrz) a.castSucc)) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    change lambdaWeight r z (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc) *
      (q a - extendLambda hd hdim q (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc)) = 0
    rw [extendLambda_castSucc, sub_self, mul_zero]
  rw [hfirst, zero_add] at hdiff
  have hw0 := lambdaWeight_ne_zero r z (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1)))
  have hlast : lam (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1))) =
      extendLambda hd hdim q (Fin.cast (Nat.sub_add_cancel hrz) (Fin.last (r + z - 1))) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hw0)
  ext m
  obtain ⟨m', rfl⟩ := (finCongr (Nat.sub_add_cancel hrz)).surjective m
  refine Fin.lastCases ?_ (fun a ↦ ?_) m'
  · exact hlast
  · change lam (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc) =
      extendLambda hd hdim q (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc)
    rw [extendLambda_castSucc]

private noncomputable def buildThetaVec {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (p : Fin (d - 1) → ℝ) :
    Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) ⊕ Fin (nrComplexPlaces K)) → ℂ
  | Sum.inl k =>
      (extendLambda hd hdim (fun a ↦ p (thetaIndexEquiv hd hdim (Sum.inl a)))
        (Fin.castAdd (nrComplexPlaces K) k) : ℂ)
  | Sum.inr (Sum.inl j) =>
      ⟨extendLambda hd hdim (fun a ↦ p (thetaIndexEquiv hd hdim (Sum.inl a)))
          (Fin.natAdd (nrRealPlaces K - 1) j),
        p (thetaIndexEquiv hd hdim (Sum.inr j))⟩
  | Sum.inr (Sum.inr j) =>
      star ⟨extendLambda hd hdim (fun a ↦ p (thetaIndexEquiv hd hdim (Sum.inl a)))
          (Fin.natAdd (nrRealPlaces K - 1) j),
        p (thetaIndexEquiv hd hdim (Sum.inr j))⟩

private lemma buildThetaVec_mem {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (p : Fin (d - 1) → ℝ) :
    (fun i : Fin d ↦ buildThetaVec hd hdim p ((sigmaTailEquiv hdim).symm i)) ∈
      conjugateSpace hdim := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · dsimp only
    rw [← sigmaTailEquiv_inl hdim k, Equiv.symm_apply_apply]
    rfl
  · dsimp only
    rw [← sigmaTailEquiv_inr_inl hdim j, ← sigmaTailEquiv_inr_inr hdim j,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

private lemma buildThetaVec_sum_zero {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (p : Fin (d - 1) → ℝ) :
    ∑ i : Fin d, buildThetaVec hd hdim p ((sigmaTailEquiv hdim).symm i) = 0 := by
  classical
  rw [← Equiv.sum_comp (sigmaTailEquiv hdim), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, buildThetaVec]
  rw [← Finset.sum_add_distrib]
  set q : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ :=
    fun a ↦ p (thetaIndexEquiv hd hdim (Sum.inl a))
  have hsum_lam := sum_lambdaWeight_mul_extendLambda hd hdim q
  rw [← sum_real_add_two_complex_eq_sum_lambdaWeight] at hsum_lam
  have hcomplex : ∀ j : Fin (nrComplexPlaces K),
      (⟨extendLambda hd hdim q (Fin.natAdd (nrRealPlaces K - 1) j),
          p (thetaIndexEquiv hd hdim (Sum.inr j))⟩ : ℂ) +
        star (⟨extendLambda hd hdim q (Fin.natAdd (nrRealPlaces K - 1) j),
          p (thetaIndexEquiv hd hdim (Sum.inr j))⟩ : ℂ) =
      ((2 * extendLambda hd hdim q (Fin.natAdd (nrRealPlaces K - 1) j) : ℝ) : ℂ) := fun j ↦ by
    apply Complex.ext <;> simp [two_mul]
  simp_rw [hcomplex]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Complex.ofReal_add,
    hsum_lam, Complex.ofReal_zero]

private noncomputable def thetaFun {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (p : Fin (d - 1) → ℝ) :
    traceZeroSpace hdim :=
  ⟨⟨fun i ↦ buildThetaVec hd hdim p ((sigmaTailEquiv hdim).symm i),
      buildThetaVec_mem hd hdim p⟩,
    buildThetaVec_sum_zero hd hdim p⟩

private noncomputable def thetaInvFun {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (ξ : traceZeroSpace hdim) : Fin (d - 1) → ℝ :=
  fun i ↦ match (thetaIndexEquiv hd hdim).symm i with
    | Sum.inl a =>
        let a' : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) :=
          Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) a.castSucc
        match finSumFinEquiv.symm a' with
        | Sum.inl k => (((ξ : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim k)).re
        | Sum.inr j => (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j)).re
    | Sum.inr j => (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j)).im

/-- Canonical `ℝ`-linear isomorphism `(Fin (d - 1) → ℝ) ≃ₗ[ℝ] traceZeroSpace hdim` sending
`(λ₁, ..., λ_{r+z-1}, θ)` to `ξ ∈ H` with `ξ_k = λ_k` (`k < r`), `ξ_{r+j} = λ_{r+j} + i θ_j`,
`ξ_{r+z+j} = λ_{r+j} - i θ_j`, and `λ_{r+z}` determined by `∑_k λ_k + 2 ∑_j λ_{r+j} = 0`. -/
noncomputable def thetaEquiv {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) :
    (Fin (d - 1) → ℝ) ≃ₗ[ℝ] traceZeroSpace hdim where
  toFun := thetaFun hd hdim
  map_add' p₁ p₂ := by
    let q₁ : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ :=
      fun a ↦ p₁ (thetaIndexEquiv hd hdim (Sum.inl a))
    let q₂ : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ :=
      fun a ↦ p₂ (thetaIndexEquiv hd hdim (Sum.inl a))
    have hq : (fun a ↦ p₁ (thetaIndexEquiv hd hdim (Sum.inl a)) +
        p₂ (thetaIndexEquiv hd hdim (Sum.inl a))) = q₁ + q₂ := rfl
    ext i
    dsimp [thetaFun]
    obtain ⟨s, rfl⟩ := (sigmaTailEquiv hdim).surjective i
    simp only [Equiv.symm_apply_apply]
    rcases s with k | (j | j)
    · dsimp [buildThetaVec]; rw [hq, map_add, Pi.add_apply, Complex.ofReal_add]
    · apply Complex.ext <;> dsimp [buildThetaVec]
      · rw [hq, map_add, Pi.add_apply]
    · apply Complex.ext <;> dsimp [buildThetaVec]
      · rw [hq, map_add, Pi.add_apply]
      · simp; ring
  map_smul' c p := by
    let q : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ :=
      fun a ↦ p (thetaIndexEquiv hd hdim (Sum.inl a))
    have hq : (fun a ↦ c * p (thetaIndexEquiv hd hdim (Sum.inl a))) = c • q := rfl
    ext i
    dsimp [thetaFun]
    obtain ⟨s, rfl⟩ := (sigmaTailEquiv hdim).surjective i
    simp only [Equiv.symm_apply_apply]
    rcases s with k | (j | j)
    · dsimp [buildThetaVec]; rw [hq, map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    · apply Complex.ext <;> dsimp [buildThetaVec]
      · rw [hq, map_smul, Pi.smul_apply, smul_eq_mul]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rfl
      · simp
    · apply Complex.ext <;> dsimp [buildThetaVec]
      · rw [hq, map_smul, Pi.smul_apply, smul_eq_mul]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          zero_mul, sub_zero]
        rfl
      · simp
  invFun := thetaInvFun hd hdim
  left_inv p := by
    ext i
    obtain ⟨s, rfl⟩ := (thetaIndexEquiv hd hdim).surjective i
    dsimp [thetaInvFun]
    rw [Equiv.symm_apply_apply]
    rcases s with a | j
    · dsimp only
      let a' : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) :=
        Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) a.castSucc
      have ha' : finSumFinEquiv (finSumFinEquiv.symm a') = a' := Equiv.apply_symm_apply _ _
      cases hcase : finSumFinEquiv.symm a' with
      | inl k =>
        have hk : Fin.castAdd (nrComplexPlaces K) k = a' := by
          simpa [hcase] using ha'
        dsimp [thetaFun]
        rw [← sigmaTailEquiv_inl hdim k, Equiv.symm_apply_apply]
        simp only [buildThetaVec, Complex.ofReal_re, hk]
        exact extendLambda_castSucc hd hdim _ a
      | inr j =>
        have hj : Fin.natAdd (nrRealPlaces K - 1) j = a' := by
          simpa [hcase] using ha'
        dsimp [thetaFun]
        rw [← sigmaTailEquiv_inr_inl hdim j, Equiv.symm_apply_apply]
        simp only [buildThetaVec, hj]
        exact extendLambda_castSucc hd hdim _ a
    · dsimp only [thetaFun]
      rw [← sigmaTailEquiv_inr_inl hdim j, Equiv.symm_apply_apply]
      rfl
  right_inv ξ := by
    let r := nrRealPlaces K - 1
    let z := nrComplexPlaces K
    let hrz := one_le_rank_places hd hdim
    let lam : Fin (r + z) → ℝ := fun m ↦ match finSumFinEquiv.symm m with
      | Sum.inl k => (((ξ : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim k)).re
      | Sum.inr j => (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j)).re
    have hlam_cast : ∀ k : Fin r,
        lam (Fin.castAdd z k) = (((ξ : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim k)).re :=
      fun k ↦ by
        dsimp [lam]
        rw [show Fin.castAdd z k = finSumFinEquiv (Sum.inl k) from rfl, Equiv.symm_apply_apply]
    have hlam_nat : ∀ j : Fin z,
        lam (Fin.natAdd r j) =
          (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j)).re :=
      fun j ↦ by
        dsimp [lam]
        rw [show Fin.natAdd r j = finSumFinEquiv (Sum.inr j) from rfl, Equiv.symm_apply_apply]
    have hsum0 : ∑ i : Fin d, ((ξ : conjugateSpace hdim) : Fin d → ℂ) i = 0 :=
      (mem_traceZeroSpace hdim).mp ξ.2
    have hsum_re : ∑ k : Fin r, lam (Fin.castAdd z k) +
        2 * ∑ j : Fin z, lam (Fin.natAdd r j) = 0 := by
      have hre := congrArg Complex.re hsum0
      rw [Complex.zero_re, Complex.re_sum, ← Equiv.sum_comp (sigmaTailEquiv hdim),
        Fintype.sum_sum_type, Fintype.sum_sum_type] at hre
      simp only [sigmaTailEquiv_inl, sigmaTailEquiv_inr_inl, sigmaTailEquiv_inr_inr] at hre
      have hconj_re : ∀ j : Fin z,
          (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexConjIdx hdim j)).re =
            (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j)).re := fun j ↦ by
        rw [(mem_conjugateSpace hdim).mp (ξ : conjugateSpace hdim).2 |>.2 j,
          Complex.star_def, Complex.conj_re]
      have hc2 : ∑ j : Fin z, (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j)).re +
          ∑ j : Fin z, (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexConjIdx hdim j)).re =
          2 * ∑ j : Fin z, lam (Fin.natAdd r j) := by
        simp_rw [hconj_re, ← hlam_nat]
        ring
      have hr1 : ∑ k : Fin r, (((ξ : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim k)).re =
          ∑ k : Fin r, lam (Fin.castAdd z k) := by
        refine Finset.sum_congr rfl fun k _ ↦ (hlam_cast k).symm
      rw [hr1, hc2] at hre
      exact hre
    have hlam_eq := eq_extendLambda_of_weighted_sum_zero hd hdim lam hsum_re
    have hq_eq : (fun a : Fin (r + z - 1) ↦
        thetaInvFun hd hdim ξ (thetaIndexEquiv hd hdim (Sum.inl a))) =
        fun a ↦ lam (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc) := by
      ext a
      dsimp [thetaInvFun, lam]
      rw [Equiv.symm_apply_apply]
      dsimp only
      cases finSumFinEquiv.symm (Fin.cast (Nat.sub_add_cancel hrz) a.castSucc) <;> rfl
    ext i
    obtain ⟨s, rfl⟩ := (sigmaTailEquiv hdim).surjective i
    dsimp [thetaFun]
    rw [Equiv.symm_apply_apply]
    rcases s with k | (j | j)
    · rw [sigmaTailEquiv_inl]
      dsimp [buildThetaVec]
      rw [hq_eq, ← hlam_eq, hlam_cast k]
      exact Complex.ext rfl ((mem_conjugateSpace hdim).mp (ξ : conjugateSpace hdim).2 |>.1 k).symm
    · rw [sigmaTailEquiv_inr_inl]
      dsimp [buildThetaVec]
      rw [hq_eq, ← hlam_eq, hlam_nat j]
      dsimp [thetaInvFun]
      rw [Equiv.symm_apply_apply]
    · rw [sigmaTailEquiv_inr_inr]
      dsimp [buildThetaVec]
      rw [hq_eq, ← hlam_eq, hlam_nat j,
        (mem_conjugateSpace hdim).mp (ξ : conjugateSpace hdim).2 |>.2 j]
      dsimp [thetaInvFun]
      rw [Equiv.symm_apply_apply]

/-- Real coordinate evaluation of `thetaEquiv` at `realIdx hdim k`. -/
theorem thetaEquiv_apply_realIdx {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (p : Fin (d - 1) → ℝ)
    (k : Fin (nrRealPlaces K - 1)) :
    ((thetaEquiv hd hdim p : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim k) =
      ((if hk : k.val < (nrRealPlaces K - 1) + nrComplexPlaces K - 1 then
          p (thetaIndexEquiv hd hdim (Sum.inl ⟨k.val, hk⟩))
        else -∑ a : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
          p (thetaIndexEquiv hd hdim (Sum.inl a))) : ℂ) := by
  dsimp [thetaEquiv, thetaFun]
  rw [← sigmaTailEquiv_inl hdim k, Equiv.symm_apply_apply]
  dsimp [buildThetaVec]
  by_cases hk : k.val < (nrRealPlaces K - 1) + nrComplexPlaces K - 1
  · simp only [hk, ↓reduceDIte]
    have hidx : Fin.castAdd (nrComplexPlaces K) k =
        Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
          (⟨k.val, hk⟩ : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)).castSucc := by
      ext; simp
    rw [hidx, extendLambda_castSucc]
  · simp only [hk, ↓reduceDIte]
    have hz : nrComplexPlaces K = 0 := by omega
    have hlast : Fin.castAdd (nrComplexPlaces K) k =
        Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
          (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) := by
      ext; simp; omega
    rw [hlast, extendLambda_last]
    have hsum : ∑ a : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
        (if a.val < nrRealPlaces K - 1 then (1 : ℝ) else 2) *
          p (thetaIndexEquiv hd hdim (Sum.inl a)) =
        ∑ a : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
          p (thetaIndexEquiv hd hdim (Sum.inl a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha : a.val < nrRealPlaces K - 1 := by omega
      simp [ha]
    rw [hsum]
    simp [hz]

/-- Real coordinate evaluation of `thetaEquiv` when `k.val < r + z - 1`. -/
theorem thetaEquiv_apply_realIdx_of_lt {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (p : Fin (d - 1) → ℝ)
    (k : Fin (nrRealPlaces K - 1))
    (hk : k.val < (nrRealPlaces K - 1) + nrComplexPlaces K - 1) :
    ((thetaEquiv hd hdim p : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim k) =
      (p (thetaIndexEquiv hd hdim (Sum.inl ⟨k.val, hk⟩)) : ℂ) := by
  rw [thetaEquiv_apply_realIdx]
  simp [hk]

/-- Complex coordinate evaluation of `thetaEquiv` at `complexPosIdx hdim j`. -/
theorem thetaEquiv_apply_complexPosIdx {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (p : Fin (d - 1) → ℝ)
    (j : Fin (nrComplexPlaces K)) :
    ((thetaEquiv hd hdim p : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j) =
      ⟨if hj : (nrRealPlaces K - 1) + j.val <
          (nrRealPlaces K - 1) + nrComplexPlaces K - 1 then
        p (thetaIndexEquiv hd hdim (Sum.inl ⟨(nrRealPlaces K - 1) + j.val, hj⟩))
      else -(1 / 2 : ℝ) * ∑ a : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
        (if a.val < nrRealPlaces K - 1 then (1 : ℝ) else 2) *
          p (thetaIndexEquiv hd hdim (Sum.inl a)),
        p (thetaIndexEquiv hd hdim (Sum.inr j))⟩ := by
  dsimp [thetaEquiv, thetaFun]
  rw [← sigmaTailEquiv_inr_inl hdim j, Equiv.symm_apply_apply]
  dsimp [buildThetaVec]
  congr 1
  by_cases hj : (nrRealPlaces K - 1) + j.val < (nrRealPlaces K - 1) + nrComplexPlaces K - 1
  · simp only [hj, ↓reduceDIte]
    have hidx : Fin.natAdd (nrRealPlaces K - 1) j =
        Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
          (⟨(nrRealPlaces K - 1) + j.val, hj⟩ :
            Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)).castSucc := by
      ext; simp
    rw [hidx, extendLambda_castSucc]
  · simp only [hj, ↓reduceDIte]
    have hne0 : nrComplexPlaces K ≠ 0 := Nat.ne_zero_of_lt (Nat.pos_of_ne_zero (Fin.pos j).ne')
    have hlast : Fin.natAdd (nrRealPlaces K - 1) j =
        Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
          (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) := by
      ext; simp; omega
    rw [hlast, extendLambda_last]
    simp only [hne0, ↓reduceIte]
    ring

@[simp]
theorem thetaEquiv_apply_complexPosIdx_im {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (p : Fin (d - 1) → ℝ)
    (j : Fin (nrComplexPlaces K)) :
    (((thetaEquiv hd hdim p : conjugateSpace hdim) : Fin d → ℂ)
        (complexPosIdx hdim j)).im =
      p (thetaIndexEquiv hd hdim (Sum.inr j)) := by
  rw [thetaEquiv_apply_complexPosIdx]

/-- Real part of `thetaEquiv` at `complexPosIdx hdim j` when `r + j < r + z - 1`. -/
theorem thetaEquiv_apply_complexPosIdx_re_of_lt {d : ℕ} (hd : 0 < d)
    {K : IntermediateField ℚ ℝ} [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (p : Fin (d - 1) → ℝ) (j : Fin (nrComplexPlaces K))
    (hj : (nrRealPlaces K - 1) + j.val < (nrRealPlaces K - 1) + nrComplexPlaces K - 1) :
    (((thetaEquiv hd hdim p : conjugateSpace hdim) : Fin d → ℂ)
        (complexPosIdx hdim j)).re =
      p (thetaIndexEquiv hd hdim (Sum.inl ⟨(nrRealPlaces K - 1) + j.val, hj⟩)) := by
  rw [thetaEquiv_apply_complexPosIdx]
  simp [hj]

/-- Conjugate coordinate evaluation of `thetaEquiv` at `complexConjIdx hdim j`. -/
theorem thetaEquiv_apply_complexConjIdx {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (p : Fin (d - 1) → ℝ)
    (j : Fin (nrComplexPlaces K)) :
    ((thetaEquiv hd hdim p : conjugateSpace hdim) : Fin d → ℂ) (complexConjIdx hdim j) =
      star (((thetaEquiv hd hdim p : conjugateSpace hdim) : Fin d → ℂ)
        (complexPosIdx hdim j)) :=
  ((mem_conjugateSpace hdim).mp (thetaEquiv hd hdim p : conjugateSpace hdim).2).2 j

/-- Inverse evaluation of `thetaEquiv` on logarithmic coordinates `Sum.inl a`. -/
theorem thetaEquiv_symm_apply_inl {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (ξ : traceZeroSpace hdim)
    (a : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) :
    (thetaEquiv hd hdim).symm ξ (thetaIndexEquiv hd hdim (Sum.inl a)) =
      if ha : a.val < nrRealPlaces K - 1 then
        (((ξ : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim ⟨a.val, ha⟩)).re
      else
        (((ξ : conjugateSpace hdim) : Fin d → ℂ)
          (complexPosIdx hdim ⟨a.val - (nrRealPlaces K - 1), by omega⟩)).re := by
  dsimp [thetaEquiv, thetaInvFun]
  rw [Equiv.symm_apply_apply]
  set a' : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) :=
    Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) a.castSucc
  change (match finSumFinEquiv.symm a' with
    | Sum.inl k => (((ξ : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim k)).re
    | Sum.inr j => (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j)).re) = _
  have ha' : finSumFinEquiv (finSumFinEquiv.symm a') = a' := Equiv.apply_symm_apply _ _
  cases hcase : finSumFinEquiv.symm a' with
  | inl k =>
    have hk : Fin.castAdd (nrComplexPlaces K) k = a' := by simpa [hcase] using ha'
    have hval : k.val = a.val := by simpa [a'] using congrArg Fin.val hk
    have ha : a.val < nrRealPlaces K - 1 := hval ▸ k.isLt
    have hk_eq : k = ⟨a.val, ha⟩ := Fin.ext hval
    simp only [ha, ↓reduceDIte]
    rw [hk_eq]
  | inr j =>
    have hj : Fin.natAdd (nrRealPlaces K - 1) j = a' := by simpa [hcase] using ha'
    have hval : (nrRealPlaces K - 1) + j.val = a.val := by
      simpa [a'] using congrArg Fin.val hj
    have hnot : ¬ a.val < nrRealPlaces K - 1 := by omega
    have hjlt : a.val - (nrRealPlaces K - 1) < nrComplexPlaces K := by
      have := j.isLt; omega
    have hj_eq : j = ⟨a.val - (nrRealPlaces K - 1), hjlt⟩ := Fin.ext (by dsimp; omega)
    simp only [hnot, ↓reduceDIte]
    rw [hj_eq]

/-- Inverse evaluation of `thetaEquiv` at real-place index `realIdx hdim k`. -/
theorem thetaEquiv_symm_apply_realIdx {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (ξ : traceZeroSpace hdim)
    (k : Fin (nrRealPlaces K - 1))
    (hk : k.val < (nrRealPlaces K - 1) + nrComplexPlaces K - 1) :
    (thetaEquiv hd hdim).symm ξ (thetaIndexEquiv hd hdim (Sum.inl ⟨k.val, hk⟩)) =
      (((ξ : conjugateSpace hdim) : Fin d → ℂ) (realIdx hdim k)).re := by
  rw [thetaEquiv_symm_apply_inl]
  simp [k.isLt]

/-- Inverse evaluation of `thetaEquiv` at complex-place index `complexPosIdx hdim j` (real part). -/
theorem thetaEquiv_symm_apply_complexPosIdx {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (ξ : traceZeroSpace hdim)
    (j : Fin (nrComplexPlaces K))
    (hj : (nrRealPlaces K - 1) + j.val < (nrRealPlaces K - 1) + nrComplexPlaces K - 1) :
    (thetaEquiv hd hdim).symm ξ
        (thetaIndexEquiv hd hdim (Sum.inl ⟨(nrRealPlaces K - 1) + j.val, hj⟩)) =
      (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j)).re := by
  rw [thetaEquiv_symm_apply_inl]
  have hnot : ¬ (nrRealPlaces K - 1) + j.val < nrRealPlaces K - 1 := by omega
  simp [hnot]

@[simp]
theorem thetaEquiv_symm_apply_inr {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (ξ : traceZeroSpace hdim)
    (j : Fin (nrComplexPlaces K)) :
    (thetaEquiv hd hdim).symm ξ (thetaIndexEquiv hd hdim (Sum.inr j)) =
      (((ξ : conjugateSpace hdim) : Fin d → ℂ) (complexPosIdx hdim j)).im := by
  dsimp [thetaEquiv, thetaInvFun]
  rw [Equiv.symm_apply_apply]

end ThetaEquiv

end Papers.arxiv_2609_29469
