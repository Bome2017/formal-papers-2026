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

public import Papers.arxiv_2609_29469.MinkowskiEmbedding

/-!
# Conjugate Space and Trace-Zero Hyperplane

This module formalizes the `d`-dimensional real subspace `V_ℝ ⊆ ℂ^d` of vectors respecting the
real and complex-conjugate symmetries of the non-identity embeddings `σ₁, ..., σ_d`, the real
coordinate bijection `coordRealEquiv : V_ℝ ≃ₗ[ℝ] ℝ^d`, and the trace-zero hyperplane
`H = {ξ ∈ V_ℝ | ∑ k, ξ_k = 0}` from Section 5 of Dhanda, Flynn, and Haynes, *A geometric proof
of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.conjugateSpace`, `Papers.arxiv_2609_29469.traceZeroSpace`:
  the `ℝ`-subspace `V_ℝ ⊆ ℂ^d` satisfying real/conjugate-pair symmetries and its trace-zero
  hyperplane `H ⊆ V_ℝ`, with dimension formulas `finrank_conjugateSpace` and
  `finrank_traceZeroSpace`.
* `Papers.arxiv_2609_29469.coordRealEquiv`: the canonical `ℝ`-linear isomorphism
  `ι : V_ℝ ≃ₗ[ℝ] ℝ^d` identifying Minkowski tail coordinates (`coordRealEquiv_sigmaConjTail`).

## Source correspondence

* Section 5 (lines 363–375): `conjugateSpace`, `traceZeroSpace`, `coordRealEquiv`,
  `finrank_conjugateSpace`, `finrank_traceZeroSpace`, and `coordRealEquiv_sigmaConjTail`.

## Formalization Notes

None.
-/

public section

open Module NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2609_29469

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

section ConjugateSpace

variable {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
variable (hdim : Module.finrank ℚ K = d + 1)

private noncomputable def conjTailEquiv :
    Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) ⊕ Fin (nrComplexPlaces K)) ≃ Fin d :=
  let hrz2 : (nrRealPlaces K - 1) + (nrComplexPlaces K + nrComplexPlaces K) = d := by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr hrz2))

@[simp]
private lemma conjTailEquiv_inl (k : Fin (nrRealPlaces K - 1)) :
    conjTailEquiv hdim (Sum.inl k) = realIdx hdim k := by
  ext; simp [conjTailEquiv, finSumFinEquiv_apply_left]

@[simp]
private lemma conjTailEquiv_inr_inl (j : Fin (nrComplexPlaces K)) :
    conjTailEquiv hdim (Sum.inr (Sum.inl j)) = complexPosIdx hdim j := by
  ext; simp [conjTailEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

@[simp]
private lemma conjTailEquiv_inr_inr (j : Fin (nrComplexPlaces K)) :
    conjTailEquiv hdim (Sum.inr (Sum.inr j)) = complexConjIdx hdim j := by
  ext; simp [conjTailEquiv, finSumFinEquiv_apply_right]; omega

/-- The `d`-dimensional real subspace `V_ℝ ⊆ ℂ^d` of vectors whose first `r` coordinates are
real and whose last `2z` coordinates occur in complex-conjugate pairs `(ξ_{r+j}, conj ξ_{r+j})`. -/
@[expose] def conjugateSpace : Submodule ℝ (Fin d → ℂ) where
  carrier :=
    {ξ : Fin d → ℂ |
      (∀ k : Fin (nrRealPlaces K - 1), (ξ (realIdx hdim k)).im = 0) ∧
        (∀ j : Fin (nrComplexPlaces K),
          ξ (complexConjIdx hdim j) = star (ξ (complexPosIdx hdim j)))}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ by simp⟩
  add_mem' {ξ η} hξ hη :=
    ⟨fun k ↦ by simp [hξ.1 k, hη.1 k],
     fun j ↦ by simp [hξ.2 j, hη.2 j]⟩
  smul_mem' c {ξ} hξ :=
    ⟨fun k ↦ by simp [Complex.real_smul, hξ.1 k],
     fun j ↦ by simp [Complex.real_smul, hξ.2 j]⟩

/-- Definitional carrier characterization of `conjugateSpace`. -/
theorem conjugateSpace_def :
    (conjugateSpace hdim : Set (Fin d → ℂ)) =
      {ξ : Fin d → ℂ |
        (∀ k : Fin (nrRealPlaces K - 1), (ξ (realIdx hdim k)).im = 0) ∧
          (∀ j : Fin (nrComplexPlaces K),
            ξ (complexConjIdx hdim j) = star (ξ (complexPosIdx hdim j)))} := rfl

/-- Membership characterization for `conjugateSpace`. -/
@[simp, grind =]
theorem mem_conjugateSpace {ξ : Fin d → ℂ} :
    ξ ∈ conjugateSpace hdim ↔
      (∀ k : Fin (nrRealPlaces K - 1), (ξ (realIdx hdim k)).im = 0) ∧
        (∀ j : Fin (nrComplexPlaces K),
          ξ (complexConjIdx hdim j) = star (ξ (complexPosIdx hdim j))) :=
  Iff.rfl

/-- The all-ones vector `(1, ..., 1) ∈ ℂ^d` lies in `conjugateSpace`. -/
theorem ones_mem_conjugateSpace : (1 : Fin d → ℂ) ∈ conjugateSpace hdim :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- `conjugateSpace` is closed under pointwise multiplication in `Fin d → ℂ`. -/
theorem mul_mem_conjugateSpace {ξ η : Fin d → ℂ}
    (hξ : ξ ∈ conjugateSpace hdim) (hη : η ∈ conjugateSpace hdim) :
    ξ * η ∈ conjugateSpace hdim := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · simp [Complex.mul_im, hξ.1 k, hη.1 k]
  · simp only [Pi.mul_apply, hξ.2 j, hη.2 j, Complex.star_def, map_mul]

/-- For every `β : K`, the conjugate vector `(σ₁(β), ..., σ_d(β))` lies in `conjugateSpace`. -/
theorem sigmaConjTail_mem_conjugateSpace (β : K) :
    (fun k : Fin d ↦ sigmaConj hdim k β) ∈ conjugateSpace hdim := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · dsimp only
    rw [sigmaConj_real_apply, Complex.ofReal_im]
  · dsimp only
    rw [sigmaConj_conj]; rfl

private noncomputable def evalCoordReal (ξ : Fin d → ℂ) :
    Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) × Fin 2) → ℝ
  | Sum.inl k => (ξ (realIdx hdim k)).re
  | Sum.inr (j, b) =>
      if b = 0 then (ξ (complexPosIdx hdim j)).re else (ξ (complexPosIdx hdim j)).im

private lemma evalCoordReal_add (ξ η : Fin d → ℂ) :
    evalCoordReal hdim (ξ + η) = evalCoordReal hdim ξ + evalCoordReal hdim η := by
  ext u; rcases u with k | ⟨j, b⟩
  · rfl
  · dsimp [evalCoordReal]; split_ifs <;> simp

private lemma evalCoordReal_smul (c : ℝ) (ξ : Fin d → ℂ) :
    evalCoordReal hdim (c • ξ) = c • evalCoordReal hdim ξ := by
  ext u; rcases u with k | ⟨j, b⟩
  · simp [evalCoordReal]
  · dsimp [evalCoordReal]; split_ifs <;> simp

private noncomputable def buildConjVec (v : Fin d → ℝ) :
    Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) ⊕ Fin (nrComplexPlaces K)) → ℂ
  | Sum.inl k => (v (realIdx hdim k) : ℂ)
  | Sum.inr (Sum.inl j) => ⟨v (complexReIdx hdim j), v (complexImIdx hdim j)⟩
  | Sum.inr (Sum.inr j) => star ⟨v (complexReIdx hdim j), v (complexImIdx hdim j)⟩

private lemma buildConjVec_mem (v : Fin d → ℝ) :
    (fun i : Fin d ↦ buildConjVec hdim v ((conjTailEquiv hdim).symm i)) ∈ conjugateSpace hdim := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · dsimp only
    rw [← conjTailEquiv_inl hdim k, Equiv.symm_apply_apply]; simp [buildConjVec]
  · dsimp only
    rw [← conjTailEquiv_inr_inl hdim j, ← conjTailEquiv_inr_inr hdim j,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

/-- The canonical `ℝ`-linear isomorphism `ι : V_ℝ ≃ₗ[ℝ] (Fin d → ℝ)` extracting the real
coordinates `ξ_k` (`1 ≤ k ≤ r`) and the real and imaginary parts of `ξ_{r+j}` (`1 ≤ j ≤ z`). -/
noncomputable def coordRealEquiv : conjugateSpace hdim ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun ξ i := evalCoordReal hdim (ξ : Fin d → ℂ) ((tailIndexEquiv hdim).symm i)
  map_add' ξ η := by ext i; simp [evalCoordReal_add]
  map_smul' c ξ := by ext i; simp [evalCoordReal_smul]
  invFun v := ⟨fun i ↦ buildConjVec hdim v ((conjTailEquiv hdim).symm i), buildConjVec_mem hdim v⟩
  left_inv ξ := by
    ext i
    obtain ⟨u, rfl⟩ := (conjTailEquiv hdim).surjective i
    dsimp; rw [Equiv.symm_apply_apply]
    rcases u with k | (j | j)
    · dsimp [buildConjVec]
      rw [conjTailEquiv_inl]
      conv_lhs => rw [← tailIndexEquiv_inl hdim k, Equiv.symm_apply_apply]
      dsimp [evalCoordReal]
      exact Complex.ext rfl (ξ.2.1 k).symm
    · dsimp [buildConjVec]
      rw [conjTailEquiv_inr_inl]
      conv_lhs =>
        rw [← tailIndexEquiv_inr_zero hdim j, Equiv.symm_apply_apply,
          ← tailIndexEquiv_inr_one hdim j, Equiv.symm_apply_apply]
      exact Complex.ext rfl rfl
    · dsimp [buildConjVec]
      rw [conjTailEquiv_inr_inr, ξ.2.2 j]
      simp only [← tailIndexEquiv_inr_zero hdim j, ← tailIndexEquiv_inr_one hdim j,
        Equiv.symm_apply_apply]
      dsimp [evalCoordReal]
  right_inv v := by
    ext i
    obtain ⟨u, rfl⟩ := (tailIndexEquiv hdim).surjective i
    dsimp; rw [Equiv.symm_apply_apply]
    rcases u with k | ⟨j, b⟩
    · dsimp [evalCoordReal]
      rw [tailIndexEquiv_inl]
      conv_lhs => rw [← conjTailEquiv_inl hdim k, Equiv.symm_apply_apply]
      rfl
    · rcases fin_two_cases b with rfl | rfl
      · dsimp [evalCoordReal]
        rw [tailIndexEquiv_inr_zero]
        conv_lhs => rw [← conjTailEquiv_inr_inl hdim j, Equiv.symm_apply_apply]
        rfl
      · dsimp [evalCoordReal]
        rw [tailIndexEquiv_inr_one]
        conv_lhs => rw [← conjTailEquiv_inr_inl hdim j, Equiv.symm_apply_apply]
        rfl

@[simp]
theorem coordRealEquiv_apply_real (ξ : conjugateSpace hdim) (k : Fin (nrRealPlaces K - 1)) :
    coordRealEquiv hdim ξ (realIdx hdim k) = ((ξ : Fin d → ℂ) (realIdx hdim k)).re := by
  rw [coordRealEquiv]
  dsimp
  conv_lhs => rw [← tailIndexEquiv_inl hdim k, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem coordRealEquiv_apply_complex_re (ξ : conjugateSpace hdim) (j : Fin (nrComplexPlaces K)) :
    coordRealEquiv hdim ξ (complexReIdx hdim j) = ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re := by
  rw [coordRealEquiv]
  dsimp
  conv_lhs => rw [← tailIndexEquiv_inr_zero hdim j, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem coordRealEquiv_apply_complex_im (ξ : conjugateSpace hdim) (j : Fin (nrComplexPlaces K)) :
    coordRealEquiv hdim ξ (complexImIdx hdim j) = ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im := by
  rw [coordRealEquiv]
  dsimp
  conv_lhs => rw [← tailIndexEquiv_inr_one hdim j, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem coordRealEquiv_symm_apply_real (v : Fin d → ℝ) (k : Fin (nrRealPlaces K - 1)) :
    ((coordRealEquiv hdim).symm v : Fin d → ℂ) (realIdx hdim k) = (v (realIdx hdim k) : ℂ) := by
  rw [coordRealEquiv]
  dsimp
  conv_lhs => rw [← conjTailEquiv_inl hdim k, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem coordRealEquiv_symm_apply_complexPos (v : Fin d → ℝ) (j : Fin (nrComplexPlaces K)) :
    ((coordRealEquiv hdim).symm v : Fin d → ℂ) (complexPosIdx hdim j) =
      ⟨v (complexReIdx hdim j), v (complexImIdx hdim j)⟩ := by
  rw [coordRealEquiv]
  dsimp
  conv_lhs => rw [← conjTailEquiv_inr_inl hdim j, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem coordRealEquiv_symm_apply_complexConj (v : Fin d → ℝ) (j : Fin (nrComplexPlaces K)) :
    ((coordRealEquiv hdim).symm v : Fin d → ℂ) (complexConjIdx hdim j) =
      star ⟨v (complexReIdx hdim j), v (complexImIdx hdim j)⟩ := by
  rw [coordRealEquiv]
  dsimp
  conv_lhs => rw [← conjTailEquiv_inr_inr hdim j, Equiv.symm_apply_apply]
  rfl

/-- Applying `coordRealEquiv` to `(σ₁(β), ..., σ_d(β))` recovers the last `d` coordinates of the
real Minkowski embedding `σ(β)`. -/
theorem coordRealEquiv_sigmaConjTail (β : K) (i : Fin d) :
    coordRealEquiv hdim
        ⟨fun k ↦ sigmaConj hdim k β, sigmaConjTail_mem_conjugateSpace hdim β⟩ i =
      minkowskiEmb hdim β i.succ := by
  obtain ⟨u, rfl⟩ := (tailIndexEquiv hdim).surjective i
  rcases u with k | ⟨j, b⟩
  · rw [tailIndexEquiv_inl, coordRealEquiv_apply_real, minkowskiEmb_succ_real]
  · rcases fin_two_cases b with rfl | rfl
    · rw [tailIndexEquiv_inr_zero, coordRealEquiv_apply_complex_re, minkowskiEmb_succ_complex_re]
    · rw [tailIndexEquiv_inr_one, coordRealEquiv_apply_complex_im, minkowskiEmb_succ_complex_im]

/-- `conjugateSpace` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional_conjugateSpace : Module.Finite ℝ (conjugateSpace hdim) :=
  Module.Finite.equiv (coordRealEquiv hdim).symm

/-- The real dimension of `V_ℝ = conjugateSpace hdim` is `d`. -/
theorem finrank_conjugateSpace : Module.finrank ℝ (conjugateSpace hdim) = d := by
  rw [(coordRealEquiv hdim).finrank_eq, Module.finrank_fin_fun]

/-- The coordinate sum `∑ k, ξ_k` of any vector `ξ ∈ V_ℝ` has vanishing imaginary part. -/
theorem sum_conjugateSpace_im_eq_zero (ξ : conjugateSpace hdim) :
    (∑ k : Fin d, (ξ : Fin d → ℂ) k).im = 0 := by
  classical
  rw [Fintype.sum_equiv (conjTailEquiv hdim).symm
    (fun k ↦ (ξ : Fin d → ℂ) k)
    (fun u ↦ (ξ : Fin d → ℂ) (conjTailEquiv hdim u)) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, conjTailEquiv_inl, conjTailEquiv_inr_inl,
    conjTailEquiv_inr_inr, Complex.add_im, Complex.im_sum]
  have hr : (∑ x : Fin (nrRealPlaces K - 1), ((ξ : Fin d → ℂ) (realIdx hdim x)).im) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ξ.2.1 k
  have hc : (∑ x : Fin (nrComplexPlaces K), ((ξ : Fin d → ℂ) (complexPosIdx hdim x)).im) +
      (∑ x : Fin (nrComplexPlaces K), ((ξ : Fin d → ℂ) (complexConjIdx hdim x)).im) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ξ.2.2 j, Complex.star_def, Complex.conj_im, add_neg_cancel]
  rw [hr, zero_add, hc]

/-- The trace-zero hyperplane `H = {ξ ∈ V_ℝ | ∑ k, ξ_k = 0}`. -/
@[expose] def traceZeroSpace : Submodule ℝ (conjugateSpace hdim) where
  carrier := {ξ : conjugateSpace hdim | ∑ k : Fin d, (ξ : Fin d → ℂ) k = 0}
  zero_mem' := by simp
  add_mem' {ξ η} hξ hη := by
    simp only [Set.mem_ofPred_eq, Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    rw [show ∑ k : Fin d, (ξ : Fin d → ℂ) k = 0 from hξ,
      show ∑ k : Fin d, (η : Fin d → ℂ) k = 0 from hη, add_zero]
  smul_mem' c {ξ} hξ := by
    simp only [Set.mem_ofPred_eq, SetLike.val_smul, Pi.smul_apply, Complex.real_smul,
      ← Finset.mul_sum]
    rw [show ∑ k : Fin d, (ξ : Fin d → ℂ) k = 0 from hξ, mul_zero]

/-- Definitional carrier characterization of `traceZeroSpace`. -/
theorem traceZeroSpace_def :
    (traceZeroSpace hdim : Set (conjugateSpace hdim)) =
      {ξ : conjugateSpace hdim | ∑ k : Fin d, (ξ : Fin d → ℂ) k = 0} := rfl

/-- Membership characterization for `traceZeroSpace`. -/
@[simp, grind =]
theorem mem_traceZeroSpace {ξ : conjugateSpace hdim} :
    ξ ∈ traceZeroSpace hdim ↔ ∑ k : Fin d, (ξ : Fin d → ℂ) k = 0 :=
  Iff.rfl

/-- When `0 < d`, the all-ones vector `1` does not lie in `traceZeroSpace`. -/
theorem ones_notMem_traceZeroSpace (hd : 0 < d) :
    (⟨1, ones_mem_conjugateSpace hdim⟩ : conjugateSpace hdim) ∉ traceZeroSpace hdim := by
  rw [mem_traceZeroSpace]
  simp [Nat.cast_ne_zero.mpr hd.ne']

/-- When `0 < d`, the real dimension of `H = traceZeroSpace hdim` is `d - 1`. -/
theorem finrank_traceZeroSpace (hd : 0 < d) :
    Module.finrank ℝ (traceZeroSpace hdim) = d - 1 := by
  let trMap : conjugateSpace hdim →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦ (∑ k : Fin d, (ξ : Fin d → ℂ) k).re
      map_add' := fun ξ η ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c ξ ↦ by simp [Complex.real_smul, ← Finset.mul_sum] }
  have hker : traceZeroSpace hdim = LinearMap.ker trMap := by
    ext ξ
    rw [mem_traceZeroSpace, LinearMap.mem_ker]
    constructor
    · intro h
      dsimp [trMap]
      rw [h, Complex.zero_re]
    · intro h
      exact Complex.ext (by simpa [trMap] using h) (sum_conjugateSpace_im_eq_zero hdim ξ)
  have hrange : LinearMap.range trMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨((r / (d : ℝ)) • (⟨1, ones_mem_conjugateSpace hdim⟩ : conjugateSpace hdim)), ?_⟩
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have htr1 : trMap ⟨1, ones_mem_conjugateSpace hdim⟩ = d := by
      simp [trMap]
    rw [map_smul, smul_eq_mul, htr1, div_mul_cancel₀ _ hd0]
  have hrk := LinearMap.finrank_range_add_finrank_ker trMap
  rw [hrange, finrank_top, Module.finrank_self, ← hker, finrank_conjugateSpace] at hrk
  omega

end ConjugateSpace

end Papers.arxiv_2609_29469
