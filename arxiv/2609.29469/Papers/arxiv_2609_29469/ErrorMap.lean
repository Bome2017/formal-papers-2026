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
public import Papers.arxiv_2609_29469.Frame

/-!
# Error Map for Simultaneous Diophantine Approximation

This module formalizes the error map `Ψ : V_ℝ →ₗ[ℝ] ℝ^d` (`lem.ErrorMap` and `\eqref{eqn.PsiDef}`),
its trace formula (`\eqref{eqn.PsiTrace}`), the normalization `Ψ(1) = e₁`, the linear-isomorphism
properties `errorMapEquiv` and `errorMapTailEquiv`, and the uniform operator bound from Section 5
of Dhanda, Flynn, and Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.errorMap`, `Papers.arxiv_2609_29469.errorMapEquiv`,
  `Papers.arxiv_2609_29469.errorMapTail`, `Papers.arxiv_2609_29469.errorMapTailEquiv`: the
  error map `Ψ`, its trace formula (`Papers.arxiv_2609_29469.errorMap_apply_complex`,
  `Papers.arxiv_2609_29469.errorMap_apply`), the normalization
  `Papers.arxiv_2609_29469.errorMap_ones`, linear-isomorphism properties on `V_ℝ` and `H`, and
  operator bound `Papers.arxiv_2609_29469.exists_bound_errorMap`.

## Source correspondence

* Section 5, Lemma `\label{lem.ErrorMap}` and `\eqref{eqn.PsiTrace}` (lines 376–398):
  `errorMap`, `errorMap_apply_complex`, `errorMap_apply`, `errorMapEquiv`, `errorMap_ones`,
  `errorMapTail`, `errorMapTailEquiv`, `exists_bound_errorMap`.

## Formalization Notes

None.
-/

public section

open Matrix Module NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2609_29469

private lemma fin_two_cases_errorMap (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

section ErrorMap

variable {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
variable (hdim : Module.finrank ℚ K = d + 1)

private noncomputable def mulConjMap (β : K) : conjugateSpace hdim →ₗ[ℝ] conjugateSpace hdim where
  toFun ξ :=
    ⟨fun k ↦ sigmaConj hdim k β * (ξ : Fin d → ℂ) k,
      mul_mem_conjugateSpace hdim (sigmaConjTail_mem_conjugateSpace hdim β) ξ.2⟩
  map_add' ξ η := by ext k; simp [mul_add]
  map_smul' c ξ := by ext k; simp [Complex.real_smul]; ring

private noncomputable def mulConjEquiv {β : K} (hβ : β ≠ 0) :
    conjugateSpace hdim ≃ₗ[ℝ] conjugateSpace hdim :=
  LinearEquiv.ofLinearMap (mulConjMap hdim β) (mulConjMap hdim β⁻¹)
    (by
      ext ξ k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, mulConjMap, LinearMap.coe_mk,
        AddHom.coe_mk, Submodule.coe_mk, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ, map_one,
        one_mul])
    (by
      ext ξ k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, mulConjMap, LinearMap.coe_mk,
        AddHom.coe_mk, Submodule.coe_mk, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hβ, map_one,
        one_mul])

/-- The error map `Ψ : V_ℝ →ₗ[ℝ] ℝ^d` defined by `Ψ(ξ) = R̃ *ᵥ ι((σ_k(α₁*) ξ_k)_{k=1}^d)`, where
`α₁* = b.traceDual ⟨0, hd⟩.succ` and `R̃ = rectifyingFrameSub hdim b`. -/
noncomputable def errorMap (b : Module.Basis (Fin (d + 1)) ℚ K) (hd : 0 < d) :
    conjugateSpace hdim →ₗ[ℝ] (Fin d → ℝ) :=
  (rectifyingFrameSub hdim b).mulVecLin.comp
    ((coordRealEquiv hdim).toLinearMap.comp
      (mulConjMap hdim (b.traceDual (⟨0, hd⟩ : Fin d).succ)))

/-- Definitional expansion of `errorMap`. -/
theorem errorMap_def (b : Module.Basis (Fin (d + 1)) ℚ K) (hd : 0 < d)
    (ξ : conjugateSpace hdim) :
    errorMap hdim b hd ξ =
      rectifyingFrameSub hdim b *ᵥ
        coordRealEquiv hdim
          ⟨fun k ↦ sigmaConj hdim k (b.traceDual (⟨0, hd⟩ : Fin d).succ) * (ξ : Fin d → ℂ) k,
            mul_mem_conjugateSpace hdim
              (sigmaConjTail_mem_conjugateSpace hdim
                (b.traceDual (⟨0, hd⟩ : Fin d).succ)) ξ.2⟩ := by
  rw [errorMap]
  rfl

/-- Action of `R̃` on the tail Minkowski coordinates of `γ : K` matches `(R σ(γ))_{i+1}`. -/
theorem rectifyingFrameSub_mulVec_coordRealEquiv_sigmaConjTail_apply
    {b : Module.Basis (Fin (d + 1)) ℚ K} (hb0 : b 0 = 1) (γ : K) (i : Fin d) :
    (rectifyingFrameSub hdim b *ᵥ
        coordRealEquiv hdim
          ⟨fun k ↦ sigmaConj hdim k γ, sigmaConjTail_mem_conjugateSpace hdim γ⟩) i =
      (rectifyingFrame hdim b *ᵥ minkowskiEmb hdim γ) i.succ := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    rectifyingFrame_succ_zero hdim hb0 i, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rectifyingFrameSub_apply, coordRealEquiv_sigmaConjTail]

/-- Complex coordinate formula for `R̃` acting on the tail conjugate embedding of `γ : K`. -/
theorem rectifyingFrameSub_mulVec_coordRealEquiv_sigmaConjTail
    {b : Module.Basis (Fin (d + 1)) ℚ K} (hb0 : b 0 = 1) (γ : K) (i : Fin d) :
    ((rectifyingFrameSub hdim b *ᵥ
        coordRealEquiv hdim
          ⟨fun k ↦ sigmaConj hdim k γ, sigmaConjTail_mem_conjugateSpace hdim γ⟩) i : ℂ) =
      ∑ k : Fin d, (sigmaConj hdim k (b i.succ) - (b i.succ : ℝ)) * sigmaConj hdim k γ := by
  rw [rectifyingFrameSub_mulVec_coordRealEquiv_sigmaConjTail_apply hdim hb0 γ i,
    rectifyingFrame_mulVec_minkowskiEmb_succ hdim hb0 γ i]
  push_cast
  have htr1 := trace_eq_coe_add_sum_sigmaConj_complex hdim (b i.succ * γ)
  have htr2 := trace_eq_coe_add_sum_sigmaConj_complex hdim γ
  rw [htr1, htr2]
  simp only [IntermediateField.coe_mul, Complex.ofReal_mul, map_mul]
  rw [add_mul, Finset.sum_mul, add_sub_add_comm, mul_comm (γ : ℂ), sub_self, zero_add,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem rectifyingFrameSub_mulVec_coordRealEquiv_complex
    {b : Module.Basis (Fin (d + 1)) ℚ K} (hb0 : b 0 = 1) (η : conjugateSpace hdim) (i : Fin d) :
    ((rectifyingFrameSub hdim b *ᵥ coordRealEquiv hdim η) i : ℂ) =
      ∑ k : Fin d, (sigmaConj hdim k (b i.succ) - (b i.succ : ℝ)) * (η : Fin d → ℂ) k := by
  let M := dualEmbeddingMatrix hdim b
  let v : Fin (d + 1) → ℝ := Fin.cons 0 (coordRealEquiv hdim η)
  let c : Fin (d + 1) → ℝ := M⁻¹ *ᵥ v
  have hMv : M *ᵥ c = v := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_dualEmbeddingMatrix hdim b),
      Matrix.one_mulVec]
  let ηb : Fin (d + 1) → conjugateSpace hdim := fun j ↦
    ⟨fun k ↦ sigmaConj hdim k (b.traceDual j),
      sigmaConjTail_mem_conjugateSpace hdim (b.traceDual j)⟩
  have hη : η = ∑ j : Fin (d + 1), c j • ηb j := by
    apply (coordRealEquiv hdim).injective
    ext r
    have hvr : (coordRealEquiv hdim η) r = (M *ᵥ c) r.succ := by rw [hMv]; simp [v]
    rw [hvr, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    dsimp [M, ηb]
    rw [dualEmbeddingMatrix_apply, coordRealEquiv_sigmaConjTail, mul_comm]
  rw [hη]
  simp only [map_sum, map_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Submodule.coe_sum,
    SetLike.val_smul, Complex.real_smul]
  have hsum : (∑ j : Fin (d + 1), (c j : ℂ) *
      ((rectifyingFrameSub hdim b *ᵥ coordRealEquiv hdim (ηb j)) i : ℂ)) =
      ∑ j : Fin (d + 1), (c j : ℂ) *
        ∑ k : Fin d, (sigmaConj hdim k (b i.succ) - (b i.succ : ℝ)) *
          sigmaConj hdim k (b.traceDual j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [rectifyingFrameSub_mulVec_coordRealEquiv_sigmaConjTail hdim hb0 (b.traceDual j) i]
  rw [hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [ηb]
  ring

/-- **Equation `\eqref{eqn.PsiTrace}` (complex form)**:
`Ψ_i(ξ) = ∑ k, σ_k(α₁*) (σ_k(α_i) - α_i) ξ_k`. -/
theorem errorMap_apply_complex {b : Module.Basis (Fin (d + 1)) ℚ K} (hb0 : b 0 = 1)
    {hd : 0 < d} (ξ : conjugateSpace hdim) (i : Fin d) :
    ((errorMap hdim b hd ξ i : ℝ) : ℂ) =
      ∑ k : Fin d,
        sigmaConj hdim k (b.traceDual (⟨0, hd⟩ : Fin d).succ) *
          (sigmaConj hdim k (b i.succ) - (b i.succ : ℝ)) * (ξ : Fin d → ℂ) k := by
  rw [errorMap_def, rectifyingFrameSub_mulVec_coordRealEquiv_complex hdim hb0 _ i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp
  ring

/-- **Equation `\eqref{eqn.PsiTrace}` (real form)**:
`Ψ_i(ξ) = ∑ k, Re(σ_k(α₁*) (σ_k(α_i) - α_i) ξ_k)`. -/
theorem errorMap_apply {b : Module.Basis (Fin (d + 1)) ℚ K} (hb0 : b 0 = 1)
    {hd : 0 < d} (ξ : conjugateSpace hdim) (i : Fin d) :
    errorMap hdim b hd ξ i =
      ∑ k : Fin d,
        (sigmaConj hdim k (b.traceDual (⟨0, hd⟩ : Fin d).succ) *
          (sigmaConj hdim k (b i.succ) - (b i.succ : ℝ)) * (ξ : Fin d → ℂ) k).re := by
  have h := congrArg Complex.re (errorMap_apply_complex hdim hb0 (hd := hd) ξ i)
  simpa [Complex.re_sum] using h

/-- **Lemma (`lem.ErrorMap`, isomorphism)**: `Ψ : V_ℝ ≃ₗ[ℝ] ℝ^d` is an `ℝ`-linear isomorphism. -/
noncomputable def errorMapEquiv (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1) (hd : 0 < d) :
    conjugateSpace hdim ≃ₗ[ℝ] (Fin d → ℝ) :=
  let hunit := isUnit_det_rectifyingFrameSub hdim hb0
  let matEquiv : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap (rectifyingFrameSub hdim b).mulVecLin
      (rectifyingFrameSub hdim b)⁻¹.mulVecLin
      (by
        ext v i
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, LinearMap.id_apply])
      (by
        ext v i
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, LinearMap.id_apply])
  ((mulConjEquiv hdim (b.traceDual.ne_zero (⟨0, hd⟩ : Fin d).succ)).trans
    (coordRealEquiv hdim)).trans matEquiv

@[simp]
theorem errorMapEquiv_apply (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1) (hd : 0 < d)
    (ξ : conjugateSpace hdim) :
    errorMapEquiv hdim b hb0 hd ξ = errorMap hdim b hd ξ := by
  rw [errorMapEquiv, errorMap]
  rfl

theorem toLinearMap_errorMapEquiv (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1)
    (hd : 0 < d) :
    (errorMapEquiv hdim b hb0 hd).toLinearMap = errorMap hdim b hd := by
  ext ξ i
  rw [LinearEquiv.coe_toLinearMap, errorMapEquiv_apply]

/-- **Lemma (`lem.ErrorMap`, evaluation at `1`)**: `Ψ(1) = e₁`. -/
theorem errorMap_ones (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1) (hd : 0 < d) :
    errorMap hdim b hd ⟨1, ones_mem_conjugateSpace hdim⟩ = Pi.single (⟨0, hd⟩ : Fin d) 1 := by
  ext i
  rw [errorMap_def]
  have h1 :
      (⟨fun k ↦ sigmaConj hdim k (b.traceDual (⟨0, hd⟩ : Fin d).succ) * (1 : Fin d → ℂ) k,
        mul_mem_conjugateSpace hdim
          (sigmaConjTail_mem_conjugateSpace hdim (b.traceDual (⟨0, hd⟩ : Fin d).succ))
          (ones_mem_conjugateSpace hdim)⟩ : conjugateSpace hdim) =
      ⟨fun k ↦ sigmaConj hdim k (b.traceDual (⟨0, hd⟩ : Fin d).succ),
        sigmaConjTail_mem_conjugateSpace hdim (b.traceDual (⟨0, hd⟩ : Fin d).succ)⟩ := by
    ext k; simp
  rw [h1, rectifyingFrameSub_mulVec_coordRealEquiv_sigmaConjTail_apply hdim hb0 _,
    rectifyingFrame_mulVec_dualBasis_one hdim b hd, Fin.cons_succ]

/-- The tail error map `Ψ' = (Ψ₂, ..., Ψ_d) : H →ₗ[ℝ] ℝ^{d-1}` on the trace-zero subspace. -/
noncomputable def errorMapTail (b : Module.Basis (Fin (d + 1)) ℚ K) (hd : 0 < d) :
    traceZeroSpace hdim →ₗ[ℝ] (Fin (d - 1) → ℝ) where
  toFun ξ i := errorMap hdim b hd (ξ : conjugateSpace hdim) ⟨i.1 + 1, by omega⟩
  map_add' ξ η := by ext i; simp
  map_smul' c ξ := by ext i; simp

@[simp]
theorem errorMapTail_apply (b : Module.Basis (Fin (d + 1)) ℚ K) (hd : 0 < d)
    (ξ : traceZeroSpace hdim) (i : Fin (d - 1)) :
    errorMapTail hdim b hd ξ i =
      errorMap hdim b hd (ξ : conjugateSpace hdim) ⟨i.1 + 1, by omega⟩ := by
  rw [errorMapTail]
  rfl

/-- **Lemma (`lem.ErrorMap`, restriction to `H`)**: `Ψ' = (Ψ₂, ..., Ψ_d)` restricts to an
`ℝ`-linear isomorphism from `H = traceZeroSpace hdim` onto `ℝ^{d-1}`. -/
noncomputable def errorMapTailEquiv (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1)
    (hd : 0 < d) :
    traceZeroSpace hdim ≃ₗ[ℝ] (Fin (d - 1) → ℝ) := by
  have hinj : Function.Injective (errorMapTail hdim b hd) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ξ hξ
    rw [LinearMap.mem_ker] at hξ
    let c : ℝ := errorMap hdim b hd (ξ : conjugateSpace hdim) ⟨0, hd⟩
    have hpsi : errorMap hdim b hd (ξ : conjugateSpace hdim) =
        errorMap hdim b hd (c • (⟨1, ones_mem_conjugateSpace hdim⟩ : conjugateSpace hdim)) := by
      rw [map_smul, errorMap_ones hdim b hb0 hd]
      ext j
      by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj
        simp [hj0, c]
      · have hj_lt := j.isLt
        have htail := congrFun hξ ⟨j.1 - 1, by omega⟩
        have hj' : (⟨(j.1 - 1) + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
        simp only [errorMapTail_apply, hj', Pi.zero_apply] at htail
        have hne : j ≠ ⟨0, hd⟩ := fun h ↦ hj (congrArg Fin.val h)
        simp [htail, hne]
    have hξ_eq : (ξ : conjugateSpace hdim) =
        c • (⟨1, ones_mem_conjugateSpace hdim⟩ : conjugateSpace hdim) :=
      (errorMapEquiv hdim b hb0 hd).injective hpsi
    have hsum : ∑ k : Fin d, ((ξ : conjugateSpace hdim) : Fin d → ℂ) k = 0 :=
      (mem_traceZeroSpace hdim).mp ξ.2
    rw [hξ_eq] at hsum
    simp only [SetLike.val_smul, Pi.smul_apply, Complex.real_smul, Pi.one_apply, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_eq_zero,
      Complex.ofReal_eq_zero, Nat.cast_eq_zero] at hsum
    rcases hsum with h0 | hc0
    · exact absurd h0 hd.ne'
    · rw [hc0, zero_smul] at hξ_eq
      ext1
      exact hξ_eq
  have hfin_dom : Module.Finite ℝ (traceZeroSpace hdim) := inferInstance
  have hfin_rank : Module.finrank ℝ (traceZeroSpace hdim) =
      Module.finrank ℝ (Fin (d - 1) → ℝ) := by
    rw [finrank_traceZeroSpace hdim hd, Module.finrank_fin_fun]
  have hsurj : Function.Surjective (errorMapTail hdim b hd) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_rank).mp hinj
  exact LinearEquiv.ofBijective (errorMapTail hdim b hd) ⟨hinj, hsurj⟩

@[simp]
theorem errorMapTailEquiv_apply (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1) (hd : 0 < d)
    (ξ : traceZeroSpace hdim) :
    errorMapTailEquiv hdim b hb0 hd ξ = errorMapTail hdim b hd ξ := by
  rw [errorMapTailEquiv]
  rfl

theorem toLinearMap_errorMapTailEquiv (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1)
    (hd : 0 < d) :
    (errorMapTailEquiv hdim b hb0 hd).toLinearMap = errorMapTail hdim b hd := by
  ext ξ i
  rw [LinearEquiv.coe_toLinearMap, errorMapTailEquiv_apply]

/-- Operator bound for `errorMap`: there is a constant `M > 0` depending only on `b` such that
`|Ψ_i(ξ)| ≤ M * ‖ξ‖` for all `ξ ∈ V_ℝ` and all `i`. -/
theorem exists_bound_errorMap (b : Module.Basis (Fin (d + 1)) ℚ K) (hd : 0 < d) :
    ∃ M > (0 : ℝ), ∀ (ξ : conjugateSpace hdim) (i : Fin d),
      |errorMap hdim b hd ξ i| ≤ M * ‖(ξ : Fin d → ℂ)‖ := by
  let R := rectifyingFrameSub hdim b
  let A : ℝ := ∑ k : Fin d, ‖sigmaConj hdim k (b.traceDual (⟨0, hd⟩ : Fin d).succ)‖
  let C_mat : Fin d → ℝ := fun i ↦ ∑ j : Fin d, |R i j|
  let M : ℝ := 1 + A * ∑ i : Fin d, C_mat i
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC : ∀ i, 0 ≤ C_mat i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ i : Fin d, C_mat i := Finset.sum_nonneg fun i _ ↦ hC i
    linarith [mul_nonneg hA hsum]
  refine ⟨M, hM, fun ξ i ↦ ?_⟩
  let η : conjugateSpace hdim :=
    ⟨fun k ↦ sigmaConj hdim k (b.traceDual (⟨0, hd⟩ : Fin d).succ) * (ξ : Fin d → ℂ) k,
      mul_mem_conjugateSpace hdim
        (sigmaConjTail_mem_conjugateSpace hdim (b.traceDual (⟨0, hd⟩ : Fin d).succ)) ξ.2⟩
  have hcoord : ∀ j : Fin d, |coordRealEquiv hdim η j| ≤ A * ‖(ξ : Fin d → ℂ)‖ := by
    intro j
    have hbound : ∀ k : Fin d, ‖(η : Fin d → ℂ) k‖ ≤ A * ‖(ξ : Fin d → ℂ)‖ := fun k ↦ by
      have hk1 : ‖sigmaConj hdim k (b.traceDual (⟨0, hd⟩ : Fin d).succ)‖ ≤ A := by
        dsimp [A]
        exact Finset.single_le_sum
          (fun m _ ↦ norm_nonneg (sigmaConj hdim m (b.traceDual (⟨0, hd⟩ : Fin d).succ)))
          (Finset.mem_univ k)
      have hk2 : ‖(ξ : Fin d → ℂ) k‖ ≤ ‖(ξ : Fin d → ℂ)‖ := norm_le_pi_norm _ k
      calc ‖(η : Fin d → ℂ) k‖
          = ‖sigmaConj hdim k (b.traceDual (⟨0, hd⟩ : Fin d).succ)‖ * ‖(ξ : Fin d → ℂ) k‖ :=
            norm_mul _ _
        _ ≤ A * ‖(ξ : Fin d → ℂ)‖ := mul_le_mul hk1 hk2 (norm_nonneg _) hA
    obtain ⟨u, rfl⟩ := (tailIndexEquiv hdim).surjective j
    rcases u with k | ⟨j', b'⟩
    · rw [tailIndexEquiv_inl, coordRealEquiv_apply_real]
      exact (Complex.abs_re_le_norm _).trans (hbound _)
    · rcases fin_two_cases_errorMap b' with rfl | rfl
      · rw [tailIndexEquiv_inr_zero, coordRealEquiv_apply_complex_re]
        exact (Complex.abs_re_le_norm _).trans (hbound _)
      · rw [tailIndexEquiv_inr_one, coordRealEquiv_apply_complex_im]
        exact (Complex.abs_im_le_norm _).trans (hbound _)
  rw [errorMap_def, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin d, R i j * coordRealEquiv hdim η j|
      ≤ ∑ j : Fin d, |R i j * coordRealEquiv hdim η j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |R i j| * |coordRealEquiv hdim η j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin d, |R i j| * (A * ‖(ξ : Fin d → ℂ)‖) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
    _ = C_mat i * (A * ‖(ξ : Fin d → ℂ)‖) := by rw [← Finset.sum_mul]
    _ ≤ (∑ r : Fin d, C_mat r) * (A * ‖(ξ : Fin d → ℂ)‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA (norm_nonneg _))
        exact Finset.single_le_sum (fun r _ ↦ hC r) (Finset.mem_univ i)
    _ = (A * ∑ r : Fin d, C_mat r) * ‖(ξ : Fin d → ℂ)‖ := by ring
    _ ≤ M * ‖(ξ : Fin d → ℂ)‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)

end ErrorMap

end Papers.arxiv_2609_29469
