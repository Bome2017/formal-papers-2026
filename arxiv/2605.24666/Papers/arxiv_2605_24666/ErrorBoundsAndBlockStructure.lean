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

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2605_24666.Basic
public import TauCeti.Probability.StrongLaw

/-!
# Error Bounds and Zero Block Structure for EDMD Sub-Dictionaries

This module formalizes the exact zero-block structure of Extended Dynamic Mode Decomposition
(EDMD) matrices on Koopman invariant sub-dictionaries and the asymptotic $L^2(\mu)$ prediction
error bounds in terms of off-diagonal Frobenius blocks and truncation tails, under standard Lean
axioms:

1. **Exact zero-block structure under Koopman invariance**: when the first `N ≤ Ntilde`
   observables span a Koopman invariant subspace and the sample evaluation matrix has full column
   rank, the top-left `N × N` block of `edmdMatrix ψ F x` equals the restricted EDMD matrix and
   its bottom-left `(Ntilde - N) × N` block vanishes identically (`injective_mulVec_evalMatrix_sub`,
   `evalMatrix_sub_comp_eq`, `topLeftBlock_edmdMatrix_eq_of_invariant`,
   `bottomLeftBlock_edmdMatrix_eq_zero_of_invariant`, `edmdMatrix_eq_popEdmdMatrix_of_invariant`,
   `topLeftBlock_edmdMatrix_eq_other_dataset_of_invariant`, and the almost-sure $L^2(\mu)$ variant
   `edmdMatrix_invariant_of_ae`).
2. **Population Galerkin truncation identity**: for an orthonormal Hilbert basis `b` of `Lp ℂ 2 μ`,
   Parseval's identity identifies the squared $L^2(\mu)$ Galerkin projection error on the first `N`
   basis observables with `trueBottomLeftFrobeniusSq` (`sum_galerkin_error_sq_eq`), which splits
   into a finite `(Ntilde - N) × N` off-diagonal block plus `trueTailFrobeniusSq`
   (`trueBottomLeftFrobeniusSq_le`).
3. **Strong-law convergence and asymptotic prediction error bounds**: via the strong law of large
   numbers on `Measure.infinitePi (fun _ : ℕ ↦ μ)`, empirical EDMD matrices converge almost surely
   to `popEdmdMatrix` (`tendsto_edmdMatrix_ae`), yielding the asymptotic prediction error bounds
   in terms of the true off-diagonal Frobenius norm (`exists_edmd_prediction_error_le_true`) and
   the computable empirical off-diagonal block plus truncation tail
   (`exists_edmd_prediction_error_le_block_add_tail`).

## Source correspondence

- `neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`), Section
  `\label{subsec:error-bounds}` and Appendix `\label{sec:proofs-error}`:
  - `\label{prop:error-block}`: `exists_edmd_prediction_error_le_block_add_tail`.
  - `\label{prop:error-bound}`: `exists_edmd_prediction_error_le_true`.
  - `\label{thm:blockstr}`: `topLeftBlock_edmdMatrix_eq_of_invariant`,
    `bottomLeftBlock_edmdMatrix_eq_zero_of_invariant`, `edmdMatrix_invariant_of_ae`,
    `edmdMatrix_eq_popEdmdMatrix_of_invariant`,
    `topLeftBlock_edmdMatrix_eq_other_dataset_of_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2605_24666

private lemma sum_fin_split {A : Type*} [AddCommMonoid A] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (f : Fin Ntilde → A) :
    ∑ k : Fin Ntilde, f k =
      (∑ i : Fin N, f (i.castLE hN)) + (∑ j : Fin (Ntilde - N), f ⟨N + j.val, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_cancel' hN)) f, Fin.sum_univ_add]
  rfl

/-! ### 1. Exact zero-block structure under Koopman invariance -/

section BlockStructure

/-- Restricting a full-column-rank dictionary `ψ : Fin Ntilde → M → ℂ` on samples `x` to its
first `N ≤ Ntilde` observables preserves full column rank. -/
theorem injective_mulVec_evalMatrix_sub {M : Type*} {M_samp N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (ψ : Fin Ntilde → M → ℂ) (x : Fin M_samp → M)
    (hX : Function.Injective (evalMatrix ψ x).mulVec) :
    Function.Injective (evalMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) x).mulVec := by
  classical
  intro v₁ v₂ hv
  let extVec : (Fin N → ℂ) → Fin Ntilde → ℂ := fun v i ↦
    if hi : i.val < N then v ⟨i.val, hi⟩ else 0
  have hext : ∀ v m, ((evalMatrix ψ x) *ᵥ extVec v) m =
      ((evalMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) x) *ᵥ v) m := by
    intro v m
    simp only [Matrix.mulVec, dotProduct, evalMatrix_apply]
    rw [sum_fin_split hN]
    have htop : ∑ i : Fin N, ψ (i.castLE hN) (x m) * extVec v (i.castLE hN) =
        ∑ i : Fin N, ψ (i.castLE hN) (x m) * v i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [extVec]
    have hbot : ∑ j : Fin (Ntilde - N),
        ψ ⟨N + j.val, by omega⟩ (x m) * extVec v ⟨N + j.val, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : ¬ ((⟨N + j.val, by omega⟩ : Fin Ntilde).val < N) := by simp
        simp [extVec, hj]
    rw [htop, hbot, add_zero]
  have hmul : (evalMatrix ψ x).mulVec (extVec v₁) = (evalMatrix ψ x).mulVec (extVec v₂) := by
    funext m
    exact (hext v₁ m).trans ((congrFun hv m).trans (hext v₂ m).symm)
  have hw : extVec v₁ = extVec v₂ := hX hmul
  ext i
  simpa [extVec] using congrFun hw (i.castLE hN)

private lemma edmdMatrix_block_of_sample_inv {M : Type*} {M_samp N Ntilde : ℕ}
    (hN : N ≤ Ntilde) (ψ : Fin Ntilde → M → ℂ) (F : M → M) (x : Fin M_samp → M)
    (hX : Function.Injective (evalMatrix ψ x).mulVec)
    (hInv : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      ∀ m : Fin M_samp, ψ (j.castLE hN) (F (x m)) = ∑ i : Fin N, c i * ψ (i.castLE hN) (x m)) :
    let ψ_sub : Fin N → M → ℂ := fun i ↦ ψ (i.castLE hN)
    evalMatrix ψ_sub (F ∘ x) = evalMatrix ψ_sub x * edmdMatrix ψ_sub F x ∧
      topLeftBlock hN (edmdMatrix ψ F x) = edmdMatrix ψ_sub F x ∧
      bottomLeftBlock hN (edmdMatrix ψ F x) = 0 := by
  classical
  intro ψ_sub
  let C : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ Classical.choose (hInv j) i
  have hY_eq : evalMatrix ψ_sub (F ∘ x) = evalMatrix ψ_sub x * C := by
    ext m j
    simp only [evalMatrix_apply, Function.comp_apply, Matrix.mul_apply, Matrix.of_apply, C, ψ_sub]
    rw [Classical.choose_spec (hInv j) m]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hX_sub : Function.Injective (evalMatrix ψ_sub x).mulVec :=
    injective_mulVec_evalMatrix_sub hN ψ x hX
  have hK_sub : edmdMatrix ψ_sub F x = C := by
    rw [edmdMatrix_def, hY_eq, ← Matrix.mul_assoc,
      pinv_mul_self_of_mulVec_injective hX_sub, Matrix.one_mul]
  have hSub_eq : evalMatrix ψ_sub (F ∘ x) = evalMatrix ψ_sub x * edmdMatrix ψ_sub F x :=
    hK_sub ▸ hY_eq
  refine ⟨hSub_eq, ?_⟩
  let K_pad : Matrix (Fin Ntilde) (Fin N) ℂ :=
    Matrix.of fun i j ↦ if hi : i.val < N then edmdMatrix ψ_sub F x ⟨i.val, hi⟩ j else 0
  have hXK : ∀ (m : Fin M_samp) (j : Fin N),
      (evalMatrix ψ x * K_pad) m j = evalMatrix ψ (F ∘ x) m (j.castLE hN) := by
    intro m j
    rw [Matrix.mul_apply, sum_fin_split hN]
    have htop : ∑ i : Fin N, evalMatrix ψ x m (i.castLE hN) * K_pad (i.castLE hN) j =
        (evalMatrix ψ_sub x * edmdMatrix ψ_sub F x) m j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [K_pad, evalMatrix_apply, ψ_sub]
    have hbot : ∑ k : Fin (Ntilde - N),
        evalMatrix ψ x m ⟨N + k.val, by omega⟩ * K_pad ⟨N + k.val, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : ¬ ((⟨N + k.val, by omega⟩ : Fin Ntilde).val < N) := by simp
        simp [K_pad, hk]
    rw [htop, hbot, add_zero, ← hSub_eq]
    rfl
  have hcol : ∀ (i : Fin Ntilde) (j : Fin N),
      edmdMatrix ψ F x i (j.castLE hN) = K_pad i j := by
    intro i j
    calc
      edmdMatrix ψ F x i (j.castLE hN)
          = ∑ m : Fin M_samp, (evalMatrix ψ x).pinv i m * evalMatrix ψ (F ∘ x) m (j.castLE hN) :=
            edmdMatrix_apply ψ F x i (j.castLE hN)
      _ = ∑ m : Fin M_samp, (evalMatrix ψ x).pinv i m * (evalMatrix ψ x * K_pad) m j :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hXK m j]
      _ = ((evalMatrix ψ x).pinv * (evalMatrix ψ x * K_pad)) i j := rfl
      _ = (((evalMatrix ψ x).pinv * evalMatrix ψ x) * K_pad) i j := by rw [Matrix.mul_assoc]
      _ = ((1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) * K_pad) i j := by
            rw [pinv_mul_self_of_mulVec_injective hX]
      _ = K_pad i j := by rw [Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · ext i j
    rw [topLeftBlock_apply, hcol (i.castLE hN) j]
    simp [K_pad]
  · ext i j
    rw [bottomLeftBlock_apply, hcol ⟨N + i.val, by omega⟩ j]
    have hi : ¬ ((⟨N + i.val, by omega⟩ : Fin Ntilde).val < N) := by simp
    simp [K_pad, hi]

/-- When the first `N` observables span a Koopman invariant subspace and `evalMatrix ψ x` has full
column rank, the restricted forward evaluation matrix equals `evalMatrix ψ_sub x *
edmdMatrix ψ_sub F x`. -/
theorem evalMatrix_sub_comp_eq {M : Type*} {M_samp N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (ψ : Fin Ntilde → M → ℂ) (F : M → M) (x : Fin M_samp → M)
    (hInv : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      ∀ z : M, ψ (j.castLE hN) (F z) = ∑ i : Fin N, c i * ψ (i.castLE hN) z)
    (hX : Function.Injective (evalMatrix ψ x).mulVec) :
    evalMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) (F ∘ x) =
      evalMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) x *
        edmdMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) F x :=
  (edmdMatrix_block_of_sample_inv hN ψ F x hX
    fun j ↦ let ⟨c, hc⟩ := hInv j; ⟨c, fun m ↦ hc (x m)⟩).1

/-- When the first `N` observables span a Koopman invariant subspace and `evalMatrix ψ x` has full
column rank, the top-left `N × N` block of `edmdMatrix ψ F x` equals the restricted EDMD matrix
`edmdMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) F x`. -/
theorem topLeftBlock_edmdMatrix_eq_of_invariant {M : Type*} {M_samp N Ntilde : ℕ}
    (hN : N ≤ Ntilde) (ψ : Fin Ntilde → M → ℂ) (F : M → M) (x : Fin M_samp → M)
    (hX : Function.Injective (evalMatrix ψ x).mulVec)
    (hInv : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      ∀ z : M, ψ (j.castLE hN) (F z) = ∑ i : Fin N, c i * ψ (i.castLE hN) z) :
    topLeftBlock hN (edmdMatrix ψ F x) =
      edmdMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) F x :=
  (edmdMatrix_block_of_sample_inv hN ψ F x hX
    fun j ↦ let ⟨c, hc⟩ := hInv j; ⟨c, fun m ↦ hc (x m)⟩).2.1

/-- When the first `N` observables span a Koopman invariant subspace and `evalMatrix ψ x` has full
column rank, the bottom-left `(Ntilde - N) × N` block of `edmdMatrix ψ F x` vanishes
identically. -/
theorem bottomLeftBlock_edmdMatrix_eq_zero_of_invariant {M : Type*} {M_samp N Ntilde : ℕ}
    (hN : N ≤ Ntilde) (ψ : Fin Ntilde → M → ℂ) (F : M → M) (x : Fin M_samp → M)
    (hX : Function.Injective (evalMatrix ψ x).mulVec)
    (hInv : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      ∀ z : M, ψ (j.castLE hN) (F z) = ∑ i : Fin N, c i * ψ (i.castLE hN) z) :
    bottomLeftBlock hN (edmdMatrix ψ F x) = 0 :=
  (edmdMatrix_block_of_sample_inv hN ψ F x hX
    fun j ↦ let ⟨c, hc⟩ := hInv j; ⟨c, fun m ↦ hc (x m)⟩).2.2

private lemma coeFn_sum_smul {M ι : Type*} [MeasurableSpace M] {μ : Measure M}
    (s : Finset ι) (c : ι → ℂ) (g : ι → Lp ℂ 2 μ) :
    ⇑(∑ i ∈ s, c i • g i) =ᵐ[μ] fun z ↦ ∑ i ∈ s, c i * (g i : M → ℂ) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℂ 2 μ).mono fun _ h ↦ h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • g a) (∑ i ∈ s, c i • g i),
      Lp.coeFn_smul (c a) (g a), ih] with z hadd hsmul hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_insert ha]

/-- Almost-sure block-triangular structure of EDMD matrices on `Measure.infinitePi (fun _ : ℕ ↦ μ)`
when the first `N` observables span a `koopmanOp`-invariant subspace in `Lp ℂ 2 μ`. -/
theorem edmdMatrix_invariant_of_ae {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (ψ : Fin Ntilde → M → ℂ) (hψ_mem : ∀ i : Fin Ntilde, MemLp (ψ i) 2 μ)
    (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    (hInv : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      koopmanOp F hF hC hmap ((hψ_mem (j.castLE hN)).toLp _) =
        ∑ i : Fin N, c i • (hψ_mem (i.castLE hN)).toLp _) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      ∀ (M_samp : ℕ),
        let x : Fin M_samp → M := fun m ↦ ω m.val
        Function.Injective (evalMatrix ψ x).mulVec →
          evalMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) (F ∘ x) =
            evalMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) x *
              edmdMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) F x ∧
          topLeftBlock hN (edmdMatrix ψ F x) =
            edmdMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) F x ∧
          bottomLeftBlock hN (edmdMatrix ψ F x) = 0 := by
  let P : Measure (ℕ → M) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hInv_ae : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      ∀ᵐ z ∂μ, ψ (j.castLE hN) (F z) = ∑ i : Fin N, c i * ψ (i.castLE hN) z := by
    intro j
    obtain ⟨c, hc⟩ := hInv j
    refine ⟨c, ?_⟩
    have h1 := coeFn_koopmanOp F hF hC hmap ((hψ_mem (j.castLE hN)).toLp _)
    have h2 := (QuasiMeasurePreserving.of_map_le_smul hF hmap).ae_eq_comp
      (hψ_mem (j.castLE hN)).coeFn_toLp
    have h3 : ⇑(koopmanOp F hF hC hmap ((hψ_mem (j.castLE hN)).toLp _)) =ᵐ[μ]
        ⇑(∑ i : Fin N, c i • (hψ_mem (i.castLE hN)).toLp _) :=
      EventuallyEq.of_eq (congrArg (fun φ : Lp ℂ 2 μ ↦ (φ : M → ℂ)) hc)
    have h4 := coeFn_sum_smul Finset.univ c (fun i : Fin N ↦ (hψ_mem (i.castLE hN)).toLp _)
    have h5 : (fun z ↦ ∑ i : Fin N, c i * ((hψ_mem (i.castLE hN)).toLp _ : M → ℂ) z) =ᵐ[μ]
        fun z ↦ ∑ i : Fin N, c i * ψ (i.castLE hN) z := by
      have hall : ∀ᵐ z ∂μ, ∀ i : Fin N,
          ((hψ_mem (i.castLE hN)).toLp _ : M → ℂ) z = ψ (i.castLE hN) z :=
        ae_all_iff.mpr fun i ↦ (hψ_mem (i.castLE hN)).coeFn_toLp
      filter_upwards [hall] with z hz
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) (hz i)
    filter_upwards [h1, h2, h3, h4, h5] with z hz1 hz2 hz3 hz4 hz5
    exact hz2.symm.trans (hz1.symm.trans (hz3.trans (hz4.trans hz5)))
  have hInv_prod : ∀ᵐ ω ∂P, ∀ (j : Fin N) (m : ℕ),
      ψ (j.castLE hN) (F (ω m)) =
        ∑ i : Fin N, Classical.choose (hInv_ae j) i * ψ (i.castLE hN) (ω m) := by
    refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun m ↦ ?_
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) m).quasiMeasurePreserving.ae_eq_comp
      (Classical.choose_spec (hInv_ae j))
  filter_upwards [hInv_prod] with ω hω M_samp x hX
  exact edmdMatrix_block_of_sample_inv hN ψ F x hX
    fun j ↦ ⟨Classical.choose (hInv_ae j), fun m ↦ hω j m.val⟩

/-- On a Koopman invariant dictionary `ψ` with linearly independent `L²(μ)` embeddings and a
full-column-rank sample evaluation matrix `evalMatrix ψ x`, the finite-sample EDMD matrix coincides
exactly with the population-level Koopman matrix `popEdmdMatrix`. -/
theorem edmdMatrix_eq_popEdmdMatrix_of_invariant {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {M_samp N : ℕ} (ψ : Fin N → M → ℂ) (hψ_mem : ∀ i : Fin N, MemLp (ψ i) 2 μ)
    (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    (x : Fin M_samp → M) (hX : Function.Injective (evalMatrix ψ x).mulVec)
    (hlin : LinearIndependent ℂ (fun i : Fin N ↦ (hψ_mem i).toLp (ψ i)))
    (hInv : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      ∀ z : M, ψ j (F z) = ∑ i : Fin N, c i * ψ i z) :
    edmdMatrix ψ F x =
      popEdmdMatrix μ (fun i : Fin N ↦ (hψ_mem i).toLp (ψ i)) (koopmanOp F hF hC hmap) := by
  classical
  let ψL2 : Fin N → Lp ℂ 2 μ := fun i ↦ (hψ_mem i).toLp (ψ i)
  let K_op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := koopmanOp F hF hC hmap
  let Cmat : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ Classical.choose (hInv j) i
  have hY : evalMatrix ψ (F ∘ x) = evalMatrix ψ x * Cmat := by
    ext m j
    simp only [evalMatrix_apply, Function.comp_apply, Matrix.mul_apply, Matrix.of_apply, Cmat]
    rw [Classical.choose_spec (hInv j) (x m)]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hK_emp : edmdMatrix ψ F x = Cmat := by
    rw [edmdMatrix_def, hY, ← Matrix.mul_assoc, pinv_mul_self_of_mulVec_injective hX,
      Matrix.one_mul]
  have hK_lp : ∀ j : Fin N, K_op (ψL2 j) = ∑ i : Fin N, Cmat i j • ψL2 i := fun j ↦ by
    refine Lp.ext ?_
    have h1 := coeFn_koopmanOp F hF hC hmap (ψL2 j)
    have h2 := (QuasiMeasurePreserving.of_map_le_smul hF hmap).ae_eq_comp (hψ_mem j).coeFn_toLp
    have h3 := coeFn_sum_smul Finset.univ (fun i ↦ Cmat i j) ψL2
    have h4 : ∀ᵐ z ∂μ, ∀ i : Fin N, (ψL2 i : M → ℂ) z = ψ i z :=
      ae_all_iff.mpr fun i ↦ (hψ_mem i).coeFn_toLp
    filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
    have hz2' : (ψL2 j : M → ℂ) (F z) = ψ j (F z) := hz2
    rw [hz1, Function.comp_apply, hz2', Classical.choose_spec (hInv j) z, hz3]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Cmat, hz4 i]
  have hCross : popCrossMatrix ψL2 K_op = popGramMatrix μ ψL2 * Cmat := by
    ext i j
    rw [popCrossMatrix_apply, hK_lp j, inner_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, popGramMatrix_apply, mul_comm]
  have hdet : IsUnit (popGramMatrix μ ψL2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_popGramMatrix μ ψL2 hlin)
  have hK_pop : popEdmdMatrix μ ψL2 K_op = Cmat := by
    rw [popEdmdMatrix_def, hCross, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul]
  exact hK_emp.trans hK_pop.symm

/-- On a Koopman invariant sub-dictionary, the top-left `N × N` block of `edmdMatrix ψ F x`
matches the restricted EDMD matrix computed on any full-column-rank sample set `x'`. -/
theorem topLeftBlock_edmdMatrix_eq_other_dataset_of_invariant {M : Type*}
    {M_samp M_samp' N Ntilde : ℕ} (hN : N ≤ Ntilde) (ψ : Fin Ntilde → M → ℂ) (F : M → M)
    (x : Fin M_samp → M) (x' : Fin M_samp' → M)
    (hX : Function.Injective (evalMatrix ψ x).mulVec)
    (hX' : Function.Injective (evalMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) x').mulVec)
    (hInv : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      ∀ z : M, ψ (j.castLE hN) (F z) = ∑ i : Fin N, c i * ψ (i.castLE hN) z) :
    topLeftBlock hN (edmdMatrix ψ F x) =
      edmdMatrix (fun i : Fin N ↦ ψ (i.castLE hN)) F x' := by
  classical
  let ψ_sub : Fin N → M → ℂ := fun i ↦ ψ (i.castLE hN)
  let Cmat : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ Classical.choose (hInv j) i
  have hY : ∀ {m : ℕ} (xs : Fin m → M), evalMatrix ψ_sub (F ∘ xs) = evalMatrix ψ_sub xs * Cmat :=
    fun xs ↦ by
      ext m j
      simp only [evalMatrix_apply, Function.comp_apply, Matrix.mul_apply, Matrix.of_apply, Cmat,
        ψ_sub]
      rw [Classical.choose_spec (hInv j) (xs m)]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hX_sub : Function.Injective (evalMatrix ψ_sub x).mulVec :=
    injective_mulVec_evalMatrix_sub hN ψ x hX
  rw [topLeftBlock_edmdMatrix_eq_of_invariant hN ψ F x hX hInv, edmdMatrix_def, edmdMatrix_def,
    hY x, hY x', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    pinv_mul_self_of_mulVec_injective hX_sub, pinv_mul_self_of_mulVec_injective hX',
    Matrix.one_mul]

end BlockStructure

/-! ### 2. Population Galerkin truncation identity -/

section GalerkinTruncation

/-- Entry `(i, j)` of the infinite-dimensional Koopman matrix
`⟪b i, koopmanOp F hF hC hmap (b j)⟫_ℂ` in an orthonormal Hilbert basis
`b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)`. -/
noncomputable def trueKoopmanEntry {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) (i j : ℕ) : ℂ :=
  ⟪b i, koopmanOp F hF hC hmap (b j)⟫_ℂ

/-- Definitional unfolding of `trueKoopmanEntry`. -/
lemma trueKoopmanEntry_def {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) (i j : ℕ) :
    trueKoopmanEntry b F hF hC hmap i j = ⟪b i, koopmanOp F hF hC hmap (b j)⟫_ℂ := rfl

/-- Squared Frobenius norm `∑_{j < N} ∑_{i ≥ 0} |K^{true}_{N + i, j}|^2` of the bottom-left
`∞ × N` leakage block of the infinite-dimensional Koopman matrix. -/
noncomputable def trueBottomLeftFrobeniusSq {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) (N : ℕ) : ℝ :=
  ∑ j : Fin N, ∑' i : ℕ, ‖trueKoopmanEntry b F hF hC hmap (N + i) j.val‖ ^ 2

/-- Definitional unfolding of `trueBottomLeftFrobeniusSq`. -/
lemma trueBottomLeftFrobeniusSq_def {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) (N : ℕ) :
    trueBottomLeftFrobeniusSq b F hF hC hmap N =
      ∑ j : Fin N, ∑' i : ℕ, ‖trueKoopmanEntry b F hF hC hmap (N + i) j.val‖ ^ 2 := rfl

/-- Squared Frobenius norm `∑_{j < Ntilde} ∑_{i ≥ 0} |K^{true}_{Ntilde + i, j}|^2` of the
truncation tail beyond the first `Ntilde` observables. -/
noncomputable def trueTailFrobeniusSq {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) (Ntilde : ℕ) : ℝ :=
  ∑ j : Fin Ntilde, ∑' i : ℕ, ‖trueKoopmanEntry b F hF hC hmap (Ntilde + i) j.val‖ ^ 2

/-- Definitional unfolding of `trueTailFrobeniusSq`. -/
lemma trueTailFrobeniusSq_def {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) (Ntilde : ℕ) :
    trueTailFrobeniusSq b F hF hC hmap Ntilde =
      ∑ j : Fin Ntilde, ∑' i : ℕ, ‖trueKoopmanEntry b F hF hC hmap (Ntilde + i) j.val‖ ^ 2 := rfl

private lemma summable_norm_sq_trueKoopmanEntry {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) (j : ℕ) :
    Summable (fun i : ℕ ↦ ‖trueKoopmanEntry b F hF hC hmap i j‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := (b.repr (koopmanOp F hF hC hmap (b j))).2.summable hp
  have hexp : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [hexp] at hs
  simpa only [Real.rpow_two, b.repr_apply_apply, trueKoopmanEntry_def] using hs

/-- Parseval identity for the population Galerkin projection error onto the first `N` basis
observables: the sum of squared `L²(μ)` residuals equals `trueBottomLeftFrobeniusSq`. -/
theorem sum_galerkin_error_sq_eq {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) (N : ℕ) :
    ∑ j : Fin N,
        ‖koopmanOp F hF hC hmap (b j.val) -
          edmdApprox (fun i : Fin N ↦ b i.val)
            (popEdmdMatrix μ (fun i : Fin N ↦ b i.val) (koopmanOp F hF hC hmap)) j‖ ^ 2 =
      trueBottomLeftFrobeniusSq b F hF hC hmap N := by
  classical
  let K := koopmanOp F hF hC hmap
  let bFin : Fin N → Lp ℂ 2 μ := fun i ↦ b i.val
  have hbFin : Orthonormal ℂ bFin := b.orthonormal.comp (f := Fin.val) Fin.val_injective
  have hpop : popEdmdMatrix μ bFin K = popCrossMatrix bFin K :=
    popEdmdMatrix_orthonormal μ bFin hbFin K
  rw [trueBottomLeftFrobeniusSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let r : Lp ℂ 2 μ := K (b j.val) - edmdApprox bFin (popEdmdMatrix μ bFin K) j
  have hr_inner : ∀ i : ℕ, ⟪b i, r⟫_ℂ =
      if i < N then 0 else trueKoopmanEntry b F hF hC hmap i j.val := by
    intro i
    simp only [r, hpop, edmdApprox_def, popCrossMatrix_apply, bFin, inner_sub_right,
      inner_sum, inner_smul_right]
    have horth : ∀ k : Fin N, ⟪b i, b k.val⟫_ℂ = if i = k.val then 1 else 0 :=
      fun k ↦ orthonormal_iff_ite.mp b.orthonormal i k.val
    simp_rw [horth, mul_ite, mul_one, mul_zero]
    split_ifs with hi
    · have hsum : (∑ k : Fin N, if i = k.val then ⟪b k.val, K (b j.val)⟫_ℂ else 0) =
          ⟪b i, K (b j.val)⟫_ℂ := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro k _ hk
          have hne : i ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum, sub_self]
    · have hsum : (∑ k : Fin N, if i = k.val then ⟪b k.val, K (b j.val)⟫_ℂ else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hne : i ≠ k.val := fun h ↦ hi (h ▸ k.isLt)
          simp [hne]
      rw [hsum, sub_zero, trueKoopmanEntry_def]
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hexp : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hnorm_sq : ‖r‖ ^ 2 = ∑' i : ℕ, ‖⟪b i, r⟫_ℂ‖ ^ 2 := by
    have h1 : ‖r‖ ^ (2 : ℝ≥0∞).toReal = ∑' i : ℕ, ‖b.repr r i‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [← b.repr.norm_map r, lp.norm_rpow_eq_tsum hp (b.repr r)]
    rw [hexp] at h1
    simpa only [Real.rpow_two, b.repr_apply_apply] using h1
  have hsumm : Summable (fun i : ℕ ↦ ‖⟪b i, r⟫_ℂ‖ ^ 2) := by
    have hs := (b.repr r).2.summable hp
    rw [hexp] at hs
    simpa only [Real.rpow_two, b.repr_apply_apply] using hs
  rw [hnorm_sq, ← hsumm.sum_add_tsum_nat_add N]
  have hhead : ∑ i ∈ Finset.range N, ‖⟪b i, r⟫_ℂ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hr_inner i, ite_eq_left (Finset.mem_range.mp hi)]
      simp
  have htail : (∑' i : ℕ, ‖⟪b (i + N), r⟫_ℂ‖ ^ 2) =
      ∑' i : ℕ, ‖trueKoopmanEntry b F hF hC hmap (N + i) j.val‖ ^ 2 := by
    refine tsum_congr fun i ↦ ?_
    have hi : ¬ (N + i < N) := by omega
    rw [add_comm i N, hr_inner (N + i), ite_eq_right hi]
  rw [hhead, zero_add, htail]

/-- Splitting the infinite bottom-left Frobenius squared norm at `Ntilde ≥ N` bounds it by the
finite `(Ntilde - N) × N` off-diagonal block plus the full tail beyond row `Ntilde`. -/
theorem trueBottomLeftFrobeniusSq_le {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) {N Ntilde : ℕ} (hN : N ≤ Ntilde) :
    trueBottomLeftFrobeniusSq b F hF hC hmap N ≤
      (∑ j : Fin N, ∑ k : Fin (Ntilde - N),
        ‖trueKoopmanEntry b F hF hC hmap (N + k.val) j.val‖ ^ 2) +
      trueTailFrobeniusSq b F hF hC hmap Ntilde := by
  rw [trueBottomLeftFrobeniusSq_def, trueTailFrobeniusSq_def]
  have hcol : ∀ j : Fin N,
      (∑' i : ℕ, ‖trueKoopmanEntry b F hF hC hmap (N + i) j.val‖ ^ 2) =
        (∑ k : Fin (Ntilde - N), ‖trueKoopmanEntry b F hF hC hmap (N + k.val) j.val‖ ^ 2) +
          (∑' i : ℕ, ‖trueKoopmanEntry b F hF hC hmap (Ntilde + i) j.val‖ ^ 2) := by
    intro j
    have hs : Summable (fun i : ℕ ↦ ‖trueKoopmanEntry b F hF hC hmap (N + i) j.val‖ ^ 2) :=
      ((summable_nat_add_iff N).mpr
        (summable_norm_sq_trueKoopmanEntry b F hF hC hmap j.val)).congr
        fun i ↦ by rw [add_comm]
    rw [← hs.sum_add_tsum_nat_add (Ntilde - N), ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine tsum_congr fun i ↦ ?_
    have hidx : N + (i + (Ntilde - N)) = Ntilde + i := by omega
    rw [hidx]
  simp_rw [hcol, Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  let f : ℕ → ℝ := fun j ↦ ∑' i : ℕ, ‖trueKoopmanEntry b F hF hC hmap (Ntilde + i) j‖ ^ 2
  change (∑ j : Fin N, f j.val) ≤ ∑ j : Fin Ntilde, f j.val
  rw [sum_fin_split hN]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun j _ ↦ rfl)) ?_
  exact Finset.sum_nonneg fun k _ ↦ tsum_nonneg fun i ↦ sq_nonneg _

end GalerkinTruncation

/-! ### 3. Strong-law convergence and asymptotic EDMD prediction error bounds -/

section AsymptoticErrorBounds

private lemma memLp_star {M : Type*} [MeasurableSpace M] {μ : Measure M} {f : M → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun z ↦ star (f z)) 2 μ :=
  hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ (norm_star (f z)).le)

private lemma tendsto_finset_sum {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Strong law of large numbers for empirical EDMD matrices on `Measure.infinitePi (fun _ : ℕ ↦ μ)`:
for any truncation level `n`, `edmdMatrix ψFin F (X_M ω)` converges almost surely to
`popEdmdMatrix μ bFin (koopmanOp F hF hC hmap)` and `evalMatrix ψFin (X_M ω)` eventually has full
column rank. -/
theorem tendsto_edmdMatrix_ae {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : μ.map F ≤ C • μ) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (ψ : ℕ → M → ℂ)
    (hψ_mem : ∀ k, MemLp (ψ k) 2 μ) (hψ_eq : ∀ k, (hψ_mem k).toLp (ψ k) = b k) (n : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun M_samp : ℕ ↦
        edmdMatrix (fun i : Fin n ↦ ψ i.val) F (fun m : Fin M_samp ↦ ω m.val))
        atTop (𝓝 (popEdmdMatrix μ (fun i : Fin n ↦ b i.val) (koopmanOp F hF hC hmap))) ∧
      ∀ᶠ M_samp : ℕ in atTop,
        Function.Injective
          (evalMatrix (fun i : Fin n ↦ ψ i.val) (fun m : Fin M_samp ↦ ω m.val)).mulVec := by
  classical
  let K := koopmanOp F hF hC hmap
  let ψFin : Fin n → M → ℂ := fun i ↦ ψ i.val
  let bFin : Fin n → Lp ℂ 2 μ := fun i ↦ b i.val
  let X_M : (ℕ → M) → ∀ M_samp : ℕ, Fin M_samp → M := fun ω _ m ↦ ω m.val
  let G_M : (ℕ → M) → ℕ → Matrix (Fin n) (Fin n) ℂ := fun ω M_samp ↦
    (M_samp : ℂ)⁻¹ • ((evalMatrix ψFin (X_M ω M_samp))ᴴ * evalMatrix ψFin (X_M ω M_samp))
  let A_M : (ℕ → M) → ℕ → Matrix (Fin n) (Fin n) ℂ := fun ω M_samp ↦
    (M_samp : ℂ)⁻¹ • ((evalMatrix ψFin (X_M ω M_samp))ᴴ * evalMatrix ψFin (F ∘ X_M ω M_samp))
  have hbFin : Orthonormal ℂ bFin := b.orthonormal.comp (f := Fin.val) Fin.val_injective
  have hG_slln : ∀ p : Fin n × Fin n, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun M_samp : ℕ ↦ G_M ω M_samp p.1 p.2) atTop
        (𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2)) := by
    rintro ⟨i, j⟩
    have hint : Integrable (fun z ↦ star (ψ i.val z) * ψ j.val z) μ :=
      (memLp_star (hψ_mem i.val)).integrable_mul (hψ_mem j.val)
    have hlim : (∫ z, star (ψ i.val z) * ψ j.val z ∂μ) =
        (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
      have hinner : (∫ z, star (ψ i.val z) * ψ j.val z ∂μ) = ⟪b i.val, b j.val⟫_ℂ := by
        rw [← hψ_eq i.val, ← hψ_eq j.val, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hψ_mem i.val).coeFn_toLp, (hψ_mem j.val).coeFn_toLp] with z hi hj
        rw [hi, hj, RCLike.inner_apply, Complex.star_def, mul_comm]
      rw [hinner, orthonormal_iff_ite.mp b.orthonormal i.val j.val, Matrix.one_apply]
      simp [Fin.ext_iff]
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi μ hint] with ω hω
    have heq : (fun M_samp : ℕ ↦ G_M ω M_samp i j) =
        fun M_samp : ℕ ↦ (M_samp : ℝ)⁻¹ •
          ∑ m ∈ Finset.range M_samp, star (ψ i.val (ω m)) * ψ j.val (ω m) := by
      ext M_samp
      simp only [G_M, X_M, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        evalMatrix_apply, ψFin, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast]
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ star (ψ i.val (ω m)) * ψ j.val (ω m))]
    rw [heq, ← hlim]
    exact hω
  have hA_slln : ∀ p : Fin n × Fin n, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun M_samp : ℕ ↦ A_M ω M_samp p.1 p.2) atTop
        (𝓝 (popCrossMatrix bFin K p.1 p.2)) := by
    rintro ⟨i, j⟩
    have hcomp := memLp_comp_of_map_le_smul hF hC hmap (hψ_mem j.val)
    have hint : Integrable (fun z ↦ star (ψ i.val z) * ψ j.val (F z)) μ :=
      (memLp_star (hψ_mem i.val)).integrable_mul hcomp
    have hlim : (∫ z, star (ψ i.val z) * ψ j.val (F z) ∂μ) = popCrossMatrix bFin K i j := by
      have htoLp : hcomp.toLp (ψ j.val ∘ F) = K (b j.val) :=
        (toLp_comp_eq_koopmanOp hF hC hmap (hψ_mem j.val)).trans (congrArg K (hψ_eq j.val))
      dsimp only [bFin]
      rw [popCrossMatrix_apply, ← hψ_eq i.val, ← htoLp, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hψ_mem i.val).coeFn_toLp, hcomp.coeFn_toLp] with z hi hj
      rw [hi, hj, Function.comp_apply, RCLike.inner_apply, Complex.star_def, mul_comm]
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi μ hint] with ω hω
    have heq : (fun M_samp : ℕ ↦ A_M ω M_samp i j) =
        fun M_samp : ℕ ↦ (M_samp : ℝ)⁻¹ •
          ∑ m ∈ Finset.range M_samp, star (ψ i.val (ω m)) * ψ j.val (F (ω m)) := by
      ext M_samp
      simp only [A_M, X_M, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        evalMatrix_apply, Function.comp_apply, ψFin, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ star (ψ i.val (ω m)) * ψ j.val (F (ω m)))]
    rw [heq, ← hlim]
    exact hω
  filter_upwards [ae_all_iff.mpr hG_slln, ae_all_iff.mpr hA_slln] with ω hG hA
  have hG_tend : Tendsto (G_M ω) atTop (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hG (i, j)
  have hA_tend : Tendsto (A_M ω) atTop (𝓝 (popCrossMatrix bFin K)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hA (i, j)
  have hDet_tend : Tendsto (fun M_samp ↦ (G_M ω M_samp).det) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      continuous_id.matrix_det.continuousAt.tendsto.comp hG_tend
  have hDet_ne : ∀ᶠ M_samp : ℕ in atTop, (G_M ω M_samp).det ≠ 0 :=
    hDet_tend.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have hM_ne : ∀ᶠ M_samp : ℕ in atTop, (M_samp : ℂ) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun M_samp hM ↦ Nat.cast_ne_zero.mpr (by omega)
  have hev : ∀ᶠ M_samp : ℕ in atTop,
      Function.Injective (evalMatrix ψFin (X_M ω M_samp)).mulVec ∧
        edmdMatrix ψFin F (X_M ω M_samp) = (G_M ω M_samp)⁻¹ * A_M ω M_samp := by
    filter_upwards [hDet_ne, hM_ne] with M_samp hdet hc
    let X := evalMatrix ψFin (X_M ω M_samp)
    have hXX_eq : Xᴴ * X = (M_samp : ℂ) • G_M ω M_samp := by
      simp only [G_M, X, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hXX_det : IsUnit (Xᴴ * X).det := by
      rw [hXX_eq, Matrix.det_smul]
      exact (Ne.isUnit hc).pow _ |>.mul (Ne.isUnit hdet)
    have hXX_unit : IsUnit (Xᴴ * X) := (Matrix.isUnit_iff_isUnit_det _).mpr hXX_det
    have hX_inj : Function.Injective X.mulVec :=
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective X).mp hXX_unit
    refine ⟨hX_inj, ?_⟩
    have hG_inv : (G_M ω M_samp)⁻¹ = (M_samp : ℂ) • (Xᴴ * X)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc
        G_M ω M_samp * ((M_samp : ℂ) • (Xᴴ * X)⁻¹)
            = ((M_samp : ℂ)⁻¹ * (M_samp : ℂ)) • ((Xᴴ * X) * (Xᴴ * X)⁻¹) := by
              simp only [G_M, X, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              rw [mul_comm]
        _ = 1 := by
              rw [inv_mul_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv _ hXX_det]
    calc
      edmdMatrix ψFin F (X_M ω M_samp)
          = (Xᴴ * X)⁻¹ * Xᴴ * evalMatrix ψFin (F ∘ X_M ω M_samp) :=
            (edmdMatrix_eq_normal ψFin F (X_M ω M_samp) hX_inj).2
      _ = ((M_samp : ℂ) * (M_samp : ℂ)⁻¹) •
            ((Xᴴ * X)⁻¹ * (Xᴴ * evalMatrix ψFin (F ∘ X_M ω M_samp))) := by
            rw [mul_inv_cancel₀ hc, one_smul, Matrix.mul_assoc]
      _ = (G_M ω M_samp)⁻¹ * A_M ω M_samp := by
            simp only [G_M, A_M, X, hG_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            rw [mul_comm]
  have hInv_cont : ContinuousAt Inv.inv (1 : Matrix (Fin n) (Fin n) ℂ) :=
    continuousAt_matrix_inv 1 (by simp [Ring.inverse_eq_inv'])
  have hProd_tend : Tendsto (fun M_samp ↦ (G_M ω M_samp)⁻¹ * A_M ω M_samp) atTop
      (𝓝 (popEdmdMatrix μ bFin K)) := by
    have h1 : Tendsto (fun M_samp ↦ (G_M ω M_samp)⁻¹) atTop
        (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      (hInv_cont.tendsto.comp hG_tend).trans_eq (congrArg nhds inv_one)
    simpa only [Matrix.one_mul, popEdmdMatrix_orthonormal μ bFin hbFin K] using h1.mul hA_tend
  exact ⟨hProd_tend.congr' (hev.mono fun _ h ↦ h.2.symm), hev.mono fun _ h ↦ h.1⟩

private lemma tendsto_edmdApprox_error_sq {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (N : ℕ)
    {K_seq : ℕ → Matrix (Fin N) (Fin N) ℂ}
    (htend : Tendsto K_seq atTop (𝓝 (popEdmdMatrix μ (fun i : Fin N ↦ b i.val) K))) :
    Tendsto (fun M_samp : ℕ ↦
        2 * ∑ j : Fin N,
          ‖edmdApprox (fun i : Fin N ↦ b i.val) (popEdmdMatrix μ (fun i : Fin N ↦ b i.val) K) j -
            edmdApprox (fun i : Fin N ↦ b i.val) (K_seq M_samp) j‖ ^ 2)
      atTop (𝓝 0) := by
  let bFin : Fin N → Lp ℂ 2 μ := fun i ↦ b i.val
  let K_N := popEdmdMatrix μ bFin K
  have hcol : ∀ j : Fin N, Tendsto (fun M_samp ↦ edmdApprox bFin (K_seq M_samp) j) atTop
      (𝓝 (edmdApprox bFin K_N j)) := by
    intro j
    simp only [edmdApprox_def]
    refine tendsto_finset_sum Finset.univ fun i _ ↦ ?_
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i) j)).smul_const (bFin i)
  have hterm : ∀ j : Fin N, Tendsto
      (fun M_samp ↦ ‖edmdApprox bFin K_N j - edmdApprox bFin (K_seq M_samp) j‖ ^ 2)
      atTop (𝓝 0) := by
    intro j
    have hsub := (tendsto_const_nhds (x := edmdApprox bFin K_N j)).sub (hcol j)
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using (hsub.norm.pow 2)
  simpa only [Finset.sum_const_zero, mul_zero] using
    (tendsto_finset_sum Finset.univ fun j _ ↦ hterm j).const_mul 2

private lemma norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v w : E) :
    ‖u - w‖ ^ 2 ≤ 2 * (‖u - v‖ ^ 2 + ‖v - w‖ ^ 2) := by
  have htri : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := norm_sub_le_norm_sub_add_norm_sub u v w
  have hsq : ‖u - w‖ ^ 2 ≤ (‖u - v‖ + ‖v - w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖u - v‖ - ‖v - w‖)]

/-- Asymptotic $L^2(\mu)$ EDMD prediction error bound in terms of `trueBottomLeftFrobeniusSq`:
almost surely with respect to `Measure.infinitePi (fun _ : ℕ ↦ μ)`, for every `ε > 0`, for all
sufficiently large `M_samp` the sample evaluation matrix has full column rank and the squared
prediction error is at most `2 * trueBottomLeftFrobeniusSq b F hF hC hmap N + ε`. -/
theorem exists_edmd_prediction_error_le_true {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : μ.map F ≤ C • μ) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (ψ : ℕ → M → ℂ)
    (hψ_mem : ∀ k, MemLp (ψ k) 2 μ) (hψ_eq : ∀ k, (hψ_mem k).toLp (ψ k) = b k) (N : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M_samp : ℕ, M₀ ≤ M_samp →
        Function.Injective
          (evalMatrix (fun i : Fin N ↦ ψ i.val) (fun m : Fin M_samp ↦ ω m.val)).mulVec ∧
        ∑ j : Fin N,
            ‖koopmanOp F hF hC hmap (b j.val) -
              edmdApprox (fun i : Fin N ↦ b i.val)
                (edmdMatrix (fun i : Fin N ↦ ψ i.val) F
                  (fun m : Fin M_samp ↦ ω m.val)) j‖ ^ 2 ≤
          2 * trueBottomLeftFrobeniusSq b F hF hC hmap N + ε := by
  filter_upwards [tendsto_edmdMatrix_ae F hF hC hmap b ψ hψ_mem hψ_eq N] with ω ⟨htend, hinj⟩
  intro ε hε
  let K := koopmanOp F hF hC hmap
  let bFin : Fin N → Lp ℂ 2 μ := fun i ↦ b i.val
  let K_N := popEdmdMatrix μ bFin K
  have hlim := tendsto_edmdApprox_error_sq b K N htend
  have hev_err : ∀ᶠ M_samp : ℕ in atTop,
      2 * ∑ j : Fin N,
        ‖edmdApprox bFin K_N j -
          edmdApprox bFin (edmdMatrix (fun i : Fin N ↦ ψ i.val) F
            (fun m : Fin M_samp ↦ ω m.val)) j‖ ^ 2 < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hinj.and hev_err)
  refine ⟨M₀, fun M_samp hM ↦ ?_⟩
  obtain ⟨hfull, herr⟩ := hM₀ M_samp hM
  refine ⟨hfull, ?_⟩
  let K_emp := edmdMatrix (fun i : Fin N ↦ ψ i.val) F (fun m : Fin M_samp ↦ ω m.val)
  calc
    ∑ j : Fin N, ‖K (b j.val) - edmdApprox bFin K_emp j‖ ^ 2
        ≤ ∑ j : Fin N,
            2 * (‖K (b j.val) - edmdApprox bFin K_N j‖ ^ 2 +
              ‖edmdApprox bFin K_N j - edmdApprox bFin K_emp j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ norm_sub_sq_le_two_mul _ _ _
    _ = 2 * (∑ j : Fin N, ‖K (b j.val) - edmdApprox bFin K_N j‖ ^ 2) +
          2 * (∑ j : Fin N, ‖edmdApprox bFin K_N j - edmdApprox bFin K_emp j‖ ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * trueBottomLeftFrobeniusSq b F hF hC hmap N +
          2 * (∑ j : Fin N, ‖edmdApprox bFin K_N j - edmdApprox bFin K_emp j‖ ^ 2) := by
          rw [sum_galerkin_error_sq_eq b F hF hC hmap N]
    _ ≤ 2 * trueBottomLeftFrobeniusSq b F hF hC hmap N + ε :=
          add_le_add le_rfl herr.le

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  calc
    ((∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2
        = ((∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast]; norm_num
    _ = (∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) * 2) :=
          (Real.rpow_mul hnonneg _ _).symm
    _ = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
          norm_num

open scoped Matrix.Norms.Frobenius in
/-- Asymptotic $L^2(\mu)$ EDMD prediction error bound in terms of the computable bottom-left
Frobenius norm `‖bottomLeftBlock hN (edmdMatrix ψ_Ntilde F X_M)‖ ^ 2` and the truncation tail
`trueTailFrobeniusSq b F hF hC hmap Ntilde`: almost surely with respect to
`Measure.infinitePi (fun _ : ℕ ↦ μ)`, for every `ε > 0`, for all sufficiently large `M_samp`
both evaluation matrices have full column rank and the squared prediction error is bounded by
`2 * (‖bottomLeftBlock hN K_{Ntilde, M}‖ ^ 2 + trueTailFrobeniusSq) + ε`. -/
theorem exists_edmd_prediction_error_le_block_add_tail {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))
    (ψ : ℕ → M → ℂ) (hψ_mem : ∀ k, MemLp (ψ k) 2 μ)
    (hψ_eq : ∀ k, (hψ_mem k).toLp (ψ k) = b k) {N Ntilde : ℕ} (hN : N ≤ Ntilde) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M_samp : ℕ, M₀ ≤ M_samp →
        Function.Injective
          (evalMatrix (fun i : Fin N ↦ ψ i.val) (fun m : Fin M_samp ↦ ω m.val)).mulVec ∧
        Function.Injective
          (evalMatrix (fun i : Fin Ntilde ↦ ψ i.val)
            (fun m : Fin M_samp ↦ ω m.val)).mulVec ∧
        ∑ j : Fin N,
            ‖koopmanOp F hF hC hmap (b j.val) -
              edmdApprox (fun i : Fin N ↦ b i.val)
                (edmdMatrix (fun i : Fin N ↦ ψ i.val) F
                  (fun m : Fin M_samp ↦ ω m.val)) j‖ ^ 2 ≤
          2 * (‖bottomLeftBlock hN
            (edmdMatrix (fun i : Fin Ntilde ↦ ψ i.val) F
              (fun m : Fin M_samp ↦ ω m.val))‖ ^ 2 +
            trueTailFrobeniusSq b F hF hC hmap Ntilde) + ε := by
  have hN_ae := tendsto_edmdMatrix_ae F hF hC hmap b ψ hψ_mem hψ_eq N
  have hNt_ae := tendsto_edmdMatrix_ae F hF hC hmap b ψ hψ_mem hψ_eq Ntilde
  filter_upwards [hN_ae, hNt_ae] with ω ⟨htend_N, hinj_N⟩ ⟨htend_Nt, hinj_Nt⟩
  intro ε hε
  let K := koopmanOp F hF hC hmap
  let bFinN : Fin N → Lp ℂ 2 μ := fun i ↦ b i.val
  let bFinNt : Fin Ntilde → Lp ℂ 2 μ := fun i ↦ b i.val
  let K_N := popEdmdMatrix μ bFinN K
  let K_Nt := popEdmdMatrix μ bFinNt K
  have hpop_Nt : K_Nt = popCrossMatrix bFinNt K :=
    popEdmdMatrix_orthonormal μ bFinNt (b.orthonormal.comp (f := Fin.val) Fin.val_injective) K
  let B_true : ℝ := ∑ j : Fin N, ∑ k : Fin (Ntilde - N),
    ‖trueKoopmanEntry b F hF hC hmap (N + k.val) j.val‖ ^ 2
  let B_emp : ℕ → ℝ := fun M_samp ↦
    ‖bottomLeftBlock hN (edmdMatrix (fun i : Fin Ntilde ↦ ψ i.val) F
      (fun m : Fin M_samp ↦ ω m.val))‖ ^ 2
  have hB_tend : Tendsto (fun M_samp ↦ B_true - B_emp M_samp) atTop (𝓝 0) := by
    have hB_emp_eq : B_emp = fun M_samp ↦
        ∑ j : Fin N, ∑ k : Fin (Ntilde - N),
          ‖edmdMatrix (fun i : Fin Ntilde ↦ ψ i.val) F
            (fun m : Fin M_samp ↦ ω m.val) ⟨N + k.val, by omega⟩ (j.castLE hN)‖ ^ 2 := by
      ext M_samp
      simp only [B_emp, frobenius_norm_sq_eq, bottomLeftBlock_apply]
      exact Finset.sum_comm
    have hB_emp_tend : Tendsto B_emp atTop (𝓝 B_true) := by
      rw [hB_emp_eq]
      refine tendsto_finset_sum Finset.univ fun j _ ↦
        tendsto_finset_sum Finset.univ fun k _ ↦ ?_
      have hentry := tendsto_pi_nhds.mp
        (tendsto_pi_nhds.mp htend_Nt ⟨N + k.val, by omega⟩) (j.castLE hN)
      have hlim_eq : popEdmdMatrix μ bFinNt K ⟨N + k.val, by omega⟩ (j.castLE hN) =
          trueKoopmanEntry b F hF hC hmap (N + k.val) j.val := by
        change K_Nt ⟨N + k.val, by omega⟩ (j.castLE hN) = _
        rw [hpop_Nt, popCrossMatrix_apply, trueKoopmanEntry_def]
        rfl
      rw [hlim_eq] at hentry
      exact hentry.norm.pow 2
    simpa only [sub_self] using (tendsto_const_nhds (x := B_true)).sub hB_emp_tend
  have hev_N : ∀ᶠ M_samp : ℕ in atTop,
      2 * ∑ j : Fin N,
        ‖edmdApprox bFinN K_N j -
          edmdApprox bFinN (edmdMatrix (fun i : Fin N ↦ ψ i.val) F
            (fun m : Fin M_samp ↦ ω m.val)) j‖ ^ 2 < ε / 2 :=
    (tendsto_edmdApprox_error_sq b K N htend_N).eventually (gt_mem_nhds (half_pos hε))
  have hev_B : ∀ᶠ M_samp : ℕ in atTop, B_true - B_emp M_samp < ε / 4 :=
    hB_tend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((hinj_N.and hinj_Nt).and (hev_N.and hev_B))
  refine ⟨M₀, fun M_samp hM ↦ ?_⟩
  obtain ⟨⟨hfull_N, hfull_Nt⟩, ⟨herr_N, herr_B⟩⟩ := hM₀ M_samp hM
  refine ⟨hfull_N, hfull_Nt, ?_⟩
  let K_emp := edmdMatrix (fun i : Fin N ↦ ψ i.val) F (fun m : Fin M_samp ↦ ω m.val)
  have hsplit_true := trueBottomLeftFrobeniusSq_le b F hF hC hmap hN
  calc
    ∑ j : Fin N, ‖K (b j.val) - edmdApprox bFinN K_emp j‖ ^ 2
        ≤ ∑ j : Fin N,
            2 * (‖K (b j.val) - edmdApprox bFinN K_N j‖ ^ 2 +
              ‖edmdApprox bFinN K_N j - edmdApprox bFinN K_emp j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ norm_sub_sq_le_two_mul _ _ _
    _ = 2 * (∑ j : Fin N, ‖K (b j.val) - edmdApprox bFinN K_N j‖ ^ 2) +
          2 * (∑ j : Fin N, ‖edmdApprox bFinN K_N j - edmdApprox bFinN K_emp j‖ ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * trueBottomLeftFrobeniusSq b F hF hC hmap N +
          2 * (∑ j : Fin N, ‖edmdApprox bFinN K_N j - edmdApprox bFinN K_emp j‖ ^ 2) := by
          rw [sum_galerkin_error_sq_eq b F hF hC hmap N]
    _ ≤ 2 * (B_true + trueTailFrobeniusSq b F hF hC hmap Ntilde) + ε / 2 := by
          linarith
    _ ≤ 2 * ((B_emp M_samp + ε / 4) + trueTailFrobeniusSq b F hF hC hmap Ntilde) + ε / 2 := by
          linarith
    _ = 2 * (B_emp M_samp + trueTailFrobeniusSq b F hF hC hmap Ntilde) + ε := by
          ring

end AsymptoticErrorBounds

end Papers.arxiv_2605_24666
