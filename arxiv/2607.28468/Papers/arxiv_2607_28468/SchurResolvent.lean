module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Memory compression
   and physical state augmentation favor different AMOC prediction tasks", arXiv:2607.28468
   (v1), https://arxiv.org/abs/2607.28468. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2607_28468.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Schur--Resolvent Criterion, Discrete Lag Kernels, and Slow-Mode Perturbation

Formalization of the discrete-time hidden-state elimination, the Schur--resolvent determinant
factorization and stationary unit-multiplier criterion (`Theorem 1`), the second-order
slow-mode multiplier perturbation expansion, and a concrete 2+1 mode AMOC benchmark realization
demonstrating Schur-stable hidden memory with a unit full-Jacobian multiplier.

## Main declarations

* `Papers.arxiv_2607_28468.hiddenState_explicit` and
  `Papers.arxiv_2607_28468.resolvedState_volterra_elimination`: discrete elimination of the
  hidden state `z_n` generating the matrix lag kernel `K_k = B D^{k-1} C`.
* `Papers.arxiv_2607_28468.tendsto_sum_lagKernel_eq_resolventMoment_zero`: geometric
  convergence of the summed lag kernel to the zeroth resolvent moment `𝒩_0 = B (I - D)⁻¹ C`
  for Schur-stable `D`.
* `Papers.arxiv_2607_28468.schurResolvent_det_factorization` and
  `Papers.arxiv_2607_28468.schurResolvent_det_factorization_of_not_mem_spectrum`: Schur-complement
  characteristic determinant factorization `det(ζ I - J) = det(ζ I - D) det Φ(ζ)`.
* `Papers.arxiv_2607_28468.stationary_unit_multiplier_iff` and
  `Papers.arxiv_2607_28468.stationary_unit_multiplier_iff_of_isSchurStable`: stationary unit
  multiplier criterion `1 ∈ spec(J) ↔ det(I_d - A - 𝒩_0) = 0`.
* `Papers.arxiv_2607_28468.schurResolvent_one_add_exact` and
  `Papers.arxiv_2607_28468.slowModeMultiplier_asymptotic_expansion`: exact resolvent expansion
  around `ζ = 1` and second-order slow-mode multiplier reconstruction
  `ρ_slow = 1 + δ / γ + (ℓᵀ (𝒩_2 + H G Q H) r / γ³) δ² + O(δ³)`.

## Source correspondence

* `manuscript_AMOC_MZ_npjCAS.tex`, Section
  `A resolvent criterion separates projected restoring feedback from full-map stability`
  (`Theorem 1`, Eqs. `(3)`--`(7)`) and Methods
  (`Continuous and sampled hidden-variable elimination`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28468

open Matrix Filter Topology Asymptotics

section DiscreteElimination

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] [Semiring R]

/-- Explicit solution of the hidden state recurrence `z_{n+1} = C q_n + D z_n` in terms of
`z_0` and the resolved trajectory `q_0, ..., q_{n-1}`. -/
theorem hiddenState_explicit {A : Matrix ι₁ ι₁ R} {B : Matrix ι₁ ι₂ R}
    {C : Matrix ι₂ ι₁ R} {D : Matrix ι₂ ι₂ R} {q : ℕ → ι₁ → R} {z : ℕ → ι₂ → R}
    (htraj : IsCoupledDiscreteTrajectory A B C D q z) (n : ℕ) :
    z n = (D ^ n) *ᵥ z 0 + ∑ k ∈ Finset.range n, (D ^ (n - 1 - k)) *ᵥ (C *ᵥ q k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := (htraj n).2
    rw [hstep, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec,
      Matrix.mulVec_sum]
    have hsum : ∑ x ∈ Finset.range n, D *ᵥ ((D ^ (n - 1 - x)) *ᵥ (C *ᵥ q x)) =
        ∑ x ∈ Finset.range n, (D ^ (n - x)) *ᵥ (C *ᵥ q x) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      have hexp : n - 1 - k + 1 = n - k := by omega
      rw [hexp]
    rw [hsum, add_comm (C *ᵥ q n), ← add_assoc]

/-- Discrete Mori--Zwanzig elimination of the hidden coordinate: `q_{n+1}` depends only on `q_n`,
the history `q_{n-k}` weighted by `lagKernel B C D k = B D^{k-1} C`, and the decaying initial
hidden transient `B D^n z_0`. -/
theorem resolvedState_volterra_elimination {A : Matrix ι₁ ι₁ R} {B : Matrix ι₁ ι₂ R}
    {C : Matrix ι₂ ι₁ R} {D : Matrix ι₂ ι₂ R} {q : ℕ → ι₁ → R} {z : ℕ → ι₂ → R}
    (htraj : IsCoupledDiscreteTrajectory A B C D q z) (n : ℕ) :
    q (n + 1) = A *ᵥ q n +
      (∑ k ∈ Finset.Icc 1 n, lagKernel B C D k *ᵥ q (n - k)) + (B * D ^ n) *ᵥ z 0 := by
  have hq := (htraj n).1
  rw [hq, hiddenState_explicit htraj n, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_sum]
  have hreindex : ∑ j ∈ Finset.range n, B *ᵥ ((D ^ (n - 1 - j)) *ᵥ (C *ᵥ q j)) =
      ∑ k ∈ Finset.Icc 1 n, lagKernel B C D k *ᵥ q (n - k) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h_eq
      have h1 := Finset.mem_range.mp hj₁
      have h2 := Finset.mem_range.mp hj₂
      omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      refine ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsub : n - (n - j) = j := by omega
      have hexp : n - j - 1 = n - 1 - j := by omega
      rw [hsub, lagKernel_def, hexp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hreindex]
  abel

end DiscreteElimination

section LagKernelSeries

/-- Finite geometric partial-sum formula for the discrete lag kernel `K_k = B D^{k-1} C`. -/
theorem sum_lagKernel_range {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) {D : Matrix ι₂ ι₂ R}
    (hD : IsUnit ((1 : Matrix ι₂ ι₂ R) - D)) (N : ℕ) :
    ∑ k ∈ Finset.range N, lagKernel B C D (k + 1) =
      resolventMoment B C D 0 - B * D ^ N * (1 - D)⁻¹ * C := by
  have hdet : IsUnit ((1 - D).det) := (Matrix.isUnit_iff_isUnit_det (1 - D)).mp hD
  have hgeom : (∑ k ∈ Finset.range N, D ^ k) * (1 - D) = 1 - D ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  have hsumD : ∑ k ∈ Finset.range N, D ^ k = (1 - D ^ N) * (1 - D)⁻¹ := by
    calc
      ∑ k ∈ Finset.range N, D ^ k
          = (∑ k ∈ Finset.range N, D ^ k) * ((1 - D) * (1 - D)⁻¹) := by
            rw [Matrix.mul_nonsing_inv (1 - D) hdet, Matrix.mul_one]
      _ = ((∑ k ∈ Finset.range N, D ^ k) * (1 - D)) * (1 - D)⁻¹ := by
            rw [Matrix.mul_assoc]
      _ = (1 - D ^ N) * (1 - D)⁻¹ := by rw [hgeom]
  calc
    ∑ k ∈ Finset.range N, lagKernel B C D (k + 1)
        = ∑ k ∈ Finset.range N, B * D ^ k * C := by
          refine Finset.sum_congr rfl fun k _ ↦ lagKernel_succ B C D k
    _ = B * (∑ k ∈ Finset.range N, D ^ k) * C := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = B * ((1 - D ^ N) * (1 - D)⁻¹) * C := by rw [hsumD]
    _ = resolventMoment B C D 0 - B * D ^ N * (1 - D)⁻¹ * C := by
          rw [resolventMoment_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
            Matrix.sub_mul]
          simp only [Matrix.mul_assoc]

private lemma tendsto_finset_sum' {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- For Schur-stable `D`, the cumulative sum of the matrix lag kernels converges to the zeroth
resolvent moment `𝒩_0 = B (I - D)⁻¹ C`. -/
theorem tendsto_sum_lagKernel_eq_resolventMoment_zero {ι₁ ι₂ : Type*}
    [Fintype ι₂] [DecidableEq ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) {D : Matrix ι₂ ι₂ ℝ}
    (hD_stab : D.IsSchurStable) (hD_unit : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, lagKernel B C D (k + 1))
      atTop (𝓝 (resolventMoment B C D 0)) := by
  have hpow : Tendsto (fun N : ℕ ↦ D ^ N) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hD_stab
  have hBD : Tendsto (fun N : ℕ ↦ B * D ^ N) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    simpa using tendsto_finset_sum' (β := ℝ) Finset.univ (a := fun _ ↦ (0 : ℝ)) fun k _ ↦ by
      simpa using Tendsto.const_mul (B i k)
        ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hpow) k)) j)
  have hrem : Tendsto (fun N : ℕ ↦ B * D ^ N * (1 - D)⁻¹ * C) atTop (𝓝 0) := by
    have hassoc : ∀ N : ℕ, B * D ^ N * (1 - D)⁻¹ * C = (B * D ^ N) * ((1 - D)⁻¹ * C) :=
      fun N ↦ Matrix.mul_assoc _ _ _
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    simp only [Matrix.zero_apply]
    have hmul : ∀ N : ℕ, ((B * D ^ N) * ((1 - D)⁻¹ * C)) i j =
        ∑ k, (B * D ^ N) i k * ((1 - D)⁻¹ * C) k j := fun N ↦ Matrix.mul_apply
    have hrew : (fun N : ℕ ↦ (B * D ^ N * (1 - D)⁻¹ * C) i j) =
        fun N : ℕ ↦ ∑ k, (B * D ^ N) i k * ((1 - D)⁻¹ * C) k j := by
      ext N; rw [hassoc, hmul]
    rw [hrew]
    simpa using tendsto_finset_sum' (β := ℝ) Finset.univ (a := fun _ ↦ (0 : ℝ)) fun k _ ↦ by
      simpa using Tendsto.mul_const (((1 - D)⁻¹ * C) k j)
        ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hBD) i)) k)
  have hsub : Tendsto (fun N : ℕ ↦ resolventMoment B C D 0 - B * D ^ N * (1 - D)⁻¹ * C)
      atTop (𝓝 (resolventMoment B C D 0 - 0)) :=
    (tendsto_const_nhds (x := resolventMoment B C D 0)).sub hrem
  rw [sub_zero] at hsub
  refine hsub.congr fun N ↦ (sum_lagKernel_range B C hD_unit N).symm

end LagKernelSeries

section SchurResolventTheorem

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- **Theorem 1 (Schur--resolvent determinant factorization, ring form)**: whenever `ζ I_m - D` is
invertible, `det(ζ I_{d+m} - J) = det(ζ I_m - D) det Φ(ζ)`. -/
theorem schurResolvent_det_factorization {R : Type*} [CommRing R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    {ζ : R} (hζ : IsUnit (ζ • (1 : Matrix ι₂ ι₂ R) - D)) :
    (ζ • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) - blockJacobian A B C D).det =
      (ζ • (1 : Matrix ι₂ ι₂ R) - D).det * (schurResolvent A B C D ζ).det := by
  have hblocks :
      ζ • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) - blockJacobian A B C D =
        Matrix.fromBlocks (ζ • (1 : Matrix ι₁ ι₁ R) - A) (-B) (-C)
          (ζ • (1 : Matrix ι₂ ι₂ R) - D) := by
    ext i j
    cases i <;> cases j <;> simp [blockJacobian_def, Matrix.one_apply]
  have : Invertible (ζ • (1 : Matrix ι₂ ι₂ R) - D) := hζ.invertible
  rw [hblocks, Matrix.det_fromBlocks₂₂]
  congr 2
  rw [schurResolvent_def, Matrix.invOf_eq_nonsing_inv]
  simp [Matrix.neg_mul, Matrix.mul_neg]

/-- **Theorem 1 (Schur--resolvent determinant factorization, field spectrum form)**: for every
`ζ ∉ spec(D)`, `det(ζ I_{d+m} - J) = det(ζ I_m - D) det Φ(ζ)`. -/
theorem schurResolvent_det_factorization_of_not_mem_spectrum {𝕂 : Type*} [Field 𝕂]
    (A : Matrix ι₁ ι₁ 𝕂) (B : Matrix ι₁ ι₂ 𝕂) (C : Matrix ι₂ ι₁ 𝕂) (D : Matrix ι₂ ι₂ 𝕂)
    {ζ : 𝕂} (hζ : ζ ∉ spectrum 𝕂 D) :
    (ζ • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕂) - blockJacobian A B C D).det =
      (ζ • (1 : Matrix ι₂ ι₂ 𝕂) - D).det * (schurResolvent A B C D ζ).det := by
  have hunit : IsUnit (ζ • (1 : Matrix ι₂ ι₂ 𝕂) - D) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at hζ
    exact hζ
  exact schurResolvent_det_factorization A B C D hunit

/-- Complex spectral specialization of Theorem 1 for real state-space blocks `(A, B, C, D)` and
complex spectral parameter `ζ ∉ spec_ℂ(D)`. -/
theorem schurResolvent_det_factorization_real_complex
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) (D : Matrix ι₂ ι₂ ℝ)
    {ζ : ℂ} (hζ : ζ ∉ spectrum ℂ (D.map Complex.ofRealHom)) :
    (ζ • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) -
        (blockJacobian A B C D).map Complex.ofRealHom).det =
      (ζ • (1 : Matrix ι₂ ι₂ ℂ) - D.map Complex.ofRealHom).det *
        (schurResolvent (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
          (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) ζ).det := by
  rw [blockJacobian_map]
  exact schurResolvent_det_factorization_of_not_mem_spectrum
    (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
    (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) hζ

/-- **Theorem 1 (Stationary unit-multiplier criterion)**: when `1 ∉ spec(D)`, `J` has a
stationary unit multiplier `1 ∈ spec(J)` if and only if `det(I_d - A - 𝒩_0) = 0`. -/
theorem stationary_unit_multiplier_iff {𝕂 : Type*} [Field 𝕂]
    (A : Matrix ι₁ ι₁ 𝕂) (B : Matrix ι₁ ι₂ 𝕂) (C : Matrix ι₂ ι₁ 𝕂) (D : Matrix ι₂ ι₂ 𝕂)
    (hD : (1 : 𝕂) ∉ spectrum 𝕂 D) :
    (1 : 𝕂) ∈ spectrum 𝕂 (blockJacobian A B C D) ↔
      (1 - A - resolventMoment B C D 0).det = 0 := by
  have hunitD : IsUnit ((1 : Matrix ι₂ ι₂ 𝕂) - D) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, not_not] at hD
    exact hD
  have hdetD : ((1 : Matrix ι₂ ι₂ 𝕂) - D).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (1 - D)).mp hunitD).ne_zero
  have hfac := schurResolvent_det_factorization_of_not_mem_spectrum A B C D hD
  simp only [one_smul, schurResolvent_one] at hfac
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hfac,
    mul_eq_zero, or_iff_right hdetD]

/-- Schur stability of the hidden block `D` implies `1 ∉ spec_ℂ(D)`. -/
theorem one_not_mem_spectrum_complex_of_isSchurStable {D : Matrix ι₂ ι₂ ℝ}
    (hD : D.IsSchurStable) :
    (1 : ℂ) ∉ spectrum ℂ (D.map Complex.ofRealHom) := by
  intro h1
  have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hD 1 h1
  norm_num at hlt

/-- Schur stability of the hidden block `D` implies `1 ∉ spec_ℝ(D)` and invertibility of `I - D`. -/
theorem isUnit_one_sub_of_isSchurStable {D : Matrix ι₂ ι₂ ℝ} (hD : D.IsSchurStable) :
    IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D) := by
  have h1C : (1 : ℂ) ∉ spectrum ℂ (D.map Complex.ofRealHom) :=
    one_not_mem_spectrum_complex_of_isSchurStable hD
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, not_not] at h1C
  have hdetC : ((1 : Matrix ι₂ ι₂ ℂ) - D.map Complex.ofRealHom).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp h1C).ne_zero
  have hmap : Complex.ofRealHom.mapMatrix ((1 : Matrix ι₂ ι₂ ℝ) - D) =
      (1 : Matrix ι₂ ι₂ ℂ) - D.map Complex.ofRealHom := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdetR
  apply hdetC
  rw [← hmap, ← RingHom.map_det, hdetR, map_zero]

/-- Stationary unit-multiplier criterion for real state-space systems with Schur-stable hidden
block `D`: `1 ∈ spec_ℂ(J) ↔ det(I_d - A - 𝒩_0) = 0`. -/
theorem stationary_unit_multiplier_complex_iff_of_isSchurStable
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) {D : Matrix ι₂ ι₂ ℝ}
    (hD : D.IsSchurStable) :
    (1 : ℂ) ∈ spectrum ℂ ((blockJacobian A B C D).map Complex.ofRealHom) ↔
      (1 - A - resolventMoment B C D 0).det = 0 := by
  rw [blockJacobian_map,
    stationary_unit_multiplier_iff _ _ _ _ (one_not_mem_spectrum_complex_of_isSchurStable hD)]
  have hunitD : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D) := isUnit_one_sub_of_isSchurStable hD
  have hmap :
      Complex.ofRealHom.mapMatrix ((1 : Matrix ι₁ ι₁ ℝ) - A - resolventMoment B C D 0) =
        1 - A.map Complex.ofRealHom -
          resolventMoment (B.map Complex.ofRealHom) (C.map Complex.ofRealHom)
            (D.map Complex.ofRealHom) 0 := by
    change ((1 : Matrix ι₁ ι₁ ℝ) - A - resolventMoment B C D 0).map Complex.ofRealHom = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _),
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _),
      resolventMoment_map_of_isUnit Complex.ofRealHom B C D hunitD 0]
  rw [← hmap, ← RingHom.map_det, map_eq_zero]

/-- Stationary unit-multiplier criterion over `ℝ` for systems with Schur-stable hidden block `D`. -/
theorem stationary_unit_multiplier_iff_of_isSchurStable
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) {D : Matrix ι₂ ι₂ ℝ}
    (hD : D.IsSchurStable) :
    (1 : ℝ) ∈ spectrum ℝ (blockJacobian A B C D) ↔
      (1 - A - resolventMoment B C D 0).det = 0 := by
  refine stationary_unit_multiplier_iff A B C D ?_
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, not_not]
  exact isUnit_one_sub_of_isSchurStable hD

end SchurResolventTheorem

section SlowModePerturbation

private lemma inv_third_order_algebra {R M : Type*} [CommRing R] [Ring M] [Module R M]
    [IsScalarTower R M M] [SMulCommClass R M M]
    (X Xinv Y Yinv : M) (Δρ : R)
    (hY_eq : Y = X + Δρ • (1 : M))
    (hXX : X * Xinv = 1) (hYY : Y * Yinv = 1) (hYY' : Yinv * Y = 1) :
    Yinv = Xinv - Δρ • (Xinv ^ 2) + (Δρ ^ 2) • (Xinv ^ 3) - (Δρ ^ 3) • (Yinv * Xinv ^ 3) := by
  have h1 : Y * Xinv = 1 + Δρ • Xinv := by
    rw [hY_eq, add_mul, hXX, smul_mul_assoc, one_mul]
  have h2 : Y * (Xinv ^ 2) = Xinv + Δρ • (Xinv ^ 2) := by
    calc
      Y * (Xinv ^ 2) = (Y * Xinv) * Xinv := by rw [sq, mul_assoc]
      _ = (1 + Δρ • Xinv) * Xinv := by rw [h1]
      _ = Xinv + Δρ • (Xinv ^ 2) := by rw [add_mul, one_mul, smul_mul_assoc, sq]
  have h3 : Y * (Xinv ^ 3) = Xinv ^ 2 + Δρ • (Xinv ^ 3) := by
    calc
      Y * (Xinv ^ 3) = (Y * (Xinv ^ 2)) * Xinv := by rw [pow_succ, mul_assoc]
      _ = (Xinv + Δρ • (Xinv ^ 2)) * Xinv := by rw [h2]
      _ = Xinv ^ 2 + Δρ • (Xinv ^ 3) := by rw [add_mul, ← sq, smul_mul_assoc, ← pow_succ]
  have h4 : Y * (Yinv * Xinv ^ 3) = Xinv ^ 3 := by
    rw [← mul_assoc, hYY, one_mul]
  have hmul :
      Y * (Xinv - Δρ • (Xinv ^ 2) + (Δρ ^ 2) • (Xinv ^ 3) - (Δρ ^ 3) • (Yinv * Xinv ^ 3)) = 1 := by
    rw [mul_sub, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      h1, h2, h3, h4]
    module
  calc
    Yinv = (Yinv * Y) * Yinv := by rw [hYY', one_mul]
    _ = Yinv * 1 := by rw [mul_assoc, hYY]
    _ = Yinv * (Y * (Xinv - Δρ • (Xinv ^ 2) + (Δρ ^ 2) • (Xinv ^ 3) -
          (Δρ ^ 3) • (Yinv * Xinv ^ 3))) := by rw [hmul]
    _ = Xinv - Δρ • (Xinv ^ 2) + (Δρ ^ 2) • (Xinv ^ 3) - (Δρ ^ 3) • (Yinv * Xinv ^ 3) := by
        rw [← mul_assoc, hYY', one_mul]

/-- Exact third-order resolvent expansion around `ζ = 1 + Δρ` over any commutative ring `R`. -/
theorem schurResolvent_one_add_exact {ι₁ ι₂ R : Type*} [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    {Δρ : R} (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ R) - D))
    (hD₁ : IsUnit ((1 + Δρ) • (1 : Matrix ι₂ ι₂ R) - D)) :
    schurResolvent A B C D (1 + Δρ) =
      (1 - A - resolventMoment B C D 0)
      + Δρ • slowModeResolventOperator B C D
      - (Δρ ^ 2) • resolventMoment B C D 2
      + (Δρ ^ 3) • (B * ((1 + Δρ) • (1 : Matrix ι₂ ι₂ R) - D)⁻¹ * ((1 - D)⁻¹ ^ 3) * C) := by
  set X : Matrix ι₂ ι₂ R := (1 : Matrix ι₂ ι₂ R) - D
  set Y : Matrix ι₂ ι₂ R := (1 + Δρ) • (1 : Matrix ι₂ ι₂ R) - D
  have hY_eq : Y = X + Δρ • (1 : Matrix ι₂ ι₂ R) := by
    dsimp [X, Y]
    rw [add_smul, one_smul, sub_add_eq_add_sub]
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hD₀
  have hdetY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hD₁
  have hinv_exp :=
    inv_third_order_algebra X X⁻¹ Y Y⁻¹ Δρ hY_eq
      (Matrix.mul_nonsing_inv X hdetX) (Matrix.mul_nonsing_inv Y hdetY)
      (Matrix.nonsing_inv_mul Y hdetY)
  rw [schurResolvent_def, add_smul, one_smul, resolventMoment_zero, slowModeResolventOperator_def,
    resolventMoment_def, resolventMoment_def]
  change (1 : Matrix ι₁ ι₁ R) + Δρ • 1 - A - B * Y⁻¹ * C =
    (1 - A - B * X⁻¹ * C) + Δρ • (1 + B * (X⁻¹ ^ 2) * C) -
      (Δρ ^ 2) • (B * (X⁻¹ ^ 3) * C) + (Δρ ^ 3) • (B * Y⁻¹ * (X⁻¹ ^ 3) * C)
  conv_lhs => rw [hinv_exp]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma eq_zero_of_smul_isBigO_pow_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E} (h : (fun δ : ℝ ↦ δ • c) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2)) : c = 0 := by
  by_contra hc
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rcases h.bound with ⟨C, hC⟩
  rw [Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨ε, hε, hball⟩
  set δ : ℝ := min (ε / 2) (‖c‖ / (2 * (|C| + 1)))
  have hδ_pos : 0 < δ := by
    apply lt_min (half_pos hε)
    apply div_pos hc_pos
    positivity
  have hδ_lt : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hbound := hball hδ_lt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg δ), sq, ← mul_assoc, mul_comm C δ, mul_assoc] at hbound
  have hle : ‖c‖ ≤ C * δ := le_of_mul_le_mul_left hbound hδ_pos
  have hCδ : C * δ ≤ |C| * (‖c‖ / (2 * (|C| + 1))) := by
    calc
      C * δ ≤ |C| * δ := mul_le_mul_of_nonneg_right (le_abs_self C) hδ_pos.le
      _ ≤ |C| * (‖c‖ / (2 * (|C| + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)
  have hlt : |C| * (‖c‖ / (2 * (|C| + 1))) < ‖c‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  linarith

private lemma eq_zero_of_mul_isBigO_pow_three {c : ℝ}
    (h : (fun δ : ℝ ↦ δ ^ 2 * c) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3)) : c = 0 := by
  by_contra hc
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  rcases h.bound with ⟨C, hC⟩
  rw [Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨ε, hε, hball⟩
  set δ : ℝ := min (ε / 2) (|c| / (2 * (|C| + 1)))
  have hδ_pos : 0 < δ := by
    apply lt_min (half_pos hε)
    apply div_pos hc_pos
    positivity
  have hδ_lt : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hbound := hball hδ_lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hδ_pos,
    abs_of_pos (pow_pos hδ_pos 3)] at hbound
  have hbound' : δ ^ 2 * |c| ≤ δ ^ 2 * (C * δ) := by
    calc
      δ ^ 2 * |c| ≤ C * δ ^ 3 := hbound
      _ = δ ^ 2 * (C * δ) := by ring
  have hle : |c| ≤ C * δ := le_of_mul_le_mul_left hbound' (sq_pos_of_pos hδ_pos)
  have hCδ : C * δ ≤ |C| * (|c| / (2 * (|C| + 1))) := by
    calc
      C * δ ≤ |C| * δ := mul_le_mul_of_nonneg_right (le_abs_self C) hδ_pos.le
      _ ≤ |C| * (|c| / (2 * (|C| + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)
  have hlt : |C| * (|c| / (2 * (|C| + 1))) < |c| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  linarith

private lemma isBigO_mulVec_const_left {ι₁ α : Type*} [Fintype ι₁] {l : Filter α}
    (M : Matrix ι₁ ι₁ ℝ) {f : α → ι₁ → ℝ} {g : α → ℝ} (hf : f =O[l] g) :
    (fun x ↦ M *ᵥ f x) =O[l] g := by
  let L : (ι₁ → ℝ) →L[ℝ] (ι₁ → ℝ) := (Matrix.mulVecLin M).toContinuousLinearMap
  rcases hf.bound with ⟨C, hC⟩
  rw [isBigO_iff]
  refine ⟨‖L‖ * C, hC.mono fun x hx ↦ ?_⟩
  calc
    ‖M *ᵥ f x‖ = ‖L (f x)‖ := rfl
    _ ≤ ‖L‖ * ‖f x‖ := L.le_opNorm (f x)
    _ ≤ ‖L‖ * (C * ‖g x‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg L)
    _ = (‖L‖ * C) * ‖g x‖ := by ring

private lemma isBigO_dotProduct_const_left {ι₁ α : Type*} [Fintype ι₁] {l : Filter α}
    (u : ι₁ → ℝ) {f : α → ι₁ → ℝ} {g : α → ℝ} (hf : f =O[l] g) :
    (fun x ↦ u ⬝ᵥ f x) =O[l] g := by
  let L : (ι₁ → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun v ↦ u ⬝ᵥ v
       map_add' := fun v w ↦ dotProduct_add u v w
       map_smul' := fun c v ↦ dotProduct_smul c u v } : (ι₁ → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  rcases hf.bound with ⟨C, hC⟩
  rw [isBigO_iff]
  refine ⟨‖L‖ * C, hC.mono fun x hx ↦ ?_⟩
  calc
    ‖u ⬝ᵥ f x‖ = ‖L (f x)‖ := rfl
    _ ≤ ‖L‖ * ‖f x‖ := L.le_opNorm (f x)
    _ ≤ ‖L‖ * (C * ‖g x‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg L)
    _ = (‖L‖ * C) * ‖g x‖ := by ring

section PerturbationTheorems

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Scalar isotropic perturbation `E = I_d` satisfies the slow-mode alignment conditions when
`ℓ · r = 1`. -/
theorem slowModePerturbation_of_one {r l : ι₁ → ℝ} (hlr : l ⬝ᵥ r = 1) :
    l ⬝ᵥ ((1 : Matrix ι₁ ι₁ ℝ) *ᵥ r) = 1 ∧
      slowModeComplementProj r l *ᵥ ((1 : Matrix ι₁ ι₁ ℝ) *ᵥ r) = 0 ∧
      ∀ w : ι₁ → ℝ, l ⬝ᵥ ((1 : Matrix ι₁ ι₁ ℝ) *ᵥ (slowModeComplementProj r l *ᵥ w)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hlr
  · simpa using slowModeComplementProj_mulVec_right_of_dotProduct_eq_one hlr
  · intro w
    simpa using dotProduct_left_slowModeComplementProj_mulVec_of_dotProduct_eq_one hlr w

/-- Rank-one slow-aligned perturbation `E = r ℓᵀ` satisfies the slow-mode alignment conditions
when `ℓ · r = 1`. -/
theorem slowModePerturbation_of_vecMulVec {r l : ι₁ → ℝ} (hlr : l ⬝ᵥ r = 1) :
    l ⬝ᵥ (Matrix.vecMulVec r l *ᵥ r) = 1 ∧
      slowModeComplementProj r l *ᵥ (Matrix.vecMulVec r l *ᵥ r) = 0 ∧
      ∀ w : ι₁ → ℝ, l ⬝ᵥ (Matrix.vecMulVec r l *ᵥ (slowModeComplementProj r l *ᵥ w)) = 0 := by
  have hmul : ∀ u : ι₁ → ℝ, Matrix.vecMulVec r l *ᵥ u = (l ⬝ᵥ u) • r := by
    intro u
    ext i
    simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul, hlr, one_smul, hlr]
  · rw [hmul, hlr, one_smul]
    exact slowModeComplementProj_mulVec_right_of_dotProduct_eq_one hlr
  · intro w
    rw [hmul, dotProduct_left_slowModeComplementProj_mulVec_of_dotProduct_eq_one hlr, zero_smul,
      dotProduct_zero]

/-- **Slow-mode multiplier perturbation expansion (`eq:slow-multiplier`)**: for a simple slow mode
with stationary unit multiplier `1`, right/left null-vectors `r, ℓ` (`ℓᵀ r = 1`), slope factor
`γ = ℓᵀ (I + 𝒩_1) r ≠ 0`, oblique complement projection `Q = I - r ℓᵀ`, and reduced inverse `G`,
a smooth eigenvalue branch `ρ(δ)` under slow-aligned drift perturbation `A₀ + δ E` satisfies
`ρ(δ) = 1 + δ / γ + (ℓᵀ (𝒩_2 + H G Q H) r / γ³) δ² + O(δ³)`. -/
theorem slowModeMultiplier_asymptotic_expansion
    {A₀ E : Matrix ι₁ ι₁ ℝ} {B₀ : Matrix ι₁ ι₂ ℝ} {C₀ : Matrix ι₂ ι₁ ℝ} {D₀ : Matrix ι₂ ι₂ ℝ}
    {r l : ι₁ → ℝ} {G : Matrix ι₁ ι₁ ℝ} {ρ : ℝ → ℝ} {v : ℝ → ι₁ → ℝ}
    (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀))
    (hr₀ : (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) *ᵥ r = 0)
    (hl₀ : l ᵥ* (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = 0)
    (hlr : l ⬝ᵥ r = 1)
    (hγ : slowModeGamma B₀ C₀ D₀ r l ≠ 0)
    (hGM : G * (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = slowModeComplementProj r l)
    (hlEr : l ⬝ᵥ (E *ᵥ r) = 1)
    (hQEr : slowModeComplementProj r l *ᵥ (E *ᵥ r) = 0)
    (hlEQ : ∀ w : ι₁ → ℝ, l ⬝ᵥ (E *ᵥ (slowModeComplementProj r l *ᵥ w)) = 0)
    (hbranch : ∀ᶠ δ in 𝓝 (0 : ℝ),
      schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ρ δ) *ᵥ v δ = 0)
    (hnorm : ∀ᶠ δ in 𝓝 (0 : ℝ), l ⬝ᵥ v δ = 1)
    (hρ_exp : ∃ ρ₁ ρ₂ : ℝ,
      (fun δ : ℝ ↦ ρ δ - (1 + ρ₁ * δ + ρ₂ * δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3))
    (hv_exp : ∃ v₁ : ι₁ → ℝ,
      (fun δ : ℝ ↦ v δ - (r + δ • v₁)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 2)) :
    (fun δ : ℝ ↦ ρ δ - (1 + δ / slowModeGamma B₀ C₀ D₀ r l +
      ((l ⬝ᵥ ((resolventMoment B₀ C₀ D₀ 2 +
        slowModeResolventOperator B₀ C₀ D₀ * G * slowModeComplementProj r l *
          slowModeResolventOperator B₀ C₀ D₀) *ᵥ r)) /
        slowModeGamma B₀ C₀ D₀ r l ^ 3) * δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  rcases hρ_exp with ⟨ρ₁, ρ₂, hRρ⟩
  rcases hv_exp with ⟨v₁, hRv⟩
  set M₀ : Matrix ι₁ ι₁ ℝ := 1 - A₀ - resolventMoment B₀ C₀ D₀ 0
  set H : Matrix ι₁ ι₁ ℝ := slowModeResolventOperator B₀ C₀ D₀
  set Q : Matrix ι₁ ι₁ ℝ := slowModeComplementProj r l
  set 𝒩₂ : Matrix ι₁ ι₁ ℝ := resolventMoment B₀ C₀ D₀ 2
  set γ : ℝ := slowModeGamma B₀ C₀ D₀ r l
  set Rρ : ℝ → ℝ := fun δ ↦ ρ δ - (1 + ρ₁ * δ + ρ₂ * δ ^ 2)
  set Rv : ℝ → ι₁ → ℝ := fun δ ↦ v δ - (r + δ • v₁)
  set Δρ : ℝ → ℝ := fun δ ↦ ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ
  have hρ_eq : ∀ δ, ρ δ = 1 + Δρ δ := fun δ ↦ by
    dsimp [Δρ, Rρ]; ring
  have hv_eq : ∀ δ, v δ = r + δ • v₁ + Rv δ := fun δ ↦ by
    dsimp [Rv]; abel
  have hΔρ_O1 : Δρ =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
    have h1 : (fun δ : ℝ ↦ ρ₁ * δ) =O[𝓝 0] (fun δ : ℝ ↦ δ) :=
      (isBigO_refl (fun δ : ℝ ↦ δ) (𝓝 0)).const_mul_left ρ₁
    have h2 : (fun δ : ℝ ↦ ρ₂ * δ ^ 2) =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
      refine IsBigO.trans ((isBigO_refl (fun δ : ℝ ↦ δ ^ 2) (𝓝 0)).const_mul_left ρ₂) ?_
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, one_mul]
      exact mul_le_of_le_one_left (abs_nonneg δ) hδ.le
    have h3 : Rρ =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
      refine hRρ.trans ?_
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_three, ← mul_assoc, one_mul]
      exact mul_le_of_le_one_left (abs_nonneg δ) (by nlinarith [abs_nonneg δ])
    exact (h1.add h2).add h3
  have hΔρ_tendsto : Tendsto Δρ (𝓝 0) (𝓝 0) := by
    have h0 := hΔρ_O1.trans_tendsto tendsto_id
    simpa using h0
  let Y : ℝ → Matrix ι₂ ι₂ ℝ := fun δ ↦ (1 + Δρ δ) • (1 : Matrix ι₂ ι₂ ℝ) - D₀
  have hY_tendsto : Tendsto Y (𝓝 0) (𝓝 ((1 : Matrix ι₂ ι₂ ℝ) - D₀)) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (1 + Δρ δ) • (1 : Matrix ι₂ ι₂ ℝ)) (𝓝 0)
        (𝓝 ((1 + (0 : ℝ)) • (1 : Matrix ι₂ ι₂ ℝ))) :=
      (tendsto_const_nhds.add hΔρ_tendsto).smul tendsto_const_nhds
    simpa [Y] using h1.sub tendsto_const_nhds
  have hdet_tendsto : Tendsto (fun δ : ℝ ↦ (Y δ).det) (𝓝 0)
      (𝓝 ((1 : Matrix ι₂ ι₂ ℝ) - D₀).det) := by
    simp only [Matrix.det_apply]
    refine tendsto_finset_sum' (β := ℝ) Finset.univ fun σ _ ↦ ?_
    exact Tendsto.const_smul
      (tendsto_finset_prod' Finset.univ fun i _ ↦
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hY_tendsto (σ i)) i))
      (Equiv.Perm.sign σ)
  have hY_unit : ∀ᶠ δ in 𝓝 (0 : ℝ), IsUnit (Y δ) := by
    have hdet₀ : ((1 : Matrix ι₂ ι₂ ℝ) - D₀).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (1 - D₀)).mp hD₀).ne_zero
    filter_upwards [hdet_tendsto.eventually_ne hdet₀] with δ hδ
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hδ
  open scoped Matrix.Norms.Elementwise in
  have hY_inv_O1 : (fun δ : ℝ ↦ (Y δ)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hdet₀ : ((1 : Matrix ι₂ ι₂ ℝ) - D₀).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (1 - D₀)).mp hD₀).ne_zero
    have hadj_tendsto : Tendsto (fun δ : ℝ ↦ (Y δ).adjugate) (𝓝 0)
        (𝓝 ((1 : Matrix ι₂ ι₂ ℝ) - D₀).adjugate) := by
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      refine tendsto_finset_sum' (β := ℝ) Finset.univ fun σ _ ↦ ?_
      refine Tendsto.const_smul (tendsto_finset_prod' Finset.univ fun k _ ↦ ?_)
        (Equiv.Perm.sign σ)
      by_cases hk : σ k = j
      · simp [Matrix.updateRow_apply, hk]
      · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
        exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hY_tendsto (σ k)) k)
    have hinv_tendsto : Tendsto (fun δ : ℝ ↦ (Y δ)⁻¹) (𝓝 0)
        (𝓝 (((1 : Matrix ι₂ ι₂ ℝ) - D₀)⁻¹)) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv]
      exact (hdet_tendsto.inv₀ hdet₀).smul hadj_tendsto
    rw [isBigO_iff]
    refine ⟨‖((1 : Matrix ι₂ ι₂ ℝ) - D₀)⁻¹‖ + 1, ?_⟩
    filter_upwards [hinv_tendsto.eventually
      (Metric.ball_mem_nhds (((1 : Matrix ι₂ ι₂ ℝ) - D₀)⁻¹) zero_lt_one)] with δ hδ
    rw [dist_eq_norm] at hδ
    have hle : ‖(Y δ)⁻¹‖ ≤ ‖((1 : Matrix ι₂ ι₂ ℝ) - D₀)⁻¹‖ + 1 := by
      linarith [norm_sub_norm_le ((Y δ)⁻¹) (((1 : Matrix ι₂ ι₂ ℝ) - D₀)⁻¹)]
    simpa using hle
  have hΔρ_sq : (fun δ : ℝ ↦ Δρ δ ^ 2) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
    simpa [sq] using hΔρ_O1.mul hΔρ_O1
  have hΔρ_cu : (fun δ : ℝ ↦ Δρ δ ^ 3) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
    simpa [pow_succ] using hΔρ_sq.mul hΔρ_O1
  have h_id_O1 : (fun δ : ℝ ↦ δ) =O[𝓝 0] (fun δ : ℝ ↦ δ) :=
    isBigO_refl (fun δ : ℝ ↦ δ) (𝓝 0)
  have h_sq_O2 : (fun δ : ℝ ↦ δ ^ 2) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) :=
    isBigO_refl (fun δ : ℝ ↦ δ ^ 2) (𝓝 0)
  have isBigO_const_vec : ∀ (x : ι₁ → ℝ),
      (fun _ : ℝ ↦ x) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    intro x
    rw [isBigO_iff]
    exact ⟨‖x‖, Eventually.of_forall fun _ ↦ by simp⟩
  have isBigO_const_real : ∀ (x : ℝ),
      (fun _ : ℝ ↦ x) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    intro x
    rw [isBigO_iff]
    exact ⟨‖x‖, Eventually.of_forall fun _ ↦ by simp⟩
  have hv_O0 : v =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hr_O0 : (fun _ : ℝ ↦ r) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := isBigO_const_vec r
    have hδv1_O0 : (fun δ : ℝ ↦ δ • v₁) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have h1 : (fun δ : ℝ ↦ δ) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        tendsto_id.isBigO_one ℝ
      simpa using h1.smul (isBigO_const_vec v₁)
    have hRv_O0 : Rv =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine hRv.trans ?_
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_one, one_mul]
      exact pow_le_one₀ (abs_nonneg δ) hδ.le
    have hsum : (fun δ : ℝ ↦ r + δ • v₁ + Rv δ) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (hr_O0.add hδv1_O0).add hRv_O0
    exact hsum.congr' (Eventually.of_forall fun δ ↦ (hv_eq δ).symm) EventuallyEq.rfl
  let RemOp : ℝ → Matrix ι₁ ι₁ ℝ :=
    fun δ ↦ B₀ * (Y δ)⁻¹ * ((1 - D₀)⁻¹ ^ 3) * C₀
  open scoped Matrix.Norms.Elementwise in
  have hRemOp_mulVec_O0 : ∀ w : ℝ → ι₁ → ℝ, w =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) →
      (fun δ : ℝ ↦ RemOp δ *ᵥ w δ) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    intro w hw
    have hw1 : (fun δ : ℝ ↦ (((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      let L : (ι₁ → ℝ) →L[ℝ] (ι₂ → ℝ) :=
        (Matrix.mulVecLin (((1 - D₀)⁻¹ ^ 3) * C₀)).toContinuousLinearMap
      rcases hw.bound with ⟨C, hC⟩
      rw [isBigO_iff]
      refine ⟨‖L‖ * C, hC.mono fun δ hδ ↦ ?_⟩
      calc
        ‖(((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ‖ = ‖L (w δ)‖ := rfl
        _ ≤ ‖L‖ * ‖w δ‖ := L.le_opNorm (w δ)
        _ ≤ ‖L‖ * (C * ‖(1 : ℝ)‖) := mul_le_mul_of_nonneg_left hδ (norm_nonneg L)
        _ = (‖L‖ * C) * ‖(1 : ℝ)‖ := by ring
    have hw2 : (fun δ : ℝ ↦ (Y δ)⁻¹ *ᵥ ((((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ)) =O[𝓝 0]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      rcases hY_inv_O1.bound with ⟨C₁, hC₁⟩
      rcases hw1.bound with ⟨C₂, hC₂⟩
      have hC₁_nonneg : 0 ≤ C₁ := by
        rcases (hC₁.and (Eventually.of_forall fun δ ↦
          norm_nonneg ((Y δ)⁻¹))).exists with ⟨δ, h1, h0⟩
        simp only [Real.norm_eq_abs, abs_one, mul_one] at h1
        exact h0.trans h1
      have hC₂_nonneg : 0 ≤ C₂ := by
        rcases (hC₂.and (Eventually.of_forall fun δ ↦
          norm_nonneg ((((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ))).exists with ⟨δ, h2, h0⟩
        simp only [Real.norm_eq_abs, abs_one, mul_one] at h2
        exact h0.trans h2
      rw [isBigO_iff]
      refine ⟨(Fintype.card ι₂ : ℝ) * C₁ * C₂, ?_⟩
      filter_upwards [hC₁, hC₂] with δ h1 h2
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Matrix.mulVec, dotProduct]
      calc
        ‖∑ j, (Y δ)⁻¹ i j * ((((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ) j‖
            ≤ ∑ j, ‖(Y δ)⁻¹ i j * ((((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ) j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : ι₂, (C₁ * ‖(1 : ℝ)‖) * (C₂ * ‖(1 : ℝ)‖) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul]
              have hij : ‖(Y δ)⁻¹ i j‖ ≤ C₁ * ‖(1 : ℝ)‖ :=
                (Matrix.norm_apply_le_norm (Y δ)⁻¹).trans h1
              have hj : ‖((((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ) j‖ ≤ C₂ * ‖(1 : ℝ)‖ :=
                (norm_le_pi_norm _ j).trans h2
              exact mul_le_mul hij hj (norm_nonneg _) (by positivity)
        _ = ((Fintype.card ι₂ : ℝ) * C₁ * C₂) * ‖(1 : ℝ)‖ := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hw3 : (fun δ : ℝ ↦ B₀ *ᵥ ((Y δ)⁻¹ *ᵥ ((((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ))) =O[𝓝 0]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      let L : (ι₂ → ℝ) →L[ℝ] (ι₁ → ℝ) := (Matrix.mulVecLin B₀).toContinuousLinearMap
      rcases hw2.bound with ⟨C, hC⟩
      rw [isBigO_iff]
      refine ⟨‖L‖ * C, hC.mono fun δ hδ ↦ ?_⟩
      calc
        ‖B₀ *ᵥ ((Y δ)⁻¹ *ᵥ ((((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ))‖ =
            ‖L ((Y δ)⁻¹ *ᵥ ((((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ))‖ := rfl
        _ ≤ ‖L‖ * ‖(Y δ)⁻¹ *ᵥ ((((1 - D₀)⁻¹ ^ 3) * C₀) *ᵥ w δ)‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (C * ‖(1 : ℝ)‖) := mul_le_mul_of_nonneg_left hδ (norm_nonneg L)
        _ = (‖L‖ * C) * ‖(1 : ℝ)‖ := by ring
    refine hw3.congr' (Eventually.of_forall fun δ ↦ ?_) EventuallyEq.rfl
    dsimp [RemOp]
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hPhi_ev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ρ δ) =
        M₀ + (Δρ δ • H - δ • E) - (Δρ δ ^ 2) • 𝒩₂ + (Δρ δ ^ 3) • RemOp δ := by
    filter_upwards [hY_unit] with δ hYδ
    rw [hρ_eq δ, schurResolvent_one_add_exact (A₀ + δ • E) B₀ C₀ D₀ hD₀ hYδ]
    have hsub : 1 - (A₀ + δ • E) - resolventMoment B₀ C₀ D₀ 0 = M₀ - δ • E := by
      dsimp [M₀]; abel
    rw [hsub]
    dsimp [H, 𝒩₂, RemOp, Y]
    abel
  have h_order1_vec : M₀ *ᵥ v₁ + (ρ₁ • H - E) *ᵥ r = 0 := by
    apply eq_zero_of_smul_isBigO_pow_two
    have h_eq : ∀ᶠ δ in 𝓝 (0 : ℝ),
        δ • (M₀ *ᵥ v₁ + (ρ₁ • H - E) *ᵥ r) =
          -(M₀ *ᵥ Rv δ + (Δρ δ • H - δ • E) *ᵥ (δ • v₁ + Rv δ) +
            ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ r -
            ((Δρ δ ^ 2) • 𝒩₂) *ᵥ v δ + ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) := by
      filter_upwards [hbranch, hPhi_ev] with δ hb hΦ
      have h0 : (M₀ + (Δρ δ • H - δ • E) - (Δρ δ ^ 2) • 𝒩₂ + (Δρ δ ^ 3) • RemOp δ) *ᵥ
          (r + δ • v₁ + Rv δ) = 0 := by
        rw [← hΦ, ← hv_eq δ]; exact hb
      have hexp :
          (M₀ + (Δρ δ • H - δ • E) - (Δρ δ ^ 2) • 𝒩₂ + (Δρ δ ^ 3) • RemOp δ) *ᵥ
            (r + δ • v₁ + Rv δ) =
          δ • (M₀ *ᵥ v₁ + (ρ₁ • H - E) *ᵥ r) +
            (M₀ *ᵥ Rv δ + (Δρ δ • H - δ • E) *ᵥ (δ • v₁ + Rv δ) +
              ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ r -
              ((Δρ δ ^ 2) • 𝒩₂) *ᵥ v δ + ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) := by
        rw [hv_eq δ]
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.smul_mulVec, hr₀, zero_add]
        have hΔH : Δρ δ • (H *ᵥ r) =
            δ • (ρ₁ • (H *ᵥ r)) + (ρ₂ * δ ^ 2 + Rρ δ) • (H *ᵥ r) := by
          dsimp [Δρ]
          module
        rw [hΔH]
        module
      rw [hexp] at h0
      exact eq_neg_of_add_eq_zero_left h0
    refine IsBigO.congr' ?_ (EventuallyEq.symm h_eq) EventuallyEq.rfl
    refine IsBigO.neg_left ?_
    have t1 : (fun δ : ℝ ↦ M₀ *ᵥ Rv δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) :=
      isBigO_mulVec_const_left M₀ hRv
    have h_tail_vec : (fun δ : ℝ ↦ δ • v₁ + Rv δ) =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
      have hv1_O1 : (fun δ : ℝ ↦ δ • v₁) =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
        simpa [mul_one] using h_id_O1.smul (isBigO_const_vec v₁)
      have hRv_O1 : Rv =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
        refine hRv.trans ?_
        rw [isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, one_mul]
        exact mul_le_of_le_one_left (abs_nonneg δ) hδ.le
      exact hv1_O1.add hRv_O1
    have t2 : (fun δ : ℝ ↦ (Δρ δ • H - δ • E) *ᵥ (δ • v₁ + Rv δ)) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
      have h2a : (fun δ : ℝ ↦ Δρ δ • (H *ᵥ (δ • v₁ + Rv δ))) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
        simpa [sq] using hΔρ_O1.smul (isBigO_mulVec_const_left H h_tail_vec)
      have h2b : (fun δ : ℝ ↦ δ • (E *ᵥ (δ • v₁ + Rv δ))) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
        simpa [sq] using h_id_O1.smul (isBigO_mulVec_const_left E h_tail_vec)
      have heq : (fun δ : ℝ ↦ (Δρ δ • H - δ • E) *ᵥ (δ • v₁ + Rv δ)) =
          (fun δ : ℝ ↦ Δρ δ • (H *ᵥ (δ • v₁ + Rv δ)) - δ • (E *ᵥ (δ • v₁ + Rv δ))) := by
        ext δ; simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [heq]
      exact h2a.sub h2b
    have t3 : (fun δ : ℝ ↦ ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ r) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
      have hcoeff : (fun δ : ℝ ↦ ρ₂ * δ ^ 2 + Rρ δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
        refine ((h_sq_O2.const_mul_left ρ₂).add (hRρ.trans ?_))
        rw [isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ, one_mul]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg δ) 2) hδ.le
      simpa [Matrix.smul_mulVec] using hcoeff.smul (isBigO_const_vec (H *ᵥ r))
    have t4 : (fun δ : ℝ ↦ ((Δρ δ ^ 2) • 𝒩₂) *ᵥ v δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
      simpa [Matrix.smul_mulVec] using hΔρ_sq.smul (isBigO_mulVec_const_left 𝒩₂ hv_O0)
    have t5 : (fun δ : ℝ ↦ ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
      have hΔ3_O2 : (fun δ : ℝ ↦ Δρ δ ^ 3) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
        refine hΔρ_cu.trans ?_
        rw [isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ, one_mul]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg δ) 2) hδ.le
      simpa [Matrix.smul_mulVec] using hΔ3_O2.smul (hRemOp_mulVec_O0 v hv_O0)
    exact (((t1.add t2).add t3).sub t4).add t5
  have hρ₁ : ρ₁ = 1 / γ := by
    have hdot := congrArg (fun u ↦ l ⬝ᵥ u) h_order1_vec
    simp only [dotProduct_add, dotProduct_zero, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.smul_mulVec, dotProduct_smul] at hdot
    have hlM : l ⬝ᵥ (M₀ *ᵥ v₁) = 0 := by
      rw [Matrix.dotProduct_mulVec, hl₀, zero_dotProduct]
    rw [hlM, hlEr, zero_add, smul_eq_mul] at hdot
    have hγ_eq : l ⬝ᵥ (H *ᵥ r) = γ := rfl
    rw [hγ_eq] at hdot
    exact eq_div_of_mul_eq hγ (sub_eq_zero.mp hdot)
  have hlv₁ : l ⬝ᵥ v₁ = 0 := by
    apply eq_zero_of_smul_isBigO_pow_two
    have h_eq : ∀ᶠ δ in 𝓝 (0 : ℝ), δ • (l ⬝ᵥ v₁) = -(l ⬝ᵥ Rv δ) := by
      filter_upwards [hnorm] with δ hn
      have h1 : l ⬝ᵥ (r + δ • v₁ + Rv δ) = 1 := by rw [← hv_eq δ]; exact hn
      simp only [dotProduct_add, dotProduct_smul, hlr, smul_eq_mul] at h1
      rw [smul_eq_mul]
      linarith
    refine IsBigO.congr' ?_ (EventuallyEq.symm h_eq) EventuallyEq.rfl
    exact (isBigO_dotProduct_const_left l hRv).neg_left
  have hv₁_eq : v₁ = -(1 / γ) • (G *ᵥ (Q *ᵥ (H *ᵥ r))) := by
    have hQv₁ : Q *ᵥ v₁ = v₁ := by
      rw [slowModeComplementProj_mulVec, hlv₁, zero_smul, sub_zero]
    have hEr_eq : E *ᵥ r = r := by
      have hQ0 := hQEr
      rw [slowModeComplementProj_mulVec, hlEr, one_smul, sub_eq_zero] at hQ0
      exact hQ0
    have hHr_eq : H *ᵥ r = γ • r + Q *ᵥ (H *ᵥ r) := by
      rw [slowModeComplementProj_mulVec]
      have hγ_eq : l ⬝ᵥ (H *ᵥ r) = γ := rfl
      rw [hγ_eq]
      abel
    have hQQ : Q * Q = Q := slowModeComplementProj_mul_self_of_dotProduct_eq_one hlr
    have hQHr : Q *ᵥ (H *ᵥ r) = Q *ᵥ (γ • r + Q *ᵥ (H *ᵥ r)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul,
        slowModeComplementProj_mulVec_right_of_dotProduct_eq_one hlr, smul_zero, zero_add]
      have hidem : Q *ᵥ (Q *ᵥ (H *ᵥ r)) = Q *ᵥ (H *ᵥ r) := by
        rw [Matrix.mulVec_mulVec, hQQ]
      exact hidem.symm
    have hM₀v₁ : M₀ *ᵥ v₁ = -(1 / γ) • (Q *ᵥ (H *ᵥ r)) := by
      have h1 : M₀ *ᵥ v₁ = -((ρ₁ • H - E) *ᵥ r) := eq_neg_of_add_eq_zero_left h_order1_vec
      rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec, hρ₁, hEr_eq, hHr_eq, smul_add,
        smul_smul, one_div_mul_cancel hγ, one_smul, add_sub_cancel_left, ← hQHr, neg_smul]
    calc
      v₁ = Q *ᵥ v₁ := hQv₁.symm
      _ = (G * M₀) *ᵥ v₁ := by rw [hGM]
      _ = G *ᵥ (M₀ *ᵥ v₁) := by rw [Matrix.mulVec_mulVec]
      _ = G *ᵥ (-(1 / γ) • (Q *ᵥ (H *ᵥ r))) := by rw [hM₀v₁]
      _ = -(1 / γ) • (G *ᵥ (Q *ᵥ (H *ᵥ r))) := by rw [Matrix.mulVec_smul]
  have hρ₂ : ρ₂ = (l ⬝ᵥ ((𝒩₂ + H * G * Q * H) *ᵥ r)) / γ ^ 3 := by
    have h_coeff2_zero :
        ρ₁ * (l ⬝ᵥ (H *ᵥ v₁)) - l ⬝ᵥ (E *ᵥ v₁) + ρ₂ * γ - ρ₁ ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r)) = 0 := by
      apply eq_zero_of_mul_isBigO_pow_three
      have h_eq : ∀ᶠ δ in 𝓝 (0 : ℝ),
          δ ^ 2 * (ρ₁ * (l ⬝ᵥ (H *ᵥ v₁)) - l ⬝ᵥ (E *ᵥ v₁) + ρ₂ * γ - ρ₁ ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r))) =
            -(l ⬝ᵥ ((Δρ δ • H - δ • E) *ᵥ Rv δ +
              (Rρ δ • H) *ᵥ r +
              ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ (δ • v₁) -
              ((Δρ δ ^ 2) • 𝒩₂) *ᵥ (δ • v₁ + Rv δ) -
              (((ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ)) • 𝒩₂) *ᵥ r +
              ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ)) := by
        filter_upwards [hbranch, hPhi_ev] with δ hb hΦ
        have hdot0 : l ⬝ᵥ (schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ρ δ) *ᵥ v δ) = 0 := by
          rw [hb, dotProduct_zero]
        rw [hΦ, hv_eq δ] at hdot0
        have hlM_any : ∀ w : ι₁ → ℝ, l ⬝ᵥ (M₀ *ᵥ w) = 0 := fun w ↦ by
          rw [Matrix.dotProduct_mulVec, hl₀, zero_dotProduct]
        have hl_order1 : ρ₁ * γ - l ⬝ᵥ (E *ᵥ r) = 0 := by
          have := congrArg (fun u ↦ l ⬝ᵥ u) h_order1_vec
          rw [dotProduct_add, hlM_any v₁, zero_add, dotProduct_zero, Matrix.sub_mulVec,
            dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at this
          exact this
        have hΔ_expand : Δρ δ • H - δ • E =
            δ • (ρ₁ • H - E) + (ρ₂ * δ ^ 2 + Rρ δ) • H := by
          dsimp [Δρ]
          module
        have hΔsq_expand : Δρ δ ^ 2 =
            (ρ₁ ^ 2) * δ ^ 2 + (ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ) := by
          dsimp [Δρ]; ring
        have h_all :
            l ⬝ᵥ ((M₀ + (Δρ δ • H - δ • E) - (Δρ δ ^ 2) • 𝒩₂ + (Δρ δ ^ 3) • RemOp δ) *ᵥ
              (r + δ • v₁ + Rv δ)) =
            δ ^ 2 * (ρ₁ * (l ⬝ᵥ (H *ᵥ v₁)) - l ⬝ᵥ (E *ᵥ v₁) + ρ₂ * γ -
              ρ₁ ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r))) +
            l ⬝ᵥ ((Δρ δ • H - δ • E) *ᵥ Rv δ +
              (Rρ δ • H) *ᵥ r +
              ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ (δ • v₁) -
              ((Δρ δ ^ 2) • 𝒩₂) *ᵥ (δ • v₁ + Rv δ) -
              (((ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ)) • 𝒩₂) *ᵥ r +
              ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) := by
          rw [hv_eq δ, hΔ_expand, hΔsq_expand]
          simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
            Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub,
            dotProduct_smul, hlM_any, smul_eq_mul]
          have hγ_eq : l ⬝ᵥ (H *ᵥ r) = γ := rfl
          rw [hγ_eq]
          linear_combination δ * hl_order1
        rw [h_all] at hdot0
        exact eq_neg_of_add_eq_zero_left hdot0
      refine IsBigO.congr' ?_ (EventuallyEq.symm h_eq) EventuallyEq.rfl
      refine IsBigO.neg_left (isBigO_dotProduct_const_left l ?_)
      have s1 : (fun δ : ℝ ↦ (Δρ δ • H - δ • E) *ᵥ Rv δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
        have s1a : (fun δ : ℝ ↦ Δρ δ • (H *ᵥ Rv δ)) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
          simpa [pow_succ'] using hΔρ_O1.smul (isBigO_mulVec_const_left H hRv)
        have s1b : (fun δ : ℝ ↦ δ • (E *ᵥ Rv δ)) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
          simpa [pow_succ'] using h_id_O1.smul (isBigO_mulVec_const_left E hRv)
        have heq : (fun δ : ℝ ↦ (Δρ δ • H - δ • E) *ᵥ Rv δ) =
            (fun δ : ℝ ↦ Δρ δ • (H *ᵥ Rv δ) - δ • (E *ᵥ Rv δ)) := by
          ext δ; simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
        rw [heq]
        exact s1a.sub s1b
      have s2a : (fun δ : ℝ ↦ (Rρ δ • H) *ᵥ r) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
        simpa [Matrix.smul_mulVec] using hRρ.smul (isBigO_const_vec (H *ᵥ r))
      have hR_O2 : (fun δ : ℝ ↦ ρ₂ * δ ^ 2 + Rρ δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
        refine (h_sq_O2.const_mul_left ρ₂).add (hRρ.trans ?_)
        rw [isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ, one_mul]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg δ) 2) hδ.le
      have hδv1_O1 : (fun δ : ℝ ↦ δ • v₁) =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
        simpa [mul_one] using h_id_O1.smul (isBigO_const_vec v₁)
      have s2b : (fun δ : ℝ ↦ ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ (δ • v₁)) =O[𝓝 0]
          (fun δ : ℝ ↦ δ ^ 3) := by
        simpa [Matrix.smul_mulVec, pow_succ] using
          hR_O2.smul (isBigO_mulVec_const_left H hδv1_O1)
      have h_tail_vec : (fun δ : ℝ ↦ δ • v₁ + Rv δ) =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
        have hRv_O1 : Rv =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
          refine hRv.trans ?_
          rw [isBigO_iff]
          refine ⟨1, ?_⟩
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, one_mul]
          exact mul_le_of_le_one_left (abs_nonneg δ) hδ.le
        exact hδv1_O1.add hRv_O1
      have s3 : (fun δ : ℝ ↦ ((Δρ δ ^ 2) • 𝒩₂) *ᵥ (δ • v₁ + Rv δ)) =O[𝓝 0]
          (fun δ : ℝ ↦ δ ^ 3) := by
        simpa [Matrix.smul_mulVec, pow_succ] using
          hΔρ_sq.smul (isBigO_mulVec_const_left 𝒩₂ h_tail_vec)
      have s4 : (fun δ : ℝ ↦
          (((ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ)) • 𝒩₂) *ᵥ r) =O[𝓝 0]
          (fun δ : ℝ ↦ δ ^ 3) := by
        have h_lin_fac : (fun δ : ℝ ↦ 2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ) =O[𝓝 0]
            (fun δ : ℝ ↦ δ) := by
          have h1 : (fun δ : ℝ ↦ 2 * ρ₁ * δ) =O[𝓝 0] (fun δ : ℝ ↦ δ) :=
            h_id_O1.const_mul_left (2 * ρ₁)
          have h2 : (fun δ : ℝ ↦ ρ₂ * δ ^ 2) =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
            refine (h_sq_O2.const_mul_left ρ₂).trans ?_
            rw [isBigO_iff]
            refine ⟨1, ?_⟩
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, one_mul]
            exact mul_le_of_le_one_left (abs_nonneg δ) hδ.le
          have h3 : Rρ =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
            refine hRρ.trans ?_
            rw [isBigO_iff]
            refine ⟨1, ?_⟩
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_three, ← mul_assoc, one_mul]
            exact mul_le_of_le_one_left (abs_nonneg δ) (by nlinarith [abs_nonneg δ])
          exact (h1.add h2).add h3
        have hprod : (fun δ : ℝ ↦ (ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ)) =O[𝓝 0]
            (fun δ : ℝ ↦ δ ^ 3) := by
          simpa [pow_succ] using hR_O2.mul h_lin_fac
        simpa [Matrix.smul_mulVec] using
          hprod.smul (isBigO_const_vec (𝒩₂ *ᵥ r))
      have s5 : (fun δ : ℝ ↦ ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
        simpa [Matrix.smul_mulVec] using hΔρ_cu.smul (hRemOp_mulVec_O0 v hv_O0)
      exact (((((s1.add s2a).add s2b).sub s3).sub s4).add s5)
    have hEv1 : l ⬝ᵥ (E *ᵥ v₁) = 0 := by
      have hQv₁ : Q *ᵥ v₁ = v₁ := by
        rw [slowModeComplementProj_mulVec, hlv₁, zero_smul, sub_zero]
      rw [← hQv₁]
      exact hlEQ v₁
    have hHv1 : l ⬝ᵥ (H *ᵥ v₁) = -(1 / γ) * (l ⬝ᵥ ((H * G * Q * H) *ᵥ r)) := by
      rw [hv₁_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hEv1, sub_zero, hHv1, hρ₁] at h_coeff2_zero
    have hγ3 : γ ^ 3 ≠ 0 := pow_ne_zero 3 hγ
    apply eq_div_of_mul_eq hγ3
    have h_cleared :
        γ ^ 2 * ((1 / γ) * (-(1 / γ) * (l ⬝ᵥ ((H * G * Q * H) *ᵥ r))) +
          ρ₂ * γ - (1 / γ) ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r))) = 0 := by
      rw [h_coeff2_zero, mul_zero]
    have h_alg :
        γ ^ 2 * ((1 / γ) * (-(1 / γ) * (l ⬝ᵥ ((H * G * Q * H) *ᵥ r))) +
          ρ₂ * γ - (1 / γ) ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r))) =
        ρ₂ * γ ^ 3 - l ⬝ᵥ ((𝒩₂ + H * G * Q * H) *ᵥ r) := by
      rw [Matrix.add_mulVec, dotProduct_add]
      field_simp [hγ]
      ring
    rw [h_alg] at h_cleared
    exact sub_eq_zero.mp h_cleared
  have h_target_eq :
      (fun δ : ℝ ↦ ρ δ - (1 + δ / γ +
        ((l ⬝ᵥ ((𝒩₂ + H * G * Q * H) *ᵥ r)) / γ ^ 3) * δ ^ 2)) =
      (fun δ : ℝ ↦ ρ δ - (1 + ρ₁ * δ + ρ₂ * δ ^ 2)) := by
    ext δ
    rw [hρ₁, hρ₂]
    ring
  rw [h_target_eq]
  exact hRρ

end PerturbationTheorems

end SlowModePerturbation

section ConcreteAMOCWitness

/-- Two-dimensional resolved block `A_0` (slow AMOC mode + fast thermal mode) in a concrete
non-degenerate 2+1 mode state-space system. -/
noncomputable def amocBenchmarkA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 / 3, -1 / 3], ![-1 / 2, 0]]

/-- Resolved-to-hidden coupling `B_0` in the concrete 2+1 mode AMOC benchmark system. -/
noncomputable def amocBenchmarkB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1 / 6], ![1 / 4]]

/-- Hidden-to-resolved coupling `C_0` in the concrete 2+1 mode AMOC benchmark system. -/
def amocBenchmarkC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, 1]]

/-- Schur-stable hidden memory block `D_0 = [[1/2]]` in the concrete 2+1 mode AMOC benchmark
system. -/
noncomputable def amocBenchmarkD : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![1 / 2]]

/-- The hidden memory block `D_0 = [[1/2]]` of the 2+1 mode AMOC benchmark is Schur stable. -/
theorem amocBenchmarkD_isSchurStable : amocBenchmarkD.IsSchurStable := by
  have hD : amocBenchmarkD = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [amocBenchmarkD]
  rw [hD]
  exact Matrix.isSchurStable_smul_one (by norm_num)

/-- Even though the hidden block `D_0` is Schur stable, the complete 3×3 block Jacobian
`J = [[A_0, B_0], [C_0, D_0]]` has a stationary unit multiplier `1 ∈ spec_ℝ(J)`, showing that
hidden-pole stability does not guarantee contractivity of the complete learned map. -/
theorem one_mem_spectrum_amocBenchmarkJacobian :
    (1 : ℝ) ∈ spectrum ℝ
      (blockJacobian amocBenchmarkA amocBenchmarkB amocBenchmarkC amocBenchmarkD) := by
  rw [stationary_unit_multiplier_iff_of_isSchurStable
    amocBenchmarkA amocBenchmarkB amocBenchmarkC amocBenchmarkD_isSchurStable]
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - amocBenchmarkD)⁻¹ =
      Matrix.of ![![(2 : ℝ)]] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i; fin_cases j
    simp [amocBenchmarkD, Matrix.mul_apply]
    norm_num
  rw [resolventMoment_zero, hinv]
  have hmat :
      (1 : Matrix (Fin 2) (Fin 2) ℝ) - amocBenchmarkA -
        amocBenchmarkB * Matrix.of ![![(2 : ℝ)]] * amocBenchmarkC =
        Matrix.of ![![0, 0], ![0, 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [amocBenchmarkA, amocBenchmarkB, amocBenchmarkC] <;>
      norm_num
  rw [hmat, Matrix.det_fin_two]
  norm_num

end ConcreteAMOCWitness

end Papers.arxiv_2607_28468
