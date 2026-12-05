/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Airat Bikchentaev, Trung Hoa Dinh, Anh Vu
   Le, Mohammad Sal Moslehian, "Spectral geometric mean and trace characterizations",
   arXiv:2605.18888 (v1), https://arxiv.org/abs/2605.18888. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_18888/README.md.
-/
module

public import Papers.arxiv_2605_18888.Preliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The Spectral Geometric Mean and Characterizations of the Trace

This module formalizes Section 3.2 ("The spectral geometric mean and characterization of trace",
lines 303–760 of `Dinh-Le-Moslehian-Bikchentaev_POS-revision1-final__1_.tex`) of Bikchentaev,
Dinh, Le, and Moslehian, *Spectral geometric mean and trace characterizations*
(`arXiv:2605.18888v1`):

1. `re_trace_spectralGeometricMean_le` (Eqs. 312–317): Cauchy–Schwarz trace bound
   $\mathrm{Tr}(A \natural B) \le \sqrt{\mathrm{Tr}(A)\,\mathrm{Tr}(B)}$ on
   positive definite matrices.
2. `eq_smul_trace_of_spectralGeometricMean_le_sqrt_mul` (Theorem 3.2): any
   positive linear functional $\varphi$ on $\mathbb{M}_n(\mathbb{C})$ satisfying
   $\varphi(A \natural B) \le \sqrt{\varphi(A)\,\varphi(B)}$ for all $A, B \in \mathbb{P}_n$ is a
   nonnegative scalar multiple of the trace.
3. `spectralGeometricMean_sq_le_iff` (Theorem 3.3): a positive linear
   functional $\varphi$ satisfies $\varphi((A \natural B)^2) \le \sqrt{\varphi(A^2)\,\varphi(B^2)}$
   for all $A, B \in \mathbb{P}_n$ if and only if $\varphi = c\,\mathrm{Tr}$ with $c \ge 0$.
4. `section3_2_paper_matrices_satisfy_inequality`, `commute_spectralGeometricMean_le_midpoint`, and
   `exists_counterexample_spectralGeometricMean_gt_midpoint` (Section 3.2 counterexample remarks,
   lines 578–586): formal verification that the commuting diagonal example proposed in the text
   satisfies $\varphi(A \natural B) \le \varphi((A + B)/2)$, together with an explicit
   non-commuting $2 \times 2$ witness where $\varphi(A \natural B) > \varphi((A + B)/2)$.
5. `eq_smul_trace_of_spectralGeometricMean_le_midpoint` (Theorem 3.4): any
   positive linear functional $\varphi$ satisfying $\varphi(A \natural B) \le \varphi((A + B)/2)$
   for all $A, B \in \mathbb{P}_n$ is a nonnegative scalar multiple of the trace.

## Formalization Notes

See `README.md#formalization-notes` for the Section 3.2 counterexample matrix choice
(lines 578–586 of `arXiv:2605.18888v1`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2605_18888

/-! ### Hilbert–Schmidt Trace Inequalities -/

section TraceInequalities

private lemma frobenius_norm_sq_eq_re_trace {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : ‖M‖ ^ 2 = (Mᴴ * M).trace.re := by
  have h1 : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact congrArg Complex.re h1

private lemma re_trace_mul_le_sqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.re ≤ Real.sqrt ((A ^ 2).trace.re * (B ^ 2).trace.re) := by
  have hnorm_sq (M : Matrix n n ℂ) (hM : M.IsHermitian) : ‖M‖ ^ 2 = (M ^ 2).trace.re := by
    rw [frobenius_norm_sq_eq_re_trace, hM.eq, sq]
  have hcs : (A * B).trace.re ≤ ‖A‖ * ‖B‖ := by
    calc (A * B).trace.re ≤ ‖(A * B).trace‖ := Complex.re_le_norm _
      _ = ‖⟪A, B⟫_ℂ‖ := by rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA.eq]
      _ ≤ ‖A‖ * ‖B‖ := norm_inner_le_norm A B
  rw [← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_sq (norm_nonneg B),
    hnorm_sq A hA, hnorm_sq B hB, ← Real.sqrt_mul (by rw [← hnorm_sq A hA]; positivity)] at hcs
  exact hcs

/-- Eqs. 312–317: For positive definite matrices `A, B : Matrix n n ℂ`,
`(spectralGeometricMean A B).trace.re ≤ Real.sqrt (A.trace.re * B.trace.re)` (with nonnegative
real traces `0 ≤ (spectralGeometricMean A B).trace.re`, `0 ≤ A.trace.re`, `0 ≤ B.trace.re`). -/
theorem re_trace_spectralGeometricMean_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ (spectralGeometricMean A B).trace.re ∧
    0 ≤ A.trace.re ∧
    0 ≤ B.trace.re ∧
    (spectralGeometricMean A B).trace.re ≤ Real.sqrt (A.trace.re * B.trace.re) := by
  refine ⟨(Complex.nonneg_iff.mp
      (PosDef.spectralGeometricMean_posDef hA hB).posSemidef.trace_nonneg).1,
    (Complex.nonneg_iff.mp hA.posSemidef.trace_nonneg).1,
    (Complex.nonneg_iff.mp hB.posSemidef.trace_nonneg).1, ?_⟩
  set X := TauCeti.geometricMean (Ring.inverse A) B
  set R := CFC.sqrt A
  have hX : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _)
  have hXAX : X * A * X = B :=
    TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
      hA.isStrictlyPositive hB.posSemidef.nonneg
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hYY : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have htr_eq : (spectralGeometricMean A B).trace = (R * (R * X)).trace := by
    calc (spectralGeometricMean A B).trace
        = (CFC.sqrt X * A * CFC.sqrt X).trace := by
            rw [spectralGeometricMean_eq_of_mul_mul_eq hA hX hXAX]
      _ = (CFC.sqrt X * (CFC.sqrt X * A)).trace :=
            Matrix.trace_mul_comm (CFC.sqrt X * A) (CFC.sqrt X)
      _ = ((CFC.sqrt X * CFC.sqrt X) * A).trace := by rw [← Matrix.mul_assoc]
      _ = (X * (R * R)).trace := by rw [hYY, ← hRR]
      _ = ((R * R) * X).trace := Matrix.trace_mul_comm X (R * R)
      _ = (R * (R * X)).trace := by rw [Matrix.mul_assoc]
  have hR_norm : ‖R‖ ^ 2 = A.trace.re := by
    rw [frobenius_norm_sq_eq_re_trace, hR.isHermitian.eq, hRR]
  have hRX_norm : ‖R * X‖ ^ 2 = B.trace.re := by
    rw [frobenius_norm_sq_eq_re_trace, Matrix.conjTranspose_mul,
      hR.isHermitian.eq, hX.isHermitian.eq]
    have h2 : ((X * R) * (R * X)).trace = B.trace := by
      calc ((X * R) * (R * X)).trace = (X * (R * R) * X).trace := by simp only [Matrix.mul_assoc]
        _ = B.trace := by rw [hRR, hXAX]
    rw [h2]
  calc (spectralGeometricMean A B).trace.re
      = (R * (R * X)).trace.re := by rw [htr_eq]
    _ = (⟪R, R * X⟫_ℂ).re := by
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hR.isHermitian.eq]
    _ ≤ ‖⟪R, R * X⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖R‖ * ‖R * X‖ := norm_inner_le_norm R (R * X)
    _ = Real.sqrt (A.trace.re * B.trace.re) := by
        rw [← Real.sqrt_sq (norm_nonneg R), ← Real.sqrt_sq (norm_nonneg (R * X)),
          hR_norm, hRX_norm, ← Real.sqrt_mul (by rw [← hR_norm]; positivity)]

end TraceInequalities

/-! ### Rank-One Perturbation and Unitary Diagonalization Helpers -/

section Helpers

private lemma cfc_sqrt_smul_one_add_ketBra {n : Type*} [Fintype n] [DecidableEq n]
    {v : n → ℂ} (hv : star v ⬝ᵥ v = 1) {ε : ℝ} (hε : 0 < ε) :
    CFC.sqrt ((ε : ℂ) • (1 : Matrix n n ℂ) + ketBra v) =
      (Real.sqrt ε : ℂ) • (1 : Matrix n n ℂ) +
        ((Real.sqrt (ε + 1) - Real.sqrt ε : ℝ) : ℂ) • ketBra v := by
  set α : ℝ := Real.sqrt ε
  set β : ℝ := Real.sqrt (ε + 1) - Real.sqrt ε
  have hα : (0 : ℂ) ≤ (α : ℂ) := by exact_mod_cast Real.sqrt_nonneg ε
  have hβ : (0 : ℂ) ≤ (β : ℂ) := by exact_mod_cast sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.PosSemidef.one.smul hα).add ((posSemidef_ketBra v).smul hβ)))
  have hmul : ((α : ℂ) • (1 : Matrix n n ℂ) + (β : ℂ) • ketBra v) *
      ((α : ℂ) • (1 : Matrix n n ℂ) + (β : ℂ) • ketBra v) =
      ((α * α : ℝ) : ℂ) • (1 : Matrix n n ℂ) + ((2 * α * β + β * β : ℝ) : ℂ) • ketBra v := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, ketBra_mul_self_of_dotProduct_eq_one hv]; module
  have hβsq : 2 * α * β + β * β = 1 := by
    have h1 : (α + β) * (α + β) = ε + 1 := by
      have : α + β = Real.sqrt (ε + 1) := by simp [α, β]
      rw [this]; exact Real.mul_self_sqrt (by linarith)
    nlinarith [Real.mul_self_sqrt hε.le]
  rw [hmul, Real.mul_self_sqrt hε.le, hβsq, Complex.ofReal_one, one_smul]

private lemma ketBra_mul_ketBra_mul_ketBra {n : Type*} [Fintype n] (u v : n → ℂ) :
    ketBra v * ketBra u * ketBra v = (Complex.normSq (star u ⬝ᵥ v) : ℂ) • ketBra v := by
  rw [ketBra_mul_ketBra, Matrix.smul_mul]
  have hvec : Matrix.vecMulVec v (star u) * ketBra v = (star u ⬝ᵥ v) • ketBra v := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, ketBra_apply, Matrix.smul_apply,
      dotProduct, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hvec, smul_smul]; congr 1
  have hconj : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by simp [dotProduct, mul_comm]
  rw [hconj, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]

private lemma rankOne_perturbation_limits {n : Type*} [Fintype n] [DecidableEq n]
    (S' : Matrix n n ℂ) {u v : n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    let Aε := fun ε : ℝ ↦ (ε : ℂ) • (1 : Matrix n n ℂ) + ketBra u
    let Xε := fun ε : ℝ ↦ (ε : ℂ) • (1 : Matrix n n ℂ) + ketBra v
    let Bε := fun ε : ℝ ↦ Xε ε * Aε ε * Xε ε
    (∀ ε : ℝ, 0 < ε → (Aε ε).PosDef ∧ (Bε ε).PosDef ∧
      spectralGeometricMean (Aε ε) (Bε ε) = CFC.sqrt (Xε ε) * Aε ε * CFC.sqrt (Xε ε)) ∧
    Tendsto (fun ε : ℝ ↦ (S' * (CFC.sqrt (Xε ε) * Aε ε * CFC.sqrt (Xε ε))).trace.re)
      (𝓝[>] 0) (𝓝 (Complex.normSq (star u ⬝ᵥ v) * (star v ⬝ᵥ (S' *ᵥ v)).re)) ∧
    Tendsto (fun ε : ℝ ↦ (S' * Aε ε).trace.re) (𝓝[>] 0) (𝓝 ((star u ⬝ᵥ (S' *ᵥ u)).re)) ∧
    Tendsto (fun ε : ℝ ↦ (S' * Bε ε).trace.re)
      (𝓝[>] 0) (𝓝 (Complex.normSq (star u ⬝ᵥ v) * (star v ⬝ᵥ (S' *ᵥ v)).re)) := by
  intro Aε Xε Bε
  have hpos1 (w : n → ℂ) {ε : ℝ} (hε : 0 < ε) :
      ((ε : ℂ) • (1 : Matrix n n ℂ) + ketBra w).PosDef :=
    (Matrix.PosDef.one.smul hε).add_posSemidef (posSemidef_ketBra w)
  have hBpos : ∀ ε : ℝ, 0 < ε → (Bε ε).PosDef := fun ε hε ↦ by
    have hX := hpos1 v hε
    have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff hX.isUnit).mpr (hpos1 u hε)
    rwa [Matrix.star_eq_conjTranspose, hX.isHermitian.eq] at hconj
  have hofReal : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hA_t : Tendsto Aε (𝓝[>] 0) (𝓝 (ketBra u)) := by
    simpa [Aε] using (hofReal.smul tendsto_const_nhds).add (tendsto_const_nhds (x := ketBra u))
  have hX_t : Tendsto Xε (𝓝[>] 0) (𝓝 (ketBra v)) := by
    simpa [Xε] using (hofReal.smul tendsto_const_nhds).add (tendsto_const_nhds (x := ketBra v))
  have hsqrt_t : Tendsto (fun ε : ℝ ↦ CFC.sqrt (Xε ε)) (𝓝[>] 0) (𝓝 (ketBra v)) := by
    rw [tendsto_congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε; exact cfc_sqrt_smul_one_add_ketBra hv hε)]
    have hc1 : Continuous (fun ε : ℝ ↦ (Real.sqrt ε : ℂ)) := by fun_prop
    have hc2 : Continuous (fun ε : ℝ ↦ ((Real.sqrt (ε + 1) - Real.sqrt ε : ℝ) : ℂ)) := by fun_prop
    have h1 : Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc1.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ ((Real.sqrt (ε + 1) - Real.sqrt ε : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (hc2.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (h1.smul (tendsto_const_nhds (x := (1 : Matrix n n ℂ)))).add
      (h2.smul (tendsto_const_nhds (x := ketBra v)))
  have hcont : Continuous (fun M : Matrix n n ℂ ↦ (S' * M).trace.re) := by fun_prop
  have hlim_val : (S' * (ketBra v * ketBra u * ketBra v)).trace.re =
      Complex.normSq (star u ⬝ᵥ v) * (star v ⬝ᵥ (S' *ᵥ v)).re := by
    rw [ketBra_mul_ketBra_mul_ketBra, Matrix.mul_smul, Matrix.trace_smul, trace_mul_ketBra,
      smul_eq_mul, Complex.re_ofReal_mul]
  refine ⟨fun ε hε ↦ ⟨hpos1 u hε, hBpos ε hε,
      spectralGeometricMean_eq_of_mul_mul_eq (hpos1 u hε) (hpos1 v hε).posSemidef rfl⟩,
    ?_, ?_, ?_⟩
  · rw [← hlim_val]; exact (hcont.tendsto _).comp ((hsqrt_t.mul hA_t).mul hsqrt_t)
  · rw [← trace_mul_ketBra]; exact (hcont.tendsto _).comp hA_t
  · rw [← hlim_val]; exact (hcont.tendsto _).comp ((hX_t.mul hA_t).mul hX_t)

private lemma exists_diagonal_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {φ : Matrix n n ℂ →ₗ[ℂ] ℂ} (hφ : IsPositiveLinearFunctional φ)
    (h_contra : ∀ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (i₁ i₂ : n),
      (∀ i, 0 ≤ d i) → i₁ ≠ i₂ → d i₂ < d i₁ →
      (∀ X : Matrix n n ℂ,
        φ ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) =
          (Matrix.diagonal (RCLike.ofReal ∘ d) * X).trace) → False) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X : Matrix n n ℂ, φ X = (c : ℂ) * X.trace := by
  obtain ⟨S, hS, hrep⟩ := (isPositiveLinearFunctional_iff_exists_posSemidef φ).mp hφ
  have hHerm := hS.isHermitian
  let U : Matrix.unitaryGroup n ℂ := hHerm.eigenvectorUnitary
  let d : n → ℝ := hHerm.eigenvalues
  have hdiag : star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ d) := by
    have h1 := hHerm.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply] at h1
  have hUstar : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  have hφU : ∀ X : Matrix n n ℂ,
      φ ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) =
        (Matrix.diagonal (RCLike.ofReal ∘ d) * X).trace := fun X ↦ by
    rw [hrep, Matrix.trace_mul_comm S, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm (U : Matrix n n ℂ), Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (star (U : Matrix n n ℂ)), hdiag, Matrix.trace_mul_comm X]
  by_cases hall : ∃ c : ℝ, ∀ i : n, d i = c
  · obtain ⟨c, hc⟩ := hall
    by_cases hn : Nonempty n
    · obtain ⟨i₀⟩ := hn
      have hdiag_c : Matrix.diagonal (RCLike.ofReal ∘ d) = (c : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij, hc]
      have hS_c : S = (c : ℂ) • (1 : Matrix n n ℂ) := by
        calc S = ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) * S *
                ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) := by
              rw [hUstar, Matrix.one_mul, Matrix.mul_one]
          _ = (U : Matrix n n ℂ) * (star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) *
                star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
          _ = (c : ℂ) • (1 : Matrix n n ℂ) := by
              rw [hdiag, hdiag_c, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUstar]
      exact ⟨c, hc i₀ ▸ hS.eigenvalues_nonneg i₀, fun X ↦ by
        rw [hrep, hS_c, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]⟩
    · have : IsEmpty n := not_nonempty_iff.mp hn
      exact ⟨0, le_rfl, fun X ↦ by rw [Subsingleton.elim X 0]; simp⟩
  · exfalso; push Not at hall
    have hn : Nonempty n := by
      by_contra hempty; have : IsEmpty n := not_nonempty_iff.mp hempty
      exact (hall 0).elim fun i _ ↦ IsEmpty.false i
    obtain ⟨i₀⟩ := hn; obtain ⟨j₀, hj₀⟩ := hall (d i₀)
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · exact h_contra U d i₀ j₀ hS.eigenvalues_nonneg (fun h ↦ hj₀ (h ▸ rfl)) hlt hφU
    · exact h_contra U d j₀ i₀ hS.eigenvalues_nonneg (fun h ↦ hj₀ (h ▸ rfl)) hgt hφU

private lemma unitary_conj_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {A : Matrix n n ℂ} (hA : A.PosDef) :
    ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)).PosDef := by
  have hUunit : IsUnit (U : Matrix n n ℂ) :=
    ⟨⟨U, star U, Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩, rfl⟩
  simpa using (Matrix.IsUnit.posDef_star_left_conjugate_iff (U := star U)
    (by simpa using hUunit.star)).mpr hA

private lemma dotProduct_two_single {n : Type*} [Fintype n] [DecidableEq n]
    {i₁ i₂ : n} (hne : i₁ ≠ i₂) (a b c e : ℝ) :
    star ((a : ℂ) • Pi.single i₁ 1 + (b : ℂ) • Pi.single i₂ 1) ⬝ᵥ
      ((c : ℂ) • Pi.single i₁ 1 + (e : ℂ) • Pi.single i₂ 1) =
    ((a * c + b * e : ℝ) : ℂ) := by
  have hsingle (i j : n) :
      star (Pi.single i (1 : ℂ)) ⬝ᵥ (Pi.single j (1 : ℂ)) = if i = j then 1 else 0 := by
    simp only [dotProduct, Pi.star_apply, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hk; simp [hk]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [star_add, star_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsingle, ↓reduceIte, hne, hne.symm, RCLike.star_def,
    Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add, Complex.ofReal_add,
    Complex.ofReal_mul]; ring

private lemma quad_diagonal_two_single {n : Type*} [Fintype n] [DecidableEq n]
    {i₁ i₂ : n} (hne : i₁ ≠ i₂) (d : n → ℝ) (a b : ℝ) :
    (star ((a : ℂ) • Pi.single i₁ 1 + (b : ℂ) • Pi.single i₂ 1) ⬝ᵥ
      (Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ
        ((a : ℂ) • Pi.single i₁ 1 + (b : ℂ) • Pi.single i₂ 1))).re =
    d i₁ * a ^ 2 + d i₂ * b ^ 2 := by
  have hmv (i : n) : (Matrix.diagonal (RCLike.ofReal ∘ d) : Matrix n n ℂ) *ᵥ Pi.single i 1 =
      (d i : ℂ) • Pi.single i 1 := by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Function.comp_apply,
      Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single j]
    · rcases eq_or_ne j i with rfl | hij
      · simp
      · simp [hij]
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hmv, hmv,
    smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    dotProduct_two_single hne, Complex.ofReal_re]; ring

private lemma posDef_twoByTwo_gram {s α β γ : ℝ}
    (hs : 0 < s) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hαβ : 0 < α + β) :
    ((s : ℂ) • !![((α + γ : ℝ) : ℂ), (γ : ℂ); (γ : ℂ), ((β + γ : ℝ) : ℂ)]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply],
    fun v hv ↦ ?_⟩
  have hre : (star v ⬝ᵥ
      (((s : ℂ) • !![((α + γ : ℝ) : ℂ), (γ : ℂ); (γ : ℂ), ((β + γ : ℝ) : ℂ)]) *ᵥ v)).re =
      s * (α * Complex.normSq (v 0) + β * Complex.normSq (v 1) +
        γ * Complex.normSq (v 0 + v 1)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
      smul_eq_mul, Complex.normSq_apply, RCLike.star_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have him : (star v ⬝ᵥ
      (((s : ℂ) • !![((α + γ : ℝ) : ℂ), (γ : ℂ); (γ : ℂ), ((β + γ : ℝ) : ℂ)]) *ᵥ v)).im = 0 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
      smul_eq_mul, RCLike.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [Complex.pos_iff]; refine ⟨?_, him.symm⟩; rw [hre]; refine mul_pos hs ?_
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
    have h1 := Complex.normSq_pos.mpr hv1
    have h01 : 0 < Complex.normSq (v 0 + v 1) := by rw [hv0, zero_add]; exact h1
    nlinarith [Complex.normSq_nonneg (v 0)]
  · have h0 := Complex.normSq_pos.mpr hv0
    by_cases hv1 : v 1 = 0
    · have h01 : 0 < Complex.normSq (v 0 + v 1) := by rw [hv1, add_zero]; exact h0
      nlinarith [Complex.normSq_nonneg (v 1)]
    · have h1 := Complex.normSq_pos.mpr hv1
      have hab : 0 < α ∨ 0 < β := by by_contra h; push Not at h; linarith
      rcases hab with hα' | hβ' <;> nlinarith [Complex.normSq_nonneg (v 0 + v 1)]

end Helpers

/-! ### Theorem 3.2: Characterization via Square-Root Submultiplicativity -/

section Theorem32

private lemma rankOne_ineq_of_sqrt_bound {n : Type*} [Fintype n] [DecidableEq n]
    {S' : Matrix n n ℂ} (hS' : S'.PosSemidef)
    (hineq : ∀ A B : Matrix n n ℂ, A.PosDef → B.PosDef →
      (S' * spectralGeometricMean A B).trace.re ≤
        Real.sqrt ((S' * A).trace.re * (S' * B).trace.re))
    {u v : n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    Complex.normSq (star u ⬝ᵥ v) * (star v ⬝ᵥ (S' *ᵥ v)).re ≤
      (star u ⬝ᵥ (S' *ᵥ u)).re := by
  obtain ⟨hpos, h1, h2, h3⟩ := rankOne_perturbation_limits S' (u := u) hv
  have hlim := le_of_tendsto_of_tendsto h1
    (Real.continuous_sqrt.continuousAt.tendsto.comp (h2.mul h3))
    (by filter_upwards [self_mem_nhdsWithin] with ε hε
        obtain ⟨hA, hB, hgm⟩ := hpos ε hε; have h := hineq _ _ hA hB; rwa [hgm] at h)
  have hquad_nonneg (w : n → ℂ) : 0 ≤ (star w ⬝ᵥ (S' *ᵥ w)).re := by
    have h := hS'.2 (Finsupp.equivFunOnFinite.symm w)
    have heq : (Finsupp.equivFunOnFinite.symm w).sum
        (fun i xi ↦ (Finsupp.equivFunOnFinite.symm w).sum fun j xj ↦ star xi * S' i j * xj) =
        star w ⬝ᵥ (S' *ᵥ w) := by
      simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq] at h; exact (Complex.nonneg_iff.mp h).1
  set c := Complex.normSq (star u ⬝ᵥ v)
  set pv := (star v ⬝ᵥ (S' *ᵥ v)).re
  set pu := (star u ⬝ᵥ (S' *ᵥ u)).re
  have hc0 : 0 ≤ c := Complex.normSq_nonneg _
  have hpv0 : 0 ≤ pv := hquad_nonneg v
  have hpu0 : 0 ≤ pu := hquad_nonneg u
  have hsq : (c * pv) ^ 2 ≤ pu * (c * pv) := by
    calc (c * pv) ^ 2 ≤ (Real.sqrt (pu * (c * pv))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc0 hpv0) hlim 2
      _ = pu * (c * pv) := Real.sq_sqrt (mul_nonneg hpu0 (mul_nonneg hc0 hpv0))
  by_cases hcpv : c * pv = 0
  · linarith
  · have hcpv_pos : 0 < c * pv := lt_of_le_of_ne (mul_nonneg hc0 hpv0) (Ne.symm hcpv); nlinarith

/-- Theorem 3.2 (`\label{eq:specGM}`, lines 320–431): A positive linear functional `φ` on
`Matrix n n ℂ` satisfying `(φ (spectralGeometricMean A B)).re ≤ Real.sqrt ((φ A).re * (φ B).re)`
for all positive definite `A, B` is a nonnegative scalar multiple of the trace. -/
theorem eq_smul_trace_of_spectralGeometricMean_le_sqrt_mul
    {n : Type*} [Fintype n] [DecidableEq n]
    {φ : Matrix n n ℂ →ₗ[ℂ] ℂ} (hφ : IsPositiveLinearFunctional φ)
    (hineq : ∀ A B : Matrix n n ℂ, A.PosDef → B.PosDef →
      (φ (spectralGeometricMean A B)).re ≤ Real.sqrt ((φ A).re * (φ B).re)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X : Matrix n n ℂ, φ X = (c : ℂ) * X.trace := by
  refine exists_diagonal_reduction hφ fun U d i₁ i₂ hd0 hne hlt hφU ↦ ?_
  set S' : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ d)
  have hS' : S'.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by dsimp; exact_mod_cast hd0 i
  have hineq' : ∀ A B : Matrix n n ℂ, A.PosDef → B.PosDef →
      (S' * spectralGeometricMean A B).trace.re ≤
        Real.sqrt ((S' * A).trace.re * (S' * B).trace.re) := fun A B hA hB ↦ by
    have hconj := PosDef.spectralGeometricMean_unitary_conj hA hB (star U)
    simp only [Unitary.coe_star, star_star] at hconj
    have h := hineq _ _ (unitary_conj_posDef U hA) (unitary_conj_posDef U hB)
    rwa [hconj, hφU, hφU, hφU] at h
  set s₁ : ℝ := d i₁; set s₂ : ℝ := d i₂
  have hs₂0 : 0 ≤ s₂ := hd0 i₂
  have hs₁_pos : 0 < s₁ := lt_of_le_of_lt hs₂0 hlt
  have hsum_pos : 0 < s₁ + s₂ := by linarith
  have hdiff_pos : 0 < s₁ - s₂ := by linarith
  set δ : ℝ := min (Real.pi / 4) ((s₁ - s₂) / (8 * (s₁ + s₂)))
  have hδ_pos : 0 < δ := lt_min (by positivity [Real.pi_pos]) (div_pos hdiff_pos (by positivity))
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_le_bound : δ ≤ (s₁ - s₂) / (8 * (s₁ + s₂)) := min_le_right _ _
  set θ : ℝ := Real.pi / 4
  let u : n → ℂ := (Real.cos θ : ℂ) • Pi.single i₁ 1 + (Real.sin θ : ℂ) • Pi.single i₂ 1
  let v : n → ℂ :=
    (Real.cos (θ - δ) : ℂ) • Pi.single i₁ 1 + (Real.sin (θ - δ) : ℂ) • Pi.single i₂ 1
  have hv_unit : star v ⬝ᵥ v = 1 := by
    dsimp only [v]; rw [dotProduct_two_single hne]
    have h1 : Real.cos (θ - δ) * Real.cos (θ - δ) + Real.sin (θ - δ) * Real.sin (θ - δ) = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq (θ - δ)
    rw [h1, Complex.ofReal_one]
  have hcore := rankOne_ineq_of_sqrt_bound hS' hineq' (u := u) hv_unit
  have huv : Complex.normSq (star u ⬝ᵥ v) = (Real.cos δ) ^ 2 := by
    dsimp only [u, v]; rw [dotProduct_two_single hne]
    have hcos : Real.cos θ * Real.cos (θ - δ) + Real.sin θ * Real.sin (θ - δ) = Real.cos δ := by
      rw [← Real.cos_sub]; ring_nf
    rw [hcos, Complex.normSq_ofReal, sq]
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hθ_trig : (Real.cos θ) ^ 2 = 1 / 2 ∧ (Real.sin θ) ^ 2 = 1 / 2 := by
    simp only [θ, Real.cos_pi_div_four, Real.sin_pi_div_four]; exact ⟨hsq2, hsq2⟩
  have hpu : (star u ⬝ᵥ (S' *ᵥ u)).re = (s₁ + s₂) / 2 := by
    dsimp only [u, S', s₁, s₂]; rw [quad_diagonal_two_single hne, hθ_trig.1, hθ_trig.2]; ring
  have hpv : (star v ⬝ᵥ (S' *ᵥ v)).re =
      (s₁ + s₂) / 2 + (s₁ - s₂) * Real.cos δ * Real.sin δ := by
    dsimp only [v, S', s₁, s₂]; rw [quad_diagonal_two_single hne]
    have hc : Real.cos (θ - δ) = (Real.sqrt 2 / 2) * (Real.cos δ + Real.sin δ) := by
      simp only [θ, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    have hs : Real.sin (θ - δ) = (Real.sqrt 2 / 2) * (Real.cos δ - Real.sin δ) := by
      simp only [θ, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    rw [hc, hs]; have htrig := Real.cos_sq_add_sin_sq δ
    calc d i₁ * ((Real.sqrt 2 / 2) * (Real.cos δ + Real.sin δ)) ^ 2 +
          d i₂ * ((Real.sqrt 2 / 2) * (Real.cos δ - Real.sin δ)) ^ 2
        = (d i₁ + d i₂) / 2 * ((Real.cos δ) ^ 2 + (Real.sin δ) ^ 2) +
            (d i₁ - d i₂) * Real.cos δ * Real.sin δ := by
          linear_combination ((d i₁ + d i₂) * ((Real.cos δ + Real.sin δ) ^ 2 +
            (Real.cos δ - Real.sin δ) ^ 2) / 2 +
            (d i₁ - d i₂) * ((Real.cos δ + Real.sin δ) ^ 2 -
            (Real.cos δ - Real.sin δ) ^ 2) / 2) * hsq2
      _ = (d i₁ + d i₂) / 2 + (d i₁ - d i₂) * Real.cos δ * Real.sin δ := by rw [htrig]; ring
  rw [huv, hpu, hpv] at hcore
  have htrig := Real.cos_sq_add_sin_sq δ
  have hrew : (s₁ - s₂) * (Real.cos δ) ^ 3 * Real.sin δ ≤
      ((s₁ + s₂) / 2) * (Real.sin δ) ^ 2 := by nlinarith
  have hθ_lt_pi : θ < Real.pi := by dsimp only [θ]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (lt_of_le_of_lt hδ_le_pi4 hθ_lt_pi)
  have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
  have hcos_ge : 1 / 2 ≤ Real.cos δ := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hδ_pos.le hθ_lt_pi.le hδ_le_pi4
    dsimp only [θ] at h1; rw [Real.cos_pi_div_four] at h1
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hcos_cube : (1 / 8 : ℝ) ≤ (Real.cos δ) ^ 3 := by nlinarith
  have hcancel : (s₁ - s₂) * (Real.cos δ) ^ 3 ≤ ((s₁ + s₂) / 2) * Real.sin δ := by nlinarith
  have hfinal : (s₁ - s₂) / 8 ≤ ((s₁ + s₂) / 2) * δ := by nlinarith
  have hcontra : ((s₁ + s₂) / 2) * δ ≤ (s₁ - s₂) / 16 := by
    have hmul := mul_le_mul_of_nonneg_left hδ_le_bound (by positivity : 0 ≤ (s₁ + s₂) / 2)
    have hsimp : ((s₁ + s₂) / 2) * ((s₁ - s₂) / (8 * (s₁ + s₂))) = (s₁ - s₂) / 16 := by
      field_simp [hsum_pos.ne']; ring
    linarith
  linarith

end Theorem32

/-! ### Theorem 3.3: Characterization via Squared Spectral Geometric Mean -/

section Theorem33

private def embed2 {n : Type*} [DecidableEq n] (i₁ i₂ : n)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦
    if i = i₁ ∧ j = i₁ then M 0 0 else if i = i₁ ∧ j = i₂ then M 0 1
    else if i = i₂ ∧ j = i₁ then M 1 0 else if i = i₂ ∧ j = i₂ then M 1 1
    else if i = j then r else 0

private lemma embed2_00 {n : Type*} [DecidableEq n] (i₁ i₂ : n)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) : embed2 i₁ i₂ M r i₁ i₁ = M 0 0 := by simp [embed2]

private lemma embed2_01 {n : Type*} [DecidableEq n] {i₁ i₂ : n} (hne : i₁ ≠ i₂)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) : embed2 i₁ i₂ M r i₁ i₂ = M 0 1 := by
  simp [embed2, hne.symm]

private lemma embed2_10 {n : Type*} [DecidableEq n] {i₁ i₂ : n} (hne : i₁ ≠ i₂)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) : embed2 i₁ i₂ M r i₂ i₁ = M 1 0 := by
  simp [embed2, hne.symm]

private lemma embed2_11 {n : Type*} [DecidableEq n] {i₁ i₂ : n} (hne : i₁ ≠ i₂)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) : embed2 i₁ i₂ M r i₂ i₂ = M 1 1 := by
  simp [embed2, hne.symm]

private lemma embed2_row_ne {n : Type*} [DecidableEq n] {i₁ i₂ i : n} (hi1 : i ≠ i₁) (hi2 : i ≠ i₂)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) (j : n) :
    embed2 i₁ i₂ M r i j = if i = j then r else 0 := by simp [embed2, hi1, hi2]

private lemma embed2_col_ne {n : Type*} [DecidableEq n] {i₁ i₂ j : n} (hj1 : j ≠ i₁) (hj2 : j ≠ i₂)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) (i : n) :
    embed2 i₁ i₂ M r i j = if i = j then r else 0 := by simp [embed2, hj1, hj2]

private lemma sum_split_two {n : Type*} [Fintype n] [DecidableEq n]
    {i₁ i₂ : n} (hne : i₁ ≠ i₂) (f : n → ℂ) :
    ∑ i : n, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₁),
    ← Finset.add_sum_erase (Finset.univ.erase i₁) f
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]; ring

private lemma embed2_mul {n : Type*} [Fintype n] [DecidableEq n]
    {i₁ i₂ : n} (hne : i₁ ≠ i₂) (M N : Matrix (Fin 2) (Fin 2) ℂ) (r₁ r₂ : ℂ) :
    embed2 i₁ i₂ M r₁ * embed2 i₁ i₂ N r₂ = embed2 i₁ i₂ (M * N) (r₁ * r₂) := by
  ext i j; simp only [Matrix.mul_apply]; rw [sum_split_two hne]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i₁).erase i₂, embed2 i₁ i₂ M r₁ i k * embed2 i₁ i₂ N r₂ k j =
        if i = j ∧ i ≠ i₁ ∧ i ≠ i₂ then r₁ * r₂ else 0 := by
    rcases eq_or_ne i i₁ with rfl | hi1
    · rw [Finset.sum_eq_zero]; · simp
      · intro k hk; have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hk2 := (Finset.mem_erase.mp hk).1; simp [embed2_col_ne hk1 hk2, Ne.symm hk1]
    · rcases eq_or_ne i i₂ with rfl | hi2
      · rw [Finset.sum_eq_zero]; · simp
        · intro k hk; have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hk2 := (Finset.mem_erase.mp hk).1; simp [embed2_col_ne hk1 hk2, Ne.symm hk2]
      · have hi_mem : i ∈ (Finset.univ.erase i₁).erase i₂ :=
          Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i⟩⟩
        rw [Finset.sum_eq_single i]
        · simp [embed2_row_ne hi1 hi2, hi1, hi2]
        · intro k _ hki; simp [embed2_row_ne hi1 hi2, Ne.symm hki]
        · intro hmem; exact (hmem hi_mem).elim
  rw [hrest]
  rcases eq_or_ne i i₁ with rfl | hi1
  · rcases eq_or_ne j i with rfl | hj1
    · simp [embed2_00, embed2_01 hne, embed2_10 hne, Matrix.mul_apply, Fin.sum_univ_two]
    · rcases eq_or_ne j i₂ with rfl | hj2
      · simp [embed2_00, embed2_01 hne, embed2_11 hne, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [embed2_col_ne hj1 hj2, hj1.symm, hj2.symm]
  · rcases eq_or_ne i i₂ with rfl | hi2
    · rcases eq_or_ne j i₁ with rfl | hj1
      · simp [embed2_00, embed2_10 hne, embed2_11 hne, Matrix.mul_apply, Fin.sum_univ_two]
      · rcases eq_or_ne j i with rfl | hj2
        · simp [embed2_01 hne, embed2_10 hne, embed2_11 hne, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [embed2_col_ne hj1 hj2, hj1.symm, hj2.symm]
    · rcases eq_or_ne j i₁ with rfl | hj1
      · simp [embed2_row_ne hi1 hi2, hi1, hi2]
      · rcases eq_or_ne j i₂ with rfl | hj2
        · simp [embed2_row_ne hi1 hi2, hi1, hi2]
        · rcases eq_or_ne i j with rfl | hij
          · simp [embed2_row_ne hi1 hi2, hi1, hi2]
          · simp [embed2_row_ne hi1 hi2, hi1, hi2, hij]

private lemma embed2_quad {n : Type*} [Fintype n] [DecidableEq n]
    {i₁ i₂ : n} (hne : i₁ ≠ i₂) (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) (x : n → ℂ) :
    star x ⬝ᵥ (embed2 i₁ i₂ M r *ᵥ x) =
      star ![x i₁, x i₂] ⬝ᵥ (M *ᵥ ![x i₁, x i₂]) +
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂, r * (star (x i) * x i) := by
  let S : Finset n := (Finset.univ.erase i₁).erase i₂
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sum_split_two hne (fun i ↦ star (x i) * ∑ j : n, embed2 i₁ i₂ M r i j * x j)]
  have row1 : ∑ j : n, embed2 i₁ i₂ M r i₁ j * x j = M 0 0 * x i₁ + M 0 1 * x i₂ := by
    rw [sum_split_two hne, embed2_00, embed2_01 hne, Finset.sum_eq_zero, add_zero]
    intro k hk; have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk2 := (Finset.mem_erase.mp hk).1; simp [embed2_col_ne hk1 hk2, Ne.symm hk1]
  have row2 : ∑ j : n, embed2 i₁ i₂ M r i₂ j * x j = M 1 0 * x i₁ + M 1 1 * x i₂ := by
    rw [sum_split_two hne, embed2_10 hne, embed2_11 hne, Finset.sum_eq_zero, add_zero]
    intro k hk; have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk2 := (Finset.mem_erase.mp hk).1; simp [embed2_col_ne hk1 hk2, Ne.symm hk2]
  have row_other : ∀ i ∈ S, ∑ j : n, embed2 i₁ i₂ M r i j * x j = r * x i := fun i hi ↦ by
    have hi2 := (Finset.mem_erase.mp hi).1
    have hi1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [Finset.sum_eq_single i]; · simp [embed2_row_ne hi1 hi2]
    · intro j _ hji; simp [embed2_row_ne hi1 hi2, Ne.symm hji]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  rw [row1, row2, Finset.sum_congr rfl fun i hi ↦ by rw [row_other i hi]]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma embed2_posDef {n : Type*} [Finite n] [DecidableEq n]
    {i₁ i₂ : n} (hne : i₁ ≠ i₂) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosDef)
    {r : ℝ} (hr : 0 < r) :
    (embed2 i₁ i₂ M (r : ℂ)).PosDef := by
  cases nonempty_fintype n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    have h00 : star (M 0 0) = M 0 0 := congrFun (congrFun hM.isHermitian.eq 0) 0
    have h11 : star (M 1 1) = M 1 1 := congrFun (congrFun hM.isHermitian.eq 1) 1
    have h01 : star (M 1 0) = M 0 1 := congrFun (congrFun hM.isHermitian.eq 0) 1
    have h10 : star (M 0 1) = M 1 0 := congrFun (congrFun hM.isHermitian.eq 1) 0
    simp only [Matrix.conjTranspose_apply]
    rcases eq_or_ne i i₁ with rfl | hi1
    · rcases eq_or_ne j i with rfl | hj1
      · simp [embed2_00, h00]
      · rcases eq_or_ne j i₂ with rfl | hj2
        · simp [embed2_01 hne, embed2_10 hne, h01]
        · simp [embed2_row_ne hj1 hj2, embed2_col_ne hj1 hj2, hj1, hj1.symm]
    · rcases eq_or_ne i i₂ with rfl | hi2
      · rcases eq_or_ne j i₁ with rfl | hj1
        · simp [embed2_01 hne, embed2_10 hne, h10]
        · rcases eq_or_ne j i with rfl | hj2
          · simp [embed2_11 hne, h11]
          · simp [embed2_row_ne hj1 hj2, embed2_col_ne hj1 hj2, hj2, hj2.symm]
      · rcases eq_or_ne j i₁ with rfl | hj1
        · simp [embed2_row_ne hi1 hi2, embed2_col_ne hi1 hi2, hi1, hi1.symm]
        · rcases eq_or_ne j i₂ with rfl | hj2
          · simp [embed2_row_ne hi1 hi2, embed2_col_ne hi1 hi2, hi2, hi2.symm]
          · rcases eq_or_ne i j with rfl | hij
            · simp [embed2_row_ne hi1 hi2]
            · simp [embed2_row_ne hi1 hi2, embed2_row_ne hj1 hj2, hij, hij.symm]
  · rw [embed2_quad hne]
    have hr0 : (0 : ℂ) ≤ (r : ℂ) := by exact_mod_cast hr.le
    by_cases hx2 : (![x i₁, x i₂] : Fin 2 → ℂ) = 0
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      have hk_mem : k ∈ (Finset.univ.erase i₁).erase i₂ :=
        Finset.mem_erase.mpr ⟨fun h ↦ hk (h ▸ congrFun hx2 1),
          Finset.mem_erase.mpr ⟨fun h ↦ hk (h ▸ congrFun hx2 0), Finset.mem_univ k⟩⟩
      have h0 : star (![x i₁, x i₂] : Fin 2 → ℂ) ⬝ᵥ (M *ᵥ ![x i₁, x i₂]) = 0 := by simp [hx2]
      rw [h0, zero_add]
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg hr0 (star_mul_self_nonneg (x i)))
        ⟨k, hk_mem, mul_pos (by exact_mod_cast hr)
          (lt_of_le_of_ne (star_mul_self_nonneg (x k))
            (Ne.symm (mul_ne_zero (star_ne_zero.mpr hk) hk)))⟩
    · exact add_pos_of_pos_of_nonneg
        ((Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 (x := ![x i₁, x i₂]) hx2)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg hr0 (star_mul_self_nonneg (x i)))

private lemma trace_diagonal_mul_embed2 {n : Type*} [Fintype n] [DecidableEq n]
    {i₁ i₂ : n} (hne : i₁ ≠ i₂) (d : n → ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) :
    (Matrix.diagonal (RCLike.ofReal ∘ d) * embed2 i₁ i₂ M r).trace =
      (d i₁ : ℂ) * M 0 0 + (d i₂ : ℂ) * M 1 1 +
        r * ∑ i ∈ (Finset.univ.erase i₁).erase i₂, (d i : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  rw [sum_split_two hne, embed2_00, embed2_11 hne]
  have hother : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, (d i : ℂ) * embed2 i₁ i₂ M r i i =
      r * ∑ i ∈ (Finset.univ.erase i₁).erase i₂, (d i : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 := (Finset.mem_erase.mp hi).1
    have hi1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [embed2_row_ne hi1 hi2, mul_comm]
  rw [hother]

/-- Theorem 3.3 (`\label{eq:specGM2}`, lines 433–562): A positive linear functional `φ` on
`Matrix n n ℂ` satisfies
`(φ (spectralGeometricMean A B ^ 2)).re ≤ Real.sqrt ((φ (A ^ 2)).re * (φ (B ^ 2)).re)`
for all positive definite `A, B` if and only if `φ` is a nonnegative scalar multiple of the
trace. -/
theorem spectralGeometricMean_sq_le_iff
    {n : Type*} [Fintype n] [DecidableEq n]
    {φ : Matrix n n ℂ →ₗ[ℂ] ℂ} (hφ : IsPositiveLinearFunctional φ) :
    (∀ A B : Matrix n n ℂ, A.PosDef → B.PosDef →
      (φ (spectralGeometricMean A B ^ 2)).re ≤
        Real.sqrt ((φ (A ^ 2)).re * (φ (B ^ 2)).re)) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : Matrix n n ℂ, φ X = (c : ℂ) * X.trace := by
  constructor
  · intro hineq
    refine exists_diagonal_reduction hφ fun U d i₁ i₂ hd0 hne hlt hφU ↦ ?_
    set t : ℝ := d i₁ + d i₂
    have ht_pos : 0 < t := by linarith [hd0 i₁, hd0 i₂]
    let d'' : n → ℝ := fun i ↦ d i / t
    set s : ℝ := (d i₁ - d i₂) / (2 * t)
    have hs_pos : 0 < s := div_pos (by linarith) (by positivity)
    have hd''_i₁ : d'' i₁ = 1 / 2 + s := by
      have h0 : d i₁ + d i₂ ≠ 0 := by positivity
      dsimp only [d'', s, t]; field_simp [h0]; ring
    have hd''_i₂ : d'' i₂ = 1 / 2 - s := by
      have h0 : d i₁ + d i₂ ≠ 0 := by positivity
      dsimp only [d'', s, t]; field_simp [h0]; ring
    have hs_nonneg : 0 ≤ 1 / 2 - s := by rw [← hd''_i₂]; exact div_nonneg (hd0 i₂) ht_pos.le
    set S'' : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ d'')
    have hineq'' : ∀ A B : Matrix n n ℂ, A.PosDef → B.PosDef →
        (S'' * spectralGeometricMean A B ^ 2).trace.re ≤
          Real.sqrt ((S'' * A ^ 2).trace.re * (S'' * B ^ 2).trace.re) := fun A B hA hB ↦ by
      have hconj := PosDef.spectralGeometricMean_unitary_conj hA hB (star U)
      simp only [Unitary.coe_star, star_star] at hconj
      have hconj_pow (M : Matrix n n ℂ) :
          ((U : Matrix n n ℂ) * M * star (U : Matrix n n ℂ)) ^ 2 =
            (U : Matrix n n ℂ) * (M ^ 2) * star (U : Matrix n n ℂ) := by
        rw [sq, sq]
        calc ((U : Matrix n n ℂ) * M * star (U : Matrix n n ℂ)) *
              ((U : Matrix n n ℂ) * M * star (U : Matrix n n ℂ))
            = (U : Matrix n n ℂ) * M * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
                M * star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
          _ = (U : Matrix n n ℂ) * (M * M) * star (U : Matrix n n ℂ) := by
              rw [Unitary.coe_star_mul_self U, Matrix.mul_one, ← Matrix.mul_assoc]
      have hS''_eq : S'' = (t⁻¹ : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ d) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [S'', d'', div_eq_inv_mul, mul_comm]
        · simp [S'', hij]
      have h := hineq _ _ (unitary_conj_posDef U hA) (unitary_conj_posDef U hB)
      rw [hconj, hconj_pow, hconj_pow, hconj_pow, hφU, hφU, hφU] at h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht_pos.le)
      have hscale (M : Matrix n n ℂ) :
          t⁻¹ * (Matrix.diagonal (RCLike.ofReal ∘ d) * M).trace.re = (S'' * M).trace.re := by
        rw [hS''_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
          Complex.re_ofReal_mul]
      rw [hscale, ← Real.sqrt_sq (inv_nonneg.mpr ht_pos.le),
        ← Real.sqrt_mul (sq_nonneg t⁻¹)] at hmul
      have hinner_eq : (t⁻¹) ^ 2 * ((Matrix.diagonal (RCLike.ofReal ∘ d) * A ^ 2).trace.re *
          (Matrix.diagonal (RCLike.ofReal ∘ d) * B ^ 2).trace.re) =
          (S'' * A ^ 2).trace.re * (S'' * B ^ 2).trace.re := by rw [← hscale, ← hscale]; ring
      rwa [hinner_eq] at hmul
    let A₂ (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
      ((1 / 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, (1 + ε : ℂ)]
    let Y₂ (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
      ((1 / 2 : ℝ) : ℂ) • !![(1 + ε : ℂ), 1; 1, (1 : ℂ)]
    let X₂ (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Y₂ ε * Y₂ ε
    let B₂ (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := X₂ ε * A₂ ε * X₂ ε
    let M₂ (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Y₂ ε * A₂ ε * Y₂ ε
    set C : ℝ := ∑ i ∈ (Finset.univ.erase i₁).erase i₂, d'' i
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ div_nonneg (hd0 i) ht_pos.le
    let fM (ε : ℝ) : ℝ :=
      (1 / 2 + s) * ((M₂ ε ^ 2) 0 0).re + (1 / 2 - s) * ((M₂ ε ^ 2) 1 1).re + C * ε ^ 4
    let fA (ε : ℝ) : ℝ :=
      (1 / 2 + s) * ((A₂ ε ^ 2) 0 0).re + (1 / 2 - s) * ((A₂ ε ^ 2) 1 1).re + C * ε ^ 2
    let fB (ε : ℝ) : ℝ :=
      (1 / 2 + s) * ((B₂ ε ^ 2) 0 0).re + (1 / 2 - s) * ((B₂ ε ^ 2) 1 1).re + C * ε ^ 6
    have hA_entries (ε : ℝ) : ((A₂ ε ^ 2) 0 0).re = 1 / 2 ∧
        ((A₂ ε ^ 2) 1 1).re = 1 / 2 + 1 / 2 * ε + 1 / 4 * ε ^ 2 := by
      simp only [A₂, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        Complex.one_im]; constructor <;> norm_num; ring
    have hM_entries (ε : ℝ) :
        ((M₂ ε ^ 2) 0 0).re = (32 + 64 * ε + 42 * ε ^ 2 + 10 * ε ^ 3 + ε ^ 4) / 64 ∧
        ((M₂ ε ^ 2) 1 1).re = (32 + 32 * ε + 10 * ε ^ 2) / 64 := by
      simp only [M₂, Y₂, A₂, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im]; constructor <;> norm_num <;> ring
    have hB_entries (ε : ℝ) :
        ((B₂ ε ^ 2) 0 0).re = 1 / 2 + (3 / 2) * ε +
          ε ^ 2 * (67 / 32 + (7 / 4) * ε + (493 / 512) * ε ^ 2 + (23 / 64) * ε ^ 3 +
            (23 / 256) * ε ^ 4 + (7 / 512) * ε ^ 5 + (1 / 1024) * ε ^ 6) ∧
        ((B₂ ε ^ 2) 1 1).re = 1 / 2 + ε +
          ε ^ 2 * (27 / 32 + (13 / 32) * ε + (61 / 512) * ε ^ 2 + (9 / 512) * ε ^ 3 +
            (1 / 1024) * ε ^ 4) := by
      simp only [B₂, X₂, Y₂, A₂, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im]; constructor <;> norm_num <;> ring
    have h_ineq_poly : ∀ ε : ℝ, 0 < ε → (fM ε) ^ 2 ≤ fA ε * fB ε := fun ε hε ↦ by
      have hA₂ : (A₂ ε).PosDef := by
        have h1 : A₂ ε = ((1 / 2 : ℝ) : ℂ) •
            !![((0 + 1 : ℝ) : ℂ), (1 : ℂ); (1 : ℂ), ((ε + 1 : ℝ) : ℂ)] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, add_comm]
        rw [h1]; exact posDef_twoByTwo_gram (by norm_num) le_rfl hε.le zero_lt_one (by linarith)
      have hY₂ : (Y₂ ε).PosDef := by
        have h1 : Y₂ ε = ((1 / 2 : ℝ) : ℂ) •
            !![((ε + 1 : ℝ) : ℂ), (1 : ℂ); (1 : ℂ), ((0 + 1 : ℝ) : ℂ)] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Y₂, add_comm]
        rw [h1]; exact posDef_twoByTwo_gram (by norm_num) hε.le le_rfl zero_lt_one (by linarith)
      have hX₂_pos : (X₂ ε).PosDef := by
        have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff hY₂.isUnit).mpr
          (Matrix.PosDef.one (n := Fin 2) (R := ℂ))
        rwa [Matrix.mul_one, Matrix.star_eq_conjTranspose, hY₂.isHermitian.eq] at hconj
      let A := embed2 i₁ i₂ (A₂ ε) (ε : ℂ)
      let Y := embed2 i₁ i₂ (Y₂ ε) (Real.sqrt ε : ℂ)
      let X := embed2 i₁ i₂ (X₂ ε) (ε : ℂ)
      let B := embed2 i₁ i₂ (B₂ ε) ((ε ^ 3 : ℝ) : ℂ)
      have hA_pos : A.PosDef := embed2_posDef hne hA₂ hε
      have hY_pos : Y.PosDef := embed2_posDef hne hY₂ (Real.sqrt_pos.mpr hε)
      have hX_pos : X.PosDef := embed2_posDef hne hX₂_pos hε
      have hYY : Y * Y = X := by
        dsimp only [Y, X, X₂]; rw [embed2_mul hne, ← Complex.ofReal_mul, Real.mul_self_sqrt hε.le]
      have hXAX : X * A * X = B := by
        dsimp only [X, A, B, B₂]
        rw [embed2_mul hne, embed2_mul hne, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1; push_cast; ring
      have hB_pos : B.PosDef := by
        rw [← hXAX]
        have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff hX_pos.isUnit).mpr hA_pos
        rwa [Matrix.star_eq_conjTranspose, hX_pos.isHermitian.eq] at hconj
      have hgm : spectralGeometricMean A B = embed2 i₁ i₂ (M₂ ε) ((ε ^ 2 : ℝ) : ℂ) := by
        rw [spectralGeometricMean_eq_of_mul_mul_eq hA_pos hX_pos.posSemidef hXAX,
          CFC.sqrt_unique hYY (Matrix.nonneg_iff_posSemidef.mpr hY_pos.posSemidef)]
        dsimp only [Y, A, M₂]
        rw [embed2_mul hne, embed2_mul hne, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 2; nlinarith [Real.mul_self_sqrt hε.le]
      have h_eval (N : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ) :
          (S'' * embed2 i₁ i₂ N (r : ℂ)).trace.re =
            (1 / 2 + s) * (N 0 0).re + (1 / 2 - s) * (N 1 1).re + C * r := by
        dsimp only [S'', C]; rw [trace_diagonal_mul_embed2 hne, hd''_i₁, hd''_i₂]
        simp [Complex.add_re, Complex.mul_re, mul_comm]
      have hsq_embed (N : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ) :
          embed2 i₁ i₂ N (r : ℂ) ^ 2 = embed2 i₁ i₂ (N ^ 2) ((r ^ 2 : ℝ) : ℂ) := by
        rw [sq, embed2_mul hne, ← Complex.ofReal_mul, ← sq]; congr 1; push_cast; ring
      have h := hineq'' A B hA_pos hB_pos
      have hpow24 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
      have hpow36 : (ε ^ 3) ^ 2 = ε ^ 6 := by ring
      rw [hgm, hsq_embed, hsq_embed, hsq_embed, h_eval, h_eval, h_eval, hpow24, hpow36] at h
      have hnnM : 0 ≤ fM ε := by
        dsimp only [fM]; rw [(hM_entries ε).1, (hM_entries ε).2]; positivity
      have hnnA : 0 ≤ fA ε := by
        dsimp only [fA]; rw [(hA_entries ε).1, (hA_entries ε).2]; positivity
      have hnnB : 0 ≤ fB ε := by
        dsimp only [fB]; rw [(hB_entries ε).1, (hB_entries ε).2]; positivity
      calc (fM ε) ^ 2 ≤ (Real.sqrt (fA ε * fB ε)) ^ 2 := pow_le_pow_left₀ hnnM h 2
        _ = fA ε * fB ε := Real.sq_sqrt (mul_nonneg hnnA hnnB)
    let rA : ℝ := (1 / 2 - s) / 4 + C
    let rM (ε : ℝ) : ℝ :=
      (1 / 2 + s) * (42 + 10 * ε + ε ^ 2) / 64 + (1 / 2 - s) * 10 / 64 + C * ε ^ 2
    let rB (ε : ℝ) : ℝ :=
      (1 / 2 + s) * (67 / 32 + (7 / 4) * ε + (493 / 512) * ε ^ 2 + (23 / 64) * ε ^ 3 +
        (23 / 256) * ε ^ 4 + (7 / 512) * ε ^ 5 + (1 / 1024) * ε ^ 6) +
      (1 / 2 - s) * (27 / 32 + (13 / 32) * ε + (61 / 512) * ε ^ 2 + (9 / 512) * ε ^ 3 +
        (1 / 1024) * ε ^ 4) + C * ε ^ 4
    let Q (ε : ℝ) : ℝ :=
      ((3 / 4 + s / 2) ^ 2 + 2 * (1 / 2 + (3 / 4 + s / 2) * ε) * rM ε + ε ^ 2 * (rM ε) ^ 2) -
      ((1 / 4 - s / 2) * (5 / 4 + s / 2) + rA / 2 + rB ε / 2 +
        ((1 / 4 - s / 2) * rB ε + (5 / 4 + s / 2) * rA) * ε + rA * rB ε * ε ^ 2)
    have hpoly_id (ε : ℝ) : (fM ε) ^ 2 - fA ε * fB ε = (s / 2) * ε + ε ^ 2 * Q ε := by
      have hfA : fA ε = 1 / 2 + (1 / 4 - s / 2) * ε + ε ^ 2 * rA := by
        dsimp only [fA, rA]; rw [(hA_entries ε).1, (hA_entries ε).2]; ring
      have hfM : fM ε = 1 / 2 + (3 / 4 + s / 2) * ε + ε ^ 2 * rM ε := by
        dsimp only [fM, rM]; rw [(hM_entries ε).1, (hM_entries ε).2]; ring
      have hfB : fB ε = 1 / 2 + (5 / 4 + s / 2) * ε + ε ^ 2 * rB ε := by
        dsimp only [fB, rB]; rw [(hB_entries ε).1, (hB_entries ε).2]; ring
      rw [hfA, hfM, hfB]; dsimp only [Q]; ring
    have hQ_tendsto : Tendsto (fun ε : ℝ ↦ s / 2 + ε * Q ε) (𝓝[>] 0) (𝓝 (s / 2)) := by
      have hc : Continuous (fun ε : ℝ ↦ s / 2 + ε * Q ε) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hle0 : s / 2 ≤ 0 := by
      refine le_of_tendsto hQ_tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have h1 : (s / 2) * ε + ε ^ 2 * Q ε ≤ 0 := by rw [← hpoly_id ε]; linarith [h_ineq_poly ε hε]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
      have h3 : ε⁻¹ * ((s / 2) * ε + ε ^ 2 * Q ε) = s / 2 + ε * Q ε := by field_simp [hε.ne']
      linarith
    linarith
  · rintro ⟨c, hc0, hc⟩ A B hA hB
    have hcs : (spectralGeometricMean A B ^ 2).trace.re ≤
        Real.sqrt ((A ^ 2).trace.re * (B ^ 2).trace.re) := by
      set X := TauCeti.geometricMean (Ring.inverse A) B
      set Y := CFC.sqrt X
      have hX : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _)
      have hXAX : X * A * X = B :=
        TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
          hA.isStrictlyPositive hB.posSemidef.nonneg
      have htr : ((spectralGeometricMean A B) ^ 2).trace = (A * B).trace := by
        rw [spectralGeometricMean_eq_of_mul_mul_eq hA hX hXAX, sq]
        calc (Y * A * Y * (Y * A * Y)).trace
            = (Y * (A * (Y * Y) * A * Y)).trace := by simp only [Matrix.mul_assoc]
          _ = ((A * (Y * Y) * A * Y) * Y).trace := Matrix.trace_mul_comm Y _
          _ = (A * (X * A * X)).trace := by
              rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self X hX.nonneg]
              simp only [Matrix.mul_assoc]
          _ = (A * B).trace := by rw [hXAX]
      rw [htr]; exact re_trace_mul_le_sqrt_sq hA.isHermitian hB.isHermitian
    have hA2_nn : 0 ≤ (A ^ 2).trace.re :=
      (Complex.nonneg_iff.mp ((hA.posSemidef.pow 2).trace_nonneg)).1
    rw [hc, hc, hc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Real.sqrt_mul (mul_nonneg hc0 hA2_nn), Real.sqrt_mul hc0, Real.sqrt_mul hc0]
    calc c * (spectralGeometricMean A B ^ 2).trace.re
        ≤ c * Real.sqrt ((A ^ 2).trace.re * (B ^ 2).trace.re) :=
          mul_le_mul_of_nonneg_left hcs hc0
      _ = Real.sqrt c * Real.sqrt (A ^ 2).trace.re *
            (Real.sqrt c * Real.sqrt (B ^ 2).trace.re) := by
          rw [← mul_mul_mul_comm, Real.mul_self_sqrt hc0, Real.sqrt_mul hA2_nn]

end Theorem33

/-! ### Section 3.2 Erratum Verification and Counterexample -/

section Counterexample

private lemma diag2_posSemidef {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (!![(a : ℂ), 0; 0, (b : ℂ)]).PosSemidef := by
  have hdiag : !![(a : ℂ), 0; 0, (b : ℂ)] = Matrix.diagonal ![(a : ℂ), (b : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag]; refine Matrix.PosSemidef.diagonal fun i ↦ ?_; fin_cases i <;> simp [ha, hb]

private lemma diag2_posDef {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (!![(a : ℂ), 0; 0, (b : ℂ)]).PosDef := by
  have hdiag : !![(a : ℂ), 0; 0, (b : ℂ)] = Matrix.diagonal ![(a : ℂ), (b : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> simp [ha, hb]

/-- Lines 578–586: The commuting diagonal matrices `A = diag(4, 1)` and `B = diag(1, 1)` with
`S = diag(1, 2)` proposed in the text satisfy `A ♮ B = diag(2, 1)` and
`Tr(S (A ♮ B)) = 4 ≤ 9/2 = Tr(S ((A + B)/2))`. -/
theorem section3_2_paper_matrices_satisfy_inequality :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![(4 : ℂ), 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 1]
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 2]
    spectralGeometricMean A B = !![(2 : ℂ), 0; 0, 1] ∧
    ((S * spectralGeometricMean A B).trace).re = 4 ∧
    ((S * ((2 : ℂ)⁻¹ • (A + B))).trace).re = 9 / 2 ∧
    ((S * spectralGeometricMean A B).trace).re ≤ ((S * ((2 : ℂ)⁻¹ • (A + B))).trace).re := by
  intro A B S
  have hA : A.PosDef := by simpa [A] using diag2_posDef (by norm_num : (0 : ℝ) < 4) zero_lt_one
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![((1 / 2 : ℝ) : ℂ), 0; 0, 1]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![((1 / Real.sqrt 2 : ℝ) : ℂ), 0; 0, 1]
  have hX_psd : X.PosSemidef := by
    simpa [X] using diag2_posSemidef (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one
  have hY_psd : Y.PosSemidef := by
    simpa [Y] using diag2_posSemidef (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) zero_le_one
  have hYY : Y * Y = X := by
    ext i j; fin_cases i <;> fin_cases j
    · suffices h00 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) + 0 * 0 =
          ((1 / 2 : ℝ) : ℂ) by
        simpa [Y, X, Matrix.mul_apply, Fin.sum_univ_two] using h00
      rw [mul_zero, add_zero, ← Complex.ofReal_mul]
      congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    · simp [Y, X, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Y, X, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Y, X, Matrix.mul_apply, Fin.sum_univ_two]
  have hXAX : X * A * X = B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, A, B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hgm : spectralGeometricMean A B = !![(2 : ℂ), 0; 0, 1] := by
    rw [spectralGeometricMean_eq_of_mul_mul_eq hA hX_psd hXAX,
      CFC.sqrt_unique hYY (Matrix.nonneg_iff_posSemidef.mpr hY_psd)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_cast; have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith
  refine ⟨hgm, ?_, ?_, ?_⟩
  · rw [hgm]; simp [S, Matrix.trace, Fin.sum_univ_two]; norm_num
  · simp [S, A, B, Matrix.trace, Fin.sum_univ_two]; norm_num
  · rw [hgm]; simp [S, A, B, Matrix.trace, Fin.sum_univ_two]; norm_num

/-- Whenever positive definite `A, B : Matrix n n ℂ` commute, every positive linear functional `φ`
satisfies `(φ (spectralGeometricMean A B)).re ≤ (φ ((2 : ℂ)⁻¹ • (A + B))).re`. -/
theorem commute_spectralGeometricMean_le_midpoint
    {n : Type*} [Fintype n] [DecidableEq n]
    {φ : Matrix n n ℂ →ₗ[ℂ] ℂ} (hφ : IsPositiveLinearFunctional φ)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hcomm : Commute A B) :
    (φ (spectralGeometricMean A B)).re ≤ (φ ((2 : ℂ)⁻¹ • (A + B))).re := by
  have heq : spectralGeometricMean A B = TauCeti.geometricMean A B :=
    (PosDef.spectralGeometricMean_eq_geometricMean_iff_commute hA hB).mpr hcomm
  have hag : TauCeti.geometricMean A B ≤ (2 : ℂ)⁻¹ • (A + B) := by
    have h2 := TauCeti.geometricMean_add_geometricMean_le
      hA.isStrictlyPositive hB.posSemidef.nonneg
    have hsmul := smul_le_smul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← two_smul ℝ (TauCeti.geometricMean A B), smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hsmul
    have hcast : ((1 / 2 : ℝ) • (A + B)) = (2 : ℂ)⁻¹ • (A + B) := by
      ext i j; simp [Complex.real_smul, mul_add]
    rwa [hcast] at hsmul
  rw [heq]; exact (Complex.le_def.mp (hφ.le_of_le hag)).1

/-- Genuine non-commuting $2 \times 2$ counterexample to
$\varphi(A \natural B) \le \varphi((A + B)/2)$:
for $S = \mathrm{diag}(100, 1)$, $A = \mathrm{diag}(1, 100)$,
$Y = \frac{1}{5}\begin{pmatrix}3 & 2\\2 & 3\end{pmatrix}$, $X = Y^2$, and $B = X A X$, we have
$\varphi((A + B)/2) = 799472 / 625 < 41804 / 25 = \varphi(A \natural B)$. -/
theorem exists_counterexample_spectralGeometricMean_gt_midpoint :
    ∃ (S A B : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ),
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, φ X = (S * X).trace) ∧
      IsPositiveLinearFunctional φ ∧
      A.PosDef ∧
      B.PosDef ∧
      (φ ((2 : ℂ)⁻¹ • (A + B))).re < (φ (spectralGeometricMean A B)).re := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![(100 : ℂ), 0; 0, 1]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 100]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 5 : ℝ) : ℂ) • !![(3 : ℂ), 2; 2, 3]
  let X : Matrix (Fin 2) (Fin 2) ℂ := Y * Y
  let B : Matrix (Fin 2) (Fin 2) ℂ := X * A * X
  let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ (S * M).trace
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M ↦ by simp [smul_eq_mul] }
  have hS_psd : S.PosSemidef := by
    simpa [S] using diag2_posSemidef (by norm_num : (0 : ℝ) ≤ 100) zero_le_one
  have hA_pos : A.PosDef := by
    simpa [A] using diag2_posDef zero_lt_one (by norm_num : (0 : ℝ) < 100)
  have hY_pos : Y.PosDef := by
    have hY_eq : Y = ((1 / 5 : ℝ) : ℂ) •
        !![((1 + 2 : ℝ) : ℂ), (2 : ℂ); (2 : ℂ), ((1 + 2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y] <;> norm_num
    rw [hY_eq]
    exact posDef_twoByTwo_gram (by norm_num) zero_le_one zero_le_one (by norm_num) (by norm_num)
  have hX_pos : X.PosDef := by
    have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff hY_pos.isUnit).mpr
      (Matrix.PosDef.one (n := Fin 2) (R := ℂ))
    rwa [Matrix.mul_one, Matrix.star_eq_conjTranspose, hY_pos.isHermitian.eq] at hconj
  have hB_pos : B.PosDef := by
    have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff hX_pos.isUnit).mpr hA_pos
    rwa [Matrix.star_eq_conjTranspose, hX_pos.isHermitian.eq] at hconj
  have hgm : spectralGeometricMean A B = Y * A * Y := by
    rw [spectralGeometricMean_eq_of_mul_mul_eq hA_pos hX_pos.posSemidef rfl,
      CFC.sqrt_unique rfl (Matrix.nonneg_iff_posSemidef.mpr hY_pos.posSemidef)]
  refine ⟨S, A, B, φ, fun _ ↦ rfl,
    (isPositiveLinearFunctional_iff_exists_posSemidef φ).mpr ⟨S, hS_psd, fun _ ↦ rfl⟩,
    hA_pos, hB_pos, ?_⟩
  change ((S * ((2 : ℂ)⁻¹ • (A + B))).trace).re < ((S * spectralGeometricMean A B).trace).re
  rw [hgm]
  have h1 : ((S * ((2 : ℂ)⁻¹ • (A + B))).trace).re = 799472 / 625 := by
    simp [S, A, B, X, Y, Matrix.trace, Fin.sum_univ_two]; norm_num
  have h2 : ((S * (Y * A * Y)).trace).re = 41804 / 25 := by
    simp [S, A, Y, Matrix.trace, Fin.sum_univ_two]; norm_num
  linarith

end Counterexample

/-! ### Theorem 3.4: Characterization via Arithmetic–Spectral Mean Inequality -/

section Theorem34

private lemma rankOne_ineq_of_midpoint_bound {n : Type*} [Fintype n] [DecidableEq n]
    (S' : Matrix n n ℂ)
    (hineq : ∀ A B : Matrix n n ℂ, A.PosDef → B.PosDef →
      (S' * spectralGeometricMean A B).trace.re ≤ (S' * ((2 : ℂ)⁻¹ • (A + B))).trace.re)
    {u v : n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    Complex.normSq (star u ⬝ᵥ v) * (star v ⬝ᵥ (S' *ᵥ v)).re ≤ (star u ⬝ᵥ (S' *ᵥ u)).re := by
  obtain ⟨hpos, h1, h2, h3⟩ := rankOne_perturbation_limits S' (u := u) hv
  let Aε := fun ε : ℝ ↦ (ε : ℂ) • (1 : Matrix n n ℂ) + ketBra u
  let Xε := fun ε : ℝ ↦ (ε : ℂ) • (1 : Matrix n n ℂ) + ketBra v
  have h_rhs : Tendsto (fun ε : ℝ ↦ (S' * ((2 : ℂ)⁻¹ • (Aε ε + Xε ε * Aε ε * Xε ε))).trace.re)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ((star u ⬝ᵥ (S' *ᵥ u)).re +
        Complex.normSq (star u ⬝ᵥ v) * (star v ⬝ᵥ (S' *ᵥ v)).re))) := by
    have hlin : ∀ ε : ℝ, (S' * ((2 : ℂ)⁻¹ • (Aε ε + Xε ε * Aε ε * Xε ε))).trace.re =
        (1 / 2 : ℝ) * ((S' * Aε ε).trace.re + (S' * (Xε ε * Aε ε * Xε ε)).trace.re) := fun ε ↦ by
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
      simp [Complex.mul_re]
    simp_rw [hlin]; exact tendsto_const_nhds.mul (h2.add h3)
  have hlim := le_of_tendsto_of_tendsto h1 h_rhs
    (by filter_upwards [self_mem_nhdsWithin] with ε hε
        obtain ⟨hA, hB, hgm⟩ := hpos ε hε; have h := hineq _ _ hA hB; rwa [hgm] at h)
  linarith

/-- Theorem 3.4 (`\label{eq:main}`, lines 590–749): A positive linear functional `φ` on
`Matrix n n ℂ` satisfying `(φ (spectralGeometricMean A B)).re ≤ (φ ((2 : ℂ)⁻¹ • (A + B))).re`
for all positive definite `A, B` is a nonnegative scalar multiple of the trace. -/
theorem eq_smul_trace_of_spectralGeometricMean_le_midpoint
    {n : Type*} [Fintype n] [DecidableEq n]
    {φ : Matrix n n ℂ →ₗ[ℂ] ℂ} (hφ : IsPositiveLinearFunctional φ)
    (hineq : ∀ A B : Matrix n n ℂ, A.PosDef → B.PosDef →
      (φ (spectralGeometricMean A B)).re ≤ (φ ((2 : ℂ)⁻¹ • (A + B))).re) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X : Matrix n n ℂ, φ X = (c : ℂ) * X.trace := by
  refine exists_diagonal_reduction hφ fun U d i₁ i₂ hd0 hne hlt hφU ↦ ?_
  have hineq' : ∀ A B : Matrix n n ℂ, A.PosDef → B.PosDef →
      (Matrix.diagonal (RCLike.ofReal ∘ d) * spectralGeometricMean A B).trace.re ≤
        (Matrix.diagonal (RCLike.ofReal ∘ d) * ((2 : ℂ)⁻¹ • (A + B))).trace.re := fun A B hA hB ↦ by
    have hconj := PosDef.spectralGeometricMean_unitary_conj hA hB (star U)
    simp only [Unitary.coe_star, star_star] at hconj
    have hmid : (2 : ℂ)⁻¹ • ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ) +
        (U : Matrix n n ℂ) * B * star (U : Matrix n n ℂ)) =
        (U : Matrix n n ℂ) * ((2 : ℂ)⁻¹ • (A + B)) * star (U : Matrix n n ℂ) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h := hineq _ _ (unitary_conj_posDef U hA) (unitary_conj_posDef U hB)
    rwa [hconj, hmid, hφU, hφU] at h
  set S' : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ d)
  set a : ℝ := d i₁; set b : ℝ := d i₂
  have hb0 : 0 ≤ b := hd0 i₂
  have ha_pos : 0 < a := lt_of_le_of_lt hb0 hlt
  let v : n → ℂ :=
    (Real.cos (Real.pi / 4) : ℂ) • Pi.single i₁ 1 +
      (Real.sin (Real.pi / 4) : ℂ) • Pi.single i₂ 1
  have hv_unit : star v ⬝ᵥ v = 1 := by
    dsimp only [v]; rw [dotProduct_two_single hne]
    have h1 : Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) +
        Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq (Real.pi / 4)
    rw [h1, Complex.ofReal_one]
  have hθ_trig : (Real.cos (Real.pi / 4)) ^ 2 = 1 / 2 ∧ (Real.sin (Real.pi / 4)) ^ 2 = 1 / 2 := by
    simp only [Real.cos_pi_div_four, Real.sin_pi_div_four]
    constructor <;> (rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hpv : (star v ⬝ᵥ (S' *ᵥ v)).re = (a + b) / 2 := by
    dsimp only [v, S', a, b]; rw [quad_diagonal_two_single hne, hθ_trig.1, hθ_trig.2]; ring
  by_cases hb_eq : b = 0
  · let u : n → ℂ := ((0 : ℝ) : ℂ) • Pi.single i₁ 1 + ((1 : ℝ) : ℂ) • Pi.single i₂ 1
    have hkey := rankOne_ineq_of_midpoint_bound S' hineq' (u := u) hv_unit
    have huv : Complex.normSq (star u ⬝ᵥ v) = 1 / 2 := by
      dsimp only [u, v]
      rw [dotProduct_two_single hne, zero_mul, one_mul, zero_add, Complex.normSq_ofReal, ← sq,
        hθ_trig.2]
    have hpu : (star u ⬝ᵥ (S' *ᵥ u)).re = 0 := by
      dsimp only [u, S']; rw [quad_diagonal_two_single hne]
      change a * 0 ^ 2 + b * 1 ^ 2 = 0; rw [hb_eq]; ring
    rw [huv, hpv, hpu, hb_eq] at hkey; linarith
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_eq)
    set c₁ : ℝ := Real.cos (Real.pi / 4) / a; set c₂ : ℝ := Real.sin (Real.pi / 4) / b
    set N : ℝ := c₁ ^ 2 + c₂ ^ 2
    have hN_pos : 0 < N := by
      have hc₁ : 0 < c₁ := div_pos (by simp [Real.cos_pi_div_four]) ha_pos; positivity
    set r : ℝ := Real.sqrt N
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hN_pos
    have hr_sq : r ^ 2 = N := Real.sq_sqrt hN_pos.le
    let u : n → ℂ := ((c₁ / r : ℝ) : ℂ) • Pi.single i₁ 1 + ((c₂ / r : ℝ) : ℂ) • Pi.single i₂ 1
    have hkey := rankOne_ineq_of_midpoint_bound S' hineq' (u := u) hv_unit
    have hdot_uz : c₁ * Real.cos (Real.pi / 4) + c₂ * Real.sin (Real.pi / 4) =
        (a + b) / (2 * a * b) := by
      dsimp only [c₁, c₂]
      calc Real.cos (Real.pi / 4) / a * Real.cos (Real.pi / 4) +
            Real.sin (Real.pi / 4) / b * Real.sin (Real.pi / 4)
          = (Real.cos (Real.pi / 4)) ^ 2 / a + (Real.sin (Real.pi / 4)) ^ 2 / b := by ring
        _ = (1 / 2) / a + (1 / 2) / b := by rw [hθ_trig.1, hθ_trig.2]
        _ = (a + b) / (2 * a * b) := by field_simp [ha_pos.ne', hb_pos.ne']; ring
    have huv : Complex.normSq (star u ⬝ᵥ v) = ((a + b) / (2 * a * b)) ^ 2 / N := by
      dsimp only [u, v]; rw [dotProduct_two_single hne, Complex.normSq_ofReal]
      calc (c₁ / r * Real.cos (Real.pi / 4) + c₂ / r * Real.sin (Real.pi / 4)) *
            (c₁ / r * Real.cos (Real.pi / 4) + c₂ / r * Real.sin (Real.pi / 4))
          = (c₁ * Real.cos (Real.pi / 4) + c₂ * Real.sin (Real.pi / 4)) ^ 2 / (r ^ 2) := by ring
        _ = ((a + b) / (2 * a * b)) ^ 2 / N := by rw [hdot_uz, hr_sq]
    have hpu : (star u ⬝ᵥ (S' *ᵥ u)).re = ((a + b) / (2 * a * b)) / N := by
      dsimp only [u, S', c₁, c₂]; rw [quad_diagonal_two_single hne]
      calc a * (Real.cos (Real.pi / 4) / a / r) ^ 2 +
            b * (Real.sin (Real.pi / 4) / b / r) ^ 2
          = ((Real.cos (Real.pi / 4)) ^ 2 / a + (Real.sin (Real.pi / 4)) ^ 2 / b) /
              (r ^ 2) := by field_simp [ha_pos.ne', hb_pos.ne', hr_pos.ne']
        _ = ((a + b) / (2 * a * b)) / N := by
            rw [hθ_trig.1, hθ_trig.2, hr_sq]; congr 1
            field_simp [ha_pos.ne', hb_pos.ne']; ring
    rw [huv, hpv, hpu] at hkey
    have hpos_factor : 0 < (a + b) / (2 * a * b) / N := by positivity
    have h1 : ((a + b) / (2 * a * b)) * ((a + b) / 2) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right hkey (inv_nonneg.mpr hpos_factor.le)
      have hlhs : ((a + b) / (2 * a * b)) ^ 2 / N * ((a + b) / 2) *
          ((a + b) / (2 * a * b) / N)⁻¹ = ((a + b) / (2 * a * b)) * ((a + b) / 2) := by
        field_simp [ha_pos.ne', hb_pos.ne', hN_pos.ne', (by positivity : a + b ≠ 0)]
      rw [hlhs, mul_inv_cancel₀ hpos_factor.ne'] at hmul; exact hmul
    have h2 : (a + b) ^ 2 ≤ 4 * a * b := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 4 * a * b)
      have hlhs : (a + b) / (2 * a * b) * ((a + b) / 2) * (4 * a * b) = (a + b) ^ 2 := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      linarith
    nlinarith

end Theorem34

end Papers.arxiv_2605_18888
