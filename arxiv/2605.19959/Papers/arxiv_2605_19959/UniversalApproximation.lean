module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Kamkari, Mohammad Sina Nabizadeh,
   Justin Solomon, "Learning Orthonormal Bases for Function Spaces", arXiv:2605.19959 (v1),
   https://arxiv.org/abs/2605.19959. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19959.RankTwoReachability

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Universal Approximation of $\mathcal{SO}(HS)$ by Time-Dependent Rank-2 Flows

Proves Lemma 4 and Theorem 1 (`\label{thm:universal-appx}`) of Kamkari, Nabizadeh, and Solomon
(`arXiv:2605.19959v1`): for `T > 0`, `rankTwoReachableSet H T` is dense in `soHS H` in HS norm,
with jointly continuous spacetime rank-2 kernel density on $L^2(\Omega, \mu)$.

## Main declarations

- `Papers.«arxiv-2605.19959».hilbertSchmidtNorm_mul_exp_sub_one_le`,
  `Papers.«arxiv-2605.19959».isHilbertSchmidt_sub_one_of_mem_soHS`,
  `Papers.«arxiv-2605.19959».not_isHilbertSchmidt_of_mem_soHS`
- `Papers.«arxiv-2605.19959».eigenspace_complexStructure_of_isSkewAdjoint`,
  `Papers.«arxiv-2605.19959».exists_commuting_soFin_approx_of_isSkewAdjoint_isHilbertSchmidt`,
  `Papers.«arxiv-2605.19959».dense_soFin_in_soHS_hilbertSchmidt` (Lemma 4),
  `Papers.«arxiv-2605.19959».dense_rankTwoReachableSet_in_soHS_hilbertSchmidt` (Theorem 1)
- `Papers.«arxiv-2605.19959».lieOdeFlow_sub_eq_mul_integral`,
  `Papers.«arxiv-2605.19959».hilbertSchmidtNorm_lieOdeFlow_sub_le`,
  `Papers.«arxiv-2605.19959».dense_continuous_spacetime_rankTwoFlow_in_soHS_l2`,
  `Papers.«arxiv-2605.19959».exists_mem_soHS_ne_one_l2Nat`

## Source correspondence

- `neurips_sections/theory1.tex` (`\label{thm:universal-appx}`), `appendix/existence_proof.tex`.
- Formalization note: `appendix/existence_proof.tex` (Eq. 30, line 97) bounds `‖exp K‖_HS`, which is
  infinite on infinite-dimensional separable `H` (`not_isHilbertSchmidt_of_mem_soHS`); replaced by
  the operator-norm ideal bound `‖exp K‖ * ...` (`hilbertSchmidtNorm_mul_exp_sub_one_le`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2605_19959
section ExpPerturbation
private lemma norm_pow_clm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : H →L[ℝ] H) : ∀ m : ℕ, ‖D ^ m‖ ≤ ‖D‖ ^ m
  | 0 => by
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  | m + 1 => by
    rw [pow_succ, pow_succ]; exact (ContinuousLinearMap.opNorm_comp_le (D ^ m) D).trans
      (mul_le_mul_of_nonneg_right (norm_pow_clm_le D m) (norm_nonneg D))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma exp_sub_one_eq_mul_remainder (D : H →L[ℝ] H) :
    ∃ R : H →L[ℝ] H, NormedSpace.exp D - 1 = D * R ∧ ‖R‖ ≤ Real.exp ‖D‖ := by
  have hexp_shift : HasSum (fun m : ℕ ↦ ((m + 1).factorial⁻¹ : ℝ) • D ^ (m + 1))
      (NormedSpace.exp D - 1) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D)
  let f : ℕ → H →L[ℝ] H := fun m ↦ ((m + 1).factorial⁻¹ : ℝ) • D ^ m
  have hexp_norm : HasSum (fun m : ℕ ↦ (m.factorial⁻¹ : ℝ) * ‖D‖ ^ m) (Real.exp ‖D‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖D‖
  have hf_bound : ∀ m : ℕ, ‖f m‖ ≤ (m.factorial⁻¹ : ℝ) * ‖D‖ ^ m := fun m ↦ by
    dsimp [f]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ m)))
      (norm_pow_clm_le D m) (norm_nonneg _) (by positivity)
  have hf_norm_sum : Summable fun m ↦ ‖f m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_bound hexp_norm.summable
  have hf_sum : Summable f := hf_norm_sum.of_norm; let R : H →L[ℝ] H := ∑' m : ℕ, f m
  have hmul : HasSum (fun m : ℕ ↦ D * f m) (D * R) :=
    (ContinuousLinearMap.mul ℝ (H →L[ℝ] H) D).hasSum hf_sum.hasSum
  rw [show (fun m : ℕ ↦ D * f m) = fun m : ℕ ↦ ((m + 1).factorial⁻¹ : ℝ) • D ^ (m + 1) by
    ext1 m; dsimp [f]; rw [mul_smul_comm, ← pow_succ']] at hmul
  have hR_le : ‖R‖ ≤ ∑' m : ℕ, ‖f m‖ :=
    le_of_tendsto_of_tendsto ((continuous_norm.tendsto R).comp hf_sum.hasSum) hf_norm_sum.hasSum
      (Filter.Eventually.of_forall fun s ↦ norm_sum_le s f)
  exact ⟨R, hexp_shift.unique hmul,
    hR_le.trans ((hf_norm_sum.tsum_le_tsum hf_bound hexp_norm.summable).trans hexp_norm.tsum_eq.le)⟩

/-- **Hilbert–Schmidt exponential perturbation bound (`appendix/existence_proof.tex`, Eq. 30)**:
for `D` Hilbert–Schmidt and `A` bounded, `‖A * (exp D - 1)‖_HS ≤ ‖A‖ * ‖D‖_HS * exp ‖D‖`. -/
theorem hilbertSchmidtNorm_mul_exp_sub_one_le (A : H →L[ℝ] H) {D : H →L[ℝ] H}
    (hD : D.IsHilbertSchmidt) : (A * (NormedSpace.exp D - 1)).IsHilbertSchmidt ∧
      (A * (NormedSpace.exp D - 1)).hilbertSchmidtNorm ≤
        ‖A‖ * D.hilbertSchmidtNorm * Real.exp ‖D‖ := by
  obtain ⟨R, hDR, hR_norm⟩ := exp_sub_one_eq_mul_remainder D
  rw [show A * (NormedSpace.exp D - 1) = A ∘L D ∘L R by rw [hDR]; rfl]
  let b₀ := (exists_hilbertBasis ℝ H).choose_spec.choose
  exact ⟨(hD.comp_left A).comp_right R,
    (ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le A D R b₀ hD).trans
      (mul_le_mul_of_nonneg_left hR_norm (mul_nonneg (norm_nonneg A) D.hilbertSchmidtNorm_nonneg))⟩

/-- Every `Q ∈ soHS H` is a Hilbert–Schmidt perturbation of the identity (`Q - 1` is HS). -/
theorem isHilbertSchmidt_sub_one_of_mem_soHS {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H) :
    (Q - 1).IsHilbertSchmidt := by
  rcases mem_soHS_iff.mp hQ with ⟨K, _, hK_hs, rfl⟩
  simpa using (hilbertSchmidtNorm_mul_exp_sub_one_le (1 : H →L[ℝ] H) hK_hs).1

/-- Any difference `Q₁ - Q₂` of operators in `soHS H` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_sub_of_mem_soHS {Q₁ Q₂ : H →L[ℝ] H} (hQ₁ : Q₁ ∈ soHS H)
    (hQ₂ : Q₂ ∈ soHS H) : (Q₁ - Q₂).IsHilbertSchmidt := by
  rw [show Q₁ - Q₂ = (Q₁ - 1) - (Q₂ - 1) by abel]
  exact (isHilbertSchmidt_sub_one_of_mem_soHS hQ₁).sub (isHilbertSchmidt_sub_one_of_mem_soHS hQ₂)

/-- On any Hilbert space admitting an `ℕ`-indexed Hilbert basis, no `Q ∈ soHS H` is HS. -/
theorem not_isHilbertSchmidt_of_mem_soHS (φ : HilbertBasis ℕ ℝ H) {Q : H →L[ℝ] H}
    (hQ : Q ∈ soHS H) : ¬ Q.IsHilbertSchmidt := fun hQ_hs ↦ by
  have hsum : Summable fun n : ℕ ↦ ‖Q (φ n)‖ ^ 2 := hQ_hs.summable_norm_sq_apply φ
  rw [show (fun n : ℕ ↦ ‖Q (φ n)‖ ^ 2) = fun _ : ℕ ↦ (1 : ℝ) by
    ext1 n; rw [norm_of_mem_soHS hQ, φ.orthonormal.1 n, one_pow]] at hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
end ExpPerturbation

section SpectralTruncation
section SubspaceHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private noncomputable def finSubspaceProj (V : Submodule ℝ H) (hV : FiniteDimensional ℝ V) :
    H →L[ℝ] H :=
  have : FiniteDimensional ℝ V := hV; have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  V.starProjection
private lemma finSubspaceProj_eq_self (V : Submodule ℝ H) (hV : FiniteDimensional ℝ V) {v : H}
    (hv : v ∈ V) : finSubspaceProj V hV v = v := by
  have : FiniteDimensional ℝ V := hV; have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact Submodule.starProjection_eq_self_iff.mpr hv
private lemma finSubspaceProj_eq_zero (V : Submodule ℝ H) (hV : FiniteDimensional ℝ V) {w : H}
    (hw : w ∈ Vᗮ) : finSubspaceProj V hV w = 0 := by
  have : FiniteDimensional ℝ V := hV; have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := V) w
  rw [Submodule.starProjection_eq_self_iff.mpr hw] at h1
  exact add_right_cancel (h1.trans (zero_add w).symm)
private lemma inner_finSubspaceProj_left (V : Submodule ℝ H) (hV : FiniteDimensional ℝ V)
    (x y : H) : ⟪finSubspaceProj V hV x, y⟫_ℝ = ⟪x, finSubspaceProj V hV y⟫_ℝ := by
  have : FiniteDimensional ℝ V := hV; have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact Submodule.inner_starProjection_left_eq_right V x y
private lemma finSubspaceProj_comm_of_inv (V : Submodule ℝ H) (hV : FiniteDimensional ℝ V)
    {K : H →L[ℝ] H} (hVi : ∀ v ∈ V, K v ∈ V) (hVo : ∀ w ∈ Vᗮ, K w ∈ Vᗮ) (z : H) :
    finSubspaceProj V hV (K z) = K (finSubspaceProj V hV z) := by
  have : FiniteDimensional ℝ V := hV; have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hsplit : z = V.starProjection z + Vᗮ.starProjection z :=
    (Submodule.starProjection_add_starProjection_orthogonal z).symm
  have hp : V.starProjection z ∈ V := Submodule.starProjection_apply_mem V z
  have hq : Vᗮ.starProjection z ∈ Vᗮ := Submodule.starProjection_apply_mem Vᗮ z
  (conv_lhs => rw [hsplit]); (conv_rhs => rw [hsplit])
  rw [map_add, map_add, map_add, finSubspaceProj_eq_self V hV (hVi _ hp),
    finSubspaceProj_eq_zero V hV (hVo _ hq), finSubspaceProj_eq_self V hV hp,
    finSubspaceProj_eq_zero V hV hq, add_zero, add_zero]
private lemma finiteDimensional_finset_sup {ι : Type*} (S : Finset ι) (E : ι → Submodule ℝ H)
    (hE : ∀ i ∈ S, FiniteDimensional ℝ (E i)) : FiniteDimensional ℝ ↥(S.sup E) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact inferInstance
  | insert a s ha ih =>
    have := hE a (Finset.mem_insert_self a s)
    have := ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
    rw [Finset.sup_insert]; exact Submodule.finiteDimensional_sup (E a) (s.sup E)
private lemma finset_sup_invariant {ι : Type*} (S : Finset ι) (E : ι → Submodule ℝ H)
    {K : H →L[ℝ] H} (hE : ∀ i ∈ S, ∀ v ∈ E i, K v ∈ E i) :
    ∀ v ∈ S.sup E, K v ∈ S.sup E := by
  classical
  induction S using Finset.induction_on with
  | empty => intro v hv; rw [Finset.sup_empty, Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
  | insert a s ha ih =>
    intro v hv; rw [Finset.sup_insert, Submodule.mem_sup] at hv ⊢
    rcases hv with ⟨x, hx, y, hy, rfl⟩
    exact ⟨K x, hE a (Finset.mem_insert_self a s) x hx,
      K y, ih (fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)) y hy, (map_add K x y).symm⟩
private lemma mem_orthogonal_finset_sup {ι : Type*} (S : Finset ι) (E : ι → Submodule ℝ H)
    {z : H} (hz : ∀ i ∈ S, z ∈ (E i)ᗮ) : z ∈ (S.sup E)ᗮ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Submodule.mem_orthogonal]
    intro u hu; rw [(Submodule.mem_bot ℝ).mp hu, inner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Submodule.mem_orthogonal]; intro u hu; rw [Submodule.mem_sup] at hu
    rcases hu with ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left,
      (Submodule.mem_orthogonal (E a) z).mp (hz a (Finset.mem_insert_self a s)) x hx,
      (Submodule.mem_orthogonal (s.sup E) z).mp
        (ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)) y hy, add_zero]
end SubspaceHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma exp_eq_self_of_apply_eq_zero {K : H →L[ℝ] H} {z : H} (hz : K z = 0) :
    NormedSpace.exp K z = z := by
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (K ^ k) z) (NormedSpace.exp K z) := by
    simpa using (ContinuousLinearMap.apply ℝ H z).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) K)
  exact hexp.unique (by
    simpa using hasSum_single (0 : ℕ)
      (f := fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (K ^ k) z) fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hk)
        rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hz, map_zero,
          smul_zero])
/-- **Spectral structure of skew-adjoint Hilbert–Schmidt generators (`appendix/existence_proof.tex`,
Lemma 4)**: for `K` skew-adjoint and HS, `A = K† ∘L K` has `ker A = ker K`, and each `E_μ` (`μ > 0`)
is finite-dimensional, `K`-invariant, with complex structure `J_μ = (√μ)⁻¹ • K|_{E_μ}`. -/
theorem eigenspace_complexStructure_of_isSkewAdjoint {K : H →L[ℝ] H} (hK_skew : IsSkewAdjoint K)
    (hK_hs : K.IsHilbertSchmidt) :
    let A : H →L[ℝ] H := ContinuousLinearMap.adjoint K ∘L K
    LinearMap.ker (A : H →ₗ[ℝ] H) = LinearMap.ker (K : H →ₗ[ℝ] H) ∧
      ∀ {μ : ℝ}, 0 < μ →
        let E : Submodule ℝ H := Module.End.eigenspace (A : Module.End ℝ H) μ
        FiniteDimensional ℝ E ∧ (∀ v ∈ E, K v ∈ E) ∧
          ∃ J : E →ₗ[ℝ] E, (∀ v : E, (J v : H) = (Real.sqrt μ)⁻¹ • K (v : H)) ∧
            J ∘ₗ J = -LinearMap.id ∧ ∀ x y : E, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ := by
  intro A; have hk := hK_skew; rw [isSkewAdjoint_def] at hk
  have hA_eq : A = -(K ∘L K) := by dsimp [A]; rw [hk, ContinuousLinearMap.neg_comp]
  have hA_compact : IsCompactOperator A :=
    ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
      (A.isHilbertSchmidt_iff.mp (hK_hs.comp_left _))
  refine ⟨?_, fun {μ} hμ ↦ ?_⟩
  · ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun hAx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ?_),
      fun hKx ↦ by dsimp [A]; rw [hKx, map_zero]⟩
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
    change ⟪x, A x⟫_ℝ = 0; rw [hAx, inner_zero_right]
  · intro E; have hE_inv : ∀ v ∈ E, K v ∈ E := fun v hv ↦ by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hcomm : A (K v) = K (A v) := by rw [hA_eq]; simp [ContinuousLinearMap.comp_apply]
      change A (K v) = μ • K v; rw [hcomm, show A v = μ • v from hv, map_smul]
    let J : E →ₗ[ℝ] E :=
      { toFun := fun v ↦ ⟨(Real.sqrt μ)⁻¹ • K (v : H), E.smul_mem _ (hE_inv v.1 v.2)⟩
        map_add' := fun _ _ ↦ by ext1; simp [smul_add]
        map_smul' := fun c _ ↦ by ext1; simp [smul_comm c] }
    have hsq_inv : (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ * μ = 1 := by
      rw [← mul_inv_rev, Real.mul_self_sqrt hμ.le, inv_mul_cancel₀ hμ.ne']
    refine ⟨ContinuousLinearMap.finite_dimensional_eigenspace hA_compact μ hμ.ne', hE_inv,
      J, fun _ ↦ rfl, ?_, fun x y ↦ ?_⟩
    · ext v; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
        Submodule.coe_neg]
      change (Real.sqrt μ)⁻¹ • K ((Real.sqrt μ)⁻¹ • K (v : H)) = -(v : H)
      have hv : A (v : H) = μ • (v : H) := Module.End.mem_eigenspace_iff.mp v.2
      have hKK : K (K (v : H)) = -(μ • (v : H)) :=
        neg_eq_iff_eq_neg.mp ((by rw [hA_eq]; rfl : A (v : H) = -K (K (v : H))).symm.trans hv)
      rw [map_smul, smul_smul, hKK, smul_neg, smul_smul, hsq_inv, one_smul]
    · change ⟪(Real.sqrt μ)⁻¹ • K (x : H), (Real.sqrt μ)⁻¹ • K (y : H)⟫_ℝ = ⟪(x : H), (y : H)⟫_ℝ
      have hy : A (y : H) = μ • (y : H) := Module.End.mem_eigenspace_iff.mp y.2
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        ← ContinuousLinearMap.adjoint_inner_right K (x : H) (K (y : H))]
      change (Real.sqrt μ)⁻¹ * ((Real.sqrt μ)⁻¹ * ⟪(x : H), A (y : H)⟫_ℝ) = ⟪(x : H), (y : H)⟫_ℝ
      rw [hy, inner_smul_right, ← mul_assoc, ← mul_assoc, hsq_inv, one_mul]
/-- **Commuting finite-rank spectral truncation (`appendix/existence_proof.tex`, Lemma 4)**:
every skew-adjoint HS `K : H →L[ℝ] H` admits commuting skew-adjoint HS approximants `K_n` with
`exp (K_n n) ∈ soFin H`, `‖K_n n - K‖_HS → 0`, and `‖exp (K_n n) - exp K‖_HS → 0`. -/
theorem exists_commuting_soFin_approx_of_isSkewAdjoint_isHilbertSchmidt {K : H →L[ℝ] H}
    (hK_skew : IsSkewAdjoint K) (hK_hs : K.IsHilbertSchmidt) :
    ∃ K_n : ℕ → H →L[ℝ] H,
      (∀ n, IsSkewAdjoint (K_n n) ∧ (K_n n).IsHilbertSchmidt ∧
        Commute K (K_n n) ∧ NormedSpace.exp (K_n n) ∈ soFin H) ∧
      Tendsto (fun n ↦ (K_n n - K).hilbertSchmidtNorm) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (NormedSpace.exp (K_n n) - NormedSpace.exp K).hilbertSchmidtNorm)
        atTop (𝓝 0) := by
  classical
  let A : H →L[ℝ] H := ContinuousLinearMap.adjoint K ∘L K
  have hspec := eigenspace_complexStructure_of_isSkewAdjoint hK_skew hK_hs
  have hA_compact : IsCompactOperator A :=
    ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
      (A.isHilbertSchmidt_iff.mp (hK_hs.comp_left _))
  have hA_symm : (A : H →ₗ[ℝ] H).IsSymmetric := fun x y ↦ by
    change ⟪(ContinuousLinearMap.adjoint K) (K x), y⟫_ℝ =
      ⟪x, (ContinuousLinearMap.adjoint K) (K y)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨s, b, nu, hb_coe, hnu_eig⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hA_compact hA_symm
  let E : ℝ → Submodule ℝ H := fun μ ↦ Module.End.eigenspace (A : Module.End ℝ H) μ
  have hE_orth := hA_symm.orthogonalFamily_eigenspaces
  have hbi_eig : ∀ i : s, b i ∈ E (nu i) := fun i ↦ by
    have h : (i : H) ∈ E (nu i) := (hnu_eig i).1; rwa [← congrFun hb_coe i] at h
  have hnu_sq : ∀ i : s, nu i = ‖K (b i)‖ ^ 2 := fun i ↦ by
    have hAi : A (b i) = nu i • b i := Module.End.mem_eigenspace_iff.mp (hbi_eig i)
    have h1 : ⟪b i, A (b i)⟫_ℝ = ‖K (b i)‖ ^ 2 := by
      dsimp [A]; rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    rwa [hAi, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      at h1
  let g : s → ℝ := fun i ↦ ‖K (b i)‖ ^ 2; have hg_sum : Summable g := hK_hs.summable_norm_sq_apply b
  choose S_n hS_n using fun n : ℕ ↦
    let ⟨S, hS⟩ := Metric.tendsto_atTop.mp hg_sum.hasSum ((1 / ((n : ℝ) + 1)) ^ 2) (by positivity)
    (⟨S, by have hd := hS S (le_refl S); rw [Real.dist_eq, abs_lt] at hd; linarith⟩ :
      ∃ S : Finset s, (∑' i : s, g i) - (∑ i ∈ S, g i) ≤ (1 / ((n : ℝ) + 1)) ^ 2)
  let F_n := fun n ↦ ((S_n n).image nu).filter (0 < ·); let V_n := fun n ↦ (F_n n).sup E
  have hVn_fd (n) : FiniteDimensional ℝ ↥(V_n n) :=
    finiteDimensional_finset_sup (F_n n) E fun _ hμ ↦ (hspec.2 (Finset.mem_filter.mp hμ).2).1
  let P_n := fun n ↦ finSubspaceProj (V_n n) (hVn_fd n); let K_n := fun n ↦ K ∘L P_n n
  have hVn_inv (n) : ∀ v ∈ V_n n, K v ∈ V_n n :=
    finset_sup_invariant (F_n n) E fun _ hμ ↦ (hspec.2 (Finset.mem_filter.mp hμ).2).2.1
  have hVn_orth_inv (n) : ∀ w ∈ (V_n n)ᗮ, K w ∈ (V_n n)ᗮ := fun w hw ↦
    (Submodule.mem_orthogonal (V_n n) (K w)).mpr fun v hv ↦ by
      rw [real_inner_comm (K w) v, (isSkewAdjoint_iff_inner K).mp hK_skew w v,
        real_inner_comm (K v) w,
        (Submodule.mem_orthogonal (V_n n) w).mp hw (K v) (hVn_inv n v hv), neg_zero]
  have hPn_comm (n) (z : H) : P_n n (K z) = K (P_n n z) :=
    finSubspaceProj_comm_of_inv (V_n n) (hVn_fd n) (hVn_inv n) (hVn_orth_inv n) z
  have hKn_props (n) : IsSkewAdjoint (K_n n) ∧ (K_n n).IsHilbertSchmidt ∧
      Commute K (K_n n) ∧ NormedSpace.exp (K_n n) ∈ soFin H := by
    have hskew_n : IsSkewAdjoint (K_n n) := (isSkewAdjoint_iff_inner _).mpr fun x y ↦ by
      dsimp [K_n]; rw [(isSkewAdjoint_iff_inner K).mp hK_skew (P_n n x) y,
        inner_finSubspaceProj_left (V_n n) (hVn_fd n) x (K y), hPn_comm n y]
    have hhs_n := hK_hs.comp_right (P_n n); have hcomm_n : Commute K (K_n n) := by
      ext z; dsimp [K_n, ContinuousLinearMap.mul_def]; rw [hPn_comm n z]
    exact ⟨hskew_n, hhs_n, hcomm_n, mem_soFin_iff.mpr
      ⟨mem_soHS_iff.mpr ⟨K_n n, hskew_n, hhs_n, rfl⟩, V_n n, hVn_fd n, fun w hw ↦
        exp_eq_self_of_apply_eq_zero
          (by dsimp [K_n]; rw [finSubspaceProj_eq_zero (V_n n) (hVn_fd n) hw, map_zero])⟩⟩
  have hKn_norm_le (n) : (K_n n - K).hilbertSchmidtNorm ≤ 1 / ((n : ℝ) + 1) := by
    have hdiff_hs := (hKn_props n).2.1.sub hK_hs; let hn (i : s) := if i ∈ S_n n then g i else 0
    have hhn_sum : HasSum hn (∑ i ∈ S_n n, g i) := by
      have h1 : HasSum hn (∑ i ∈ S_n n, hn i) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
      rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h] at h1
    have hterm_le (i : s) : ‖(K_n n - K) (b i)‖ ^ 2 + hn i ≤ g i := by
      by_cases hmem_F : nu i ∈ F_n n
      · have hbi_V : b i ∈ V_n n := Finset.le_sup (f := E) hmem_F (hbi_eig i)
        have hzero : (K_n n - K) (b i) = 0 := by
          dsimp [K_n]; rw [sub_apply, ContinuousLinearMap.comp_apply,
            finSubspaceProj_eq_self (V_n n) (hVn_fd n) hbi_V, sub_self]
        rw [hzero, norm_zero, zero_pow two_ne_zero, zero_add]
        dsimp [hn]; split_ifs <;> [exact le_refl _; exact sq_nonneg _]
      · have hbi_orth : b i ∈ (V_n n)ᗮ := mem_orthogonal_finset_sup (F_n n) E fun μ hμ ↦
          (Submodule.mem_orthogonal (E μ) (b i)).mpr fun u hu ↦
            hE_orth (fun heq : μ = nu i ↦ hmem_F (heq ▸ hμ)) ⟨u, hu⟩ ⟨b i, hbi_eig i⟩
        have hneg : (K_n n - K) (b i) = -K (b i) := by
          dsimp [K_n]; rw [sub_apply, ContinuousLinearMap.comp_apply,
            finSubspaceProj_eq_zero (V_n n) (hVn_fd n) hbi_orth, map_zero, zero_sub]
        rw [hneg, norm_neg]; by_cases hi_S : i ∈ S_n n
        · have hnot_pos : ¬ (0 < nu i) := fun hpos ↦
            hmem_F (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem nu hi_S, hpos⟩)
          have hg0 : g i = 0 :=
            le_antisymm (by dsimp [g]; linarith [hnu_sq i, not_lt.mp hnot_pos]) (sq_nonneg _)
          dsimp [hn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi_S h,
            show ‖K (b i)‖ ^ 2 = g i from rfl, hg0, add_zero]
        · dsimp [hn]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_S, add_zero]
    have hadd := (hdiff_hs.summable_norm_sq_apply b).hasSum.add hhn_sum
    have htsum_le : (∑' i : s, ‖(K_n n - K) (b i)‖ ^ 2) + ∑ i ∈ S_n n, g i ≤ ∑' i : s, g i := by
      rw [← hadd.tsum_eq]; exact hadd.summable.tsum_le_tsum hterm_le hg_sum
    have hsq_le : (K_n n - K).hilbertSchmidtNorm ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [← hdiff_hs.tsum_norm_sq_apply b]; linarith [hS_n n]
    nlinarith [(K_n n - K).hilbertSchmidtNorm_nonneg, (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))]
  have htend_K : Tendsto (fun n ↦ (K_n n - K).hilbertSchmidtNorm) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (K_n n - K).hilbertSchmidtNorm_nonneg) hKn_norm_le
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨K_n, hKn_props, htend_K, ?_⟩
  have hball (X : H →L[ℝ] H) :
      X ∈ Metric.eball (0 : H →L[ℝ] H) (NormedSpace.expSeries ℝ (H →L[ℝ] H)).radius :=
    (NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℝ] H)).symm ▸ edist_lt_top _ _
  have hexp_le (n) : (NormedSpace.exp (K_n n) - NormedSpace.exp K).hilbertSchmidtNorm ≤
      ‖NormedSpace.exp K‖ * (K_n n - K).hilbertSchmidtNorm *
        Real.exp ((K_n n - K).hilbertSchmidtNorm) := by
    have hcomm_diff : Commute K (K_n n - K) := (hKn_props n).2.2.1.sub_right (Commute.refl K)
    have hexp_eq : NormedSpace.exp (K_n n) - NormedSpace.exp K =
        NormedSpace.exp K * (NormedSpace.exp (K_n n - K) - 1) := by
      conv_lhs => rw [show K_n n = K + (K_n n - K) by abel,
        NormedSpace.exp_add_of_commute_of_mem_ball hcomm_diff (hball _) (hball _)]
      rw [mul_sub, mul_one]
    have hdiff_hs : (K_n n - K).IsHilbertSchmidt := (hKn_props n).2.1.sub hK_hs
    let b₀ := (exists_hilbertBasis ℝ H).choose_spec.choose; rw [hexp_eq]
    exact (hilbertSchmidtNorm_mul_exp_sub_one_le (NormedSpace.exp K) hdiff_hs).2.trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b₀ hdiff_hs))
        (mul_nonneg (norm_nonneg _) (K_n n - K).hilbertSchmidtNorm_nonneg))
  have htend_rhs : Tendsto (fun n ↦ ‖NormedSpace.exp K‖ * (K_n n - K).hilbertSchmidtNorm *
      Real.exp ((K_n n - K).hilbertSchmidtNorm)) atTop (𝓝 0) := by
    simpa using (htend_K.const_mul ‖NormedSpace.exp K‖).mul
      ((Real.continuous_exp.tendsto 0).comp htend_K)
  exact squeeze_zero
    (fun n ↦ (NormedSpace.exp (K_n n) - NormedSpace.exp K).hilbertSchmidtNorm_nonneg)
    hexp_le htend_rhs

/-- **Lemma 4 (`dense_soFin_in_soHS_hilbertSchmidt`, `appendix/existence_proof.tex`)**: `soFin H`
is dense in `soHS H` under the Hilbert–Schmidt perturbation distance. -/
theorem dense_soFin_in_soHS_hilbertSchmidt {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q_fin ∈ soFin H, (Q_fin - Q).IsHilbertSchmidt ∧ (Q_fin - Q).hilbertSchmidtNorm < ε := by
  rcases mem_soHS_iff.mp hQ with ⟨K, hK_skew, hK_hs, rfl⟩
  obtain ⟨K_n, hKn_props, _, htend_exp⟩ :=
    exists_commuting_soFin_approx_of_isSkewAdjoint_isHilbertSchmidt hK_skew hK_hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_exp ε hε
  refine ⟨NormedSpace.exp (K_n N), (hKn_props N).2.2.2,
    isHilbertSchmidt_sub_of_mem_soHS (soFin_subset_soHS (hKn_props N).2.2.2)
      (mem_soHS_iff.mpr ⟨K, hK_skew, hK_hs, rfl⟩), ?_⟩
  have hd := hN N (le_refl N)
  rwa [Real.dist_eq, sub_zero,
    abs_of_nonneg (NormedSpace.exp (K_n N) - NormedSpace.exp K).hilbertSchmidtNorm_nonneg] at hd

/-- **Theorem 1 (`\label{thm:universal-appx}`)**: for every horizon `T > 0`, the time-`T`
reachable set `rankTwoReachableSet H T` of continuous rank-2 skew-adjoint ODE flows is dense in
`soHS H` under the Hilbert–Schmidt perturbation distance. -/
theorem dense_rankTwoReachableSet_in_soHS_hilbertSchmidt {T : ℝ} (hT : 0 < T) {Q : H →L[ℝ] H}
    (hQ : Q ∈ soHS H) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q_T ∈ rankTwoReachableSet H T,
      (Q_T - Q).IsHilbertSchmidt ∧ (Q_T - Q).hilbertSchmidtNorm < ε := by
  obtain ⟨Q_fin, hQ_fin, hHS, hlt⟩ := dense_soFin_in_soHS_hilbertSchmidt hQ hε
  exact ⟨Q_fin, soFin_subset_rankTwoReachableSet hT hQ_fin, hHS, hlt⟩
end SpectralTruncation

section UnitaryDuhamelAndSpacetimeDensity
section Duhamel
private lemma sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, g t) ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, g t ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos; · simp
  let A : ℝ := ∫ t in (0 : ℝ)..T, g t; let B : ℝ := ∫ t in (0 : ℝ)..T, g t ^ 2; let c : ℝ := A / T
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hT_pos.le fun _ _ ↦ sq_nonneg _
  have hint_g : IntervalIntegrable g volume 0 T := hg.intervalIntegrable 0 T
  have hint_g2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 T :=
    (hg.pow 2).intervalIntegrable 0 T
  rw [show (fun t ↦ (g t - c) ^ 2) = fun t ↦ (g t ^ 2 - 2 * c * g t) + c ^ 2 by ext1 t; ring,
    intervalIntegral.integral_add (hint_g2.sub (hint_g.const_mul (2 * c))) intervalIntegrable_const,
    intervalIntegral.integral_sub hint_g2 (hint_g.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    at hnonneg
  have hid : T * ((B - 2 * c * A) + T * c ^ 2) = T * B - A ^ 2 := by
    dsimp [c]; field_simp [hT_pos.ne']; ring
  linarith [mul_nonneg hT_pos.le hnonneg]
private lemma intervalIntegral_finset_sum_cont {ι : Type*} (u : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ u, Continuous (f i)) (a b : ℝ) :
    Continuous (fun t ↦ ∑ i ∈ u, f i t) ∧
      ∫ t in a..b, (∑ i ∈ u, f i t) = ∑ i ∈ u, ∫ t in a..b, f i t := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert j s hj ih =>
    obtain ⟨hcont_s, hint_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcont_j : Continuous (f j) := hf j (Finset.mem_insert_self j s)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hcont_j.add hcont_s, by
      rw [intervalIntegral.integral_add (hcont_j.intervalIntegrable a b)
        (hcont_s.intervalIntegrable a b), hint_s]⟩
/-- Continuity of `(u, v) ↦ rankTwoSkewOp u v` in operator norm. -/
theorem continuous_rankTwoSkewOp_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : Continuous fun p : H × H ↦ rankTwoSkewOp p.1 p.2 := by
  have hbilin : IsBoundedBilinearMap ℝ (fun p : H × H ↦ InnerProductSpace.rankOne ℝ p.1 p.2) :=
    { add_left := fun _ _ _ ↦ by ext; simp
      smul_left := fun c _ _ ↦ by ext; simp [InnerProductSpace.rankOne_apply, smul_comm c]
      add_right := fun _ _ _ ↦ by ext; simp
      smul_right := fun _ _ _ ↦ by ext; simp [InnerProductSpace.rankOne_apply, smul_smul]
      bound := ⟨1, zero_lt_one, fun u v ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        fun z ↦ by
          rw [InnerProductSpace.rankOne_apply, norm_smul]
          calc ‖⟪v, z⟫_ℝ‖ * ‖u‖ ≤ (‖v‖ * ‖z‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm v z) (norm_nonneg u)
            _ = 1 * ‖u‖ * ‖v‖ * ‖z‖ := by ring⟩ }
  simp_rw [rankTwoSkewOp_def]; exact hbilin.continuous.sub (hbilin.continuous.comp continuous_swap)

/-- Bilinear difference decomposition of `rankTwoSkewOp`. -/
theorem rankTwoSkewOp_sub_rankTwoSkewOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u₁ v₁ u₀ v₀ : H) :
    rankTwoSkewOp u₁ v₁ - rankTwoSkewOp u₀ v₀ =
      rankTwoSkewOp (u₁ - u₀) v₁ + rankTwoSkewOp u₀ (v₁ - v₀) := by
  ext z; simp only [sub_apply, add_apply, rankTwoSkewOp_apply, inner_sub_left, sub_smul, smul_sub]
  abel
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma continuous_duhamelIntegrand {K₁ K₂ : ℝ → H →L[ℝ] H} (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂) : Continuous fun t ↦
      ContinuousLinearMap.adjoint (lieOdeFlow K₂ t) * (K₁ t - K₂ t) * lieOdeFlow K₁ t :=
  ((ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap.continuous.comp
    (Differentiable.continuous fun t ↦ (hasDerivAt_lieOdeFlow hK₂ t).differentiableAt)).mul
    (hK₁.sub hK₂)).mul
    (Differentiable.continuous fun t ↦ (hasDerivAt_lieOdeFlow hK₁ t).differentiableAt)

/-- **Unitary Duhamel formula**: for continuous `K₁, K₂ : ℝ → H →L[ℝ] H` with `K₂` pointwise
skew-adjoint, `Q₁(T) - Q₂(T) = Q₂(T) * ∫_0^T Q₂(t)† * (K₁(t) - K₂(t)) * Q₁(t) dt`. -/
theorem lieOdeFlow_sub_eq_mul_integral {K₁ K₂ : ℝ → H →L[ℝ] H} (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂) (hskew₂ : ∀ t, IsSkewAdjoint (K₂ t)) (T : ℝ) :
    lieOdeFlow K₁ T - lieOdeFlow K₂ T =
      lieOdeFlow K₂ T * ∫ t in (0 : ℝ)..T,
        ContinuousLinearMap.adjoint (lieOdeFlow K₂ t) * (K₁ t - K₂ t) * lieOdeFlow K₁ t := by
  let Q₁ := lieOdeFlow K₁; let Q₂ := lieOdeFlow K₂
  let adjL : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let W := fun t ↦ adjL (Q₂ t) * Q₁ t; let F := fun t ↦ adjL (Q₂ t) * (K₁ t - K₂ t) * Q₁ t
  have hF_cont : Continuous F := continuous_duhamelIntegrand hK₁ hK₂
  have hW_deriv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt W (F t) t := fun t _ ↦ by
    have hd₂ : HasDerivAt (fun s ↦ adjL (Q₂ s)) (adjL (K₂ t * Q₂ t)) t :=
      adjL.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_lieOdeFlow hK₂ t)
    have hprod : HasDerivAt W (adjL (K₂ t * Q₂ t) * Q₁ t + adjL (Q₂ t) * (K₁ t * Q₁ t)) t :=
      hd₂.fun_mul (hasDerivAt_lieOdeFlow hK₁ t)
    have hk₂ := hskew₂ t; rw [isSkewAdjoint_def] at hk₂
    have hadj_mul : adjL (K₂ t * Q₂ t) = -(adjL (Q₂ t) * K₂ t) := by
      change ContinuousLinearMap.adjoint (K₂ t ∘L Q₂ t) =
        -(ContinuousLinearMap.adjoint (Q₂ t) * K₂ t)
      rw [ContinuousLinearMap.adjoint_comp, hk₂]; exact mul_neg _ _
    convert hprod using 1; dsimp [F]; rw [hadj_mul, mul_sub, sub_mul, mul_assoc, neg_mul]; abel
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
    (hF_cont.intervalIntegrable 0 T)
  have hW0 : W 0 = 1 := by
    dsimp [W, adjL, Q₁, Q₂]; rw [lieOdeFlow_zero, lieOdeFlow_zero, mul_one,
      ← ContinuousLinearMap.star_eq_adjoint, star_one]
  have hu₂ : Q₂ T * adjL (Q₂ T) = 1 := by
    simpa [adjL, ContinuousLinearMap.star_eq_adjoint] using
      (Unitary.mem_iff.mp (lieOdeFlow_mem_unitary hK₂ hskew₂ T)).2
  change Q₁ T - Q₂ T = Q₂ T * ∫ t in (0 : ℝ)..T, F t
  rw [hint_eq, hW0, mul_sub, mul_one, ← mul_assoc, hu₂, one_mul]

/-- **Unitary Duhamel Hilbert–Schmidt stability**: if `K₁, K₂` are continuous and skew-adjoint,
`0 ≤ T`, `0 ≤ C`, and `‖K₁(t) - K₂(t)‖_HS ≤ C` on `[0, T]`, then `‖Q₁(T) - Q₂(T)‖_HS ≤ T * C`. -/
theorem hilbertSchmidtNorm_lieOdeFlow_sub_le {K₁ K₂ : ℝ → H →L[ℝ] H} (hK₁ : Continuous K₁)
    (hskew₁ : ∀ t, IsSkewAdjoint (K₁ t)) (hK₂ : Continuous K₂)
    (hskew₂ : ∀ t, IsSkewAdjoint (K₂ t)) {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hHS : ∀ t ∈ Set.Icc 0 T,
      (K₁ t - K₂ t).IsHilbertSchmidt ∧ (K₁ t - K₂ t).hilbertSchmidtNorm ≤ C) :
    (lieOdeFlow K₁ T - lieOdeFlow K₂ T).IsHilbertSchmidt ∧
      (lieOdeFlow K₁ T - lieOdeFlow K₂ T).hilbertSchmidtNorm ≤ T * C := by
  let Q₁ := lieOdeFlow K₁; let Q₂ := lieOdeFlow K₂
  let F : ℝ → H →L[ℝ] H := fun t ↦ ContinuousLinearMap.adjoint (Q₂ t) * (K₁ t - K₂ t) * Q₁ t
  have hF_cont : Continuous F := continuous_duhamelIntegrand hK₁ hK₂
  have hQ₁_norm (t) : ‖Q₁ t‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ by rw [one_mul, norm_lieOdeFlow hK₁ hskew₁ t x]
  have hQ₂_norm (t) : ‖Q₂ t‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ by rw [one_mul, norm_lieOdeFlow hK₂ hskew₂ t x]
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  have hF_hs : ∀ t ∈ Icc 0 T, (F t).IsHilbertSchmidt ∧ (F t).hilbertSchmidtNorm ≤ C := fun t ht ↦ by
    have hle := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
      (ContinuousLinearMap.adjoint (Q₂ t)) (K₁ t - K₂ t) (Q₁ t) b (hHS t ht).1
    rw [ContinuousLinearMap.adjoint.norm_map] at hle
    have h1 : ‖Q₂ t‖ * (K₁ t - K₂ t).hilbertSchmidtNorm * ‖Q₁ t‖ ≤ (1 * C) * 1 :=
      mul_le_mul (mul_le_mul (hQ₂_norm t) (hHS t ht).2
        (K₁ t - K₂ t).hilbertSchmidtNorm_nonneg zero_le_one)
        (hQ₁_norm t) (norm_nonneg _) (by positivity)
    exact ⟨((hHS t ht).1.comp_left _).comp_right _, hle.trans (h1.trans (by ring_nf; rfl))⟩
  let J : H →L[ℝ] H := ∫ t in (0 : ℝ)..T, F t
  have hcol_cont (i) : Continuous fun t ↦ ‖F t (b i)‖ :=
    continuous_norm.comp (((ContinuousLinearMap.apply ℝ H (b i)).continuous).comp hF_cont)
  have hJ_col (i) : ‖J (b i)‖ ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, ‖F t (b i)‖ ^ 2 := by
    have hev : J (b i) = ∫ t in (0 : ℝ)..T, F t (b i) :=
      ((ContinuousLinearMap.apply ℝ H (b i)).intervalIntegral_comp_comm
        (hF_cont.intervalIntegrable 0 T)).symm
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (hev ▸ intervalIntegral.norm_integral_le_integral_norm hT) 2).trans
      (sq_intervalIntegral_le (hcol_cont i) hT)
  have hJ_finset (u : Finset _) : ∑ i ∈ u, ‖J (b i)‖ ^ 2 ≤ (T * C) ^ 2 := by
    obtain ⟨hsum_cont, hsum_int⟩ := intervalIntegral_finset_sum_cont u
      (fun i t ↦ ‖F t (b i)‖ ^ 2) (fun i _ ↦ (hcol_cont i).pow 2) 0 T
    have hsum_le : ∑ i ∈ u, ‖J (b i)‖ ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, (∑ i ∈ u, ‖F t (b i)‖ ^ 2) :=
      (Finset.sum_le_sum fun i _ ↦ hJ_col i).trans (by rw [← Finset.mul_sum, ← hsum_int])
    have hmono : ∫ t in (0 : ℝ)..T, (∑ i ∈ u, ‖F t (b i)‖ ^ 2) ≤ ∫ _ in (0 : ℝ)..T, C ^ 2 :=
      intervalIntegral.integral_mono_on hT (hsum_cont.intervalIntegrable 0 T)
        intervalIntegrable_const fun t ht ↦ by
          have h1 := ((hF_hs t ht).1.summable_norm_sq_apply b).sum_le_tsum u fun _ _ ↦ sq_nonneg _
          rw [(hF_hs t ht).1.tsum_norm_sq_apply b] at h1
          exact h1.trans (pow_le_pow_left₀ (F t).hilbertSchmidtNorm_nonneg (hF_hs t ht).2 2)
    have hc_int : ∫ _ in (0 : ℝ)..T, C ^ 2 = T * C ^ 2 := by simp [smul_eq_mul]
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left hmono hT).trans (by rw [hc_int]; ring_nf; rfl))
  have hJ_hs : J.IsHilbertSchmidt :=
    (J.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr
      ((J.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr
        (summable_of_sum_le (fun _ ↦ sq_nonneg _) hJ_finset))
  have hJ_norm : J.hilbertSchmidtNorm ≤ T * C := by
    have hsq : J.hilbertSchmidtNorm ^ 2 ≤ (T * C) ^ 2 :=
      (hJ_hs.tsum_norm_sq_apply b).symm ▸ Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hJ_finset
    nlinarith [J.hilbertSchmidtNorm_nonneg, mul_nonneg hT hC]
  let idH := ContinuousLinearMap.id ℝ H
  rw [show lieOdeFlow K₁ T - lieOdeFlow K₂ T = Q₂ T ∘L J ∘L idH by
    rw [lieOdeFlow_sub_eq_mul_integral hK₁ hK₂ hskew₂ T]; rfl]
  have hcomp_le := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le (Q₂ T) J idH b hJ_hs
  have hprod_le : ‖Q₂ T‖ * J.hilbertSchmidtNorm * ‖idH‖ ≤ (1 * (T * C)) * 1 :=
    mul_le_mul (mul_le_mul (hQ₂_norm T) hJ_norm J.hilbertSchmidtNorm_nonneg zero_le_one)
      (norm_pow_clm_le (1 : H →L[ℝ] H) 0) (norm_nonneg _) (by positivity)
  exact ⟨(hJ_hs.comp_left (Q₂ T)).comp_right _, hcomp_le.trans (hprod_le.trans (by ring_nf; rfl))⟩
private lemma hilbertSchmidtNorm_rankOne_le (u v : H) :
    (InnerProductSpace.rankOne ℝ u v).IsHilbertSchmidt ∧
      (InnerProductSpace.rankOne ℝ u v).hilbertSchmidtNorm ≤ ‖u‖ * ‖v‖ := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  have hinner_sum : HasSum (fun i ↦ ‖⟪v, b i⟫_ℝ‖ ^ 2) (‖v‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (b.hasSum_inner_mul_inner v v).congr_fun fun i ↦ by
      rw [real_inner_comm (b i) v, Real.norm_eq_abs, sq_abs, sq]
  have hcol_sum : HasSum (fun i ↦ ‖InnerProductSpace.rankOne ℝ u v (b i)‖ ^ 2)
      ((‖u‖ * ‖v‖) ^ 2) := by
    have h1 := hinner_sum.mul_right (‖u‖ ^ 2)
    rw [show ‖v‖ ^ 2 * ‖u‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 by ring] at h1
    exact h1.congr_fun fun i ↦ by rw [InnerProductSpace.rankOne_apply, norm_smul, mul_pow]
  have hhs : (InnerProductSpace.rankOne ℝ u v).IsHilbertSchmidt :=
    ((InnerProductSpace.rankOne ℝ u v).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr
      (((InnerProductSpace.rankOne ℝ u v).hilbertSchmidtEnergy_ne_top_iff_summable b).mpr
        hcol_sum.summable)
  have hsq : (InnerProductSpace.rankOne ℝ u v).hilbertSchmidtNorm ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [← hhs.tsum_norm_sq_apply b, hcol_sum.tsum_eq]
  have hprod_nonneg : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  exact ⟨hhs, by nlinarith [(InnerProductSpace.rankOne ℝ u v).hilbertSchmidtNorm_nonneg]⟩
/-- Hilbert–Schmidt norm upper bound `‖rankTwoSkewOp u v‖_HS ≤ 2 * ‖u‖ * ‖v‖`. -/
theorem hilbertSchmidtNorm_rankTwoSkewOp_le (u v : H) :
    (rankTwoSkewOp u v).hilbertSchmidtNorm ≤ 2 * ‖u‖ * ‖v‖ := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  obtain ⟨h1, hle1⟩ := hilbertSchmidtNorm_rankOne_le u v
  obtain ⟨h2, hle2⟩ := hilbertSchmidtNorm_rankOne_le v u; rw [rankTwoSkewOp_def, sub_eq_add_neg]
  have hadd := ContinuousLinearMap.hilbertSchmidtNorm_add_le
    (InnerProductSpace.rankOne ℝ u v) (-InnerProductSpace.rankOne ℝ v u) b h1
  have hneg : (-InnerProductSpace.rankOne ℝ v u).hilbertSchmidtNorm =
      (InnerProductSpace.rankOne ℝ v u).hilbertSchmidtNorm := by
    rw [← neg_one_smul ℝ (InnerProductSpace.rankOne ℝ v u),
      ContinuousLinearMap.hilbertSchmidtNorm_smul, norm_neg, norm_one, one_mul]
  linarith
end Duhamel
private lemma abs_scaledBump_le {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) (t : ℝ) :
    |scaledBump Δ m t| ≤ (1 / Real.sqrt Δ) * Real.sqrt 30 := by
  have hbump (τ : ℝ) : |bumpControl τ| ≤ Real.sqrt 30 := by
    by_cases hτ : τ ∈ Set.Icc (0 : ℝ) 1
    · rw [bumpControl_of_mem_Icc hτ, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 30),
        abs_of_nonneg hτ.1, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
      nlinarith [show τ * (1 - τ) ≤ 1 by nlinarith [hτ.1, hτ.2], Real.sqrt_nonneg 30]
    · rw [bumpControl_eq_zero_of_notMem (fun h ↦ hτ (Ioo_subset_Icc_self h)), abs_zero]; positivity
  rw [scaledBump_apply, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hbump _) (by positivity)
private lemma continuous_fin_sum {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {M : ℕ} {f : Fin M → X → E}
    (hf : ∀ k : Fin M, Continuous (f k)) : Continuous fun x ↦ ∑ k : Fin M, f k x := by
  classical
  have hind (s : Finset (Fin M)) : Continuous fun x ↦ ∑ k ∈ s, f k x := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hind Finset.univ
private lemma norm_scaledBump_sum_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} {Δ δ : ℝ} (hΔ : 0 < Δ) {w₁ w₀ : Fin M → E} (hw : ∀ k : Fin M, ‖w₁ k - w₀ k‖ ≤ δ)
    (t : ℝ) : ‖(∑ k : Fin M, scaledBump Δ k t • w₁ k) - ∑ k : Fin M, scaledBump Δ k t • w₀ k‖ ≤
      (M : ℝ) * ((1 / Real.sqrt Δ) * Real.sqrt 30) * δ := by
  let B : ℝ := (1 / Real.sqrt Δ) * Real.sqrt 30; rw [← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin M, (scaledBump Δ k t • w₁ k - scaledBump Δ k t • w₀ k)‖
      ≤ ∑ k : Fin M, ‖scaledBump Δ k t • (w₁ k - w₀ k)‖ := by
        simp_rw [← smul_sub]; exact norm_sum_le _ _
    _ ≤ ∑ _ : Fin M, B * δ := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (abs_scaledBump_le hΔ k t) (hw k) (norm_nonneg _) (by positivity)
    _ = (M : ℝ) * B * δ := by simp [mul_assoc]

/-- **Jointly continuous spacetime rank-2 kernel density on $L^2(\Omega, \mu)$
(`appendix/existence_proof.tex`)**: on a compact normal space `Ω` with finite weakly regular Borel
measure `μ`, for `T > 0`, `Q ∈ soHS (Lp ℝ 2 μ)`, and `ε > 0`, continuous `α, β : C(ℝ × Ω, ℝ)` give
`‖Q_T - Q‖_HS < ε`. -/
theorem dense_continuous_spacetime_rankTwoFlow_in_soHS_l2
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [NormalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {T : ℝ} (hT : 0 < T) {Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hQ : Q ∈ soHS (Lp ℝ 2 μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : C(ℝ × Ω, ℝ),
      let Q_T := lieOdeFlow (fun t ↦ rankTwoSkewOp (ContinuousMap.toLp 2 μ ℝ (α.curry t))
        (ContinuousMap.toLp 2 μ ℝ (β.curry t))) T
      (Q_T - Q).IsHilbertSchmidt ∧ (Q_T - Q).hilbertSchmidtNorm < ε := by
  let H := Lp ℝ 2 μ; let ι : C(Ω, ℝ) →L[ℝ] H := ContinuousMap.toLp 2 μ ℝ
  obtain ⟨Q_fin, hQ_fin, hHS_fin, hlt_fin⟩ := dense_soFin_in_soHS_hilbertSchmidt hQ (half_pos hε)
  obtain ⟨L, rfl⟩ := exists_prod_exp_rankTwoSkewOp_of_mem_soFin hQ_fin
  by_cases hL : L = []
  · subst hL; refine ⟨0, 0, ?_⟩
    have hzero : (fun t : ℝ ↦ rankTwoSkewOp (ι ((0 : C(ℝ × Ω, ℝ)).curry t))
        (ι ((0 : C(ℝ × Ω, ℝ)).curry t))) = fun _ ↦ (0 : H →L[ℝ] H) := by ext t z; simp
    dsimp only; rw [hzero, lieOdeFlow_const, smul_zero, NormedSpace.exp_zero]
    exact ⟨by simpa using hHS_fin, (by simpa using hlt_fin :
      ((1 : H →L[ℝ] H) - Q).hilbertSchmidtNorm < ε / 2).trans (half_lt_self hε)⟩
  · let R := L.reverse; let M := R.length
    have hM_pos : 0 < M := List.length_pos_iff.mpr (by simpa [R] using hL)
    let Δ : ℝ := T / (M : ℝ); have hΔ : 0 < Δ := div_pos hT (Nat.cast_pos.mpr hM_pos)
    let u : Fin M → H := fun m ↦ (R[m.1]).1; let v : Fin M → H := fun m ↦ (R[m.1]).2
    let α₀ : ℝ → H := fun t ↦ ∑ k : Fin M, scaledBump Δ k t • u k
    let β₀ : ℝ → H := fun t ↦ ∑ k : Fin M, scaledBump Δ k t • v k
    have hflow₀ : lieOdeFlow (fun t ↦ rankTwoSkewOp (α₀ t) (β₀ t)) T =
        (L.map fun ⟨x, y⟩ ↦ NormedSpace.exp (rankTwoSkewOp x y)).prod := by
      let f : H × H → H →L[ℝ] H := fun p ↦ NormedSpace.exp (rankTwoSkewOp p.1 p.2)
      have hind (k : ℕ) : k ≤ M → lieOdeFlow (fun t ↦ rankTwoSkewOp (α₀ t) (β₀ t)) ((k : ℝ) * Δ) =
          ((R.take k).reverse.map f).prod := by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk; let m : Fin M := ⟨k, hk⟩
          rw [show ((k + 1 : ℕ) : ℝ) * Δ = (((m : ℕ) : ℝ) + 1) * Δ by dsimp [m]; push_cast; ring,
            lieOdeFlow_stitched_step hΔ u v m,
            show (((m : ℕ) : ℝ) * Δ) = (k : ℝ) * Δ from rfl, ih (Nat.le_of_succ_le hk),
            show R.take (k + 1) = R.take k ++ [R[k]] by
              rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some],
            List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.map_cons, List.prod_cons]
      rw [show T = (M : ℝ) * Δ by dsimp [Δ]; rw [mul_div_cancel₀ T (Nat.cast_pos.mpr hM_pos).ne'],
        hind M (le_refl M), List.take_length, List.reverse_reverse]
    let B : ℝ := (1 / Real.sqrt Δ) * Real.sqrt 30; have hB_pos : 0 < B := by positivity
    let U : ℝ := 1 + ∑ k : Fin M, B * (‖u k‖ + ‖v k‖ + 1); have hU_pos : 0 < U :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
    let δ₀ : ℝ := ε / (16 * T * (M : ℝ) * B * U); let δ : ℝ := min 1 δ₀
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_le_one : δ ≤ 1 := min_le_left _ _; have hδ_le_δ₀ : δ ≤ δ₀ := min_le_right _ _
    have hdense : DenseRange ι := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num)
    choose f hf using fun k : Fin M ↦ (Metric.denseRange_iff.mp hdense) (u k) δ hδ_pos
    choose g hg using fun k : Fin M ↦ (Metric.denseRange_iff.mp hdense) (v k) δ hδ_pos
    have hfu_lt (k) : ‖ι (f k) - u k‖ ≤ δ := by rw [← dist_eq_norm, dist_comm]; exact (hf k).le
    have hgv_lt (k) : ‖ι (g k) - v k‖ ≤ δ := by rw [← dist_eq_norm, dist_comm]; exact (hg k).le
    let α : C(ℝ × Ω, ℝ) := ⟨fun p ↦ ∑ k : Fin M, scaledBump Δ k p.1 * f k p.2,
      continuous_fin_sum fun k ↦ ((continuous_scaledBump Δ k).comp continuous_fst).mul
        ((f k).continuous.comp continuous_snd)⟩
    let β : C(ℝ × Ω, ℝ) := ⟨fun p ↦ ∑ k : Fin M, scaledBump Δ k p.1 * g k p.2,
      continuous_fin_sum fun k ↦ ((continuous_scaledBump Δ k).comp continuous_fst).mul
        ((g k).continuous.comp continuous_snd)⟩
    let α₁ : ℝ → H := fun t ↦ ι (α.curry t); let β₁ : ℝ → H := fun t ↦ ι (β.curry t)
    have hα₁_eq (t) : α₁ t = ∑ k : Fin M, scaledBump Δ k t • ι (f k) := by
      have hcur : α.curry t = ∑ k : Fin M, scaledBump Δ k t • f k := by ext x; simp [α]
      dsimp [α₁]; rw [hcur, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_smul ι _ _
    have hβ₁_eq (t) : β₁ t = ∑ k : Fin M, scaledBump Δ k t • ι (g k) := by
      have hcur : β.curry t = ∑ k : Fin M, scaledBump Δ k t • g k := by ext x; simp [β]
      dsimp [β₁]; rw [hcur, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_smul ι _ _
    have hα_diff (t) : ‖α₁ t - α₀ t‖ ≤ (M : ℝ) * B * δ := by
      rw [hα₁_eq t]; exact norm_scaledBump_sum_sub_le hΔ hfu_lt t
    have hβ_diff (t) : ‖β₁ t - β₀ t‖ ≤ (M : ℝ) * B * δ := by
      rw [hβ₁_eq t]; exact norm_scaledBump_sum_sub_le hΔ hgv_lt t
    have hsum_U (w : Fin M → H) (hw : ∀ k, ‖w k‖ ≤ ‖u k‖ + ‖v k‖ + 1) (t : ℝ) :
        ‖∑ k : Fin M, scaledBump Δ k t • w k‖ ≤ U := by
      have h1 : ‖∑ k : Fin M, scaledBump Δ k t • w k‖ ≤ ∑ k : Fin M, B * (‖u k‖ + ‖v k‖ + 1) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_scaledBump_le hΔ k t) (hw k) (norm_nonneg _) hB_pos.le)
      dsimp [U]; linarith
    have hα₀_bound : ∀ t : ℝ, ‖α₀ t‖ ≤ U := hsum_U u fun k ↦ by linarith [norm_nonneg (v k)]
    have hβ₁_bound : ∀ t : ℝ, ‖β₁ t‖ ≤ U := fun t ↦ by
      rw [hβ₁_eq t]; exact hsum_U (fun k ↦ ι (g k)) (fun k ↦ by
        linarith [norm_le_insert' (ι (g k)) (v k), hgv_lt k, hδ_le_one, norm_nonneg (u k)]) t
    let K₁ := fun t ↦ rankTwoSkewOp (α₁ t) (β₁ t); let K₀ := fun t ↦ rankTwoSkewOp (α₀ t) (β₀ t)
    have hK₁_cont : Continuous K₁ := continuous_rankTwoSkewOp_pair.comp
      ((ι.continuous.comp α.curry.continuous).prodMk (ι.continuous.comp β.curry.continuous))
    have hK₀_cont : Continuous K₀ := continuous_rankTwoSkewOp_pair.comp
      ((continuous_fin_sum fun k ↦ (continuous_scaledBump Δ k).smul continuous_const).prodMk
        (continuous_fin_sum fun k ↦ (continuous_scaledBump Δ k).smul continuous_const))
    let C : ℝ := 4 * (M : ℝ) * B * U * δ; have hC_nonneg : 0 ≤ C := by positivity
    have hK_diff : ∀ t ∈ Set.Icc 0 T,
        (K₁ t - K₀ t).IsHilbertSchmidt ∧ (K₁ t - K₀ t).hilbertSchmidtNorm ≤ C := fun t _ ↦ by
      have hs1 := isHilbertSchmidt_rankTwoSkewOp (α₁ t - α₀ t) (β₁ t)
      have hs2 := isHilbertSchmidt_rankTwoSkewOp (α₀ t) (β₁ t - β₀ t)
      dsimp [K₁, K₀]; rw [rankTwoSkewOp_sub_rankTwoSkewOp]; refine ⟨hs1.add hs2, ?_⟩
      let b₀ := (exists_hilbertBasis ℝ H).choose_spec.choose
      have hadd := ContinuousLinearMap.hilbertSchmidtNorm_add_le
        (rankTwoSkewOp (α₁ t - α₀ t) (β₁ t)) (rankTwoSkewOp (α₀ t) (β₁ t - β₀ t)) b₀ hs1
      have hb1 := (hilbertSchmidtNorm_rankTwoSkewOp_le (α₁ t - α₀ t) (β₁ t)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hα_diff t) zero_le_two) (hβ₁_bound t)
          (norm_nonneg _) (by positivity))
      have hb2 := (hilbertSchmidtNorm_rankTwoSkewOp_le (α₀ t) (β₁ t - β₀ t)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hα₀_bound t) zero_le_two) (hβ_diff t)
          (norm_nonneg _) (by positivity))
      dsimp [C]; linarith
    obtain ⟨hduhamel_hs, hduhamel_le⟩ := hilbertSchmidtNorm_lieOdeFlow_sub_le hK₁_cont
      (fun _ ↦ isSkewAdjoint_rankTwoSkewOp _ _) hK₀_cont
      (fun _ ↦ isSkewAdjoint_rankTwoSkewOp _ _) hT.le hC_nonneg hK_diff
    have hTC_lt : T * C < ε / 2 := by
      have hle : T * C ≤ T * (4 * (M : ℝ) * B * U * δ₀) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hδ_le_δ₀ (by positivity)) hT.le
      have heq : T * (4 * (M : ℝ) * B * U * δ₀) = ε / 4 := by
        dsimp [δ₀]
        field_simp [hT.ne', (Nat.cast_pos.mpr hM_pos).ne', hB_pos.ne', hU_pos.ne']; ring
      linarith
    refine ⟨α, β, ?_⟩; dsimp only; let Q_T := lieOdeFlow K₁ T; let Q_0 := lieOdeFlow K₀ T
    change (Q_T - Q).IsHilbertSchmidt ∧ (Q_T - Q).hilbertSchmidtNorm < ε
    have hQ0_hs : (Q_0 - Q).IsHilbertSchmidt := by rw [show Q_0 = _ from hflow₀]; exact hHS_fin
    have hQ0_lt : (Q_0 - Q).hilbertSchmidtNorm < ε / 2 := by
      rw [show Q_0 = _ from hflow₀]; exact hlt_fin
    rw [show Q_T - Q = (Q_T - Q_0) + (Q_0 - Q) by abel]; refine ⟨hduhamel_hs.add hQ0_hs, ?_⟩
    linarith [ContinuousLinearMap.hilbertSchmidtNorm_add_le
      (Q_T - Q_0) (Q_0 - Q) (exists_hilbertBasis ℝ H).choose_spec.choose hduhamel_hs]

/-- **Non-degenerate infinite-dimensional witness**: on `ℓ²(ℕ, ℝ) = lp (fun _ : ℕ ↦ ℝ) 2`, there
exists a genuine non-identity operator `Q ∈ soHS (lp (fun _ : ℕ ↦ ℝ) 2)` (`Q ≠ 1`). -/
theorem exists_mem_soHS_ne_one_l2Nat : ∃ Q ∈ soHS (lp (fun _ : ℕ ↦ ℝ) 2), Q ≠ 1 := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : H := lp.single 2 0 (1 : ℝ); let e₁ : H := lp.single 2 1 (1 : ℝ)
  have he_sq (i : ℕ) : ⟪(lp.single 2 i (1 : ℝ) : H), lp.single 2 i (1 : ℝ)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by rw [lp.inner_single_left]; simp [e₁]
  let K : H →L[ℝ] H := rankTwoSkewOp ((Real.pi / 2) • e₀) e₁; let Q : H →L[ℝ] H := NormedSpace.exp K
  refine ⟨Q, mem_soHS_iff.mpr ⟨K, isSkewAdjoint_rankTwoSkewOp _ _,
    isHilbertSchmidt_rankTwoSkewOp _ _, rfl⟩, ?_⟩
  have hKe₀ : K e₀ = -(Real.pi / 2) • e₁ := by
    dsimp [K]; rw [rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real, he_sq 0,
      real_inner_comm e₀ e₁, he₀₁]; simp [neg_smul]
  have hKe₁ : K e₁ = (Real.pi / 2) • e₀ := by
    dsimp [K]; rw [rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real, he_sq 1, he₀₁]; simp
  let y : ℝ → H := fun t ↦ Real.sin ((Real.pi / 2) * t) • e₀ + Real.cos ((Real.pi / 2) * t) • e₁
  let z : ℝ → H := fun t ↦ lieOdeFlow (fun _ ↦ K) t e₁
  have hy_deriv (t : ℝ) : HasDerivAt y (K (y t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (Real.pi / 2) * s) (Real.pi / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
    have hsin : HasDerivAt (fun s ↦ Real.sin ((Real.pi / 2) * s) • e₀)
        ((Real.cos ((Real.pi / 2) * t) * (Real.pi / 2)) • e₀) t := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_sin _).comp t hlin).smul_const e₀
    have hcos : HasDerivAt (fun s ↦ Real.cos ((Real.pi / 2) * s) • e₁)
        ((-(Real.sin ((Real.pi / 2) * t) * (Real.pi / 2))) • e₁) t := by
      simpa [Function.comp_def, neg_mul] using ((Real.hasDerivAt_cos _).comp t hlin).smul_const e₁
    convert hsin.add hcos using 1; dsimp [y]
    rw [map_add, map_smul, map_smul, hKe₀, hKe₁, smul_smul, smul_smul,
      show Real.sin (Real.pi / 2 * t) * -(Real.pi / 2) =
        -(Real.sin (Real.pi / 2 * t) * (Real.pi / 2)) by ring, add_comm]
  have hz_deriv (t : ℝ) : HasDerivAt z (K (z t)) t :=
    (ContinuousLinearMap.apply ℝ H e₁).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_lieOdeFlow continuous_const t)
  let E : ℝ → ℝ := fun t ↦ ⟪z t - y t, z t - y t⟫_ℝ
  have hE_deriv (t : ℝ) : HasDerivAt E 0 t := by
    have h1 := ((hz_deriv t).sub (hy_deriv t)).inner ℝ ((hz_deriv t).sub (hy_deriv t))
    dsimp only [Pi.sub_apply] at h1; convert h1 using 1
    rw [(map_sub K (z t) (y t)).symm, real_inner_comm (K (z t - y t)),
      (isSkewAdjoint_rankTwoSkewOp _ _).inner_self_eq_zero _, zero_add]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hE_deriv t)
    (a := 0) (b := 1) intervalIntegrable_const; rw [intervalIntegral.integral_zero] at hint
  have hz1 : z 1 = y 1 := sub_eq_zero.mp (inner_self_eq_zero.mp
    ((show E 1 = E 0 by linarith).trans (by simp [E, z, y])))
  have hQe₁ : Q e₁ = e₀ := by
    rw [show Q e₁ = z 1 by dsimp [z, Q]; rw [lieOdeFlow_const, one_smul], hz1]; simp [y]
  intro hQ1; have hcoord := congrArg (fun x : H ↦ (x : ℕ → ℝ) 0)
    (by simpa [hQe₁] using (congrArg (fun T : H →L[ℝ] H ↦ T e₁) hQ1).symm : e₁ = e₀)
  simp [e₀, e₁] at hcoord
end UnitaryDuhamelAndSpacetimeDensity
end Papers.arxiv_2605_19959
