module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.FiniteDimAndCStarDuality
public import Papers.arxiv_2608_16395.BoundedOperatorSystem
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Self-Duality of `B(H)` for Separable Hilbert Spaces

Formalization of Section 3.2 (Theorem 3.1 `\label{thm:bh}`, `duality.tex` lines 451–484) from
Markus Dannemüller and Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`):
- `Papers.arxiv_2608_16395.operatorSystemDuality_boundedOperators_self`: for a separable complex
  Hilbert space `H`, `boundedOperatorsOpSys H` is in operator system duality with itself via a
  positive trace-class weight operator `ρ` with dense range.

## Source correspondence

- `duality.tex`, Section 3.2 (`\label{thm:bh}`, lines 451–484).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Function MeasureTheory Set TensorProduct

namespace Papers.arxiv_2608_16395

section BoundedOperatorsSeparable

private theorem countable_of_orthonormal_of_separableSpace {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] {v : ι → H}
    (hv : Orthonormal ℂ v) : Countable ι := by
  have hdisj : (Set.univ : Set ι).PairwiseDisjoint fun i ↦ Metric.ball (v i) (1 / 2) := by
    intro i _ j _ hij
    refine Metric.ball_disjoint_ball ?_
    have hnorm_sq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hij]; simp; norm_num
    have hdist : 1 ≤ dist (v i) (v j) := by
      rw [dist_eq_norm]; nlinarith [norm_nonneg (v i - v j)]
    linarith
  exact Set.countable_univ_iff.mp (hdisj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
    fun i _ ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

private def hilbertWeightDiag {ι : Type*} (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_le : ∀ i, w i ≤ 1) : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  have hmem : ∀ f : lp (fun _ : ι ↦ ℂ) 2, Memℓp (fun i ↦ (w i : ℂ) * f i) 2 := fun f ↦ by
    rw [memℓp_gen_iff (by norm_num)]
    refine ((lp.memℓp f).summable (by norm_num)).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun i ↦ ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn i),
      ENNReal.toReal_ofNat]
    rw [Real.rpow_two, Real.rpow_two, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hw_nn i) (hw_le i))
  let L : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨fun i ↦ (w i : ℂ) * f i, hmem f⟩
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]; rfl
      map_smul' := fun _ _ ↦ by ext i; simp; ring }
  LinearMap.mkContinuous L 1 (fun f ↦ by
    have h1 : ‖L f‖ ^ (2 : ℝ) = ∑' i, ‖(L f) i‖ ^ (2 : ℝ) := by
      simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (L f)
    have h2 : ‖f‖ ^ (2 : ℝ) = ∑' i, ‖f i‖ ^ (2 : ℝ) := by
      simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_natCast ‖f‖ 2, Nat.cast_ofNat, h1, h2]
    have hle : ∀ i, ‖(L f) i‖ ^ (2 : ℝ) ≤ ‖f i‖ ^ (2 : ℝ) := fun i ↦ by
      change ‖(w i : ℂ) * f i‖ ^ (2 : ℝ) ≤ ‖f i‖ ^ (2 : ℝ)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn i)]
      rw [Real.rpow_two, Real.rpow_two, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hw_nn i) (hw_le i))
    exact Summable.tsum_le_tsum hle
      (((lp.memℓp f).summable (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity) hle)
      ((lp.memℓp f).summable (by norm_num)))

private def hilbertWeightOp {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (b : HilbertBasis ι ℂ K) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_le : ∀ i, w i ≤ 1) : K →L[ℂ] K :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((hilbertWeightDiag w hw_nn hw_le).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma hilbertWeightOp_apply_vec {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1) (x : K) :
    hilbertWeightOp b w hw_nn hw_le x =
      b.repr.symm (hilbertWeightDiag w hw_nn hw_le (b.repr x)) := rfl

private lemma hilbertWeightOp_apply {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1) (i : ι) :
    hilbertWeightOp b w hw_nn hw_le (b i) = (w i : ℂ) • b i := by
  classical
  have h1 : b.repr (b i) = lp.single 2 i 1 := by
    ext j; rw [b.repr_apply_apply, lp.coeFn_single, Pi.single_apply]
    by_cases hj : j = i
    · subst hj; simp [b.orthonormal.1]
    · simp only [hj, ↓reduceIte]
      exact b.orthonormal.2 hj
  have h2 : hilbertWeightOp b w hw_nn hw_le (b i) = b.repr.symm ((w i : ℂ) • lp.single 2 i 1) := by
    rw [hilbertWeightOp_apply_vec]
    congr 1; ext j
    dsimp [hilbertWeightDiag]
    rw [h1, lp.coeFn_single, Pi.single_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h2, map_smul, b.repr_symm_single]

private lemma hilbertWeightOp_isSelfAdjoint {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1) :
    IsSelfAdjoint (hilbertWeightOp b w hw_nn hw_le) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪hilbertWeightOp b w hw_nn hw_le x, y⟫_ℂ = ⟪x, hilbertWeightOp b w hw_nn hw_le y⟫_ℂ
  rw [hilbertWeightOp_apply_vec, hilbertWeightOp_apply_vec,
    ← b.repr.inner_map_map, ← b.repr.inner_map_map,
    b.repr.apply_symm_apply, b.repr.apply_symm_apply,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  dsimp [hilbertWeightDiag]
  change ⟪(w i : ℂ) * b.repr x i, b.repr y i⟫_ℂ = ⟪b.repr x i, (w i : ℂ) * b.repr y i⟫_ℂ
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma hilbertWeightOp_inner_basis {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1) (i : ι) (x : K) :
    ⟪b i, hilbertWeightOp b w hw_nn hw_le x⟫_ℂ = (w i : ℂ) * b.repr x i := by
  have hsym : ⟪hilbertWeightOp b w hw_nn hw_le (b i), x⟫_ℂ =
      ⟪b i, hilbertWeightOp b w hw_nn hw_le x⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (hilbertWeightOp_isSelfAdjoint b w hw_nn hw_le) (b i) x
  have h1 : ⟪hilbertWeightOp b w hw_nn hw_le (b i), x⟫_ℂ = (w i : ℂ) * ⟪b i, x⟫_ℂ := by
    rw [hilbertWeightOp_apply, inner_smul_left, Complex.conj_ofReal]
  have h2 : b.repr x i = ⟪b i, x⟫_ℂ := b.repr_apply_apply x i
  rw [← hsym, h1, h2]

private lemma hilbertWeightOp_denseRange {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_le : ∀ i, w i ≤ 1) :
    DenseRange (hilbertWeightOp b w (fun i ↦ (hw_pos i).le) hw_le) := by
  classical
  let T := hilbertWeightOp b w (fun i ↦ (hw_pos i).le) hw_le
  have hcl : (LinearMap.range (T : K →ₗ[ℂ] K)).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← b.dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    refine ⟨((w i)⁻¹ : ℂ) • b i, ?_⟩
    change T (((w i)⁻¹ : ℂ) • b i) = b i
    rw [map_smul, hilbertWeightOp_apply, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hw_pos i).ne'), one_smul]
  intro x
  have hx : x ∈ (LinearMap.range (T : K →ₗ[ℂ] K)).topologicalClosure := by rw [hcl]; trivial
  change x ∈ closure ((LinearMap.range (T : K →ₗ[ℂ] K) : Submodule ℂ K) : Set K) at hx
  rw [LinearMap.coe_range] at hx
  exact hx

private def traceClassPairingOfBasis {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1) (hw_sum : Summable w) :
    selfAdjoint (K →L[ℂ] K) →ₗ[ℝ] selfAdjoint (K →L[ℂ] K) →ₗ[ℝ] ℝ :=
  let ρ := hilbertWeightOp b w hw_nn hw_le
  have hsum : ∀ A B : K →L[ℂ] K,
      Summable fun i ↦ w i * (⟪b i, (A * ρ * B) (b i)⟫_ℂ).re := fun A B ↦
    (hw_sum.mul_left ‖A * ρ * B‖).of_norm_bounded fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn i), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hw_nn i)
      calc |(⟪b i, (A * ρ * B) (b i)⟫_ℂ).re| ≤ ‖⟪b i, (A * ρ * B) (b i)⟫_ℂ‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖b i‖ * ‖(A * ρ * B) (b i)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖A * ρ * B‖ * 1) := by
            rw [b.orthonormal.1 i]; exact mul_le_mul_of_nonneg_left
              (by simpa [b.orthonormal.1 i] using (A * ρ * B).le_opNorm (b i)) zero_le_one
        _ = ‖A * ρ * B‖ := by ring
  { toFun := fun a ↦
      { toFun := fun c ↦ ∑' i, w i * (⟪b i, ((a : K →L[ℂ] K) * ρ * (c : K →L[ℂ] K)) (b i)⟫_ℂ).re
        map_add' := fun _ _ ↦ by
          simp only [AddSubgroup.coe_add, mul_add, add_apply, inner_add_right,
            Complex.add_re, mul_add]
          exact (hsum _ _).tsum_add (hsum _ _)
        map_smul' := fun r _ ↦ by
          have hsmul : ∀ v : K, r • v = (r : ℂ) • v :=
            fun v ↦ (IsScalarTower.algebraMap_smul ℂ r v).symm
          simp only [selfAdjoint.val_smul, mul_smul_comm, smul_apply, RingHom.id_apply,
            hsmul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, smul_eq_mul]
          rw [← tsum_mul_left]
          exact tsum_congr fun i ↦ by ring }
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [AddSubgroup.coe_add, add_mul, add_apply, inner_add_right,
        Complex.add_re, mul_add]
      exact (hsum _ _).tsum_add (hsum _ _)
    map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by
      have hsmul : ∀ v : K, r • v = (r : ℂ) • v :=
        fun v ↦ (IsScalarTower.algebraMap_smul ℂ r v).symm
      simp only [LinearMap.coe_mk, AddHom.coe_mk, selfAdjoint.val_smul,
        smul_mul_assoc, smul_apply, RingHom.id_apply, LinearMap.smul_apply,
        hsmul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, smul_eq_mul]
      rw [← tsum_mul_left]
      exact tsum_congr fun i ↦ by ring }

private lemma traceClassPairingOfBasis_symm {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1) (hw_sum : Summable w)
    (a c : selfAdjoint (K →L[ℂ] K)) :
    traceClassPairingOfBasis b w hw_nn hw_le hw_sum a c =
      traceClassPairingOfBasis b w hw_nn hw_le hw_sum c a := by
  dsimp [traceClassPairingOfBasis]; refine tsum_congr fun i ↦ ?_; congr 1
  have hρ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (hilbertWeightOp_isSelfAdjoint b w hw_nn hw_le)
  have ha := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp a.2
  have hc := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp c.2
  have h1 : ⟪b i, ((a : K →L[ℂ] K) * hilbertWeightOp b w hw_nn hw_le * (c : K →L[ℂ] K)) (b i)⟫_ℂ =
      ⟪((c : K →L[ℂ] K) * hilbertWeightOp b w hw_nn hw_le * (a : K →L[ℂ] K)) (b i), b i⟫_ℂ := by
    calc ⟪b i, (a : K →L[ℂ] K) (hilbertWeightOp b w hw_nn hw_le ((c : K →L[ℂ] K) (b i)))⟫_ℂ
        = ⟪(a : K →L[ℂ] K) (b i), hilbertWeightOp b w hw_nn hw_le ((c : K →L[ℂ] K) (b i))⟫_ℂ :=
            (ha (b i) _).symm
      _ = ⟪hilbertWeightOp b w hw_nn hw_le ((a : K →L[ℂ] K) (b i)), (c : K →L[ℂ] K) (b i)⟫_ℂ :=
            (hρ _ _).symm
      _ = ⟪(c : K →L[ℂ] K) (hilbertWeightOp b w hw_nn hw_le ((a : K →L[ℂ] K) (b i))), b i⟫_ℂ :=
            (hc _ (b i)).symm
  rw [h1, ← inner_conj_symm, Complex.conj_re]

private lemma traceClassPairingOfBasis_nonneg {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1) (hw_sum : Summable w)
    {a c : selfAdjoint (K →L[ℂ] K)} (ha : 0 ≤ (a : K →L[ℂ] K)) (hc : 0 ≤ (c : K →L[ℂ] K)) :
    0 ≤ traceClassPairingOfBasis b w hw_nn hw_le hw_sum a c := by
  let ρ := hilbertWeightOp b w hw_nn hw_le
  have hρ_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (hilbertWeightOp_isSelfAdjoint b w hw_nn hw_le)
  let s : K →L[ℂ] K := CFC.sqrt (a : K →L[ℂ] K)
  have hs_sym : ∀ u v : K, ⟪s u, v⟫_ℂ = ⟪u, s v⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (by dsimp [s]; cfc_tac)
  have hss : s * s = (a : K →L[ℂ] K) := CFC.sqrt_mul_sqrt_self (a : K →L[ℂ] K) ha
  let F : ι × ι → ℂ := fun ij ↦
    ⟪(s * ρ) (b ij.1), b ij.2⟫_ℂ * ⟪b ij.2, (s * ρ * (c : K →L[ℂ] K)) (b ij.1)⟫_ℂ
  have hterm : ∀ i : ι,
      w i * (⟪b i, ((a : K →L[ℂ] K) * ρ * (c : K →L[ℂ] K)) (b i)⟫_ℂ).re =
      (∑' j : ι, F (i, j)).re := fun i ↦ by
    have hi1 : (w i : ℂ) * ⟪b i, ((a : K →L[ℂ] K) * ρ * (c : K →L[ℂ] K)) (b i)⟫_ℂ =
        ⟪(s * ρ) (b i), (s * ρ * (c : K →L[ℂ] K)) (b i)⟫_ℂ := by
      rw [← hss]
      calc (w i : ℂ) * ⟪b i, s (s (ρ ((c : K →L[ℂ] K) (b i))))⟫_ℂ
          = ⟪(w i : ℂ) • b i, s (s (ρ ((c : K →L[ℂ] K) (b i))))⟫_ℂ := by
              rw [inner_smul_left, Complex.conj_ofReal]
        _ = ⟪ρ (b i), s (s (ρ ((c : K →L[ℂ] K) (b i))))⟫_ℂ := by
              rw [← hilbertWeightOp_apply b w hw_nn hw_le i]
        _ = ⟪s (ρ (b i)), s (ρ ((c : K →L[ℂ] K) (b i)))⟫_ℂ :=
              (hs_sym _ _).symm
    have hre_mul : w i * (⟪b i, ((a : K →L[ℂ] K) * ρ * (c : K →L[ℂ] K)) (b i)⟫_ℂ).re =
        ((w i : ℂ) * ⟪b i, ((a : K →L[ℂ] K) * ρ * (c : K →L[ℂ] K)) (b i)⟫_ℂ).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_mul, hi1, ← b.tsum_inner_mul_inner]
  have hF_sum : Summable F := by
    let T := s * ρ * (c : K →L[ℂ] K)
    have hnorm_inner : ∀ (u : K) (j : ι), (⟪u, b j⟫_ℂ * ⟪b j, u⟫_ℂ).re = ‖⟪u, b j⟫_ℂ‖ ^ 2 := by
      intro u j
      rw [← inner_conj_symm u (b j), RCLike.conj_mul, RCLike.norm_conj]
      norm_cast
    have hnorm_inner' : ∀ (u : K) (j : ι), (⟪u, b j⟫_ℂ * ⟪b j, u⟫_ℂ).re = ‖⟪b j, u⟫_ℂ‖ ^ 2 := by
      intro u j
      rw [hnorm_inner, ← inner_conj_symm (b j) u, RCLike.norm_conj]
    let G : ι × ι → ℝ := fun ij ↦
      (w ij.1 / 2) * (‖⟪s (b ij.1), b ij.2⟫_ℂ‖ ^ 2 + ‖⟪b ij.2, T (b ij.1)⟫_ℂ‖ ^ 2)
    have hG_nonneg : ∀ ij : ι × ι, 0 ≤ G ij := fun ij ↦
      mul_nonneg (div_nonneg (hw_nn ij.1) zero_le_two) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hG_row_sum : ∀ i : ι, Summable fun j : ι ↦ G (i, j) := fun i ↦ by
      have hs1 : Summable fun j : ι ↦ ‖⟪s (b i), b j⟫_ℂ‖ ^ 2 := by
        simp_rw [← hnorm_inner]
        exact Complex.reCLM.summable (b.summable_inner_mul_inner (s (b i)) (s (b i)))
      have hs2 : Summable fun j : ι ↦ ‖⟪b j, T (b i)⟫_ℂ‖ ^ 2 := by
        simp_rw [← hnorm_inner']
        exact Complex.reCLM.summable (b.summable_inner_mul_inner (T (b i)) (T (b i)))
      exact (hs1.add hs2).mul_left (w i / 2)
    have hG_tsum_bound : ∀ i : ι,
        ∑' j : ι, G (i, j) ≤ (w i / 2) * (‖s‖ ^ 2 + ‖T‖ ^ 2) := fun i ↦ by
      have hs1 : ∑' j : ι, ‖⟪s (b i), b j⟫_ℂ‖ ^ 2 = ‖s (b i)‖ ^ 2 := by
        have h := congrArg Complex.re (b.tsum_inner_mul_inner (s (b i)) (s (b i)))
        rw [← Complex.reCLM_apply,
          Complex.reCLM.map_tsum (b.summable_inner_mul_inner (s (b i)) (s (b i)))] at h
        simp_rw [Complex.reCLM_apply, hnorm_inner] at h
        rw [inner_self_eq_norm_sq_to_K] at h
        norm_cast at h
      have hs2 : ∑' j : ι, ‖⟪b j, T (b i)⟫_ℂ‖ ^ 2 = ‖T (b i)‖ ^ 2 := by
        have h := congrArg Complex.re (b.tsum_inner_mul_inner (T (b i)) (T (b i)))
        rw [← Complex.reCLM_apply,
          Complex.reCLM.map_tsum (b.summable_inner_mul_inner (T (b i)) (T (b i)))] at h
        simp_rw [Complex.reCLM_apply, hnorm_inner'] at h
        rw [inner_self_eq_norm_sq_to_K] at h
        norm_cast at h
      have hs1_sum : Summable fun j : ι ↦ ‖⟪s (b i), b j⟫_ℂ‖ ^ 2 := by
        simp_rw [← hnorm_inner]
        exact Complex.reCLM.summable (b.summable_inner_mul_inner (s (b i)) (s (b i)))
      have hs2_sum : Summable fun j : ι ↦ ‖⟪b j, T (b i)⟫_ℂ‖ ^ 2 := by
        simp_rw [← hnorm_inner']
        exact Complex.reCLM.summable (b.summable_inner_mul_inner (T (b i)) (T (b i)))
      dsimp [G]
      rw [tsum_mul_left, hs1_sum.tsum_add hs2_sum, hs1, hs2]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (div_nonneg (hw_nn i) zero_le_two)
      · calc ‖s (b i)‖ ^ 2 ≤ (‖s‖ * ‖b i‖) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (by positivity)]; exact s.le_opNorm _)
          _ = ‖s‖ ^ 2 := by rw [b.orthonormal.1 i]; ring
      · calc ‖T (b i)‖ ^ 2 ≤ (‖T‖ * ‖b i‖) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (by positivity)]; exact T.le_opNorm _)
          _ = ‖T‖ ^ 2 := by rw [b.orthonormal.1 i]; ring
    have hG_sum : Summable G := by
      rw [summable_prod_of_nonneg hG_nonneg]
      refine ⟨hG_row_sum, ?_⟩
      have hdom : Summable fun i : ι ↦ (w i / 2) * (‖s‖ ^ 2 + ‖T‖ ^ 2) :=
        (hw_sum.div_const 2).mul_right (‖s‖ ^ 2 + ‖T‖ ^ 2)
      exact hdom.of_nonneg_of_le (fun i ↦ tsum_nonneg fun j ↦ hG_nonneg (i, j)) hG_tsum_bound
    refine hG_sum.of_norm_bounded fun ij ↦ ?_
    have h1 : ‖⟪(s * ρ) (b ij.1), b ij.2⟫_ℂ‖ = w ij.1 * ‖⟪s (b ij.1), b ij.2⟫_ℂ‖ := by
      change ‖⟪s (ρ (b ij.1)), b ij.2⟫_ℂ‖ = _
      rw [hilbertWeightOp_apply, map_smul, inner_smul_left, norm_mul, Complex.conj_ofReal,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn ij.1)]
    calc ‖F ij‖ = ‖⟪(s * ρ) (b ij.1), b ij.2⟫_ℂ‖ * ‖⟪b ij.2, T (b ij.1)⟫_ℂ‖ := norm_mul _ _
      _ = (w ij.1 / 2) * (2 * ‖⟪s (b ij.1), b ij.2⟫_ℂ‖ * ‖⟪b ij.2, T (b ij.1)⟫_ℂ‖) := by
          rw [h1]; ring
      _ ≤ (w ij.1 / 2) * (‖⟪s (b ij.1), b ij.2⟫_ℂ‖ ^ 2 + ‖⟪b ij.2, T (b ij.1)⟫_ℂ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (two_mul_le_add_sq _ _) (div_nonneg (hw_nn ij.1) zero_le_two)
  have hreF_sum : Summable fun ij : ι × ι ↦ Complex.reCLM (F ij) := Complex.reCLM.summable hF_sum
  have hρ_sym' : ∀ u v : K, ⟪ρ u, v⟫_ℂ = ⟪u, ρ v⟫_ℂ := hρ_sym
  have hc_sym' : ∀ u v : K, ⟪(c : K →L[ℂ] K) u, v⟫_ℂ = ⟪u, (c : K →L[ℂ] K) v⟫_ℂ := by
    intro u v
    have hadj : ContinuousLinearMap.adjoint (c : K →L[ℂ] K) = (c : K →L[ℂ] K) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact c.2.star_eq
    calc ⟪(c : K →L[ℂ] K) u, v⟫_ℂ = ⟪ContinuousLinearMap.adjoint (c : K →L[ℂ] K) u, v⟫_ℂ := by
            rw [hadj]
      _ = ⟪u, (c : K →L[ℂ] K) v⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
  change 0 ≤ ∑' i : ι, w i * (⟪b i, ((a : K →L[ℂ] K) * ρ * (c : K →L[ℂ] K)) (b i)⟫_ℂ).re
  simp_rw [hterm, ← Complex.reCLM_apply, Complex.reCLM.map_tsum (hF_sum.prod_factor _)]
  rw [← Summable.tsum_comm' hreF_sum (fun i ↦ hreF_sum.prod_factor i)
    (fun j ↦ hreF_sum.prod_symm.prod_factor j)]
  refine tsum_nonneg fun j ↦ ?_
  have hcol : ∑' i : ι, F (i, j) = ⟪(ρ * s) (b j), (c : K →L[ℂ] K) ((ρ * s) (b j))⟫_ℂ := by
    have hswap : ∀ i : ι, F (i, j) =
        ⟪((c : K →L[ℂ] K) * ρ * s) (b j), b i⟫_ℂ * ⟪b i, (ρ * s) (b j)⟫_ℂ := fun i ↦ by
      change ⟪s (ρ (b i)), b j⟫_ℂ * ⟪b j, s (ρ ((c : K →L[ℂ] K) (b i)))⟫_ℂ =
        ⟪(c : K →L[ℂ] K) (ρ (s (b j))), b i⟫_ℂ * ⟪b i, ρ (s (b j))⟫_ℂ
      conv_lhs =>
        rw [hs_sym (ρ (b i)) (b j), hρ_sym' (b i) (s (b j)),
          ← hs_sym (b j) (ρ ((c : K →L[ℂ] K) (b i))),
          ← hρ_sym' (s (b j)) ((c : K →L[ℂ] K) (b i)),
          ← hc_sym' (ρ (s (b j))) (b i), mul_comm]
    simp_rw [hswap]; rw [b.tsum_inner_mul_inner]
    change ⟪(c : K →L[ℂ] K) (ρ (s (b j))), ρ (s (b j))⟫_ℂ =
      ⟪ρ (s (b j)), (c : K →L[ℂ] K) (ρ (s (b j)))⟫_ℂ
    exact hc_sym' _ _
  have hcol_sum : Summable fun i : ι ↦ F (i, j) := hF_sum.prod_symm.prod_factor j
  have hre_col : (∑' i : ι, Complex.reCLM (F (i, j))) = (∑' i : ι, F (i, j)).re := by
    rw [← Complex.reCLM.map_tsum hcol_sum]; rfl
  rw [hre_col, hcol]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive.mp hc).re_inner_nonneg_right _)

private lemma traceClassPairingOfBasis_converse {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_le : ∀ i, w i ≤ 1) (hw_sum : Summable w)
    {a : selfAdjoint (K →L[ℂ] K)}
    (ha : ∀ c : selfAdjoint (K →L[ℂ] K), 0 ≤ (c : K →L[ℂ] K) →
      0 ≤ traceClassPairingOfBasis b w (fun i ↦ (hw_pos i).le) hw_le hw_sum a c) :
    0 ≤ (a : K →L[ℂ] K) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨a.2, fun h ↦ ?_⟩
  by_contra hneg
  have hsym : ∀ u v : K, ⟪(a : K →L[ℂ] K) u, v⟫_ℂ = ⟪u, (a : K →L[ℂ] K) v⟫_ℂ := by
    intro u v
    have hadj : ContinuousLinearMap.adjoint (a : K →L[ℂ] K) = (a : K →L[ℂ] K) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact a.2.star_eq
    calc ⟪(a : K →L[ℂ] K) u, v⟫_ℂ = ⟪ContinuousLinearMap.adjoint (a : K →L[ℂ] K) u, v⟫_ℂ := by
            rw [hadj]
      _ = ⟪u, (a : K →L[ℂ] K) v⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
  have him : (⟪(a : K →L[ℂ] K) h, h⟫_ℂ).im = 0 := by
    have h1 : (⟪(a : K →L[ℂ] K) h, h⟫_ℂ).im = (⟪h, (a : K →L[ℂ] K) h⟫_ℂ).im :=
      congrArg Complex.im (hsym h h)
    rw [← inner_conj_symm h ((a : K →L[ℂ] K) h), Complex.conj_im] at h1
    linarith
  have hre_neg : (⟪(a : K →L[ℂ] K) h, h⟫_ℂ).re < 0 := by
    rw [Complex.nonneg_iff, not_and] at hneg; exact lt_of_not_ge fun hge ↦ hneg hge him.symm
  let ρ := hilbertWeightOp b w (fun i ↦ (hw_pos i).le) hw_le
  obtain ⟨x, hx⟩ := (hilbertWeightOp_denseRange b w hw_pos hw_le).exists_mem_open
    (isOpen_lt (Complex.continuous_re.comp (a.1.continuous.inner continuous_id)) continuous_const)
    ⟨h, hre_neg⟩
  let c₀ : K →L[ℂ] K := InnerProductSpace.rankOne ℂ x x
  have hc₀_pos : 0 ≤ c₀ := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (InnerProductSpace.isPositive_rankOne_self x)
  have hc₀_sa : IsSelfAdjoint c₀ :=
    ((ContinuousLinearMap.isPositive_iff' c₀).mp (InnerProductSpace.isPositive_rankOne_self x)).1
  have hpair : traceClassPairingOfBasis b w (fun i ↦ (hw_pos i).le) hw_le hw_sum a ⟨c₀, hc₀_sa⟩ =
      (⟪(a : K →L[ℂ] K) (ρ x), ρ x⟫_ℂ).re := by
    dsimp [traceClassPairingOfBasis]
    have hterm : ∀ i : ι,
        w i * (⟪b i, ((a : K →L[ℂ] K) * ρ * c₀) (b i)⟫_ℂ).re =
        (⟪ρ x, b i⟫_ℂ * ⟪b i, (a : K →L[ℂ] K) (ρ x)⟫_ℂ).re := fun i ↦ by
      have h1 : (w i : ℂ) * ⟪b i, ((a : K →L[ℂ] K) * ρ * c₀) (b i)⟫_ℂ =
          ⟪ρ x, b i⟫_ℂ * ⟪b i, (a : K →L[ℂ] K) (ρ x)⟫_ℂ := by
        change (w i : ℂ) * ⟪b i, (a : K →L[ℂ] K) (ρ (c₀ (b i)))⟫_ℂ = _
        simp only [c₀, InnerProductSpace.rankOne_apply, map_smul, inner_smul_right]
        have hρ_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (hilbertWeightOp_isSelfAdjoint b w (fun i ↦ (hw_pos i).le) hw_le)
        calc (w i : ℂ) * (⟪x, b i⟫_ℂ * ⟪b i, (a : K →L[ℂ] K) (ρ x)⟫_ℂ)
            = ⟪x, (w i : ℂ) • b i⟫_ℂ * ⟪b i, (a : K →L[ℂ] K) (ρ x)⟫_ℂ := by
                rw [inner_smul_right]; ring
          _ = ⟪ρ x, b i⟫_ℂ * ⟪b i, (a : K →L[ℂ] K) (ρ x)⟫_ℂ := by
                have h2 : ⟪x, ρ (b i)⟫_ℂ = ⟪ρ x, b i⟫_ℂ := (hρ_sym x (b i)).symm
                rw [← hilbertWeightOp_apply b w (fun i ↦ (hw_pos i).le) hw_le i, h2]
      rw [← h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsum_eq : (∑' i : ι, w i * (⟪b i, ((a : K →L[ℂ] K) * ρ * c₀) (b i)⟫_ℂ).re) =
        ∑' i : ι, (⟪ρ x, b i⟫_ℂ * ⟪b i, (a : K →L[ℂ] K) (ρ x)⟫_ℂ).re := tsum_congr hterm
    rw [hsum_eq]
    simp_rw [← Complex.reCLM_apply]
    rw [← Complex.reCLM.map_tsum (b.summable_inner_mul_inner (ρ x) ((a : K →L[ℂ] K) (ρ x))),
      Complex.reCLM_apply, b.tsum_inner_mul_inner, hsym (ρ x) (ρ x)]
    rfl
  change (⟪(a : K →L[ℂ] K) (ρ x), ρ x⟫_ℂ).re < 0 at hx
  linarith [ha ⟨c₀, hc₀_sa⟩ hc₀_pos, hx]

private lemma memℓp_fin {m : ℕ} {H : Type*} [NormedAddCommGroup H] (f : Fin m → H) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact Summable.of_finite

private def lpFinProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℕ) (j : Fin m) : lp (fun _ : Fin m ↦ H) 2 →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) f j)

private def matToLpOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (m : ℕ) :
    CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H) ≃⋆ₐ[ℂ]
      (lp (fun _ : Fin m ↦ H) 2 →L[ℂ] lp (fun _ : Fin m ↦ H) 2) where
  toFun M :=
    let L : lp (fun _ : Fin m ↦ H) 2 →ₗ[ℂ] lp (fun _ : Fin m ↦ H) 2 :=
      { toFun := fun f ↦ ⟨fun j ↦ ∑ k : Fin m, M j k (f k), memℓp_fin _⟩
        map_add' := fun _ _ ↦ by ext j; simp [map_add, Finset.sum_add_distrib]; rfl
        map_smul' := fun _ _ ↦ by ext j; simp [map_smul, Finset.smul_sum] }
    LinearMap.mkContinuous L ((m : ℝ) * ((m : ℝ) * ‖M‖))
      (fun f ↦ by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hf0 : f = 0 := by ext j; exact j.elim0
          subst hf0; rw [map_zero]; simp
        · have hnorm_sq : ‖L f‖ ^ (2 : ℝ) = ∑ j : Fin m, ‖(L f) j‖ ^ (2 : ℝ) := by
            simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (L f)
          rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)),
            ← Real.rpow_two ‖L f‖, hnorm_sq]
          have hrow : ∀ j : Fin m, ‖∑ k : Fin m, M j k (f k)‖ ≤ (m : ℝ) * ‖M‖ * ‖f‖ := fun j ↦ by
            calc ‖∑ k : Fin m, M j k (f k)‖ ≤ ∑ k : Fin m, ‖M j k (f k)‖ := norm_sum_le _ _
              _ ≤ ∑ _ : Fin m, ‖M‖ * ‖f‖ := Finset.sum_le_sum fun k _ ↦
                  ((M j k).le_opNorm (f k)).trans (mul_le_mul CStarMatrix.norm_entry_le_norm
                    (lp.norm_apply_le_norm (by norm_num) f k) (norm_nonneg _) (norm_nonneg _))
              _ = (m : ℝ) * ‖M‖ * ‖f‖ := by simp [mul_assoc]
          calc ∑ j : Fin m, ‖(L f) j‖ ^ (2 : ℝ)
              ≤ ∑ _ : Fin m, ((m : ℝ) * ‖M‖ * ‖f‖) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.rpow_two]
                have h0 : -((m : ℝ) * ‖M‖ * ‖f‖) ≤ ‖(L f) j‖ :=
                  (neg_nonpos.mpr (by positivity)).trans (norm_nonneg _)
                exact sq_le_sq' h0 (hrow j)
            _ = (m : ℝ) * ((m : ℝ) * ‖M‖ * ‖f‖) ^ 2 := by simp
            _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) * ‖M‖ * ‖f‖) ^ 2 :=
                mul_le_mul_of_nonneg_right (le_self_pow₀ (by exact_mod_cast hm) (by norm_num))
                  (sq_nonneg _)
            _ = ((m : ℝ) * ((m : ℝ) * ‖M‖) * ‖f‖) ^ 2 := by ring)
  invFun T := CStarMatrix.ofMatrix fun j k ↦
    (lpFinProj m j).comp (T.comp (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ H) 2 k))
  left_inv M := by
    refine CStarMatrix.ext fun j k ↦ ContinuousLinearMap.ext fun x ↦ ?_
    change ((lpFinProj m j).comp ((LinearMap.mkContinuous _ _ _).comp
      (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ H) 2 k))) x = M j k x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearMap.mkContinuous_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, lp.singleContinuousLinearMap_apply,
      lp.coeFn_single, Pi.single_apply]
    change ∑ l : Fin m, M j l (if l = k then x else 0) = M j k x
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp
  right_inv T := by
    apply ContinuousLinearMap.ext; intro f; ext j
    have hf : f = ∑ k : Fin m, lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ H) 2 k (f k) := by
      ext l; simp only [lp.coeFn_sum, Finset.sum_apply,
        lp.singleContinuousLinearMap_apply, lp.coeFn_single, Pi.single_apply]
      rw [Finset.sum_eq_single l (fun k _ hkl ↦ by simp [Ne.symm hkl])
        (fun h ↦ absurd (Finset.mem_univ l) h)]; simp
    change ∑ k : Fin m, ((lpFinProj m j).comp
      (T.comp (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ H) 2 k))) (f k) = (T f) j
    conv_rhs => rw [hf, map_sum, lp.coeFn_sum, Finset.sum_apply]
    rfl
  map_mul' M N := by
    apply ContinuousLinearMap.ext; intro f; ext j
    simp only [mul_apply_eq_comp, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, CStarMatrix.mul_apply, sum_apply, map_sum]
    rw [Finset.sum_comm]
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by
    ext j; simp [LinearMap.mkContinuous_apply, Finset.sum_add_distrib]; rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ by
    ext j; simp [LinearMap.mkContinuous_apply, Finset.smul_sum]
  map_star' M := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro f g
    simp only [lp.inner_eq_tsum, tsum_fintype, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, CStarMatrix.star_apply, ContinuousLinearMap.star_eq_adjoint,
      inner_sum, sum_inner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      ContinuousLinearMap.adjoint_inner_left _ _ _

private lemma inner_matToLpOp_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (m : ℕ)
    (M : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)) (f : lp (fun _ : Fin m ↦ H) 2) :
    ⟪matToLpOp (H := H) m M f, f⟫_ℂ =
      ∑ i : Fin m, ∑ j : Fin m, ⟪M i j (lpFinProj m j f), lpFinProj m i f⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlpProj : ∀ g : lp (fun _ : Fin m ↦ H) 2, lpFinProj m i g = g i := fun _ ↦ rfl
  have hrow : lpFinProj m i (matToLpOp (H := H) m M f) =
      ∑ j : Fin m, M i j (lpFinProj m j f) := by
    dsimp [matToLpOp]
    rfl
  rw [← hlpProj (matToLpOp (H := H) m M f), ← hlpProj f, hrow, sum_inner]

private lemma isSelfAdjoint_sum_adjoint_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (m : ℕ)
    (M : selfAdjoint (CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)))
    (ξ : Fin m → (H →L[ℂ] H)) :
    IsSelfAdjoint (∑ i : Fin m, ∑ j : Fin m,
      ContinuousLinearMap.adjoint (ξ i) *
        (M : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)) i j * ξ j) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [Finset.sum_apply, FunLike.coe_sum, mul_apply_eq_comp,
    sum_inner, inner_sum, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj : ContinuousLinearMap.adjoint
      ((M : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)) j i) =
      (M : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)) i j := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact congrArg (fun N : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H) ↦ N i j) M.2.star_eq
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]

private lemma boundedOperatorsOpSys_cone_iff_matToLpOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℕ) (x : HerSpace m (selfAdjoint (H →L[ℂ] H))) :
    x ∈ (boundedOperatorsOpSys H).cone m ↔
      0 ≤ matToLpOp (H := H) m (herSpaceEquivSelfAdjointMatrix m (H →L[ℂ] H) x) := by
  let Ψ := matToLpOp (H := H) m
  let Φ := herSpaceEquivSelfAdjointMatrix m (H →L[ℂ] H)
  have hmat_eq : herSpaceToBoundedMatrix H m x =
      (Φ x : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)) := by
    induction x using TensorProduct.inductionOn with
    | tmul M a =>
      ext i j
      rw [herSpaceToBoundedMatrix_tmul_apply]
      simp [Φ, herSpaceEquivSelfAdjointMatrix_tmul]
    | add _ _ hx hy =>
      simp only [map_add, hx, hy]
      rfl
  change (∀ ξ : Fin m → (H →L[ℂ] H),
      (∑ i : Fin m, ∑ j : Fin m,
        ContinuousLinearMap.adjoint (ξ i) * herSpaceToBoundedMatrix H m x i j * ξ j).IsPositive) ↔
    0 ≤ Ψ (Φ x)
  rw [hmat_eq, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff' (Ψ (Φ x))]
  refine ⟨fun hx ↦ ⟨(Φ x).2.map Ψ, fun f ↦ ?_⟩, fun ⟨_, hpos⟩ ξ ↦ ?_⟩
  · rw [inner_matToLpOp_eq m (Φ x) f]
    by_cases hnt : Nontrivial H
    · have : Nontrivial H := hnt
      obtain ⟨h₀, hh₀⟩ := exists_ne (0 : H)
      have hn0 : ‖h₀‖ ≠ 0 := norm_ne_zero_iff.mpr hh₀
      let ξ : Fin m → (H →L[ℂ] H) := fun j ↦
        (‖h₀‖ ^ (-2 : ℝ)) • InnerProductSpace.rankOne ℂ (lpFinProj m j f) h₀
      have hξh : ∀ j : Fin m, ξ j h₀ = lpFinProj m j f := fun j ↦ by
        dsimp [ξ]
        rw [smul_apply, InnerProductSpace.rankOne_apply]
        have hnorm2 : ⟪h₀, h₀⟫_ℂ = ((‖h₀‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h₀]
          norm_cast
        have hsmul : ((‖h₀‖ ^ 2 : ℝ) : ℂ) • lpFinProj m j f = (‖h₀‖ ^ 2) • lpFinProj m j f :=
          IsScalarTower.algebraMap_smul ℂ (‖h₀‖ ^ 2) (lpFinProj m j f)
        rw [hnorm2, hsmul, smul_smul]
        have h1 : (‖h₀‖ ^ (-2 : ℝ)) * (‖h₀‖ ^ 2) = 1 := by
          rw [← Real.rpow_natCast ‖h₀‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hh₀)]
          norm_num
        rw [h1, one_smul]
      have hq := ((ContinuousLinearMap.isPositive_iff' _).mp (hx ξ)).2 h₀
      have hq_eq : ⟪(∑ i : Fin m, ∑ j : Fin m,
          ContinuousLinearMap.adjoint (ξ i) *
            ((Φ x : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)) i j) * ξ j) h₀, h₀⟫_ℂ =
          ∑ i : Fin m, ∑ j : Fin m,
            ⟪((Φ x : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)) i j) (lpFinProj m j f),
              lpFinProj m i f⟫_ℂ := by
        simp only [sum_apply, mul_apply_eq_comp,
          sum_inner, ContinuousLinearMap.adjoint_inner_left, hξh]
      rwa [hq_eq] at hq
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : Subsingleton H := hnt
      simp [Subsingleton.elim (lpFinProj m _ f) 0]
  · rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨isSelfAdjoint_sum_adjoint_mul m (Φ x) ξ, fun h ↦ ?_⟩
    set f : lp (fun _ : Fin m ↦ H) 2 := ⟨fun j ↦ ξ j h, memℓp_fin _⟩
    have hq := hpos f; rw [inner_matToLpOp_eq m (Φ x) f] at hq
    have hproj_eq : ∀ j : Fin m, lpFinProj m j f = ξ j h := fun _ ↦ rfl
    simp_rw [hproj_eq] at hq
    simpa [sum_apply, mul_apply_eq_comp, Function.comp_apply,
      sum_inner, ContinuousLinearMap.adjoint_inner_left] using hq

private lemma starAlgEquiv_op_nonneg_iff {A K : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : A ≃⋆ₐ[ℂ] (K →L[ℂ] K)) (X : A) :
    0 ≤ X ↔ 0 ≤ e X := by
  refine ⟨fun hX ↦ ?_, fun heX ↦ ?_⟩
  · let S := CFC.sqrt X
    have hS_sa : IsSelfAdjoint S := by dsimp [S]; cfc_tac
    have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX
    have heX : e X = star (e S) * e S := by
      rw [← hSS, map_mul, (hS_sa.map e).star_eq]
    rw [heX]; exact star_mul_self_nonneg (e S)
  · let T := CFC.sqrt (e X)
    have hT_sa : IsSelfAdjoint T := by dsimp [T]; cfc_tac
    have hTT : T * T = e X := CFC.sqrt_mul_sqrt_self (e X) heX
    let R := e.symm T
    have hR_sa : IsSelfAdjoint R := hT_sa.map e.symm
    have hX_eq : X = star R * R := e.toEquiv.injective
      (show e X = e (star R * R) by
        rw [map_mul, hR_sa.star_eq, StarAlgEquiv.apply_symm_apply e T, hTT])
    rw [hX_eq]; exact star_mul_self_nonneg R

/-- Level-`m` positive cone equality between `boundedOperatorsOpSys H` and
`cstarOpSys (H →L[ℂ] H)`. -/
theorem boundedOperatorsOpSys_cone_eq_cstarOpSys_cone (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (m : ℕ) :
    (boundedOperatorsOpSys H).cone m = (cstarOpSys (H →L[ℂ] H)).cone m := by
  ext x
  rw [boundedOperatorsOpSys_cone_iff_matToLpOp m x,
    ← starAlgEquiv_op_nonneg_iff (matToLpOp (H := H) m)]
  rfl

private noncomputable def finLpHilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (m : ℕ) :
    HilbertBasis (ι × Fin m) ℂ (lp (fun _ : Fin m ↦ H) 2) := by
  classical
  let v_m : ι × Fin m → lp (fun _ : Fin m ↦ H) 2 := fun p ↦ lp.single 2 p.2 (b p.1)
  have hv_ortho : Orthonormal ℂ v_m := by
    rw [orthonormal_iff_ite]; rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    dsimp [v_m]; rw [lp.inner_single_left, lp.coeFn_single, Pi.single_apply]
    by_cases hj : j₁ = j₂
    · subst hj; by_cases hi : i₁ = i₂
      · subst hi; simp [b.orthonormal.1]
      · simp [hi, b.orthonormal.2 hi]
    · have hpq : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hj (congrArg Prod.snd h)
      simp [hj, hpq]
  have hv_bot : (Submodule.span ℂ (Set.range v_m))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]; ext j
    let K0 : Submodule ℂ H :=
      { carrier := {u : H | ⟪u, f j⟫_ℂ = 0}
        add_mem' := fun hu hv ↦ by dsimp at hu hv ⊢; rw [inner_add_left, hu, hv, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c _ hu ↦ by dsimp at hu ⊢; rw [inner_smul_left, hu, mul_zero] }
    have hK0_closed : IsClosed (K0 : Set H) :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hspan_le : Submodule.span ℂ (Set.range b) ≤ K0 := Submodule.span_le.mpr fun u hu ↦ by
      rcases hu with ⟨i, rfl⟩
      have hmem : v_m (i, j) ∈ Submodule.span ℂ (Set.range v_m) :=
        Submodule.subset_span ⟨(i, j), rfl⟩
      have horth := (Submodule.span ℂ (Set.range v_m)).inner_right_of_mem_orthogonal hmem hf
      dsimp [K0, v_m] at horth ⊢
      rwa [lp.inner_single_left] at horth
    have hcl_le := (Submodule.span ℂ (Set.range b)).topologicalClosure_minimal hspan_le hK0_closed
    rw [b.dense_span] at hcl_le
    exact inner_self_eq_zero.mp (hcl_le trivial)
  exact HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot

private lemma finLpHilbertBasis_apply {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (m : ℕ) (p : ι × Fin m) :
    finLpHilbertBasis b m p = lp.single 2 p.2 (b p.1) := by
  dsimp [finLpHilbertBasis]; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma hilbertWeightOp_finLp_single {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (wt : ι → ℝ)
    (hwt_nn : ∀ i, 0 ≤ wt i) (hwt_le : ∀ i, wt i ≤ 1) (m : ℕ) (r : Fin m) (u : H) :
    hilbertWeightOp (finLpHilbertBasis b m) (fun p : ι × Fin m ↦ wt p.1)
      (fun p ↦ hwt_nn p.1) (fun p ↦ hwt_le p.1) (lp.single 2 r u) =
    lp.single 2 r (hilbertWeightOp b wt hwt_nn hwt_le u) := by
  let b_m := finLpHilbertBasis b m
  let wt_m : ι × Fin m → ℝ := fun p ↦ wt p.1
  refine b_m.repr.injective (Subtype.ext (funext fun p ↦ ?_))
  change b_m.repr (hilbertWeightOp b_m wt_m _ _ (lp.single 2 r u)) p =
    b_m.repr (lp.single 2 r (hilbertWeightOp b wt hwt_nn hwt_le u)) p
  rw [b_m.repr_apply_apply, b_m.repr_apply_apply]
  have h1 : b_m.repr (lp.single 2 r u) p = if p.2 = r then b.repr u p.1 else 0 := by
    rw [b_m.repr_apply_apply, finLpHilbertBasis_apply, lp.inner_single_left,
      lp.coeFn_single, Pi.single_apply]
    by_cases hp : p.2 = r
    · subst hp; simp [b.repr_apply_apply]
    · simp [hp]
  rw [hilbertWeightOp_inner_basis, h1, finLpHilbertBasis_apply,
    lp.inner_single_left, lp.coeFn_single, Pi.single_apply]
  by_cases hp : p.2 = r
  · subst hp
    simp [hilbertWeightOp_inner_basis, wt_m]
  · simp [hp]

private lemma bilinear_eq_of_tmul {m : ℕ} {A E : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup E] [Module ℝ E]
    (B : HerSpace m A →ₗ[ℝ] HerSpace m A →ₗ[ℝ] ℝ)
    (B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : HerSpace m A → E)
    (hL_add : ∀ x y, L (x + y) = L x + L y)
    (htmul : ∀ (M : HerMat m) (a : A) (N : HerMat m) (c : A),
      B (M ⊗ₜ[ℝ] a) (N ⊗ₜ[ℝ] c) = B' (L (M ⊗ₜ[ℝ] a)) (L (N ⊗ₜ[ℝ] c)))
    (x y : HerSpace m A) :
    B x y = B' (L x) (L y) := by
  induction x using TensorProduct.inductionOn with
  | tmul M a =>
    induction y using TensorProduct.inductionOn with
    | tmul N c => exact htmul M a N c
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hL_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hL_add, hx₁, hx₂]

local instance instStarModuleLpFinOp (m : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    StarModule ℝ (lp (fun _ : Fin m ↦ H) 2 →L[ℂ] lp (fun _ : Fin m ↦ H) 2) where
  star_smul r T := by
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_left ℂ; intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      smul_apply, smul_apply, ContinuousLinearMap.star_eq_adjoint,
      ← IsScalarTower.algebraMap_smul ℂ r, ← IsScalarTower.algebraMap_smul ℂ (star r),
      inner_smul_left, inner_smul_right, Complex.coe_algebraMap, Complex.conj_ofReal,
      star_trivial, ContinuousLinearMap.adjoint_inner_right]

private lemma traceClassPairing_finLp_matrixDualPairing {w H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis w ℂ H) (wt : w → ℝ) (hwt_pos : ∀ i, 0 < wt i)
    (hwt_le : ∀ i, wt i ≤ 1) (hwt_sum : Summable wt)
    (m : ℕ) (hwtm_sum : Summable fun p : w × Fin m ↦ wt p.1)
    (x y : HerSpace m (selfAdjoint (H →L[ℂ] H))) :
    matrixDualPairing (traceClassPairingOfBasis b wt (fun i ↦ (hwt_pos i).le) hwt_le hwt_sum)
      m x y =
      traceClassPairingOfBasis (finLpHilbertBasis b m) (fun p : w × Fin m ↦ wt p.1)
        (fun p ↦ (hwt_pos p.1).le) (fun p ↦ hwt_le p.1) hwtm_sum
        ⟨matToLpOp (H := H) m (herSpaceEquivSelfAdjointMatrix m (H →L[ℂ] H) x),
          (herSpaceEquivSelfAdjointMatrix m (H →L[ℂ] H) x).2.map (matToLpOp (H := H) m)⟩
        ⟨matToLpOp (H := H) m (herSpaceEquivSelfAdjointMatrix m (H →L[ℂ] H) y),
          (herSpaceEquivSelfAdjointMatrix m (H →L[ℂ] H) y).2.map (matToLpOp (H := H) m)⟩ := by
  let b_m := finLpHilbertBasis b m
  let wt_m : w × Fin m → ℝ := fun p ↦ wt p.1
  let Ψ := matToLpOp (H := H) m
  let Φ := herSpaceEquivSelfAdjointMatrix m (H →L[ℂ] H)
  let ρ := hilbertWeightOp b wt (fun i ↦ (hwt_pos i).le) hwt_le
  let ρ_m := hilbertWeightOp b_m wt_m (fun p ↦ (hwt_pos p.1).le) (fun p ↦ hwt_le p.1)
  have hΨ_apply : ∀ (M : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H))
      (f : lp (fun _ : Fin m ↦ H) 2) (s : Fin m),
      Ψ M f s = ∑ k : Fin m, M s k (f k) := fun _ _ _ ↦ rfl
  refine bilinear_eq_of_tmul
    (matrixDualPairing (traceClassPairingOfBasis b wt (fun i ↦ (hwt_pos i).le) hwt_le hwt_sum) m)
    (traceClassPairingOfBasis b_m wt_m (fun p ↦ (hwt_pos p.1).le) (fun p ↦ hwt_le p.1) hwtm_sum)
    (fun z ↦ ⟨Ψ (Φ z), (Φ z).2.map Ψ⟩)
    (fun z₁ z₂ ↦ by
      have hΦ : Φ (z₁ + z₂) = Φ z₁ + Φ z₂ := map_add Φ z₁ z₂
      exact Subtype.ext (by simp only [hΦ, AddSubgroup.coe_add, map_add]))
    (fun M a N c ↦ ?_) x y
  rw [matrixDualPairing_tmul, herTracePairing_apply]
  have hinner_ij : ∀ (i : w) (j : Fin m), ⟪b_m (i, j),
      (Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))) (b_m (i, j))⟫_ℂ =
      (∑ r : Fin m, (M : Matrix (Fin m) (Fin m) ℂ) j r *
        (N : Matrix (Fin m) (Fin m) ℂ) r j) *
        ⟪b i, ((a : H →L[ℂ] H) * ρ * (c : H →L[ℂ] H)) (b i)⟫_ℂ := by
    intro i j
    have hΨN : Ψ (Φ (N ⊗ₜ[ℝ] c)) (b_m (i, j)) =
        ∑ r : Fin m, lp.single 2 r
          (((N : Matrix (Fin m) (Fin m) ℂ) r j) • (c : H →L[ℂ] H) (b i)) := by
      ext s
      rw [hΨ_apply, lp.coeFn_sum, Finset.sum_apply]
      simp only [Φ, herSpaceEquivSelfAdjointMatrix_tmul, b_m, finLpHilbertBasis_apply,
        lp.coeFn_single, Pi.single_apply, smul_apply]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun k _ hkj ↦ by simp [hkj]),
        Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun r _ hrs ↦ by simp [Ne.symm hrs])]
      simp
    have hρΨN : ρ_m (Ψ (Φ (N ⊗ₜ[ℝ] c)) (b_m (i, j))) =
        ∑ r : Fin m, lp.single 2 r
          (((N : Matrix (Fin m) (Fin m) ℂ) r j) • (ρ ((c : H →L[ℂ] H) (b i)))) := by
      rw [hΨN, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hilbertWeightOp_finLp_single b wt (fun i ↦ (hwt_pos i).le) hwt_le m r _, map_smul]
    have hcomp : (Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))) (b_m (i, j)) =
        Ψ (Φ (M ⊗ₜ[ℝ] a)) (ρ_m (Ψ (Φ (N ⊗ₜ[ℝ] c)) (b_m (i, j)))) := rfl
    rw [hcomp, hρΨN, map_sum]
    have hbm_ij : b_m (i, j) = lp.single 2 j (b i) := finLpHilbertBasis_apply b m (i, j)
    rw [hbm_ij, lp.inner_single_left, lp.coeFn_sum, Finset.sum_apply,
      inner_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hval : (Ψ (Φ (M ⊗ₜ[ℝ] a)) (lp.single 2 r
        (((N : Matrix (Fin m) (Fin m) ℂ) r j) • ρ ((c : H →L[ℂ] H) (b i))))) j =
        ((M : Matrix (Fin m) (Fin m) ℂ) j r * (N : Matrix (Fin m) (Fin m) ℂ) r j) •
          ((a : H →L[ℂ] H) (ρ ((c : H →L[ℂ] H) (b i)))) := by
      rw [hΨ_apply]
      simp only [Φ, herSpaceEquivSelfAdjointMatrix_tmul, lp.coeFn_single, Pi.single_apply,
        smul_apply]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) (fun k _ hkr ↦ by simp [hkr])]
      simp [smul_smul]
    rw [hval, inner_smul_right]; rfl
  have htr_im : (Matrix.trace ((M : Matrix (Fin m) (Fin m) ℂ) *
      (N : Matrix (Fin m) (Fin m) ℂ))).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    change star (Matrix.trace ((M : Matrix (Fin m) (Fin m) ℂ) *
      (N : Matrix (Fin m) (Fin m) ℂ))) = _
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul,
      M.2.star_eq, N.2.star_eq, Matrix.trace_mul_comm]
  have hsum_j : ∀ i : w, ∑ j : Fin m,
      wt_m (i, j) * (⟪b_m (i, j),
        (Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))) (b_m (i, j))⟫_ℂ).re =
      (Matrix.trace ((M : Matrix (Fin m) (Fin m) ℂ) * (N : Matrix (Fin m) (Fin m) ℂ))).re *
        (wt i * (⟪b i, ((a : H →L[ℂ] H) * ρ * (c : H →L[ℂ] H)) (b i)⟫_ℂ).re) := fun i ↦ by
    simp_rw [hinner_ij, wt_m, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul]
    change wt i * ((Matrix.trace ((M : Matrix (Fin m) (Fin m) ℂ) *
      (N : Matrix (Fin m) (Fin m) ℂ))) *
      ⟪b i, ((a : H →L[ℂ] H) * ρ * (c : H →L[ℂ] H)) (b i)⟫_ℂ).re = _
    rw [Complex.mul_re, htr_im, zero_mul, sub_zero]; ring
  have hg_sum : Summable fun p : w × Fin m ↦
      wt_m p * (⟪b_m p, (Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))) (b_m p)⟫_ℂ).re := by
    refine (hwtm_sum.mul_left
      ‖Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))‖).of_norm_bounded fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwt_pos p.1).le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hwt_pos p.1).le
    calc |(⟪b_m p, (Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))) (b_m p)⟫_ℂ).re|
        ≤ ‖⟪b_m p, (Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))) (b_m p)⟫_ℂ‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖b_m p‖ * ‖(Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))) (b_m p)‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (‖Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))‖ * 1) := by
          have hbp : ‖b_m p‖ = 1 := b_m.orthonormal.1 p
          have hop :=
            (Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))).le_opNorm (b_m p)
          rw [hbp] at hop ⊢
          exact mul_le_mul_of_nonneg_left hop zero_le_one
      _ = ‖Ψ (Φ (M ⊗ₜ[ℝ] a)) * ρ_m * Ψ (Φ (N ⊗ₜ[ℝ] c))‖ := by ring
  dsimp [traceClassPairingOfBasis]
  rw [hg_sum.tsum_prod]; simp_rw [tsum_fintype, hsum_j, tsum_mul_left]; rfl

private lemma traceClassPairingOfBasis_flip {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (b : HilbertBasis ι ℂ K) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1) (hw_sum : Summable w) :
    (traceClassPairingOfBasis b w hw_nn hw_le hw_sum).flip =
      traceClassPairingOfBasis b w hw_nn hw_le hw_sum :=
  LinearMap.ext fun c ↦ LinearMap.ext fun a ↦
    traceClassPairingOfBasis_symm b w hw_nn hw_le hw_sum a c

private lemma selfDual_isConicPairing_of_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hflip : B.flip = B) (C : PointedCone ℝ V)
    (hiff : ∀ x : V, x ∈ C ↔ ∀ y ∈ (C : Set V), 0 ≤ B x y) :
    IsConicPairing B C C := by
  have h1 : C = PointedCone.dual B (C : Set V) := by
    refine SetLike.ext fun x ↦ ?_
    change x ∈ C ↔ ∀ y ∈ (C : Set V), 0 ≤ B.flip x y
    rw [hflip]
    exact hiff x
  have h2 : C = PointedCone.dual B.flip (C : Set V) := by
    refine SetLike.ext fun x ↦ ?_
    change x ∈ C ↔ ∀ y ∈ (C : Set V), 0 ≤ B x y
    exact hiff x
  exact ⟨h1, h2⟩

private lemma isDualPair_traceClassPairingOfBasis {w H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis w ℂ H) (wt : w → ℝ) (hwt_pos : ∀ i, 0 < wt i)
    (hwt_le : ∀ i, wt i ≤ 1) (hwt_sum : Summable wt) :
    IsDualPair (traceClassPairingOfBasis b wt (fun i ↦ (hwt_pos i).le) hwt_le hwt_sum) := by
  let B := traceClassPairingOfBasis b wt (fun i ↦ (hwt_pos i).le) hwt_le hwt_sum
  have hsep : B.SeparatingLeft := fun a ha ↦ by
    have ha_pos : 0 ≤ (a : H →L[ℂ] H) :=
      traceClassPairingOfBasis_converse b wt hwt_pos hwt_le hwt_sum fun c _ ↦ by rw [ha c]
    have hna_pos : 0 ≤ (-a : selfAdjoint (H →L[ℂ] H)).1 :=
      traceClassPairingOfBasis_converse b wt hwt_pos hwt_le hwt_sum fun c _ ↦ by
        rw [map_neg, LinearMap.neg_apply, ha c, neg_zero]
    apply Subtype.ext; rw [ZeroMemClass.coe_zero]
    exact le_antisymm (neg_nonneg.mp hna_pos) ha_pos
  exact ⟨hsep, fun c hc ↦ hsep c fun a ↦ by rw [traceClassPairingOfBasis_symm]; exact hc a⟩

private lemma summable_wt_prod {w : Type*} (wt : w → ℝ) (hwt_nn : ∀ i, 0 ≤ wt i)
    (hwt_sum : Summable wt) (m : ℕ) : Summable fun p : w × Fin m ↦ wt p.1 := by
  rw [summable_prod_of_nonneg fun p ↦ hwt_nn p.1]
  exact ⟨fun _ ↦ Summable.of_finite, by simpa [tsum_fintype] using hwt_sum.mul_left (m : ℝ)⟩

private lemma isConicPairing_boundedOperators_level {w H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis w ℂ H) (wt : w → ℝ) (hwt_pos : ∀ i, 0 < wt i)
    (hwt_le : ∀ i, wt i ≤ 1) (hwt_sum : Summable wt) (m : ℕ) :
    IsConicPairing
      (matrixDualPairing (traceClassPairingOfBasis b wt (fun i ↦ (hwt_pos i).le) hwt_le hwt_sum) m)
      ((boundedOperatorsOpSys H).cone m) ((boundedOperatorsOpSys H).cone m) := by
  let B := traceClassPairingOfBasis b wt (fun i ↦ (hwt_pos i).le) hwt_le hwt_sum
  let Ψ := matToLpOp (H := H) m
  let Φ := herSpaceEquivSelfAdjointMatrix m (H →L[ℂ] H)
  let b_m := finLpHilbertBasis b m
  let wt_m : w × Fin m → ℝ := fun p ↦ wt p.1
  have hwtm_pos : ∀ p : w × Fin m, 0 < wt_m p := fun p ↦ hwt_pos p.1
  have hwtm_le : ∀ p : w × Fin m, wt_m p ≤ 1 := fun p ↦ hwt_le p.1
  have hwtm_sum : Summable wt_m := summable_wt_prod wt (fun i ↦ (hwt_pos i).le) hwt_sum m
  let B_m := traceClassPairingOfBasis b_m wt_m (fun p ↦ (hwtm_pos p).le) hwtm_le hwtm_sum
  have hpair_eq : ∀ x y, matrixDualPairing B m x y =
      B_m ⟨Ψ (Φ x), (Φ x).2.map Ψ⟩ ⟨Ψ (Φ y), (Φ y).2.map Ψ⟩ :=
    traceClassPairing_finLp_matrixDualPairing b wt hwt_pos hwt_le hwt_sum m hwtm_sum
  have hflip_eq : (matrixDualPairing B m).flip = matrixDualPairing B m := by
    rw [matrixDualPairing_flip,
      traceClassPairingOfBasis_flip b wt (fun i ↦ (hwt_pos i).le) hwt_le hwt_sum]
  refine selfDual_isConicPairing_of_iff hflip_eq ((boundedOperatorsOpSys H).cone m) fun x ↦ ?_
  refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
  · rw [hpair_eq]
    exact traceClassPairingOfBasis_nonneg b_m wt_m (fun p ↦ (hwtm_pos p).le) hwtm_le hwtm_sum
      ((boundedOperatorsOpSys_cone_iff_matToLpOp m x).mp hx)
      ((boundedOperatorsOpSys_cone_iff_matToLpOp m y).mp hy)
  · rw [boundedOperatorsOpSys_cone_iff_matToLpOp m x]
    refine traceClassPairingOfBasis_converse b_m wt_m hwtm_pos hwtm_le hwtm_sum
      (a := ⟨Ψ (Φ x), (Φ x).2.map Ψ⟩) fun Y hY ↦ ?_
    let y : HerSpace m (selfAdjoint (H →L[ℂ] H)) := Φ.symm ⟨Ψ.symm Y, Y.2.map Ψ.symm⟩
    have hy_id : (⟨Ψ (Φ y), (Φ y).2.map Ψ⟩ :
        selfAdjoint (lp (fun _ : Fin m ↦ H) 2 →L[ℂ] lp (fun _ : Fin m ↦ H) 2)) = Y :=
      Subtype.ext (by dsimp [y]; simp [Ψ, Φ])
    have hy_mem : y ∈ (boundedOperatorsOpSys H).cone m := by
      rw [boundedOperatorsOpSys_cone_iff_matToLpOp m y]
      change 0 ≤ (⟨Ψ (Φ y), (Φ y).2.map Ψ⟩ :
        selfAdjoint (lp (fun _ : Fin m ↦ H) 2 →L[ℂ] lp (fun _ : Fin m ↦ H) 2)).1
      rw [hy_id]
      exact hY
    have h1 := hx y hy_mem
    rw [hpair_eq] at h1
    rwa [hy_id] at h1

/-- **Theorem 3.1 (`\label{thm:bh}`, lines 457–484)**: for a separable complex Hilbert space `H`,
the operator system `B(H)` is in operator system duality with itself via a positive trace-class
weight operator `ρ` with dense range. -/
theorem operatorSystemDuality_boundedOperators_self (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    Nonempty (OperatorSystemDuality (boundedOperatorsOpSys H) (boundedOperatorsOpSys H)) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have : Countable w := countable_of_orthonormal_of_separableSpace b.orthonormal
  let e : Encodable w := Encodable.ofCountable w
  let wt : w → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (e.encode i + 1)
  have hwt_pos : ∀ i : w, 0 < wt i := fun _ ↦ by positivity
  have hwt_le : ∀ i : w, wt i ≤ 1 := fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hwt_sum : Summable wt :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ e.encode_injective (Nat.succ.inj h))
  exact ⟨{ pairing := traceClassPairingOfBasis b wt (fun i ↦ (hwt_pos i).le) hwt_le hwt_sum
           isDualPair := isDualPair_traceClassPairingOfBasis b wt hwt_pos hwt_le hwt_sum
           levelwise_conic :=
             isConicPairing_boundedOperators_level b wt hwt_pos hwt_le hwt_sum }⟩

end BoundedOperatorsSeparable

end Papers.arxiv_2608_16395
