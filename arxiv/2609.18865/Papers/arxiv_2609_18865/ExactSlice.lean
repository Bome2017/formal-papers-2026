module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18865.Dilations
public import Papers.arxiv_2609_18865.FourProjections

import Mathlib.GroupTheory.Perm.Fin

/-!
# Synchrony Moment Reduction, Symmetrized Realizations, and the Exact Slice

Commuting-operator moment reduction from synchronous behaviors with vanishing witness `F(p, α) = 0`
to four orthogonal projections summing to `α • 1`, maximally entangled trace identities and
`S_4`-symmetrized finite-dimensional realizations of `curveBehavior (discreteAlpha m)` in dimension
`24 * m`, and the exact parameter intersection of `curveBehavior` on `(1, 2)` with every quantum
correlation model between `FiniteTensorCorrelations` and `CommutingOperatorCorrelations`, for Minbo
Gao, Zhengfeng Ji, and Chenghua Liu, *"Quantum Behaviors Are Not Semialgebraic"*
(`arXiv:2609.18865v1`).

## Main declarations

* `Papers.arxiv_2609_18865.exists_four_projections_of_synchronous_cqc_witnessF_zero`:
  synchronous commuting-operator behaviors satisfying `witnessF p α = 0` yield four orthogonal
  projections on a nonzero complex Hilbert space summing to `(α : ℂ) • 1`.
* `Papers.arxiv_2609_18865.maxEntangledState`,
  `Papers.arxiv_2609_18865.norm_maxEntangledState`,
  `Papers.arxiv_2609_18865.inner_maxEntangledState_tensor_mul`:
  canonical maximally entangled unit vector `Φ_d` and normalized trace expectation `<Φ_d, (X ⊗ Yᵀ)
  Φ_d> = d⁻¹ Tr(X Y)`.
* `Papers.arxiv_2609_18865.permPairBehavior`,
  `Papers.arxiv_2609_18865.permPairBehavior_mem_fixedDimQuantumCorrelations`,
  `Papers.arxiv_2609_18865.avg_permPairBehavior_eq_curveBehavior`:
  dimension-`m` permuted projection behaviors and their uniform `S_4` average equal to
  `curveBehavior (discreteAlpha m)`.
* `Papers.arxiv_2609_18865.symmetrizedFourProjectionMatrix`,
  `Papers.arxiv_2609_18865.symmetrizedFourProjectionsFin`,
  `Papers.arxiv_2609_18865.curveBehavior_discreteAlpha_mem_fixedDimQuantumCorrelations`,
  `Papers.arxiv_2609_18865.curveBehavior_discreteAlpha_mem_finiteTensorCorrelations`:
  explicit `d = 24 * m` block-direct-sum projection realization of `curveBehavior (discreteAlpha m)`
  in `FixedDimQuantumCorrelations` and `FiniteTensorCorrelations`.
* `Papers.arxiv_2609_18865.exactSlice_sandwich`,
  `Papers.arxiv_2609_18865.exactSlice_finiteTensor`,
  `Papers.arxiv_2609_18865.exactSlice_mixedPOVM`,
  `Papers.arxiv_2609_18865.exactSlice_approxTensor`,
  `Papers.arxiv_2609_18865.exactSlice_commutingOperator`:
  exact parameter intersection `{α ∈ (1, 2) | curveBehavior α ∈ C} = {2 - 2 / m | m ≥ 3}` for every
  model `C_q ⊆ C ⊆ C_{qc}`.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`, , , ,
  , , :
  `exists_four_projections_of_synchronous_cqc_witnessF_zero`.
* , , , ,
  : `maxEntangledState`, `inner_maxEntangledState_tensor_mul`,
  `permPairBehavior`, `avg_permPairBehavior_eq_curveBehavior`, `symmetrizedFourProjectionMatrix`,
  `symmetrizedFourProjectionsFin`, `curveBehavior_discreteAlpha_mem_finiteTensorCorrelations`.
*  and :
  `exactSlice_sandwich`, `exactSlice_finiteTensor`, `exactSlice_mixedPOVM`,
  `exactSlice_approxTensor`, `exactSlice_commutingOperator`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Topology
open CStarAlgebra Set

namespace Papers.arxiv_2609_18865

/-! ### 1. Synchrony Forces a Scalar Operator Identity -/

section ScalarIdentity

private def bobWordOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Input4 → H →L[ℂ] H) : List Input4 → H →L[ℂ] H
  | [] => 1
  | j :: w => B j * bobWordOp B w

private lemma bobWordOp_append_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : Input4 → H →L[ℂ] H) (w : List Input4) (i : Input4) :
    bobWordOp B (w ++ [i]) = bobWordOp B w * B i := by
  induction w with
  | nil => simp [bobWordOp]
  | cons j w ih => simp [bobWordOp, ih, mul_assoc]

private lemma commute_bobWordOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B : Input4 → H →L[ℂ] H} {T : H →L[ℂ] H} (hT : ∀ j, T * B j = B j * T) :
    ∀ w : List Input4, T * bobWordOp B w = bobWordOp B w * T
  | [] => by simp [bobWordOp]
  | j :: w => by
    simp only [bobWordOp]
    calc T * (B j * bobWordOp B w)
        = (T * B j) * bobWordOp B w := (mul_assoc T (B j) _).symm
      _ = B j * (T * bobWordOp B w) := by rw [hT j, mul_assoc]
      _ = (B j * bobWordOp B w) * T := by rw [commute_bobWordOp hT w, mul_assoc]

private lemma inner_proj_self_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (v : H) :
    ⟪Q v, Q v⟫_ℂ = ⟪v, Q v⟫_ℂ := by
  calc ⟪Q v, Q v⟫_ℂ
      = ⟪Q.adjoint v, Q v⟫_ℂ := by rw [hQ.isSelfAdjoint.adjoint_eq]
    _ = ⟪v, (Q * Q) v⟫_ℂ := Q.adjoint_inner_left (Q v) v
    _ = ⟪v, Q v⟫_ℂ := by rw [hQ.isIdempotentElem.eq]

private lemma inner_proj_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (u v : H) :
    ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := by
  calc ⟪Q u, v⟫_ℂ
      = ⟪Q.adjoint u, v⟫_ℂ := by rw [hQ.isSelfAdjoint.adjoint_eq]
    _ = ⟪u, Q v⟫_ℂ := Q.adjoint_inner_left v u

private lemma re_inner_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; simp [sq]

/-- If a synchronous behavior `p` in `CommutingOperatorCorrelations` satisfies `witnessF p α = 0`,
then there exist four orthogonal projections on a nonzero complex Hilbert space whose sum equals
`(α : ℂ) • 1`. -/
theorem exists_four_projections_of_synchronous_cqc_witnessF_zero
    {p : BipartiteCorrelation Input4 Input4 Output2 Output2} {α : ℝ}
    (hp : p ∈ CommutingOperatorCorrelations Input4 Input4 Output2 Output2)
    (hsync : IsSynchronous p) (hwit : witnessF p α = 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Input4 → K →L[ℂ] K),
      (∀ i, IsStarProjection (P i)) ∧
      ∑ i : Input4, P i = (α : ℂ) • (1 : K →L[ℂ] K) := by
  obtain ⟨H, _, _, _, A, B, ψ, hψ, hA, hB, hcomm, hp_repr⟩ :=
    exists_commuting_projection_repr_of_mem_cqc hp
  have hsync' := isSynchronous_binary_iff.mp hsync
  have hAB_ψ : ∀ i : Input4, A i ψ = B i ψ := fun i ↦ by
    have h10 : (⟪ψ, (A i * (1 - B i)) ψ⟫_ℂ).re = 0 := by
      have h := hp_repr i i 1 0
      simp only [Fin.isValue, ↓reduceIte, Fin.zero_ne_one] at h
      linarith [(hsync' i).1]
    have h01 : (⟪ψ, ((1 - A i) * B i) ψ⟫_ℂ).re = 0 := by
      have h := hp_repr i i 0 1
      simp only [Fin.isValue, Fin.zero_ne_one, ↓reduceIte] at h
      linarith [(hsync' i).2]
    have hnorm_inner :
        ⟪(A i - B i) ψ, (A i - B i) ψ⟫_ℂ =
          ⟪ψ, (A i * (1 - B i)) ψ⟫_ℂ + ⟪ψ, ((1 - A i) * B i) ψ⟫_ℂ := by
      have hBA : B i (A i ψ) = A i (B i ψ) := DFunLike.congr_fun (hcomm i i).symm ψ
      have hexp1 : (A i * (1 - B i)) ψ = A i ψ - A i (B i ψ) := by
        change A i (ψ - B i ψ) = _; rw [map_sub]
      have hexp2 : ((1 - A i) * B i) ψ = B i ψ - A i (B i ψ) := rfl
      rw [sub_apply, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_proj_self_eq (hA i), inner_proj_self_eq (hB i), inner_proj_left (hA i),
        inner_proj_left (hB i), hBA, hexp1, hexp2, inner_sub_right, inner_sub_right]
      ring
    have hsq0 : ‖(A i - B i) ψ‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hnorm_inner
      rwa [re_inner_self_eq_norm_sq, Complex.add_re, h10, h01, add_zero] at hre
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hp11 : ∀ i j : Input4, (⟪A i ψ, A j ψ⟫_ℂ).re = p i j 1 1 := fun i j ↦ by
    have h := hp_repr i j 1 1
    simp only [Fin.isValue, ↓reduceIte] at h
    rw [h, inner_proj_left (hA i), hAB_ψ j]; rfl
  have hp_diag : ∀ i : Input4, (⟪A i ψ, ψ⟫_ℂ).re = p i i 1 1 ∧ (⟪ψ, A i ψ⟫_ℂ).re = p i i 1 1 :=
    fun i ↦ by
      have hself := inner_proj_self_eq (hA i) ψ
      exact ⟨by rw [inner_proj_left (hA i), ← hself, hp11 i i], by rw [← hself, hp11 i i]⟩
  set S : H →L[ℂ] H := ∑ i : Input4, A i
  set L : H →L[ℂ] H := S - (α : ℂ) • (1 : H →L[ℂ] H)
  have hL_ψ : L ψ = 0 := by
    have hS_ψ : S ψ = ∑ i : Input4, A i ψ := sum_apply _ _ _
    have hSS : (⟪S ψ, S ψ⟫_ℂ).re = ∑ i : Input4, ∑ j : Input4, p i j 1 1 := by
      rw [hS_ψ, sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hp11 i j
    have hS1 : (⟪S ψ, (α : ℂ) • ψ⟫_ℂ).re = α * ∑ i : Input4, p i i 1 1 := by
      rw [hS_ψ, inner_smul_right, sum_inner, Complex.re_ofReal_mul, Complex.re_sum]
      exact congrArg (α * ·) (Finset.sum_congr rfl fun i _ ↦ (hp_diag i).1)
    have h1S : (⟪(α : ℂ) • ψ, S ψ⟫_ℂ).re = α * ∑ i : Input4, p i i 1 1 := by
      rw [hS_ψ, inner_smul_left, Complex.conj_ofReal, inner_sum, Complex.re_ofReal_mul,
        Complex.re_sum]
      exact congrArg (α * ·) (Finset.sum_congr rfl fun i _ ↦ (hp_diag i).2)
    have h11 : (⟪(α : ℂ) • ψ, (α : ℂ) • ψ⟫_ℂ).re = α ^ 2 := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hψ]
      simp [sq]
    have hsq : ‖L ψ‖ ^ 2 = witnessF p α := by
      rw [← re_inner_self_eq_norm_sq, show L ψ = S ψ - (α : ℂ) • ψ by simp [L],
        inner_sub_left, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re,
        Complex.sub_re, hSS, hS1, h1S, h11, witnessF_def]
      ring
    rw [hwit] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  let D : Submodule ℂ H := Submodule.span ℂ (Set.range fun w : List Input4 ↦ bobWordOp B w ψ)
  let K_sub : Submodule ℂ H := D.topologicalClosure
  let _ : CompleteSpace K_sub := D.isClosed_topologicalClosure.completeSpace_coe
  have hψ_mem : ψ ∈ K_sub :=
    D.le_topologicalClosure (Submodule.subset_span ⟨[], by simp [bobWordOp]⟩)
  have hnt : Nontrivial K_sub := ⟨⟨⟨ψ, hψ_mem⟩, 0, fun h ↦ by
    have h0 : ψ = 0 := congrArg Subtype.val h
    rw [h0, norm_zero] at hψ; norm_num at hψ⟩⟩
  have hA_inv : ∀ (i : Input4), ∀ x ∈ K_sub, A i x ∈ K_sub := fun i ↦ by
    have hgen : Set.range (fun w : List Input4 ↦ bobWordOp B w ψ) ⊆
        (K_sub.comap (A i).toLinearMap : Set H) := by
      rintro _ ⟨w, rfl⟩
      change A i (bobWordOp B w ψ) ∈ K_sub
      have hw : A i (bobWordOp B w ψ) = bobWordOp B (w ++ [i]) ψ := by
        calc A i (bobWordOp B w ψ)
            = (bobWordOp B w * A i) ψ := by
                change (A i * bobWordOp B w) ψ = _; rw [commute_bobWordOp (hcomm i) w]
          _ = bobWordOp B (w ++ [i]) ψ := by
                rw [bobWordOp_append_singleton]; exact congrArg (bobWordOp B w) (hAB_ψ i)
      rw [hw]
      exact D.le_topologicalClosure (Submodule.subset_span ⟨w ++ [i], rfl⟩)
    exact D.topologicalClosure_minimal (Submodule.span_le.mpr hgen)
      (D.isClosed_topologicalClosure.preimage (A i).continuous)
  have hL_ker : ∀ x ∈ K_sub, L x = 0 := by
    have hL_comm : ∀ j : Input4, L * B j = B j * L := fun j ↦ by
      have hS_comm : S * B j = B j * S := by
        dsimp only [S]; rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hcomm i j
      dsimp only [L]; rw [sub_mul, mul_sub, hS_comm]; simp
    have hgen : Set.range (fun w : List Input4 ↦ bobWordOp B w ψ) ⊆
        (LinearMap.ker L.toLinearMap : Set H) := by
      rintro _ ⟨w, rfl⟩
      change (L * bobWordOp B w) ψ = 0
      rw [commute_bobWordOp hL_comm w]
      change bobWordOp B w (L ψ) = 0
      rw [hL_ψ, map_zero]
    exact D.topologicalClosure_minimal (Submodule.span_le.mpr hgen)
      (isClosed_singleton.preimage L.continuous)
  let P : Input4 → K_sub →L[ℂ] K_sub := fun i ↦
    { toFun := fun x ↦ ⟨A i x.1, hA_inv i x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext ((A i).map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext ((A i).map_smul c x.1)
      cont := ((A i).continuous.comp continuous_subtype_val).subtype_mk _ }
  have hP_proj : ∀ i : Input4, IsStarProjection (P i) := fun i ↦ by
    refine ⟨?_, ?_⟩
    · ext1 x; exact Subtype.ext (DFunLike.congr_fun (hA i).isIdempotentElem.eq x.1)
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      ext1 x; apply ext_inner_left ℂ; intro u
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact inner_proj_left (hA i) u.1 x.1
  have hP_sum : ∑ i : Input4, P i = (α : ℂ) • (1 : K_sub →L[ℂ] K_sub) := by
    ext1 x; apply Subtype.ext
    have hSx : (∑ i : Input4, A i x.1) = (α : ℂ) • x.1 := by
      rw [← sum_apply]
      exact sub_eq_zero.mp (hL_ker x.1 x.2)
    have hlhs : ((∑ i : Input4, P i) x).1 = ∑ i : Input4, A i x.1 := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
    exact hlhs.trans hSx
  exact ⟨K_sub, inferInstance, inferInstance, inferInstance, hnt, P, hP_proj, hP_sum⟩

end ScalarIdentity

/-! ### 2. Maximally Entangled State and Symmetrized Finite-Dimensional Realization -/

section SymmetrizedRealization

/-- Canonical maximally entangled state `Φ_d = d^{-1/2} ∑_{r=0}^{d-1} e_r ⊗ e_r` in
`EuclideanSpace ℂ (Fin d × Fin d)`. -/
def maxEntangledState (d : ℕ) : EuclideanSpace ℂ (Fin d × Fin d) :=
  WithLp.toLp 2 fun q ↦ if q.1 = q.2 then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0

/-- Definitional formula for `maxEntangledState`. -/
theorem maxEntangledState_def (d : ℕ) :
    maxEntangledState d =
      WithLp.toLp 2 fun q ↦ if q.1 = q.2 then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0 := by rfl

/-- Coordinate evaluation of `maxEntangledState`. -/
@[simp, grind =]
theorem maxEntangledState_apply (d : ℕ) (q : Fin d × Fin d) :
    maxEntangledState d q = if q.1 = q.2 then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0 := by rfl

/-- For `1 ≤ d`, `maxEntangledState d` is a unit vector (`‖Φ_d‖ = 1`). -/
theorem norm_maxEntangledState {d : ℕ} (hd : 1 ≤ d) : ‖maxEntangledState d‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsq : ‖maxEntangledState d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hrow : ∀ r : Fin d,
        (∑ s : Fin d, ‖maxEntangledState d (r, s)‖ ^ 2) = (d : ℝ)⁻¹ := fun r ↦ by
      rw [Finset.sum_eq_single r]
      · simp only [maxEntangledState_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, inv_pow, Real.sq_sqrt hd_pos.le]
      · intro s _ hsr; simp [hsr.symm]
      · simp
    refine (Finset.sum_congr rfl fun r _ ↦ hrow r).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hd_pos.ne']
  nlinarith [norm_nonneg (maxEntangledState d)]

/-- Normalized trace identity on the maximally entangled state:
`⟪Φ_d, (X ⊗ Yᵀ) Φ_d⟫ = d⁻¹ Tr(X Y)` for `1 ≤ d` and `X, Y : Matrix (Fin d) (Fin d) ℂ`. -/
theorem inner_maxEntangledState_tensor_mul {d : ℕ} (hd : 1 ≤ d)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ⟪maxEntangledState d,
      (tensorLeftCLM (dB := d) (Matrix.toEuclideanLin X).toContinuousLinearMap *
        tensorRightCLM (dA := d) (Matrix.toEuclideanLin Yᵀ).toContinuousLinearMap)
        (maxEntangledState d)⟫_ℂ =
      ((d : ℂ)⁻¹) * Matrix.trace (X * Y) := by
  let L := (Matrix.toEuclideanLin X).toContinuousLinearMap
  let R := (Matrix.toEuclideanLin Yᵀ).toContinuousLinearMap
  set c : ℂ := (((Real.sqrt d)⁻¹ : ℝ) : ℂ)
  have hc_sq : c * c = (d : ℂ)⁻¹ := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hreal : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hd_pos.le]
    dsimp only [c]
    rw [← Complex.ofReal_mul, hreal, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hR_apply : ∀ u s : Fin d,
      tensorRightCLM (dA := d) R (maxEntangledState d) (u, s) = Y u s * c := fun u s ↦ by
    rw [tensorRightCLM_apply]
    simp only [R, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, WithLp.ofLp_toLp, Matrix.transpose_apply, maxEntangledState_apply]
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]; rfl
    · intro k _ hku; simp [hku.symm]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  have hLR_apply : ∀ r s : Fin d,
      (tensorLeftCLM (dB := d) L * tensorRightCLM (dA := d) R)
        (maxEntangledState d) (r, s) = ∑ u : Fin d, X r u * (Y u s * c) := fun r s ↦ by
    change tensorLeftCLM (dB := d) L (tensorRightCLM (dA := d) R (maxEntangledState d)) (r, s) = _
    rw [tensorLeftCLM_apply]
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, WithLp.ofLp_toLp, hR_apply]
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hrow : ∀ r : Fin d,
      (∑ s : Fin d,
        ⟪(maxEntangledState d).ofLp (r, s),
          ((tensorLeftCLM (dB := d) L * tensorRightCLM (dA := d) R)
            (maxEntangledState d)).ofLp (r, s)⟫_ℂ) =
        (c * c) * ∑ u : Fin d, X r u * Y u r := fun r ↦ by
    rw [Finset.sum_eq_single r]
    · rw [hLR_apply, maxEntangledState_apply]
      simp only [↓reduceIte, RCLike.inner_apply]
      have hconj : starRingEnd ℂ c = c := Complex.conj_ofReal _
      rw [hconj, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    · intro s _ hsr
      change ⟪maxEntangledState d (r, s), _⟫_ℂ = 0
      simp [maxEntangledState_apply, hsr.symm]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  refine (Finset.sum_congr rfl fun r _ ↦ hrow r).trans ?_
  rw [← Finset.mul_sum, hc_sq, Matrix.trace]
  congr 1

private def realMatCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  (Matrix.toEuclideanLin (M.map (Complex.ofRealHom : ℝ →+* ℂ))).toContinuousLinearMap

private lemma realMatCLM_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    realMatCLM M v j = ∑ k : Fin d, (M j k : ℂ) * v k := by
  simp [realMatCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma realMatCLM_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    realMatCLM (M * N) = realMatCLM M * realMatCLM N := by
  ext v j
  simp only [realMatCLM_apply, mul_apply_eq_comp, Matrix.mul_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma star_realMatCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    star (realMatCLM M) = realMatCLM Mᵀ := by
  change ContinuousLinearMap.adjoint (realMatCLM M) = realMatCLM Mᵀ
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp only [PiLp.inner_apply, realMatCLM_apply, Matrix.transpose_apply, RCLike.inner_apply]
  calc ∑ j : Fin d, y j * star (∑ k : Fin d, (M k j : ℂ) * x k)
      = ∑ j : Fin d, ∑ k : Fin d, y j * ((M k j : ℂ) * star (x k)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [star_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    _ = ∑ k : Fin d, (∑ j : Fin d, (M k j : ℂ) * y j) * star (x k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private def binaryOutcomeMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a : Output2) :
    Matrix (Fin d) (Fin d) ℝ :=
  if a = 1 then M else 1 - M

private lemma isSymm_binaryOutcomeMatrix {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (a : Output2) : (binaryOutcomeMatrix M a).IsSymm := by
  dsimp only [binaryOutcomeMatrix]; split_ifs
  · exact hM
  · exact Matrix.isSymm_one.sub hM

private lemma realMatCLM_binaryOutcomeMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a : Output2) :
    realMatCLM (binaryOutcomeMatrix M a) =
      if a = 1 then realMatCLM M else 1 - realMatCLM M := by
  dsimp only [binaryOutcomeMatrix]; split_ifs
  · rfl
  · ext v j
    simp [realMatCLM_apply, Matrix.one_apply, apply_ite Complex.ofReal, sub_mul, ite_mul,
      Finset.sum_sub_distrib]

private lemma inner_maxEntangledState_realMatCLM {d : ℕ} (hd : 1 ≤ d)
    (X Y : Matrix (Fin d) (Fin d) ℝ) (hY : Y.IsSymm) :
    (⟪maxEntangledState d,
      (tensorLeftCLM (dB := d) (realMatCLM X) * tensorRightCLM (dA := d) (realMatCLM Y))
        (maxEntangledState d)⟫_ℂ).re =
      (d : ℝ)⁻¹ * Matrix.trace (X * Y) := by
  have hYt : (Y.map (Complex.ofRealHom : ℝ →+* ℂ))ᵀ = Y.map (Complex.ofRealHom : ℝ →+* ℂ) := by
    ext r s
    simp only [Matrix.transpose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, hY.apply r s]
  change (⟪maxEntangledState d,
    (tensorLeftCLM (dB := d) (Matrix.toEuclideanLin (X.map _)).toContinuousLinearMap *
      tensorRightCLM (dA := d) (Matrix.toEuclideanLin (Y.map _)).toContinuousLinearMap)
      (maxEntangledState d)⟫_ℂ).re = _
  rw [← hYt, inner_maxEntangledState_tensor_mul hd]
  have htr : Matrix.trace
      (X.map (Complex.ofRealHom : ℝ →+* ℂ) * Y.map (Complex.ofRealHom : ℝ →+* ℂ)) =
      ((Matrix.trace (X * Y) : ℝ) : ℂ) := by
    rw [Matrix.trace, Matrix.trace, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.diag_apply, Matrix.mul_apply]
  rw [htr]
  have hcast : ((d : ℂ)⁻¹) * ((Matrix.trace (X * Y) : ℝ) : ℂ) =
      (((d : ℝ)⁻¹ * Matrix.trace (X * Y) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

private lemma trace_binaryOutcomeMatrix_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (a b : Output2) :
    Matrix.trace (binaryOutcomeMatrix M a * binaryOutcomeMatrix N b) =
      match a, b with
      | 1, 1 => Matrix.trace (M * N)
      | 1, 0 => Matrix.trace M - Matrix.trace (M * N)
      | 0, 1 => Matrix.trace N - Matrix.trace (M * N)
      | 0, 0 => (d : ℝ) - Matrix.trace M - Matrix.trace N + Matrix.trace (M * N) := by
  (fin_cases a <;> fin_cases b <;>
    simp only [binaryOutcomeMatrix, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.zero_ne_one,
      ↓reduceIte, one_sub_mul, mul_one_sub, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin]); ring

/-- Dimension-`m` bipartite behavior obtained by measuring the permuted projections
`fourProjectionsFin m (π i)` on Alice and `fourProjectionsFin m (π j)` on Bob on the maximally
entangled state `maxEntangledState m`. -/
def permPairBehavior (m : ℕ) (π : Equiv.Perm Input4) :
    BipartiteCorrelation Input4 Input4 Output2 Output2 :=
  pvmCorrelationTable
    (fun i (a : Output2) ↦
      tensorLeftCLM (dB := m)
        (if a = 1 then fourProjectionsFin m (π i) else 1 - fourProjectionsFin m (π i)))
    (fun j (b : Output2) ↦
      tensorRightCLM (dA := m)
        (if b = 1 then fourProjectionsFin m (π j) else 1 - fourProjectionsFin m (π j)))
    (maxEntangledState m)

/-- Definitional formula for `permPairBehavior`. -/
theorem permPairBehavior_def (m : ℕ) (π : Equiv.Perm Input4) :
    permPairBehavior m π =
      pvmCorrelationTable
        (fun i (a : Output2) ↦
          tensorLeftCLM (dB := m)
            (if a = 1 then fourProjectionsFin m (π i) else 1 - fourProjectionsFin m (π i)))
        (fun j (b : Output2) ↦
          tensorRightCLM (dA := m)
            (if b = 1 then fourProjectionsFin m (π j) else 1 - fourProjectionsFin m (π j)))
        (maxEntangledState m) := by rfl

private lemma permPairBehavior_eq_trace {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm Input4)
    (i j : Input4) (a b : Output2) :
    permPairBehavior m π i j a b =
      (m : ℝ)⁻¹ *
        Matrix.trace (binaryOutcomeMatrix (fourProjectionMatrix m (π i)) a *
          binaryOutcomeMatrix (fourProjectionMatrix m (π j)) b) := by
  rw [permPairBehavior_def, pvmCorrelationTable_apply]
  have h1 : (if a = 1 then fourProjectionsFin m (π i) else 1 - fourProjectionsFin m (π i)) =
      realMatCLM (binaryOutcomeMatrix (fourProjectionMatrix m (π i)) a) := by
    rw [fourProjectionsFin_def]
    exact (realMatCLM_binaryOutcomeMatrix (fourProjectionMatrix m (π i)) a).symm
  have h2 : (if b = 1 then fourProjectionsFin m (π j) else 1 - fourProjectionsFin m (π j)) =
      realMatCLM (binaryOutcomeMatrix (fourProjectionMatrix m (π j)) b) := by
    rw [fourProjectionsFin_def]
    exact (realMatCLM_binaryOutcomeMatrix (fourProjectionMatrix m (π j)) b).symm
  rw [h1, h2]
  exact inner_maxEntangledState_realMatCLM hm _ _
    (isSymm_binaryOutcomeMatrix (isSymm_fourProjectionMatrix m (π j)) b)

/-- For every `m ≥ 3` and permutation `π ∈ S_4`, `permPairBehavior m π` belongs to
`FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 m m`. -/
theorem permPairBehavior_mem_fixedDimQuantumCorrelations {m : ℕ} (hm : 3 ≤ m)
    (π : Equiv.Perm Input4) :
    permPairBehavior m π ∈ FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 m m := by
  have hm1 : 1 ≤ m := by omega
  let E : Input4 → Output2 → EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    fun i a ↦ if a = 1 then fourProjectionsFin m (π i) else 1 - fourProjectionsFin m (π i)
  have hE : IsFiniteDimPOVM E := isFiniteDimPOVM_iff.mpr ⟨fun i a ↦ by
    dsimp only [E]; split_ifs
    · exact (isStarProjection_fourProjectionsFin m (π i)).nonneg
    · exact (isStarProjection_fourProjectionsFin m (π i)).one_sub.nonneg,
    fun i ↦ by dsimp only [E]; rw [Fin.sum_univ_two]; simp⟩
  exact mem_fixedDimQuantumCorrelations_iff.mpr
    ⟨hm1, hm1, pureStateDensity (maxEntangledState m), E, E,
      isDensityOperatorCLM_pureStateDensity (norm_maxEntangledState hm1), hE, hE,
      (povmCorrelationTable_pureStateDensity (maxEntangledState m) E E).symm⟩

private lemma card_perm_apply_eq (i r : Input4) :
    (Finset.univ.filter fun π : Equiv.Perm Input4 ↦ π i = r).card = 6 := by
  revert i r; decide

private lemma card_perm_pair_eq {i j : Input4} (hij : i ≠ j) (r s : Input4) :
    (Finset.univ.filter fun π : Equiv.Perm Input4 ↦ π i = r ∧ π j = s).card =
      if r = s then 0 else 2 := by
  revert i j hij r s; decide

private lemma sum_perm_single (i : Input4) (f : Input4 → ℝ) :
    (∑ π : Equiv.Perm Input4, f (π i)) = 6 * ∑ r : Input4, f r := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm Input4 ↦ π i)
    (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm Input4 ↦ π i = r), f (π i) = f r :=
    fun π hπ ↦ congrArg f (Finset.mem_filter.mp hπ).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_perm_apply_eq i r, nsmul_eq_mul]
  norm_num

private lemma sum_perm_pair {i j : Input4} (hij : i ≠ j) (g : Input4 → Input4 → ℝ) :
    (∑ π : Equiv.Perm Input4, g (π i) (π j)) =
      2 * ∑ r : Input4, ∑ s : Input4, if r = s then 0 else g r s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm Input4 ↦ (π i, π j))
    (fun _ _ ↦ Finset.mem_univ _), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfilt : Finset.univ.filter (fun π : Equiv.Perm Input4 ↦ (π i, π j) = (r, s)) =
      Finset.univ.filter (fun π : Equiv.Perm Input4 ↦ π i = r ∧ π j = s) := by
    ext π; simp [Prod.ext_iff]
  have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm Input4 ↦ π i = r ∧ π j = s),
      g (π i) (π j) = g r s := fun π hπ ↦ by
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hr, hs⟩; rw [hr, hs]
  rw [hfilt, Finset.sum_congr rfl hconst, Finset.sum_const, card_perm_pair_eq hij r s]
  by_cases hrs : r = s <;> simp [hrs, nsmul_eq_mul]

private lemma sum_trace_fourProjectionMatrix (m : ℕ) :
    (∑ r : Input4, Matrix.trace (fourProjectionMatrix m r)) = (m : ℝ) * discreteAlpha m := by
  have h := congrArg Matrix.trace (sum_fourProjectionMatrix m)
  rw [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    mul_comm] at h
  exact h

private lemma sum_offDiag_trace_fourProjectionMatrix_mul (m : ℕ) :
    (∑ r : Input4, ∑ s : Input4,
      if r = s then 0 else Matrix.trace (fourProjectionMatrix m r * fourProjectionMatrix m s)) =
      (m : ℝ) * discreteAlpha m * (discreteAlpha m - 1) := by
  have hsq :
      (∑ r : Input4, ∑ s : Input4,
        Matrix.trace (fourProjectionMatrix m r * fourProjectionMatrix m s)) =
        (m : ℝ) * discreteAlpha m ^ 2 := by
    have hprod :
        (∑ r : Input4, fourProjectionMatrix m r) * (∑ s : Input4, fourProjectionMatrix m s) =
          ∑ r : Input4, ∑ s : Input4, fourProjectionMatrix m r * fourProjectionMatrix m s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
    have h := congrArg Matrix.trace hprod
    rw [sum_fourProjectionMatrix m, smul_mul_smul, one_mul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, Matrix.trace_sum] at h
    simp_rw [Matrix.trace_sum] at h
    linarith [h]
  have hsplit : ∀ r : Input4,
      (∑ s : Input4, Matrix.trace (fourProjectionMatrix m r * fourProjectionMatrix m s)) =
        Matrix.trace (fourProjectionMatrix m r) +
          ∑ s : Input4,
            if r = s then 0
            else Matrix.trace (fourProjectionMatrix m r * fourProjectionMatrix m s) := fun r ↦ by
    have hterm : ∀ s : Input4,
        Matrix.trace (fourProjectionMatrix m r * fourProjectionMatrix m s) =
          (if r = s then Matrix.trace (fourProjectionMatrix m r) else 0) +
            (if r = s then 0
              else Matrix.trace (fourProjectionMatrix m r * fourProjectionMatrix m s)) := fun s ↦ by
      by_cases hrs : r = s
      · subst hrs; simp [mul_self_fourProjectionMatrix]
      · simp [hrs]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_add_distrib]
    congr 1; simp
  simp_rw [hsplit] at hsq
  rw [Finset.sum_add_distrib, sum_trace_fourProjectionMatrix m] at hsq
  linarith [show (m : ℝ) * discreteAlpha m ^ 2 - (m : ℝ) * discreteAlpha m =
    (m : ℝ) * discreteAlpha m * (discreteAlpha m - 1) by ring]

/-- Averaging `permPairBehavior m π` uniformly over all `24` permutations `π ∈ S_4` reproduces
`curveBehavior (discreteAlpha m)` for every `m ≥ 3`. -/
theorem avg_permPairBehavior_eq_curveBehavior {m : ℕ} (hm : 3 ≤ m) :
    ((24 : ℝ)⁻¹) • (∑ π : Equiv.Perm Input4, permPairBehavior m π) =
      curveBehavior (discreteAlpha m) := by
  have hm1 : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard24 : Fintype.card (Equiv.Perm Input4) = 24 := by decide
  ext i j a b
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, permPairBehavior_eq_trace hm1,
    trace_binaryOutcomeMatrix_mul, ← Finset.mul_sum]
  have hmarg : ∀ k : Input4,
      (∑ π : Equiv.Perm Input4, Matrix.trace (fourProjectionMatrix m (π k))) =
        6 * ((m : ℝ) * discreteAlpha m) := fun k ↦ by
    rw [sum_perm_single k (fun r ↦ Matrix.trace (fourProjectionMatrix m r)),
      sum_trace_fourProjectionMatrix m]
  by_cases hij : i = j
  · subst hij
    simp_rw [mul_self_fourProjectionMatrix]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sub_self, Finset.sum_const_zero, mul_zero,
        curveBehavior_diag_zero_zero, curveBehavior_diag_zero_one, curveBehavior_diag_one_zero,
        curveBehavior_diag_one_one]
    · have h00 : ∀ π : Equiv.Perm Input4,
          (m : ℝ) - Matrix.trace (fourProjectionMatrix m (π i)) -
            Matrix.trace (fourProjectionMatrix m (π i)) +
            Matrix.trace (fourProjectionMatrix m (π i)) =
            (m : ℝ) - Matrix.trace (fourProjectionMatrix m (π i)) := fun _ ↦ by ring
      simp_rw [h00]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard24, nsmul_eq_mul,
        hmarg i]
      field_simp [hm_ne]; ring
    · rw [hmarg i]; field_simp [hm_ne]; ring
  · have hpair :
        (∑ π : Equiv.Perm Input4,
          Matrix.trace (fourProjectionMatrix m (π i) * fourProjectionMatrix m (π j))) =
          2 * ((m : ℝ) * discreteAlpha m * (discreteAlpha m - 1)) := by
      rw [sum_perm_pair hij (fun r s ↦ Matrix.trace (fourProjectionMatrix m r *
          fourProjectionMatrix m s)), sum_offDiag_trace_fourProjectionMatrix_mul m]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard24, nsmul_eq_mul,
        hmarg i, hmarg j, hpair, curveBehavior_offDiag_zero_zero _ hij,
        curveBehavior_offDiag_zero_one _ hij, curveBehavior_offDiag_one_zero _ hij,
        curveBehavior_offDiag_one_one _ hij] <;>
      · field_simp [hm_ne]; ring

private def permFin24Equiv : Equiv.Perm Input4 ≃ Fin 24 :=
  (Fintype.equivFin (Equiv.Perm Input4)).trans
    (finCongr (by decide : Fintype.card (Equiv.Perm Input4) = 24))

private def permBlockIdxEquiv (m : ℕ) : Equiv.Perm Input4 × Fin m ≃ Fin (24 * m) :=
  (permFin24Equiv.prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv

private def permBlockDiag {m : ℕ} (B : Equiv.Perm Input4 → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (24 * m)) (Fin (24 * m)) ℝ :=
  Matrix.of fun p q ↦
    if ((permBlockIdxEquiv m).symm p).1 = ((permBlockIdxEquiv m).symm q).1 then
      B ((permBlockIdxEquiv m).symm p).1 ((permBlockIdxEquiv m).symm p).2
        ((permBlockIdxEquiv m).symm q).2
    else 0

private lemma permBlockDiag_one (m : ℕ) :
    permBlockDiag (fun _ : Equiv.Perm Input4 ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) = 1 := by
  ext p q
  simp only [permBlockDiag, Matrix.of_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : (permBlockIdxEquiv m).symm p ≠ (permBlockIdxEquiv m).symm q :=
      (permBlockIdxEquiv m).symm.injective.ne hpq
    by_cases h1 : ((permBlockIdxEquiv m).symm p).1 = ((permBlockIdxEquiv m).symm q).1
    · have h2 : ((permBlockIdxEquiv m).symm p).2 ≠ ((permBlockIdxEquiv m).symm q).2 :=
        fun h2 ↦ hne (Prod.ext h1 h2)
      simp [hpq, h1, h2]
    · simp [hpq, h1]

private lemma permBlockDiag_sub {m : ℕ} (B₁ B₂ : Equiv.Perm Input4 → Matrix (Fin m) (Fin m) ℝ) :
    permBlockDiag (fun π ↦ B₁ π - B₂ π) = permBlockDiag B₁ - permBlockDiag B₂ := by
  ext p q; simp only [permBlockDiag, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

private lemma permBlockDiag_isSymm {m : ℕ} {B : Equiv.Perm Input4 → Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ π, (B π).IsSymm) : (permBlockDiag B).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, permBlockDiag, Matrix.of_apply]
  by_cases h1 : ((permBlockIdxEquiv m).symm p).1 = ((permBlockIdxEquiv m).symm q).1
  · simp only [h1, ↓reduceIte, (hB _).apply]
  · have h2 : ((permBlockIdxEquiv m).symm q).1 ≠ ((permBlockIdxEquiv m).symm p).1 := Ne.symm h1
    simp [h1, h2]

private lemma permBlockDiag_mul {m : ℕ} (B₁ B₂ : Equiv.Perm Input4 → Matrix (Fin m) (Fin m) ℝ) :
    permBlockDiag B₁ * permBlockDiag B₂ = permBlockDiag (fun π ↦ B₁ π * B₂ π) := by
  ext p q
  rw [Matrix.mul_apply, ← (permBlockIdxEquiv m).sum_comp, Fintype.sum_prod_type]
  simp only [permBlockDiag, Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases h1 : ((permBlockIdxEquiv m).symm p).1 = ((permBlockIdxEquiv m).symm q).1
  · simp only [h1, ↓reduceIte]
    rw [Finset.sum_eq_single ((permBlockIdxEquiv m).symm q).1]
    · simp [Matrix.mul_apply]
    · intro π _ hπ; simp [hπ.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [h1, ↓reduceIte]
    refine Finset.sum_eq_zero fun π _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hpπ : ((permBlockIdxEquiv m).symm p).1 = π
    · subst hpπ; simp [h1]
    · simp [hpπ]

private lemma trace_permBlockDiag {m : ℕ} (B : Equiv.Perm Input4 → Matrix (Fin m) (Fin m) ℝ) :
    Matrix.trace (permBlockDiag B) = ∑ π : Equiv.Perm Input4, Matrix.trace (B π) := by
  rw [Matrix.trace, ← (permBlockIdxEquiv m).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun π _ ↦ by simp [permBlockDiag, Matrix.trace]

/-- Explicit `(24 * m) × (24 * m)` real symmetric block-direct-sum projection matrix
`Q_i = ⨁_{π ∈ S_4} P_{π(i)}`. -/
def symmetrizedFourProjectionMatrix (m : ℕ) (i : Input4) :
    Matrix (Fin (24 * m)) (Fin (24 * m)) ℝ :=
  permBlockDiag fun π ↦ fourProjectionMatrix m (π i)

/-- Symmetry of `symmetrizedFourProjectionMatrix m i`. -/
theorem isSymm_symmetrizedFourProjectionMatrix (m : ℕ) (i : Input4) :
    (symmetrizedFourProjectionMatrix m i).IsSymm :=
  permBlockDiag_isSymm fun π ↦ isSymm_fourProjectionMatrix m (π i)

/-- Idempotence of `symmetrizedFourProjectionMatrix m i`. -/
@[simp]
theorem mul_self_symmetrizedFourProjectionMatrix (m : ℕ) (i : Input4) :
    symmetrizedFourProjectionMatrix m i * symmetrizedFourProjectionMatrix m i =
      symmetrizedFourProjectionMatrix m i := by
  dsimp only [symmetrizedFourProjectionMatrix]
  rw [permBlockDiag_mul]
  congr 1; ext1 π
  exact mul_self_fourProjectionMatrix m (π i)

/-- The four symmetrized `(24 * m) × (24 * m)` projection matrices sum to `discreteAlpha m • 1`. -/
@[simp]
theorem sum_symmetrizedFourProjectionMatrix (m : ℕ) :
    ∑ i : Input4, symmetrizedFourProjectionMatrix m i =
      discreteAlpha m • (1 : Matrix (Fin (24 * m)) (Fin (24 * m)) ℝ) := by
  ext p q
  rw [Matrix.sum_apply, ← permBlockDiag_one m, Matrix.smul_apply]
  simp only [symmetrizedFourProjectionMatrix, permBlockDiag, Matrix.of_apply, smul_eq_mul]
  by_cases h1 : ((permBlockIdxEquiv m).symm p).1 = ((permBlockIdxEquiv m).symm q).1
  · simp only [h1, ↓reduceIte]
    set π := ((permBlockIdxEquiv m).symm q).1
    have hsum : (∑ i : Input4,
        fourProjectionMatrix m (π i) ((permBlockIdxEquiv m).symm p).2
          ((permBlockIdxEquiv m).symm q).2) =
        (∑ r : Input4,
          fourProjectionMatrix m r ((permBlockIdxEquiv m).symm p).2
            ((permBlockIdxEquiv m).symm q).2) :=
      Equiv.sum_comp π fun r ↦
        fourProjectionMatrix m r ((permBlockIdxEquiv m).symm p).2
          ((permBlockIdxEquiv m).symm q).2
    rw [hsum, ← Matrix.sum_apply, sum_fourProjectionMatrix m, Matrix.smul_apply, smul_eq_mul]
  · simp [h1]

/-- Normalized trace marginal `((24 * m : ℕ) : ℝ)⁻¹ * Tr(Q_i) = discreteAlpha m / 4` for `m ≥ 1`. -/
theorem normalizedTrace_symmetrizedFourProjectionMatrix {m : ℕ} (hm : 1 ≤ m) (i : Input4) :
    (((24 * m : ℕ) : ℝ)⁻¹) * Matrix.trace (symmetrizedFourProjectionMatrix m i) =
      discreteAlpha m / 4 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [symmetrizedFourProjectionMatrix]
  rw [trace_permBlockDiag,
    sum_perm_single i (fun r ↦ Matrix.trace (fourProjectionMatrix m r)),
    sum_trace_fourProjectionMatrix m, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hm_ne]; ring

/-- Normalized trace pair expectation `((24 * m : ℕ) : ℝ)⁻¹ * Tr(Q_i Q_j) = α (α - 1) / 12` for
distinct inputs `i ≠ j` and `m ≥ 1`. -/
theorem normalizedTrace_symmetrizedFourProjectionMatrix_mul_offDiag {m : ℕ} (hm : 1 ≤ m)
    {i j : Input4} (hij : i ≠ j) :
    (((24 * m : ℕ) : ℝ)⁻¹) *
      Matrix.trace (symmetrizedFourProjectionMatrix m i * symmetrizedFourProjectionMatrix m j) =
      discreteAlpha m * (discreteAlpha m - 1) / 12 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [symmetrizedFourProjectionMatrix]
  rw [permBlockDiag_mul, trace_permBlockDiag,
    sum_perm_pair hij (fun r s ↦ Matrix.trace (fourProjectionMatrix m r *
      fourProjectionMatrix m s)),
    sum_offDiag_trace_fourProjectionMatrix_mul m, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hm_ne]; ring

/-- Orthogonal projections `Q_i` on `EuclideanSpace ℂ (Fin (24 * m))` induced by
`symmetrizedFourProjectionMatrix m i`. -/
def symmetrizedFourProjectionsFin (m : ℕ) (i : Input4) :
    EuclideanSpace ℂ (Fin (24 * m)) →L[ℂ] EuclideanSpace ℂ (Fin (24 * m)) :=
  realMatCLM (symmetrizedFourProjectionMatrix m i)

/-- Definitional formula for `symmetrizedFourProjectionsFin`. -/
theorem symmetrizedFourProjectionsFin_def (m : ℕ) (i : Input4) :
    symmetrizedFourProjectionsFin m i =
      (Matrix.toEuclideanLin
        ((symmetrizedFourProjectionMatrix m i).map
          (Complex.ofRealHom : ℝ →+* ℂ))).toContinuousLinearMap := by rfl

/-- Each `symmetrizedFourProjectionsFin m i` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_symmetrizedFourProjectionsFin (m : ℕ) (i : Input4) :
    IsStarProjection (symmetrizedFourProjectionsFin m i) := by
  rw [isStarProjection_iff, symmetrizedFourProjectionsFin]
  exact ⟨by rw [IsIdempotentElem, ← realMatCLM_mul, mul_self_symmetrizedFourProjectionMatrix],
    by rw [IsSelfAdjoint, star_realMatCLM, (isSymm_symmetrizedFourProjectionMatrix m i).eq]⟩

private lemma symmetrizedPVM_eq_curveBehavior {m : ℕ} (hm : 3 ≤ m) :
    pvmCorrelationTable
      (fun i (a : Output2) ↦
        tensorLeftCLM (dB := 24 * m)
          (if a = 1 then symmetrizedFourProjectionsFin m i
            else 1 - symmetrizedFourProjectionsFin m i))
      (fun j (b : Output2) ↦
        tensorRightCLM (dA := 24 * m)
          (if b = 1 then symmetrizedFourProjectionsFin m j
            else 1 - symmetrizedFourProjectionsFin m j))
      (maxEntangledState (24 * m)) = curveBehavior (discreteAlpha m) := by
  have hd : 1 ≤ 24 * m := by omega
  have hm1 : 1 ≤ m := by omega
  rw [← avg_permPairBehavior_eq_curveBehavior hm]
  ext i j a b
  simp only [pvmCorrelationTable_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    permPairBehavior_eq_trace hm1]
  have h1 : (if a = 1 then symmetrizedFourProjectionsFin m i
        else 1 - symmetrizedFourProjectionsFin m i) =
      realMatCLM (binaryOutcomeMatrix (symmetrizedFourProjectionMatrix m i) a) :=
    (realMatCLM_binaryOutcomeMatrix (symmetrizedFourProjectionMatrix m i) a).symm
  have h2 : (if b = 1 then symmetrizedFourProjectionsFin m j
        else 1 - symmetrizedFourProjectionsFin m j) =
      realMatCLM (binaryOutcomeMatrix (symmetrizedFourProjectionMatrix m j) b) :=
    (realMatCLM_binaryOutcomeMatrix (symmetrizedFourProjectionMatrix m j) b).symm
  rw [h1, h2, inner_maxEntangledState_realMatCLM hd _ _
    (isSymm_binaryOutcomeMatrix (isSymm_symmetrizedFourProjectionMatrix m j) b)]
  have hblk : ∀ k : Input4, ∀ c : Output2,
      binaryOutcomeMatrix (symmetrizedFourProjectionMatrix m k) c =
        permBlockDiag fun π ↦ binaryOutcomeMatrix (fourProjectionMatrix m (π k)) c := fun k c ↦ by
    dsimp only [binaryOutcomeMatrix, symmetrizedFourProjectionMatrix]
    split_ifs
    · rfl
    · rw [permBlockDiag_sub, permBlockDiag_one]
  rw [hblk i a, hblk j b, permBlockDiag_mul, trace_permBlockDiag, Nat.cast_mul, Nat.cast_ofNat,
    mul_inv, ← Finset.mul_sum, mul_assoc]

/-- For every `m ≥ 3`, `curveBehavior (discreteAlpha m)` belongs to `FiniteTensorCorrelations`
($C_q$). -/
theorem curveBehavior_discreteAlpha_mem_finiteTensorCorrelations {m : ℕ} (hm : 3 ≤ m) :
    curveBehavior (discreteAlpha m) ∈
      FiniteTensorCorrelations Input4 Input4 Output2 Output2 := by
  have hd : 1 ≤ 24 * m := by omega
  let E : Input4 → Output2 →
      EuclideanSpace ℂ (Fin (24 * m)) →L[ℂ] EuclideanSpace ℂ (Fin (24 * m)) :=
    fun i a ↦ if a = 1 then symmetrizedFourProjectionsFin m i
      else 1 - symmetrizedFourProjectionsFin m i
  have hPVM : IsCompletePVMSystem (EuclideanSpace ℂ (Fin (24 * m))) E := by
    refine ⟨fun i a ↦ ?_, fun i a₁ a₂ hne ↦ ?_, fun i ↦ ?_⟩
    · fin_cases a
      · exact (isStarProjection_symmetrizedFourProjectionsFin m i).one_sub
      · exact isStarProjection_symmetrizedFourProjectionsFin m i
    · fin_cases a₁ <;> fin_cases a₂
      · exact (hne rfl).elim
      · simp [E, (isStarProjection_symmetrizedFourProjectionsFin m i).isIdempotentElem.eq, sub_mul]
      · simp [E, (isStarProjection_symmetrizedFourProjectionsFin m i).isIdempotentElem.eq, mul_sub]
      · exact (hne rfl).elim
    · simp [E, Fin.sum_univ_two]
  exact ⟨24 * m, 24 * m, hd, hd, E, E, maxEntangledState (24 * m), hPVM, hPVM,
    norm_maxEntangledState hd, (symmetrizedPVM_eq_curveBehavior hm).symm⟩

/-- For every `m ≥ 3`, `curveBehavior (discreteAlpha m)` is realized in local quantum dimensions
`(24 * m, 24 * m)` (`FixedDimQuantumCorrelations`). -/
theorem curveBehavior_discreteAlpha_mem_fixedDimQuantumCorrelations {m : ℕ} (hm : 3 ≤ m) :
    curveBehavior (discreteAlpha m) ∈
      FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 (24 * m) (24 * m) := by
  have hd : 1 ≤ 24 * m := by omega
  let E : Input4 → Output2 →
      EuclideanSpace ℂ (Fin (24 * m)) →L[ℂ] EuclideanSpace ℂ (Fin (24 * m)) :=
    fun i a ↦ if a = 1 then symmetrizedFourProjectionsFin m i
      else 1 - symmetrizedFourProjectionsFin m i
  have hE : IsFiniteDimPOVM E := isFiniteDimPOVM_iff.mpr ⟨fun i a ↦ by
    dsimp only [E]; split_ifs
    · exact (isStarProjection_symmetrizedFourProjectionsFin m i).nonneg
    · exact (isStarProjection_symmetrizedFourProjectionsFin m i).one_sub.nonneg,
    fun i ↦ by dsimp only [E]; rw [Fin.sum_univ_two]; simp⟩
  rw [mem_fixedDimQuantumCorrelations_iff]
  refine ⟨hd, hd, pureStateDensity (maxEntangledState (24 * m)), E, E,
    isDensityOperatorCLM_pureStateDensity (norm_maxEntangledState hd), hE, hE, ?_⟩
  rw [povmCorrelationTable_pureStateDensity]
  exact (symmetrizedPVM_eq_curveBehavior hm).symm

end SymmetrizedRealization

/-! ### 3. The Exact Polynomial Slice -/

section ExactSlice

/-- **Exact slice theorem (sandwich form).** For every set `C` of four-input binary-output
correlations satisfying `FiniteTensorCorrelations ⊆ C ⊆ CommutingOperatorCorrelations`, the
intersection of the curve `curveBehavior α` on `(1, 2)` with `C` is `{2 - 2 / m | m ≥ 3}`. -/
theorem exactSlice_sandwich
    {C : Set (BipartiteCorrelation Input4 Input4 Output2 Output2)}
    (hCq : FiniteTensorCorrelations Input4 Input4 Output2 Output2 ⊆ C)
    (hCqc : C ⊆ CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :
    {α ∈ Set.Ioo (1 : ℝ) 2 | curveBehavior α ∈ C} =
      {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m} := by
  ext α
  constructor
  · rintro ⟨hα, hpC⟩
    obtain ⟨K, _, _, _, _, P, hP, hsum⟩ :=
      exists_four_projections_of_synchronous_cqc_witnessF_zero (hCqc hpC)
        (isSynchronous_curveBehavior α) (witnessF_curveBehavior α)
    exact exists_discreteAlpha_of_sum_four_projections P hP hsum hα
  · rintro ⟨m, hm, rfl⟩
    exact ⟨discreteAlpha_mem_Ioo hm,
      hCq (curveBehavior_discreteAlpha_mem_finiteTensorCorrelations hm)⟩

/-- Exact parameter slice of `FiniteTensorCorrelations` ($C_q$) along `curveBehavior` on `(1, 2)`.
-/
theorem exactSlice_finiteTensor :
    {α ∈ Set.Ioo (1 : ℝ) 2 |
      curveBehavior α ∈ FiniteTensorCorrelations Input4 Input4 Output2 Output2} =
      {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m} :=
  exactSlice_sandwich Subset.rfl
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _)

/-- Exact parameter slice of `MixedPOVMCorrelations` along `curveBehavior` on `(1, 2)`. -/
theorem exactSlice_mixedPOVM :
    {α ∈ Set.Ioo (1 : ℝ) 2 |
      curveBehavior α ∈ MixedPOVMCorrelations Input4 Input4 Output2 Output2} =
      {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m} := by
  rw [mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
  exact exactSlice_finiteTensor

/-- Exact parameter slice of `ApproxTensorCorrelations` ($C_{qa}$) along `curveBehavior` on
`(1, 2)`. -/
theorem exactSlice_approxTensor :
    {α ∈ Set.Ioo (1 : ℝ) 2 |
      curveBehavior α ∈ ApproxTensorCorrelations Input4 Input4 Output2 Output2} =
      {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m} := by
  refine exactSlice_sandwich
    (finiteTensorCorrelations_subset_approxTensorCorrelations _ _ _ _) ?_
  rw [approxTensorCorrelations_def, ← mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations]
  exact approxTensorCorrelations_subset_cqc Input4 Input4

/-- Exact parameter slice of `CommutingOperatorCorrelations` ($C_{qc}$) along `curveBehavior` on
`(1, 2)`. -/
theorem exactSlice_commutingOperator :
    {α ∈ Set.Ioo (1 : ℝ) 2 |
      curveBehavior α ∈ CommutingOperatorCorrelations Input4 Input4 Output2 Output2} =
      {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m} :=
  exactSlice_sandwich
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations _ _ _ _) Subset.rfl

end ExactSlice

end Papers.arxiv_2609_18865
