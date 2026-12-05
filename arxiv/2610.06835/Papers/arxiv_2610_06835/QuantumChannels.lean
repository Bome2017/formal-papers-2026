module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.WitnessSets

/-!
# Quantum Channels, Partial Traces, and Tensor Products

This module provides reusable quantum-channel and tensor-product infrastructure used across
Sections 5.3, 7, 8, and 9 of *Distributional Quantum Query Complexity*
(Ben-David & Ebtehaj, arXiv:2610.06835):

- Reindexing helpers (`submatrix_equiv_isHermitian`) and Kraus-represented completely positive
  trace-preserving maps (`krausMap`, `krausAdjoint`,
  `IsKrausTP`), norm contraction (`krausAdjoint_opNorm_le`, `krausMap_traceNorm_le`), and
  data processing of root fidelity (`rootFidelity_krausMap_ge`).
- Binary Kronecker product (`⊗ₖ`) multiplicativity of `CFC.sqrt`, `traceNorm`, and `rootFidelity`,
  partial trace (`partialTraceLeft`), and state-insertion channels (`X ↦ ρ ⊗ₖ X`).
- Finite `k`-fold tensor products (`matTensor`, `matTensorPow`), multiplicativity of `PosSemidef`,
  `CFC.sqrt`, `traceNorm`, `rootFidelity`, and `opNorm`, plus the coordinate-splitting equivalence
  `splitCoordEquiv` and telescoping identity `matTensorPow_sub_eq_sum`.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators Kronecker
open Matrix Cslib.Quantum

namespace Papers.arxiv_2610_06835

public section

private lemma isHermitian_trace_im {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : A.trace.im = 0 := by
  have hdiag : ∀ i : ι, (A i i).im = 0 := fun i => by
    have h := congrFun (congrFun hA.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    exact Complex.conj_eq_iff_im.mp h
  simp [Matrix.trace, Matrix.diag, hdiag]

private lemma posSemidef_finset_sum {ι κ : Type*} (s : Finset κ)
    {f : κ → Matrix ι ι ℂ} (hf : ∀ r ∈ s, (f r).PosSemidef) :
    (∑ r ∈ s, f r).PosSemidef := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ => by simpa using Matrix.PosSemidef.zero) ?_
  intro a t hat ih h
  rw [Finset.sum_insert hat]
  exact (h a (Finset.mem_insert_self a t)).add
    (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

/-! ### Helper lemmas for reindexing by equivalences -/

section ReindexEquiv

lemma submatrix_equiv_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma submatrix_equiv_conjTranspose {α β : Type*} (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e)ᴴ = (Aᴴ).submatrix e e := by
  ext i j; simp [Matrix.conjTranspose_apply]

lemma submatrix_equiv_one {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = (1 : Matrix α α ℂ) := by
  ext i j; simp [Matrix.one_apply, e.injective.eq_iff]

lemma submatrix_equiv_trace {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma submatrix_equiv_posSemidef {α β : Type*} (e : α ≃ β) {A : Matrix β β ℂ}
    (hA : A.PosSemidef) : (A.submatrix e e).PosSemidef :=
  hA.submatrix e

lemma submatrix_equiv_isHermitian {α β : Type*} (e : α ≃ β) {A : Matrix β β ℂ}
    (hA : A.IsHermitian) : (A.submatrix e e).IsHermitian := by
  rw [Matrix.IsHermitian, submatrix_equiv_conjTranspose, hA.eq]

lemma submatrix_equiv_hadamard {α β : Type*} (e : α ≃ β) (A B : Matrix β β ℂ) :
    (A ⊙ B).submatrix e e = A.submatrix e e ⊙ B.submatrix e e := by
  ext i j; simp [Matrix.hadamard_apply]

lemma submatrix_equiv_hsInner {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    hsInner (A.submatrix e e) (B.submatrix e e) = hsInner A B := by
  rw [hsInner_def, hsInner_def]
  rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, submatrix_equiv_trace]

private lemma submatrix_equiv_opNorm_le {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (f : γ ≃ δ) (M : Matrix δ δ ℂ) :
    opNorm (M.submatrix f f) ≤ opNorm M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg M) fun v => ?_
  let w : EuclideanSpace ℂ δ := WithLp.toLp 2 (fun d => v.ofLp (f.symm d))
  have hnorm_w : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv f.symm _ _ (fun _ => rfl)
    exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp hsq
  have hnorm_mv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M.submatrix f f) v‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M w‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M.submatrix f f) v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv f _ _ fun c => ?_
      congr 2
      change (M.submatrix f f *ᵥ v.ofLp) c = (M *ᵥ w.ofLp) (f c)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, w]
      exact Fintype.sum_equiv f _ _ (fun x => by simp)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm_mv, ← hnorm_w]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) w

lemma submatrix_equiv_opNorm {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℂ) :
    opNorm (A.submatrix e e) = opNorm A := by
  refine le_antisymm (submatrix_equiv_opNorm_le e A) ?_
  have hback : (A.submatrix e e).submatrix e.symm e.symm = A := by ext i j; simp
  simpa [hback] using submatrix_equiv_opNorm_le e.symm (A.submatrix e e)

end ReindexEquiv

/-! ### Kraus quantum channels, norm contraction, and data processing -/

section KrausChannels

/-- A completely positive map in Kraus form: `Φ(X) = ∑ r, K r * X * (K r)ᴴ`. -/
@[expose] def krausMap {α β γ : Type*} [Fintype α] [Fintype γ]
    (K : γ → Matrix β α ℂ) (X : Matrix α α ℂ) : Matrix β β ℂ :=
  ∑ r : γ, K r * X * (K r)ᴴ

lemma krausMap_def {α β γ : Type*} [Fintype α] [Fintype γ]
    (K : γ → Matrix β α ℂ) (X : Matrix α α ℂ) :
    krausMap K X = ∑ r : γ, K r * X * (K r)ᴴ := rfl

/-- The Hilbert-Schmidt adjoint of `krausMap K`: `Φ†(Y) = ∑ r, (K r)ᴴ * Y * K r`. -/
@[expose] def krausAdjoint {α β γ : Type*} [Fintype β] [Fintype γ]
    (K : γ → Matrix β α ℂ) (Y : Matrix β β ℂ) : Matrix α α ℂ :=
  ∑ r : γ, (K r)ᴴ * Y * K r

lemma krausAdjoint_def {α β γ : Type*} [Fintype β] [Fintype γ]
    (K : γ → Matrix β α ℂ) (Y : Matrix β β ℂ) :
    krausAdjoint K Y = ∑ r : γ, (K r)ᴴ * Y * K r := rfl

/-- Trace-preservation condition for a Kraus family: `∑ r, (K r)ᴴ * K r = 1`. -/
@[expose] def IsKrausTP {α β γ : Type*} [DecidableEq α] [Fintype β] [Fintype γ]
    (K : γ → Matrix β α ℂ) : Prop :=
  ∑ r : γ, (K r)ᴴ * K r = 1

lemma IsKrausTP_def {α β γ : Type*} [DecidableEq α] [Fintype β] [Fintype γ]
    (K : γ → Matrix β α ℂ) : IsKrausTP K ↔ ∑ r : γ, (K r)ᴴ * K r = 1 := Iff.rfl

lemma krausMap_posSemidef {α β γ : Type*} [Fintype α] [Fintype γ]
    (K : γ → Matrix β α ℂ) {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    (krausMap K A).PosSemidef := by
  unfold krausMap
  refine posSemidef_finset_sum Finset.univ fun r _ => ?_
  simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
    hA.conjTranspose_mul_mul_same (K r)ᴴ

lemma krausAdjoint_posSemidef {α β γ : Type*} [Fintype β] [Fintype γ]
    (K : γ → Matrix β α ℂ) {B : Matrix β β ℂ} (hB : B.PosSemidef) :
    (krausAdjoint K B).PosSemidef := by
  unfold krausAdjoint
  exact posSemidef_finset_sum Finset.univ fun r _ => hB.conjTranspose_mul_mul_same (K r)

lemma krausMap_isHermitian {α β γ : Type*} [Fintype α] [Fintype γ]
    (K : γ → Matrix β α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (krausMap K A).IsHermitian := by
  rw [Matrix.IsHermitian, krausMap, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

lemma krausAdjoint_isHermitian {α β γ : Type*} [Fintype β] [Fintype γ]
    (K : γ → Matrix β α ℂ) {B : Matrix β β ℂ} (hB : B.IsHermitian) :
    (krausAdjoint K B).IsHermitian := by
  rw [Matrix.IsHermitian, krausAdjoint, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hB.eq, Matrix.mul_assoc]

lemma krausAdjoint_one {α β γ : Type*} [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    {K : γ → Matrix β α ℂ} (hK : IsKrausTP K) :
    krausAdjoint K 1 = 1 := by
  simpa [krausAdjoint, IsKrausTP, Matrix.mul_one] using hK

lemma krausMap_trace {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    {K : γ → Matrix β α ℂ} (hK : IsKrausTP K) (X : Matrix α α ℂ) :
    (krausMap K X).trace = X.trace := by
  unfold krausMap
  rw [Matrix.trace_sum]
  have hterm : ∀ r : γ, (K r * X * (K r)ᴴ).trace = ((K r)ᴴ * K r * X).trace := fun r => by
    calc (K r * X * (K r)ᴴ).trace
        = ((K r)ᴴ * (K r * X)).trace := Matrix.trace_mul_comm _ _
      _ = ((K r)ᴴ * K r * X).trace := by rw [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

lemma hsInner_krausMap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (K : γ → Matrix β α ℂ) (Y : Matrix β β ℂ) (X : Matrix α α ℂ) :
    hsInner Y (krausMap K X) = hsInner (krausAdjoint K Y) X := by
  rw [hsInner_def, hsInner_def]; unfold krausMap krausAdjoint
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.conjTranspose_sum, Finset.sum_mul,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (Yᴴ * (K r * X * (K r)ᴴ)).trace
      = (Yᴴ * (K r * X) * (K r)ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = ((K r)ᴴ * (Yᴴ * (K r * X))).trace := Matrix.trace_mul_comm _ _
    _ = ((K r)ᴴ * (Yᴴ * K r) * X).trace := by simp only [Matrix.mul_assoc]

lemma hsInnerRe_krausMap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (K : γ → Matrix β α ℂ) (Y : Matrix β β ℂ) (X : Matrix α α ℂ) :
    hsInnerRe Y (krausMap K X) = hsInnerRe (krausAdjoint K Y) X := by
  simp [hsInnerRe_def, hsInner_krausMap]

private lemma inner_toEuclideanCLM_eq {δ : Type*} [Fintype δ] [DecidableEq δ]
    (M : Matrix δ δ ℂ) (u v : EuclideanSpace ℂ δ) :
    inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) M v) = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [inner_eq_star_dotProduct_left]
  rfl

private lemma norm_sq_ofReal_eq_star_dotProduct {δ : Type*} [Fintype δ]
    (z : EuclideanSpace ℂ δ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = star z.ofLp ⬝ᵥ z.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- Operator-norm contraction (`lem:channel-norm-contraction`, dual form): for any Kraus TP
channel `Φ`, its adjoint `Φ†` satisfies `‖Φ†(Y)‖ ≤ ‖Y‖`. -/
theorem krausAdjoint_opNorm_le {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ]
    {K : γ → Matrix β α ℂ} (hK : IsKrausTP K) (Y : Matrix β β ℂ) :
    opNorm (krausAdjoint K Y) ≤ opNorm Y := by
  refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg Y) fun v => ?_
  set w := Matrix.toEuclideanCLM (𝕜 := ℂ) (krausAdjoint K Y) v
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact mul_nonneg (opNorm_nonneg Y) (norm_nonneg v)
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
  have hquad : ∀ u : EuclideanSpace ℂ α,
      ∑ r : γ, ‖(WithLp.toLp 2 (K r *ᵥ u.ofLp) : EuclideanSpace ℂ β)‖ ^ 2 = ‖u‖ ^ 2 := by
    intro u
    have hre : (∑ r : γ, star (K r *ᵥ u.ofLp) ⬝ᵥ (K r *ᵥ u.ofLp)) =
        star u.ofLp ⬝ᵥ u.ofLp := by
      have hterm : ∀ r : γ, star (K r *ᵥ u.ofLp) ⬝ᵥ (K r *ᵥ u.ofLp) =
          star u.ofLp ⬝ᵥ (((K r)ᴴ * K r) *ᵥ u.ofLp) := fun r => by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      simp_rw [hterm]
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
    have hc : ((∑ r : γ, ‖(WithLp.toLp 2 (K r *ᵥ u.ofLp) : EuclideanSpace ℂ β)‖ ^ 2 : ℝ) : ℂ) =
        ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [norm_sq_ofReal_eq_star_dotProduct]
      exact hre
    exact Complex.ofReal_injective hc
  have hinner : inner ℂ w w = ∑ r : γ,
      inner ℂ (WithLp.toLp 2 (K r *ᵥ w.ofLp) : EuclideanSpace ℂ β)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) Y (WithLp.toLp 2 (K r *ᵥ v.ofLp))) := by
    change inner ℂ w (Matrix.toEuclideanCLM (𝕜 := ℂ) (krausAdjoint K Y) v) = _
    rw [inner_toEuclideanCLM_eq, krausAdjoint, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_toEuclideanCLM_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    change star w.ofLp ⬝ᵥ (((K r)ᴴ * Y * K r) *ᵥ v.ofLp) =
      star w.ofLp ⬝ᵥ ((K r)ᴴ *ᵥ (Y *ᵥ (K r *ᵥ v.ofLp)))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hww_norm : ‖w‖ ^ 2 = ‖inner ℂ w w‖ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have hle : ‖w‖ ^ 2 ≤ opNorm Y * (‖w‖ * ‖v‖) := by
    rw [hww_norm, hinner]
    calc ‖∑ r : γ, inner ℂ (WithLp.toLp 2 (K r *ᵥ w.ofLp) : EuclideanSpace ℂ β)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) Y (WithLp.toLp 2 (K r *ᵥ v.ofLp)))‖
        ≤ ∑ r : γ, ‖inner ℂ (WithLp.toLp 2 (K r *ᵥ w.ofLp) : EuclideanSpace ℂ β)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) Y (WithLp.toLp 2 (K r *ᵥ v.ofLp)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r : γ, ‖(WithLp.toLp 2 (K r *ᵥ w.ofLp) : EuclideanSpace ℂ β)‖ *
            (opNorm Y * ‖(WithLp.toLp 2 (K r *ᵥ v.ofLp) : EuclideanSpace ℂ β)‖) := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) Y) _)
              (norm_nonneg _))
      _ = opNorm Y * ∑ r : γ,
            ‖(WithLp.toLp 2 (K r *ᵥ w.ofLp) : EuclideanSpace ℂ β)‖ *
            ‖(WithLp.toLp 2 (K r *ᵥ v.ofLp) : EuclideanSpace ℂ β)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ opNorm Y * (Real.sqrt (∑ r : γ,
            ‖(WithLp.toLp 2 (K r *ᵥ w.ofLp) : EuclideanSpace ℂ β)‖ ^ 2) *
            Real.sqrt (∑ r : γ,
            ‖(WithLp.toLp 2 (K r *ᵥ v.ofLp) : EuclideanSpace ℂ β)‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (opNorm_nonneg Y)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun r : γ => ‖(WithLp.toLp 2 (K r *ᵥ w.ofLp) : EuclideanSpace ℂ β)‖)
            (fun r : γ => ‖(WithLp.toLp 2 (K r *ᵥ v.ofLp) : EuclideanSpace ℂ β)‖)
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le hcs
      _ = opNorm Y * (‖w‖ * ‖v‖) := by
          rw [hquad w, hquad v, Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (norm_nonneg v)]
  nlinarith

/-- Trace-norm contraction (`lem:channel-norm-contraction`, primal form): for any Kraus TP
channel `Φ`, `‖Φ(X)‖₁ ≤ ‖X‖₁`. -/
theorem krausMap_traceNorm_le {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ]
    {K : γ → Matrix β α ℂ} (hK : IsKrausTP K) (X : Matrix α α ℂ) :
    (krausMap K X).traceNorm ≤ X.traceNorm := by
  obtain ⟨U, hU, hpolar⟩ := exists_polar_decomp (krausMap K X)
  have hUh_op : opNorm U ≤ 1 := by
    have hU1 : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
    have hsq : opNorm U ^ 2 ≤ 1 := by
      rw [opNorm_sq_eq_opNorm_conjTranspose_mul, hU1]
      by_cases hne : Nonempty β
      · rw [opNorm_one]
      · have h0 : (1 : Matrix β β ℂ) = 0 := by ext i; exact (hne ⟨i⟩).elim
        rw [h0, opNorm_zero]; norm_num
    nlinarith [opNorm_nonneg U]
  have htn_eq : (krausMap K X).traceNorm = ‖hsInner U (krausMap K X)‖ := by
    have h1 : Uᴴ * krausMap K X = CFC.sqrt ((krausMap K X)ᴴ * krausMap K X) := by
      have hUU : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
      calc Uᴴ * krausMap K X
          = Uᴴ * (U * CFC.sqrt ((krausMap K X)ᴴ * krausMap K X)) := by rw [← hpolar]
        _ = (Uᴴ * U) * CFC.sqrt ((krausMap K X)ᴴ * krausMap K X) := by rw [Matrix.mul_assoc]
        _ = CFC.sqrt ((krausMap K X)ᴴ * krausMap K X) := by rw [hUU, Matrix.one_mul]
    have hpsd : (CFC.sqrt ((krausMap K X)ᴴ * krausMap K X)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have htr_eq : hsInner U (krausMap K X) = ((krausMap K X).traceNorm : ℂ) := by
      rw [hsInner_def, h1, Matrix.traceNorm]
      exact Complex.ext rfl (by simpa using isHermitian_trace_im hpsd.isHermitian)
    rw [htr_eq, Complex.norm_real, Real.norm_of_nonneg (Matrix.traceNorm_nonneg _)]
  calc (krausMap K X).traceNorm
      = ‖hsInner U (krausMap K X)‖ := htn_eq
    _ = ‖hsInner (krausAdjoint K U) X‖ := by rw [hsInner_krausMap]
    _ ≤ opNorm (krausAdjoint K U) * X.traceNorm :=
        norm_hsInner_le_opNorm_mul_traceNorm _ _
    _ ≤ opNorm U * X.traceNorm :=
        mul_le_mul_of_nonneg_right (krausAdjoint_opNorm_le hK U) (Matrix.traceNorm_nonneg _)
    _ ≤ 1 * X.traceNorm :=
        mul_le_mul_of_nonneg_right hUh_op (Matrix.traceNorm_nonneg _)
    _ = X.traceNorm := one_mul _

/-- Data processing (monotonicity) of root fidelity under any Kraus TP quantum channel:
`F(A, B) ≤ F(Φ(A), Φ(B))`. -/
theorem rootFidelity_krausMap_ge {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ]
    {K : γ → Matrix β α ℂ} (hK : IsKrausTP K)
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity A B ≤ rootFidelity (krausMap K A) (krausMap K B) := by
  classical
  let SA : Matrix α α ℂ := CFC.sqrt A
  let SB : Matrix α α ℂ := CFC.sqrt B
  have hSA_herm : SA.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSB_herm : SB.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hSA_sq : SA * SAᴴ = A := by
    rw [hSA_herm.eq]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSB_sq : SB * SBᴴ = B := by
    rw [hSB_herm.eq]; exact CFC.sqrt_mul_sqrt_self B hB.nonneg
  let M : Matrix β (γ × α) ℂ := Matrix.of fun b p => (K p.1 * SA) b p.2
  let N : Matrix β (γ × α) ℂ := Matrix.of fun b p => (K p.1 * SB) b p.2
  have hMM : M * Mᴴ = krausMap K A := by
    ext b₁ b₂
    rw [Matrix.mul_apply, krausMap, Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul : K r * SA * (K r * SA)ᴴ = K r * A * (K r)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc SA, hSA_sq]
      simp only [Matrix.mul_assoc]
    rw [← hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [M, Matrix.conjTranspose_apply]
  have hNN : N * Nᴴ = krausMap K B := by
    ext b₁ b₂
    rw [Matrix.mul_apply, krausMap, Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul : K r * SB * (K r * SB)ᴴ = K r * B * (K r)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc SB, hSB_sq]
      simp only [Matrix.mul_assoc]
    rw [← hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [N, Matrix.conjTranspose_apply]
  obtain ⟨U, hU, hpolar⟩ := exists_polar_decomp (SBᴴ * SA)
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have hF_eq : rootFidelity A B = ‖hsInner U (SBᴴ * SA)‖ := by
    have hF1 : rootFidelity A B = (SBᴴ * SA).traceNorm := by
      simpa [hSA_sq, hSB_sq] using (traceNorm_conjTranspose_mul_eq_rootFidelity SA SB).symm
    have h1 : Uᴴ * (SBᴴ * SA) = CFC.sqrt ((SBᴴ * SA)ᴴ * (SBᴴ * SA)) := by
      calc Uᴴ * (SBᴴ * SA)
          = Uᴴ * (U * CFC.sqrt ((SBᴴ * SA)ᴴ * (SBᴴ * SA))) := by rw [← hpolar]
        _ = (Uᴴ * U) * CFC.sqrt ((SBᴴ * SA)ᴴ * (SBᴴ * SA)) := by rw [Matrix.mul_assoc]
        _ = CFC.sqrt ((SBᴴ * SA)ᴴ * (SBᴴ * SA)) := by rw [hUU, Matrix.one_mul]
    have hpsd : (CFC.sqrt ((SBᴴ * SA)ᴴ * (SBᴴ * SA))).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have htr : hsInner U (SBᴴ * SA) = ((SBᴴ * SA).traceNorm : ℂ) := by
      rw [hsInner_def, h1, Matrix.traceNorm]
      exact Complex.ext rfl (by simpa using isHermitian_trace_im hpsd.isHermitian)
    rw [hF1, htr, Complex.norm_real, Real.norm_of_nonneg (Matrix.traceNorm_nonneg _)]
  let W : Matrix (γ × α) (γ × α) ℂ := (1 : Matrix γ γ ℂ) ⊗ₖ U
  have hW_op : opNorm W ≤ 1 := by
    have hW1 : Wᴴ * W = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
        Matrix.one_mul, hUU, Matrix.one_kronecker_one]
    have hsq : opNorm W ^ 2 ≤ 1 := by
      rw [opNorm_sq_eq_opNorm_conjTranspose_mul, hW1]
      by_cases hne : Nonempty (γ × α)
      · rw [opNorm_one]
      · have h0 : (1 : Matrix (γ × α) (γ × α) ℂ) = 0 := by ext i; exact (hne ⟨i⟩).elim
        rw [h0, opNorm_zero]; norm_num
    nlinarith [opNorm_nonneg W]
  have hinner_eq : hsInner W (Nᴴ * M) = hsInner U (SBᴴ * SA) := by
    simp only [hsInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      W, Matrix.kroneckerMap_apply, Matrix.one_apply, N, M, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hsimp : ∀ (r₁ : γ) (a₁ : α),
        ∑ r₂ : γ, ∑ a₂ : α,
          star ((if r₂ = r₁ then (1 : ℂ) else 0) * U a₂ a₁) *
            ∑ b : β, star ((K r₂ * SB) b a₂) * (K r₁ * SA) b a₁ =
        ∑ a₂ : α, star (U a₂ a₁) *
            ∑ b : β, star ((K r₁ * SB) b a₂) * (K r₁ * SA) b a₁ := by
      intro r₁ a₁
      rw [Finset.sum_eq_single r₁]
      · simp
      · intro r₂ _ hr₂; simp [hr₂]
      · intro h; exact (h (Finset.mem_univ r₁)).elim
    calc ∑ r₁ : γ, ∑ a₁ : α, ∑ r₂ : γ, ∑ a₂ : α,
            star ((if r₂ = r₁ then (1 : ℂ) else 0) * U a₂ a₁) *
              ∑ b : β, star ((K r₂ * SB) b a₂) * (K r₁ * SA) b a₁
        = ∑ r₁ : γ, ∑ a₁ : α, ∑ a₂ : α,
            star (U a₂ a₁) * ∑ b : β, star ((K r₁ * SB) b a₂) * (K r₁ * SA) b a₁ := by
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun a₁ _ => hsimp r₁ a₁
      _ = ∑ a₁ : α, ∑ r₁ : γ, ∑ a₂ : α,
            star (U a₂ a₁) * ∑ b : β, star ((K r₁ * SB) b a₂) * (K r₁ * SA) b a₁ :=
          Finset.sum_comm
      _ = ∑ a₁ : α, ∑ a₂ : α, ∑ r₁ : γ,
            star (U a₂ a₁) * ∑ b : β, star ((K r₁ * SB) b a₂) * (K r₁ * SA) b a₁ := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      _ = ∑ a₁ : α, ∑ a₂ : α, star (U a₂ a₁) * (SBᴴ * SA) a₂ a₁ := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          have hsum_k : (∑ r : γ, (K r * SB)ᴴ * (K r * SA)) a₂ a₁ = (SBᴴ * SA) a₂ a₁ := by
            have heq : ∑ r : γ, (K r * SB)ᴴ * (K r * SA) =
                SBᴴ * (∑ r : γ, (K r)ᴴ * K r) * SA := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
            rw [heq, hK, Matrix.mul_one]
          rw [← hsum_k, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [Matrix.conjTranspose_apply]
      _ = ∑ a₁ : α, ∑ a₂ : α, star (U a₂ a₁) * ∑ b : α, star (SB b a₂) * SA b a₁ := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc rootFidelity A B
      = ‖hsInner U (SBᴴ * SA)‖ := hF_eq
    _ = ‖hsInner W (Nᴴ * M)‖ := by rw [hinner_eq]
    _ ≤ opNorm W * (Nᴴ * M).traceNorm := norm_hsInner_le_opNorm_mul_traceNorm W (Nᴴ * M)
    _ ≤ 1 * (Nᴴ * M).traceNorm :=
        mul_le_mul_of_nonneg_right hW_op (Matrix.traceNorm_nonneg _)
    _ = (Nᴴ * M).traceNorm := one_mul _
    _ = rootFidelity (M * Mᴴ) (N * Nᴴ) := traceNorm_conjTranspose_mul_eq_rootFidelity M N
    _ = rootFidelity (krausMap K A) (krausMap K B) := by rw [hMM, hNN]

end KrausChannels

/-! ### Binary Kronecker product multiplicativity and partial trace -/

section BinaryKronecker

lemma kronecker_hadamard {α β : Type*} (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    (A₁ ⊗ₖ B₁) ⊙ (A₂ ⊗ₖ B₂) = (A₁ ⊙ A₂) ⊗ₖ (B₁ ⊙ B₂) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.hadamard_apply, Matrix.kroneckerMap_apply]
  ring

lemma kronecker_trace {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

lemma kronecker_sqrt {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let _ := Classical.decEq α; let _ := Classical.decEq β
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
  classical
  have hsq : (CFC.sqrt A ⊗ₖ CFC.sqrt B) * (CFC.sqrt A ⊗ₖ CFC.sqrt B) = A ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hnn : 0 ≤ CFC.sqrt A ⊗ₖ CFC.sqrt B :=
    (posSemidef_kronecker (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A))
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))).nonneg
  exact (CFC.sqrt_eq_iff (A ⊗ₖ B) (CFC.sqrt A ⊗ₖ CFC.sqrt B)
    (posSemidef_kronecker hA hB).nonneg hnn).mpr hsq

lemma kronecker_traceNorm {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  have hA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hB : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have hsqrtA : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrtB : (CFC.sqrt (Bᴴ * B)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have himA : (CFC.sqrt (Aᴴ * A)).trace.im = 0 := isHermitian_trace_im hsqrtA.isHermitian
  have himB : (CFC.sqrt (Bᴴ * B)).trace.im = 0 := isHermitian_trace_im hsqrtB.isHermitian
  simp only [Matrix.traceNorm, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    kronecker_sqrt hA hB, kronecker_trace, Complex.mul_re, himA, himB, mul_zero, sub_zero]

lemma kronecker_rootFidelity {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A₁ B₁ : Matrix α α ℂ} {A₂ B₂ : Matrix β β ℂ}
    (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef)
    (hA₂ : A₂.PosSemidef) (hB₂ : B₂.PosSemidef) :
    rootFidelity (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) = rootFidelity A₁ B₁ * rootFidelity A₂ B₂ := by
  unfold rootFidelity
  rw [kronecker_sqrt hA₁ hA₂, kronecker_sqrt hB₁ hB₂, ← Matrix.mul_kronecker_mul,
    kronecker_traceNorm]

/-- Left partial trace `Tr_α : M(α × β) → M(β)`. -/
@[expose] def partialTraceLeft {α β : Type*} [Fintype α]
    (Y : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : α, Y (a, b₁) (a, b₂)

/-- Kraus family representing `partialTraceLeft`: `K a = ⟨a| ⊗ I_β`. -/
@[expose] def partialTraceLeftKraus {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) : Matrix β (α × β) ℂ :=
  Matrix.of fun b p => if p.1 = a ∧ p.2 = b then 1 else 0

lemma partialTraceLeftKraus_isTP {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] :
    IsKrausTP (partialTraceLeftKraus (α := α) (β := β)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    partialTraceLeftKraus, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
  · subst ha; subst hb
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb'; simp [Ne.symm hb']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha'; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [Prod.mk.injEq, ha, hb, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs <;> simp_all
  · simp only [Prod.mk.injEq, ha, hb, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs <;> simp_all
  · simp only [Prod.mk.injEq, ha, hb, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs <;> simp_all

lemma krausMap_partialTraceLeftKraus {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (Y : Matrix (α × β) (α × β) ℂ) :
    krausMap (partialTraceLeftKraus (α := α) (β := β)) Y = partialTraceLeft Y := by
  ext b₁ b₂
  simp only [krausMap, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    partialTraceLeftKraus, partialTraceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b₁]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b' _ hb'; simp [hb']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma krausAdjoint_partialTraceLeftKraus {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (X : Matrix β β ℂ) :
    krausAdjoint (partialTraceLeftKraus (α := α) (β := β)) X = (1 : Matrix α α ℂ) ⊗ₖ X := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [krausAdjoint, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    partialTraceLeftKraus, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single b₁]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      have h0 : ∑ x : β, star (if a₁ = a' ∧ b₁ = x then (1 : ℂ) else 0) * X x b' = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Ne.symm ha']
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [ha, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : a₂ = a ∧ b₂ = b
    · rcases h1 with ⟨rfl, rfl⟩
      have h0 : ∑ x : β, star (if a₁ = a₂ ∧ b₁ = x then (1 : ℂ) else 0) * X x b₂ = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [ha]
      rw [h0, zero_mul]
    · simp [h1]

lemma partialTraceLeft_hadamard_kronecker {α β : Type*} [Fintype α]
    (Y : Matrix (α × β) (α × β) ℂ) (D : Matrix β β ℂ) :
    partialTraceLeft Y ⊙ D = partialTraceLeft (Y ⊙ (allOnes α ⊗ₖ D)) := by
  ext b₁ b₂
  simp only [partialTraceLeft, Matrix.hadamard_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    allOnes_apply, one_mul, Finset.sum_mul]

/-- Kraus family implementing the state-insertion quantum channel `X ↦ ρ ⊗ₖ X` for a density
matrix `ρ : Matrix α α ℂ`: `K z = (√ρ e_z) ⊗ I_β`. -/
@[expose] noncomputable def stateInsertKraus {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (ρ : Matrix α α ℂ) (z : α) : Matrix (α × β) β ℂ :=
  Matrix.of fun p b => CFC.sqrt ρ p.1 z * (if p.2 = b then 1 else 0)

lemma stateInsertKraus_isTP {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    IsKrausTP (stateInsertKraus (β := β) ρ) := by
  have hsh : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hsq : (CFC.sqrt ρ)ᴴ * CFC.sqrt ρ = ρ := by
    rw [hsh.eq]; exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  ext b₁ b₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    stateInsertKraus, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte]
    have hinner : ∀ z : α, ∑ a : α, ∑ b : β,
        star (CFC.sqrt ρ a z * (if b = b₁ then (1 : ℂ) else 0)) *
        (CFC.sqrt ρ a z * (if b = b₁ then 1 else 0)) =
        ((CFC.sqrt ρ)ᴴ * CFC.sqrt ρ) z z := fun z => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb'; simp [hb']
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, hsq]
    simpa [Matrix.trace, Matrix.diag] using htr
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b = b₁
    · subst h1; simp [hb]
    · simp [h1]

lemma krausMap_stateInsertKraus {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (X : Matrix β β ℂ) :
    krausMap (stateInsertKraus (β := β) ρ) X = ρ ⊗ₖ X := by
  have hsh : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hsq : CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ = ρ := by
    rw [hsh.eq]; exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [krausMap, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    stateInsertKraus, Matrix.of_apply, Matrix.kroneckerMap_apply]
  have hterm : ∀ z : α,
      ∑ x : β, (∑ y : β, CFC.sqrt ρ a₁ z * (if b₁ = y then (1 : ℂ) else 0) * X y x) *
        star (CFC.sqrt ρ a₂ z * (if b₂ = x then 1 else 0)) =
      (CFC.sqrt ρ a₁ z * star (CFC.sqrt ρ a₂ z)) * X b₁ b₂ := fun z => by
    rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single b₁]
      · simp; ring
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congr_fun (congr_fun hsq a₁) a₂

lemma krausAdjoint_stateInsertKraus {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    (Y : Matrix (α × β) (α × β) ℂ) :
    krausAdjoint (stateInsertKraus (β := β) ρ) Y =
      partialTraceLeft ((ρ ⊗ₖ (1 : Matrix β β ℂ)) * Y) := by
  have hsh : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hsq : CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ = ρ := by
    rw [hsh.eq]; exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  ext b₁ b₂
  simp only [krausAdjoint, partialTraceLeft, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, stateInsertKraus, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hL : ∀ z : α,
      ∑ a' : α, ∑ b' : β,
        (∑ a : α, ∑ b : β,
          star (CFC.sqrt ρ a z * (if b = b₁ then (1 : ℂ) else 0)) * Y (a, b) (a', b')) *
        (CFC.sqrt ρ a' z * (if b' = b₂ then 1 else 0)) =
      ∑ a' : α, ∑ a : α, (CFC.sqrt ρ a' z * star (CFC.sqrt ρ a z)) * Y (a, b₁) (a', b₂) := by
    intro z
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b₂]
    · simp only [↓reduceIte, mul_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp; ring
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b' _ hb'; simp [hb']
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b₁]
  · simp only [↓reduceIte, mul_one, ← Finset.sum_mul]
    congr 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congr_fun (congr_fun hsq a') a
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Operator-norm contraction for `Y ↦ Tr_α[(ρ ⊗ I) Y]` when `ρ` is a density matrix. -/
theorem opNorm_partialTraceLeft_state_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (Y : Matrix (α × β) (α × β) ℂ) :
    opNorm (partialTraceLeft ((ρ ⊗ₖ (1 : Matrix β β ℂ)) * Y)) ≤ opNorm Y := by
  rw [← krausAdjoint_stateInsertKraus hρ]
  exact krausAdjoint_opNorm_le (stateInsertKraus_isTP hρ htr) Y

end BinaryKronecker

/-! ### Finite `k`-fold tensor products (`Fin k → Dom`) -/

section FiniteTensor

/-- The `k`-fold tensor product `⨂ i : Fin k, A i` on `Fin k → Dom`. -/
@[expose] def matTensor {Dom : Type*} {k : ℕ} (A : Fin k → Matrix Dom Dom ℂ) :
    Matrix (Fin k → Dom) (Fin k → Dom) ℂ :=
  Matrix.of fun x y => ∏ i : Fin k, A i (x i) (y i)

/-- The `k`-th tensor power `A^{\otimes k}` on `Fin k → Dom`. -/
@[expose] def matTensorPow {Dom : Type*} (k : ℕ) (A : Matrix Dom Dom ℂ) :
    Matrix (Fin k → Dom) (Fin k → Dom) ℂ :=
  matTensor fun _ : Fin k => A

lemma matTensorPow_def {Dom : Type*} (k : ℕ) (A : Matrix Dom Dom ℂ) :
    matTensorPow k A = matTensor fun _ : Fin k => A := rfl

@[simp] lemma matTensor_apply {Dom : Type*} {k : ℕ} (A : Fin k → Matrix Dom Dom ℂ)
    (x y : Fin k → Dom) :
    matTensor A x y = ∏ i : Fin k, A i (x i) (y i) := rfl

@[simp] lemma matTensorPow_apply {Dom : Type*} (k : ℕ) (A : Matrix Dom Dom ℂ)
    (x y : Fin k → Dom) :
    matTensorPow k A x y = ∏ i : Fin k, A (x i) (y i) := rfl

lemma matTensor_one {Dom : Type*} [DecidableEq Dom] (k : ℕ) :
    matTensor (fun _ : Fin k => (1 : Matrix Dom Dom ℂ)) =
      (1 : Matrix (Fin k → Dom) (Fin k → Dom) ℂ) := by
  ext x y
  simp only [matTensor_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma matTensorPow_one {Dom : Type*} [DecidableEq Dom] (k : ℕ) :
    matTensorPow k (1 : Matrix Dom Dom ℂ) = 1 := matTensor_one k

lemma matTensorPow_allOnes {Dom : Type*} (k : ℕ) :
    matTensorPow k (allOnes Dom) = allOnes (Fin k → Dom) := by
  ext x y; simp [matTensorPow, matTensor, allOnes_apply]

lemma matTensor_mul {Dom : Type*} [Fintype Dom] {k : ℕ}
    (A B : Fin k → Matrix Dom Dom ℂ) :
    matTensor A * matTensor B = matTensor (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, matTensor_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma matTensor_conjTranspose {Dom : Type*} {k : ℕ} (A : Fin k → Matrix Dom Dom ℂ) :
    (matTensor A)ᴴ = matTensor (fun i => (A i)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, matTensor_apply, star_prod]

lemma matTensor_isHermitian {Dom : Type*} {k : ℕ} {A : Fin k → Matrix Dom Dom ℂ}
    (hA : ∀ i, (A i).IsHermitian) : (matTensor A).IsHermitian := by
  rw [Matrix.IsHermitian, matTensor_conjTranspose]
  congr 1; funext i; exact (hA i).eq

lemma matTensor_hadamard {Dom : Type*} {k : ℕ} (A B : Fin k → Matrix Dom Dom ℂ) :
    matTensor A ⊙ matTensor B = matTensor (fun i => A i ⊙ B i) := by
  ext x y
  simp only [Matrix.hadamard_apply, matTensor_apply, Finset.prod_mul_distrib]

lemma matTensor_trace {Dom : Type*} [Fintype Dom] {k : ℕ}
    (A : Fin k → Matrix Dom Dom ℂ) :
    (matTensor A).trace = ∏ i : Fin k, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, matTensor_apply]
  exact (Fintype.prod_sum (fun i d => A i d d)).symm

lemma matTensor_posSemidef {Dom : Type*} [Finite Dom] {k : ℕ}
    {A : Fin k → Matrix Dom Dom ℂ} (hA : ∀ i, (A i).PosSemidef) :
    (matTensor A).PosSemidef := by
  classical
  have : Fintype Dom := Fintype.ofFinite Dom
  have heq : matTensor A = (matTensor (fun i => CFC.sqrt (A i)))ᴴ *
      matTensor (fun i => CFC.sqrt (A i)) := by
    rw [matTensor_conjTranspose, matTensor_mul]
    congr 1; funext i
    have hsh : (CFC.sqrt (A i)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A i))).isHermitian
    rw [hsh.eq]
    exact (CFC.sqrt_mul_sqrt_self (A i) (hA i).nonneg).symm
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma matTensorPow_posSemidef {Dom : Type*} [Finite Dom]
    (k : ℕ) {A : Matrix Dom Dom ℂ} (hA : A.PosSemidef) :
    (matTensorPow k A).PosSemidef :=
  matTensor_posSemidef fun _ => hA

lemma matTensorPow_isGramMatrix {Dom : Type*} [Finite Dom]
    (k : ℕ) {Ψ : Matrix Dom Dom ℂ} (hΨ : IsGramMatrix Ψ) :
    IsGramMatrix (matTensorPow k Ψ) :=
  ⟨matTensorPow_posSemidef k hΨ.1, fun x => by simp [matTensorPow_apply, hΨ.2]⟩

lemma matTensor_sqrt {Dom : Type*} [Fintype Dom] {k : ℕ}
    {A : Fin k → Matrix Dom Dom ℂ} (hA : ∀ i, (A i).PosSemidef) :
    let _ := Classical.decEq Dom
    CFC.sqrt (matTensor A) = matTensor (fun i => CFC.sqrt (A i)) := by
  classical
  have hsq : matTensor (fun i => CFC.sqrt (A i)) * matTensor (fun i => CFC.sqrt (A i)) =
      matTensor A := by
    rw [matTensor_mul]
    congr 1; funext i
    exact CFC.sqrt_mul_sqrt_self (A i) (hA i).nonneg
  have hnn : 0 ≤ matTensor (fun i => CFC.sqrt (A i)) :=
    (matTensor_posSemidef fun i =>
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A i))).nonneg
  exact (CFC.sqrt_eq_iff (matTensor A) _ (matTensor_posSemidef hA).nonneg hnn).mpr hsq

lemma matTensor_traceNorm {Dom : Type*} [Fintype Dom] [DecidableEq Dom] {k : ℕ}
    (A : Fin k → Matrix Dom Dom ℂ) :
    (matTensor A).traceNorm = ∏ i : Fin k, (A i).traceNorm := by
  have hAA : ∀ i, ((A i)ᴴ * A i).PosSemidef := fun i =>
    Matrix.posSemidef_conjTranspose_mul_self (A i)
  have htr_real : ∀ i, (CFC.sqrt ((A i)ᴴ * A i)).trace = (((A i).traceNorm : ℝ) : ℂ) := fun i => by
    have hpsd : (CFC.sqrt ((A i)ᴴ * A i)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    exact Complex.ext rfl (by simpa using isHermitian_trace_im hpsd.isHermitian)
  have htr_prod : (CFC.sqrt ((matTensor A)ᴴ * matTensor A)).trace =
      ((∏ i : Fin k, (A i).traceNorm : ℝ) : ℂ) := by
    rw [matTensor_conjTranspose, matTensor_mul, matTensor_sqrt hAA, matTensor_trace]
    simp_rw [htr_real]
    rw [← Complex.ofReal_prod]
  rw [Matrix.traceNorm, htr_prod, Complex.ofReal_re]

lemma matTensor_rootFidelity {Dom : Type*} [Fintype Dom] [DecidableEq Dom] {k : ℕ}
    {A B : Fin k → Matrix Dom Dom ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef) :
    rootFidelity (matTensor A) (matTensor B) = ∏ i : Fin k, rootFidelity (A i) (B i) := by
  unfold rootFidelity
  rw [matTensor_sqrt hA, matTensor_sqrt hB, matTensor_mul, matTensor_traceNorm]

lemma matTensorPow_rootFidelity {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    (k : ℕ) {A B : Matrix Dom Dom ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity (matTensorPow k A) (matTensorPow k B) = (rootFidelity A B) ^ k := by
  simpa [matTensorPow] using matTensor_rootFidelity (fun _ : Fin k => hA) (fun _ : Fin k => hB)

/-- Coordinate-splitting equivalence isolating coordinate `ℓ : Fin k`:
`(Fin k → Dom) ≃ (({j : Fin k // j ≠ ℓ} → Dom) × Dom)`. -/
@[expose] def splitCoordEquiv {Dom : Type*} {k : ℕ} (ℓ : Fin k) :
    (Fin k → Dom) ≃ (({j : Fin k // j ≠ ℓ} → Dom) × Dom) where
  toFun x := (fun j => x j.1, x ℓ)
  invFun p i := if h : i = ℓ then p.2 else p.1 ⟨i, h⟩
  left_inv x := by
    ext i
    by_cases h : i = ℓ
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext j
    · simp [j.2]
    · simp

/-- `matTensor A` reindexed via `splitCoordEquiv ℓ` is the binary Kronecker product of the
complementary tensor product with `A ℓ`. -/
lemma matTensor_submatrix_splitCoord {Dom : Type*} {k : ℕ} (ℓ : Fin k)
    (A : Fin k → Matrix Dom Dom ℂ) :
    (matTensor A).submatrix (splitCoordEquiv ℓ).symm (splitCoordEquiv ℓ).symm =
      (Matrix.of fun (z₁ z₂ : {j : Fin k // j ≠ ℓ} → Dom) =>
          ∏ j : {j : Fin k // j ≠ ℓ}, A j.1 (z₁ j) (z₂ j)) ⊗ₖ A ℓ := by
  ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
  simp only [Matrix.submatrix_apply, matTensor_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ), mul_comm]
  congr 1
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congr_arg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
      (fun i hi => ?_)
    have hne : i ≠ ℓ := (Finset.mem_erase.mp hi).1
    simp [splitCoordEquiv, hne]
  · simp [splitCoordEquiv]

/-- Operator norm of a single-factor tensor `I^{\otimes(k-1)} ⊗_ℓ X` equals `opNorm X`. -/
lemma opNorm_matTensor_single {Dom : Type*} [Fintype Dom] [DecidableEq Dom] [Nonempty Dom]
    {k : ℕ} (ℓ : Fin k) (X : Matrix Dom Dom ℂ) :
    opNorm (matTensor (fun j : Fin k => if j = ℓ then X else 1)) = opNorm X := by
  have hsub := matTensor_submatrix_splitCoord ℓ (fun j : Fin k => if j = ℓ then X else 1)
  have hcompl : (Matrix.of fun (z₁ z₂ : {j : Fin k // j ≠ ℓ} → Dom) =>
      ∏ j : {j : Fin k // j ≠ ℓ},
        (if j.1 = ℓ then X else (1 : Matrix Dom Dom ℂ)) (z₁ j) (z₂ j)) =
      (1 : Matrix ({j : Fin k // j ≠ ℓ} → Dom) ({j : Fin k // j ≠ ℓ} → Dom) ℂ) := by
    ext z₁ z₂
    simp only [Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ j : {j : Fin k // j ≠ ℓ},
        (if j.1 = ℓ then X else (1 : Matrix Dom Dom ℂ)) (z₁ j) (z₂ j) =
          if z₁ j = z₂ j then 1 else 0 := fun j => by
      simp [j.2, Matrix.one_apply]
    simp_rw [hterm]
    by_cases hz : z₁ = z₂
    · subst hz; simp
    · simp only [hz, ↓reduceIte]
      have hex : ∃ j, z₁ j ≠ z₂ j := by
        by_contra hall; push Not at hall; exact hz (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hfull : (matTensor (fun j : Fin k => if j = ℓ then X else 1)).submatrix
      (splitCoordEquiv ℓ).symm (splitCoordEquiv ℓ).symm =
      (1 : Matrix ({j : Fin k // j ≠ ℓ} → Dom) ({j : Fin k // j ≠ ℓ} → Dom) ℂ) ⊗ₖ X := by
    rw [hsub, hcompl]; simp
  rw [← submatrix_equiv_opNorm (splitCoordEquiv ℓ).symm, hfull, opNorm_kronecker, opNorm_one,
    one_mul]

/-- Entrywise telescoping identity for finite products over `Fin k`:
`∏ i, b i - ∏ i, a i = ∑ ℓ, ∏ j, (if j < ℓ then a j else if j = ℓ then b j - a j else b j)`. -/
lemma prod_sub_prod_fin {k : ℕ} (a b : Fin k → ℂ) :
    (∏ i : Fin k, b i) - (∏ i : Fin k, a i) =
      ∑ ℓ : Fin k, ∏ j : Fin k,
        if j < ℓ then a j else if j = ℓ then b j - a j else b j := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin m, b i.castSucc) * b (Fin.last m) -
        (∏ i : Fin m, a i.castSucc) * a (Fin.last m) =
        ((∏ i : Fin m, b i.castSucc) - (∏ i : Fin m, a i.castSucc)) * b (Fin.last m) +
        (∏ i : Fin m, a i.castSucc) * (b (Fin.last m) - a (Fin.last m)) := by ring
    rw [hsplit, ih (fun i => a i.castSucc) (fun i => b i.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Fin.prod_univ_castSucc]
      have hlast_not_lt : ¬ Fin.last m < ℓ.castSucc :=
        not_lt.mpr (le_of_lt (Fin.castSucc_lt_last ℓ))
      have hlast_ne : Fin.last m ≠ ℓ.castSucc := ne_of_gt (Fin.castSucc_lt_last ℓ)
      simp only [hlast_not_lt, hlast_ne, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      simp only [lt_self_iff_false, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Fin.castSucc_lt_last]

/-- Matrix telescoping identity for tensor powers:
`B^{\otimes k} - A^{\otimes k} = ∑ ℓ, ⨂ j, (if j < ℓ then A else if j = ℓ then B - A else B)`. -/
lemma matTensorPow_sub_eq_sum {Dom : Type*} (k : ℕ) (A B : Matrix Dom Dom ℂ) :
    matTensorPow k B - matTensorPow k A =
      ∑ ℓ : Fin k, matTensor (fun j : Fin k =>
        if j < ℓ then A else if j = ℓ then B - A else B) := by
  ext x y
  simp only [Matrix.sub_apply, matTensorPow_apply, Matrix.sum_apply, matTensor_apply]
  rw [prod_sub_prod_fin (fun i => A (x i) (y i)) (fun i => B (x i) (y i))]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

end FiniteTensor

end

end Papers.arxiv_2610_06835
