module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2605_16631.PIEDefs

/-!
# Finite-Dimensional ODE Projection Lemma

Matrix bounded-linear helpers and the necessary and sufficient finite-dimensional Projection Lemma
(Lemma 1) of Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`),
following Pipeleers et al. (2009).

## Main declarations

- `Papers.arxiv_2605_16631.ode_projection_lemma`: kernel characterization for feasibility of
  $Q + U^T F^T V + V^T F U \prec 0$.
- `Papers.arxiv_2605_16631.ode_projection_lemma_basis`: null-space basis formulation
  $N_u^T Q N_u \prec 0$ and $N_v^T Q N_v \prec 0$ (Lemma 1).

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: `\label{eliminationODE}` (Lemma 1),
  `\label{projecionlem2}`.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace

public section

private noncomputable def matCLM {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

private lemma matCLM_apply {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) :
    matCLM A x = WithLp.toLp 2 (Matrix.mulVec A x.ofLp) := rfl

private lemma matCLM_transpose_adjoint {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    matCLM A.transpose = (matCLM A).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [matCLM_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma matCLM_mul {r k c : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin c) ℝ) :
    matCLM (A * B) = (matCLM A).comp (matCLM B) := by
  ext x i; simp [matCLM_apply, Matrix.mulVec_mulVec]

private lemma matCLM_add {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℝ) :
    matCLM (A + B) = matCLM A + matCLM B := by
  ext x i; simp [matCLM_apply, Matrix.add_mulVec]

private lemma matCLM_selfAdjoint {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.transpose = Q) :
    (matCLM Q).adjoint = matCLM Q := by
  rw [← matCLM_transpose_adjoint, hQ]

/-- Strict negative definiteness of an operator on a closed subspace implies uniform coercivity
on that subspace by compactness of the unit sphere. -/
private lemma exists_coercive_on_submodule {m : ℕ}
    (Q : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (hneg : ∀ x ∈ K, x ≠ 0 → ⟪x, Q x⟫_ℝ < 0) :
    ∃ δ > 0, ∀ x ∈ K, ⟪x, Q x⟫_ℝ ≤ -δ * ‖x‖ ^ 2 := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1 ∩ (K : Set _)
  have hS_compact : IsCompact S :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).inter_right K.isClosed_of_finiteDimensional
  by_cases hS_empty : S = ∅
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · exfalso
      have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      have hmem : (‖x‖⁻¹ • x) ∈ S :=
        ⟨by simp [norm_smul, inv_mul_cancel₀ hnorm], K.smul_mem _ hx⟩
      rw [hS_empty] at hmem; exact Set.notMem_empty _ hmem
  · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS_empty
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin m) => ⟪x, Q x⟫_ℝ) :=
      continuous_id.inner Q.continuous
    obtain ⟨x₀, hx₀S, hx₀_max⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [S] using hx₀S.1
    have hx₀_ne : x₀ ≠ 0 := fun h0 => by simp [h0] at hx₀_norm
    refine ⟨-⟪x₀, Q x₀⟫_ℝ, neg_pos.mpr (hneg x₀ hx₀S.2 hx₀_ne), fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      have hunit : (‖x‖⁻¹ • x) ∈ S :=
        ⟨by simp [norm_smul, inv_mul_cancel₀ hnorm], K.smul_mem _ hx⟩
      have hle : ⟪‖x‖⁻¹ • x, Q (‖x‖⁻¹ • x)⟫_ℝ ≤ ⟪x₀, Q x₀⟫_ℝ := hx₀_max hunit
      have hquad : ⟪x, Q x⟫_ℝ = ‖x‖ ^ 2 * ⟪‖x‖⁻¹ • x, Q (‖x‖⁻¹ • x)⟫_ℝ := by
        simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; field_simp [hnorm]
      rw [hquad]; nlinarith [sq_nonneg ‖x‖]

private lemma ode_projection_nec {m p q r : ℕ}
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin p) (Fin m) ℝ) (V : Matrix (Fin q) (Fin m) ℝ)
    (W : Matrix (Fin r) (Fin m) ℝ) (F : Matrix (Fin q) (Fin p) ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hcoerc : OpCoercive (-(Matrix.toEuclideanLin
      (Q + U.transpose * F.transpose * V + V.transpose * F * U)).toContinuousLinearMap) δ)
    (hW : ∀ x : EuclideanSpace ℝ (Fin m), Matrix.toEuclideanLin W x = 0 →
      Matrix.toEuclideanLin U x = 0 ∨ Matrix.toEuclideanLin V x = 0) :
    ∀ x : EuclideanSpace ℝ (Fin m), Matrix.toEuclideanLin W x = 0 → x ≠ 0 →
      ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ < 0 := by
  intro x hWx hx0
  have h1 := hcoerc x
  simp only [neg_apply, inner_neg_right] at h1
  have hexp : (Matrix.toEuclideanLin
      (Q + U.transpose * F.transpose * V + V.transpose * F * U)).toContinuousLinearMap x =
      matCLM Q x + (matCLM U).adjoint ((matCLM F).adjoint (matCLM V x)) +
      (matCLM V).adjoint (matCLM F (matCLM U x)) := by
    change matCLM (Q + U.transpose * F.transpose * V + V.transpose * F * U) x = _
    rw [matCLM_add, matCLM_add, matCLM_mul, matCLM_mul, matCLM_mul,
      matCLM_mul, matCLM_transpose_adjoint, matCLM_transpose_adjoint, matCLM_transpose_adjoint]
    simp
  rcases hW x hWx with hUx | hVx
  · have hUx' : matCLM U x = 0 := hUx
    rw [hexp, inner_add_right, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right (matCLM U),
      hUx', inner_zero_left, add_zero,
      map_zero, map_zero, inner_zero_right, add_zero] at h1
    have hpos : 0 < δ * ‖x‖ ^ 2 := mul_pos hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0))
    by_contra hnonneg
    push Not at hnonneg
    change 0 ≤ ⟪x, matCLM Q x⟫_ℝ at hnonneg
    linarith
  · have hVx' : matCLM V x = 0 := hVx
    rw [hexp, inner_add_right, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right (matCLM V),
      hVx', inner_zero_left, add_zero,
      map_zero, map_zero, inner_zero_right, add_zero] at h1
    have hpos : 0 < δ * ‖x‖ ^ 2 := mul_pos hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0))
    by_contra hnonneg
    push Not at hnonneg
    change 0 ≤ ⟪x, matCLM Q x⟫_ℝ at hnonneg
    linarith

private lemma schur_complement_exists {m : ℕ}
    (Qop : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hQsymm : ∀ a b, ⟪a, Qop b⟫_ℝ = ⟪Qop a, b⟫_ℝ)
    (Ku Kv S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (hS₀ : Ku ⊓ Kv = S₀)
    {δu δv : ℝ} (hδu : 0 < δu) (hδv : 0 < δv)
    (hQu : ∀ x ∈ Ku, ⟪x, Qop x⟫_ℝ ≤ -δu * ‖x‖ ^ 2)
    (hQv : ∀ x ∈ Kv, ⟪x, Qop x⟫_ℝ ≤ -δv * ‖x‖ ^ 2) :
    ∃ (Qs : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (Cz : ℝ), 0 ≤ Cz ∧
      (∀ a b, ⟪a, Qs b⟫_ℝ = ⟪Qs a, b⟫_ℝ) ∧
      (∀ u ∈ Ku ⊓ S₀ᗮ, ⟪u, Qs u⟫_ℝ ≤ -δu * ‖u‖ ^ 2) ∧
      (∀ v ∈ Kv ⊓ S₀ᗮ, ⟪v, Qs v⟫_ℝ ≤ -δv * ‖v‖ ^ 2) ∧
      (∀ (x₀ : S₀) (w : EuclideanSpace ℝ (Fin m)), ∃ z₀ : S₀,
        ‖(z₀ : EuclideanSpace ℝ (Fin m))‖ ≤ Cz * ‖w‖ ∧
        ⟪(x₀ : EuclideanSpace ℝ (Fin m)) + w,
            Qop ((x₀ : EuclideanSpace ℝ (Fin m)) + w)⟫_ℝ =
          ⟪((x₀ + z₀ : S₀) : EuclideanSpace ℝ (Fin m)),
            Qop ((x₀ + z₀ : S₀) : EuclideanSpace ℝ (Fin m))⟫_ℝ + ⟪w, Qs w⟫_ℝ) := by
  let H := EuclideanSpace ℝ (Fin m)
  let P₀ : H →L[ℝ] S₀ := S₀.orthogonalProjectionOnto
  let Q₀₀ : S₀ →ₗ[ℝ] S₀ := (P₀.comp (Qop.comp S₀.subtypeL)).toLinearMap
  have hP₀_inner : ∀ (v : S₀) (w : H), ⟪v, P₀ w⟫_ℝ = ⟪(v : H), w⟫_ℝ := by
    intro v w
    have horth : ⟪(v : H), w - S₀.starProjection w⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal v.2 (Submodule.sub_starProjection_mem_orthogonal w)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  have hQ₀₀_inj : Function.Injective Q₀₀ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have h1 : ⟪(y : H), Qop (y : H)⟫_ℝ = 0 := by
      have h2 : ⟪y, Q₀₀ y⟫_ℝ = 0 := by simp [hy]
      exact (hP₀_inner y (Qop (y : H))).symm.trans h2
    have hyS₀ : (y : H) ∈ Ku ⊓ Kv := by rw [hS₀]; exact y.2
    have h2 := hQu (y : H) hyS₀.1
    have hy0 : (y : H) = 0 := by
      by_contra hne
      have : 0 < δu * ‖(y : H)‖ ^ 2 :=
        mul_pos hδu (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
      linarith
    exact Subtype.ext hy0
  have hQ₀₀_bij : Function.Bijective Q₀₀ :=
    ⟨hQ₀₀_inj, LinearMap.injective_iff_surjective.mp hQ₀₀_inj⟩
  obtain ⟨Q₀₀_inv, hQ₀₀_right⟩ :
      ∃ Q₀₀_inv : S₀ →L[ℝ] S₀, ∀ a : S₀, P₀ (Qop (Q₀₀_inv a : H)) = a :=
    ⟨(LinearEquiv.ofBijective Q₀₀ hQ₀₀_bij).symm.toLinearMap.toContinuousLinearMap,
      fun a => (LinearEquiv.ofBijective Q₀₀ hQ₀₀_bij).apply_symm_apply a⟩
  have hQ₀₀_symm : ∀ a b : S₀, ⟪a, Q₀₀_inv b⟫_ℝ = ⟪Q₀₀_inv a, b⟫_ℝ := by
    intro a b
    generalize hy : Q₀₀_inv a = y, hz : Q₀₀_inv b = z
    have ha : P₀ (Qop (y : H)) = a := hy ▸ hQ₀₀_right a
    have hb : P₀ (Qop (z : H)) = b := hz ▸ hQ₀₀_right b
    calc ⟪a, z⟫_ℝ = ⟪P₀ (Qop (y : H)), z⟫_ℝ := by rw [ha]
      _ = ⟪z, P₀ (Qop (y : H))⟫_ℝ := real_inner_comm _ _
      _ = ⟪(z : H), Qop (y : H)⟫_ℝ := hP₀_inner z _
      _ = ⟪Qop (y : H), (z : H)⟫_ℝ := real_inner_comm _ _
      _ = ⟪(y : H), Qop (z : H)⟫_ℝ := (hQsymm (y : H) (z : H)).symm
      _ = ⟪y, P₀ (Qop (z : H))⟫_ℝ := (hP₀_inner y _).symm
      _ = ⟪y, b⟫_ℝ := by rw [hb]
  obtain ⟨Qs, hQs_def⟩ :
      ∃ Qs : H →L[ℝ] H, Qs = Qop - Qop.comp (S₀.subtypeL.comp (Q₀₀_inv.comp (P₀.comp Qop))) :=
    ⟨_, rfl⟩
  have hQs_symm : ∀ a b : H, ⟪a, Qs b⟫_ℝ = ⟪Qs a, b⟫_ℝ := by
    intro a b
    simp only [hQs_def, sub_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, inner_sub_left, inner_sub_right]
    congr 1
    · exact hQsymm a b
    · calc ⟪a, Qop (Q₀₀_inv (P₀ (Qop b)) : H)⟫_ℝ
          = ⟪Qop a, (Q₀₀_inv (P₀ (Qop b)) : H)⟫_ℝ := hQsymm _ _
        _ = ⟪(Q₀₀_inv (P₀ (Qop b)) : H), Qop a⟫_ℝ := real_inner_comm _ _
        _ = ⟪Q₀₀_inv (P₀ (Qop b)), P₀ (Qop a)⟫_ℝ := (hP₀_inner _ _).symm
        _ = ⟪P₀ (Qop a), Q₀₀_inv (P₀ (Qop b))⟫_ℝ := real_inner_comm _ _
        _ = ⟪Q₀₀_inv (P₀ (Qop a)), P₀ (Qop b)⟫_ℝ := hQ₀₀_symm _ _
        _ = ⟪(Q₀₀_inv (P₀ (Qop a)) : H), Qop b⟫_ℝ := hP₀_inner _ _
        _ = ⟪Qop (Q₀₀_inv (P₀ (Qop a)) : H), b⟫_ℝ := hQsymm _ _
  have hSchur_id : ∀ (x₀ z₀ : S₀) (w : H), P₀ (Qop (z₀ : H)) = P₀ (Qop w) →
      ⟪(x₀ : H) + w, Qop ((x₀ : H) + w)⟫_ℝ =
        ⟪((x₀ + z₀ : S₀) : H), Qop ((x₀ + z₀ : S₀) : H)⟫_ℝ +
          (⟪w, Qop w⟫_ℝ - ⟪(z₀ : H), Qop (z₀ : H)⟫_ℝ) := by
    intro x₀ z₀ w hz₀_proj
    have hz₀_inner : ∀ y₀ : S₀, ⟪(y₀ : H), Qop w⟫_ℝ = ⟪(y₀ : H), Qop (z₀ : H)⟫_ℝ := by
      intro y₀
      calc ⟪(y₀ : H), Qop w⟫_ℝ = ⟪y₀, P₀ (Qop w)⟫_ℝ := (hP₀_inner y₀ _).symm
        _ = ⟪y₀, P₀ (Qop (z₀ : H))⟫_ℝ := by rw [hz₀_proj]
        _ = ⟪(y₀ : H), Qop (z₀ : H)⟫_ℝ := hP₀_inner y₀ _
    have h1 : ⟪(x₀ : H) + w, Qop ((x₀ : H) + w)⟫_ℝ =
        ⟪(x₀ : H), Qop (x₀ : H)⟫_ℝ + 2 * ⟪(x₀ : H), Qop w⟫_ℝ + ⟪w, Qop w⟫_ℝ := by
      simp only [map_add, inner_add_left, inner_add_right]
      rw [hQsymm w (x₀ : H), real_inner_comm (Qop w) (x₀ : H)]; ring
    have h2 : ⟪((x₀ + z₀ : S₀) : H), Qop ((x₀ + z₀ : S₀) : H)⟫_ℝ =
        ⟪(x₀ : H), Qop (x₀ : H)⟫_ℝ + 2 * ⟪(x₀ : H), Qop (z₀ : H)⟫_ℝ +
        ⟪(z₀ : H), Qop (z₀ : H)⟫_ℝ := by
      simp only [Submodule.coe_add, map_add, inner_add_left, inner_add_right]
      rw [hQsymm (z₀ : H) (x₀ : H), real_inner_comm (Qop (z₀ : H)) (x₀ : H)]; ring
    rw [h1, h2, hz₀_inner x₀]; ring
  have hQs_w_eq : ∀ w : H, ⟪w, Qs w⟫_ℝ = ⟪w, Qop w⟫_ℝ -
      ⟪(Q₀₀_inv (P₀ (Qop w)) : H), Qop (Q₀₀_inv (P₀ (Qop w)) : H)⟫_ℝ := by
    intro w
    let z₀ : S₀ := Q₀₀_inv (P₀ (Qop w))
    simp only [hQs_def, sub_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, inner_sub_right]
    congr 1
    calc ⟪w, Qop (z₀ : H)⟫_ℝ = ⟪Qop w, (z₀ : H)⟫_ℝ := hQsymm w (z₀ : H)
      _ = ⟪(z₀ : H), Qop w⟫_ℝ := real_inner_comm _ _
      _ = ⟪z₀, P₀ (Qop w)⟫_ℝ := (hP₀_inner z₀ _).symm
      _ = ⟪z₀, P₀ (Qop (z₀ : H))⟫_ℝ := by rw [hQ₀₀_right]
      _ = ⟪(z₀ : H), Qop (z₀ : H)⟫_ℝ := hP₀_inner z₀ _
  have hQs_sub : ∀ {K : Submodule ℝ H} {δk : ℝ}, 0 < δk → S₀ ≤ K →
      (∀ y ∈ K, ⟪y, Qop y⟫_ℝ ≤ -δk * ‖y‖ ^ 2) →
      ∀ u ∈ K ⊓ S₀ᗮ, ⟪u, Qs u⟫_ℝ ≤ -δk * ‖u‖ ^ 2 := by
    intro K δk hδk hSK hQK u hu
    let z₀ : S₀ := Q₀₀_inv (P₀ (Qop u))
    have hid := hSchur_id (-z₀) z₀ u (hQ₀₀_right (P₀ (Qop u)))
    simp only [neg_add_cancel, ZeroMemClass.coe_zero, map_zero, inner_zero_left, zero_add] at hid
    rw [hQs_w_eq u, ← hid]
    have hmemK : ((-z₀ : S₀) : H) + u ∈ K := K.add_mem (K.neg_mem (hSK z₀.2)) hu.1
    have horth : ⟪((-z₀ : S₀) : H), u⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (S₀.neg_mem z₀.2) hu.2
    have hnorm_sq : ‖((-z₀ : S₀) : H) + u‖ ^ 2 = ‖((-z₀ : S₀) : H)‖ ^ 2 + ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, horth]; ring
    have hle := hQK _ hmemK
    rw [hnorm_sq] at hle
    nlinarith only [hle, hδk, sq_nonneg ‖((-z₀ : S₀) : H)‖]
  refine ⟨Qs, ‖Q₀₀_inv.comp (P₀.comp Qop)‖, norm_nonneg _, hQs_symm,
    hQs_sub hδu (hS₀ ▸ inf_le_left) hQu, hQs_sub hδv (hS₀ ▸ inf_le_right) hQv,
    fun x₀ w => ?_⟩
  let z₀ : S₀ := Q₀₀_inv (P₀ (Qop w))
  refine ⟨z₀, ?_, ?_⟩
  · simpa [z₀] using (Q₀₀_inv.comp (P₀.comp Qop)).le_opNorm w
  · rw [hQs_w_eq w]
    exact hSchur_id x₀ z₀ w (hQ₀₀_right (P₀ (Qop w)))

private lemma left_inv_on_sup {m : ℕ}
    {Hw : Type} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
    (Wop : EuclideanSpace ℝ (Fin m) →L[ℝ] Hw)
    (S_sub Suv : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (hdisj : (S_sub ⊔ Suv) ⊓ LinearMap.ker Wop.toLinearMap = ⊥) :
    ∃ Wpinv : Hw →L[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ w ∈ S_sub ⊔ Suv, Wpinv (Wop w) = w := by
  have hinj : Function.Injective (Wop.toLinearMap.domRestrict (S_sub ⊔ Suv)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hz
    have hmem : (z : EuclideanSpace ℝ (Fin m)) ∈
        (S_sub ⊔ Suv) ⊓ LinearMap.ker Wop.toLinearMap := ⟨z.2, hz⟩
    rw [hdisj, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
  let Rw := LinearMap.range (Wop.toLinearMap.domRestrict (S_sub ⊔ Suv))
  let eW := LinearEquiv.ofInjective (Wop.toLinearMap.domRestrict (S_sub ⊔ Suv)) hinj
  refine ⟨(S_sub ⊔ Suv).subtypeL.comp
    (eW.symm.toLinearMap.toContinuousLinearMap.comp Rw.orthogonalProjectionOnto),
    fun w hw => ?_⟩
  have hmem : Wop w ∈ Rw := ⟨⟨w, hw⟩, rfl⟩
  have hproj : Rw.orthogonalProjectionOnto (Wop w) = ⟨Wop w, hmem⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hmem)
  simp only [ContinuousLinearMap.comp_apply, hproj, Submodule.subtypeL_apply]
  exact congrArg Subtype.val (eW.symm_apply_apply ⟨w, hw⟩)

private lemma four_way_proj_exists {m : ℕ}
    (Ku Kv S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hS₀ : Ku ⊓ Kv = S₀) :
    ∃ (π₀ πu πv πuv : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      (∀ x, x = π₀ x + πu x + πv x + πuv x) ∧
      (∀ x, π₀ x ∈ S₀) ∧
      (∀ x, πu x ∈ Ku ⊓ S₀ᗮ) ∧
      (∀ x, πv x ∈ Kv ⊓ S₀ᗮ) ∧
      (∀ x, πuv x ∈ (Ku ⊔ Kv)ᗮ) ∧
      (∀ x, πv (πv x + πuv x) = πv x ∧ πuv (πv x + πuv x) = πuv x) := by
  let H := EuclideanSpace ℝ (Fin m)
  let Su : Submodule ℝ H := Ku ⊓ S₀ᗮ
  let Sv : Submodule ℝ H := Kv ⊓ S₀ᗮ
  let Suv : Submodule ℝ H := (Ku ⊔ Kv)ᗮ
  let P₀ : H →L[ℝ] S₀ := S₀.orthogonalProjectionOnto
  let Puv : H →L[ℝ] Suv := Suv.orthogonalProjectionOnto
  let φ : S₀ × Su × Sv × Suv →ₗ[ℝ] H :=
    { toFun := fun t => (t.1 : H) + (t.2.1 : H) + (t.2.2.1 : H) + (t.2.2.2 : H)
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c a => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
          RingHom.id_apply, smul_add] }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro t ht
    rw [LinearMap.mem_ker] at ht; dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at ht
    have ht1_mem : (t.1 : H) ∈ Ku ⊓ Kv := hS₀ ▸ t.1.2
    have huv_mem : (t.2.2.2 : H) ∈ (Ku ⊔ Kv) ⊓ (Ku ⊔ Kv)ᗮ := by
      refine ⟨?_, t.2.2.2.2⟩
      have heq : (t.2.2.2 : H) = -((t.1 : H) + (t.2.1 : H) + (t.2.2.1 : H)) := by
        calc (t.2.2.2 : H)
            = ((t.1 : H) + (t.2.1 : H) + (t.2.2.1 : H) + (t.2.2.2 : H)) -
                ((t.1 : H) + (t.2.1 : H) + (t.2.2.1 : H)) := by abel
          _ = 0 - ((t.1 : H) + (t.2.1 : H) + (t.2.2.1 : H)) := by rw [ht]
          _ = -((t.1 : H) + (t.2.1 : H) + (t.2.2.1 : H)) := zero_sub _
      rw [heq]; exact (Ku ⊔ Kv).neg_mem ((Ku ⊔ Kv).add_mem
        ((Ku ⊔ Kv).add_mem (Submodule.mem_sup_left ht1_mem.1) (Submodule.mem_sup_left t.2.1.2.1))
        (Submodule.mem_sup_right t.2.2.1.2.1))
    have huv0 : (t.2.2.2 : H) = 0 := by
      rw [Submodule.inf_orthogonal_eq_bot] at huv_mem; exact huv_mem
    have hu_mem : (t.2.1 : H) ∈ S₀ ⊓ S₀ᗮ := by
      have hkuv : (t.2.1 : H) ∈ Ku ⊓ Kv := by
        refine ⟨t.2.1.2.1, ?_⟩
        have heq : (t.2.1 : H) = -((t.1 : H) + (t.2.2.1 : H)) := by
          calc (t.2.1 : H)
              = ((t.1 : H) + (t.2.1 : H) + (t.2.2.1 : H) + (t.2.2.2 : H)) -
                  (t.2.2.2 : H) - ((t.1 : H) + (t.2.2.1 : H)) := by abel
            _ = 0 - 0 - ((t.1 : H) + (t.2.2.1 : H)) := by rw [ht, huv0]
            _ = -((t.1 : H) + (t.2.2.1 : H)) := by abel
        rw [heq]; exact Kv.neg_mem (Kv.add_mem ht1_mem.2 t.2.2.1.2.1)
      exact ⟨hS₀ ▸ hkuv, t.2.1.2.2⟩
    have hu0 : (t.2.1 : H) = 0 := by
      rw [Submodule.inf_orthogonal_eq_bot] at hu_mem; exact hu_mem
    have hv_mem : (t.2.2.1 : H) ∈ S₀ ⊓ S₀ᗮ := by
      refine ⟨?_, t.2.2.1.2.2⟩
      have heq : (t.2.2.1 : H) = -(t.1 : H) := by
        calc (t.2.2.1 : H)
            = ((t.1 : H) + (t.2.1 : H) + (t.2.2.1 : H) + (t.2.2.2 : H)) -
                (t.2.2.2 : H) - (t.2.1 : H) - (t.1 : H) := by abel
          _ = 0 - 0 - 0 - (t.1 : H) := by rw [ht, huv0, hu0]
          _ = -(t.1 : H) := by abel
      rw [heq]; exact S₀.neg_mem t.1.2
    have hv0 : (t.2.2.1 : H) = 0 := by
      rw [Submodule.inf_orthogonal_eq_bot] at hv_mem; exact hv_mem
    have h00 : (t.1 : H) = 0 := by
      calc (t.1 : H)
          = ((t.1 : H) + (t.2.1 : H) + (t.2.2.1 : H) + (t.2.2.2 : H)) -
              (t.2.2.2 : H) - (t.2.1 : H) - (t.2.2.1 : H) := by abel
        _ = 0 - 0 - 0 - 0 := by rw [ht, huv0, hu0, hv0]
        _ = 0 := by abel
    exact Prod.ext (Subtype.ext h00)
      (Prod.ext (Subtype.ext hu0) (Prod.ext (Subtype.ext hv0) (Subtype.ext huv0)))
  have hφ_surj : Function.Surjective φ := by
    intro x
    let xuv : Suv := Puv x
    have hy_mem : x - (xuv : H) ∈ Ku ⊔ Kv := by
      have h1 : x - (xuv : H) ∈ Suvᗮ := Submodule.sub_starProjection_mem_orthogonal x
      rwa [Submodule.orthogonal_orthogonal] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy_mem
    let a₀ : S₀ := P₀ a
    let b₀ : S₀ := P₀ b
    have ha₀ : (a₀ : H) ∈ Ku ⊓ Kv := hS₀ ▸ a₀.2
    have hb₀ : (b₀ : H) ∈ Ku ⊓ Kv := hS₀ ▸ b₀.2
    let xu : Su := ⟨a - (a₀ : H), Ku.sub_mem ha ha₀.1,
      Submodule.sub_starProjection_mem_orthogonal a⟩
    let xv : Sv := ⟨b - (b₀ : H), Kv.sub_mem hb hb₀.2,
      Submodule.sub_starProjection_mem_orthogonal b⟩
    refine ⟨⟨a₀ + b₀, xu, xv, xuv⟩, ?_⟩
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, xu, xv, a₀, b₀, xuv]
    simp only [Submodule.coe_add]
    calc (P₀ a : H) + (P₀ b : H) + (a - (P₀ a : H)) + (b - (P₀ b : H)) + (Puv x : H)
        = (a + b) + (Puv x : H) := by abel
      _ = (x - (Puv x : H)) + (Puv x : H) := by rw [hab]
      _ = x := by abel
  let φe : (S₀ × Su × Sv × Suv) ≃ₗ[ℝ] H := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  let π₀ : H →L[ℝ] H :=
    S₀.subtypeL.comp ((LinearMap.fst ℝ S₀ _).comp φe.symm.toLinearMap).toContinuousLinearMap
  let πu : H →L[ℝ] H :=
    Su.subtypeL.comp ((LinearMap.fst ℝ Su _).comp
      ((LinearMap.snd ℝ S₀ _).comp φe.symm.toLinearMap)).toContinuousLinearMap
  let πv : H →L[ℝ] H :=
    Sv.subtypeL.comp ((LinearMap.fst ℝ Sv _).comp
      ((LinearMap.snd ℝ Su _).comp
        ((LinearMap.snd ℝ S₀ _).comp φe.symm.toLinearMap))).toContinuousLinearMap
  let πuv : H →L[ℝ] H :=
    Suv.subtypeL.comp ((LinearMap.snd ℝ Sv _).comp
      ((LinearMap.snd ℝ Su _).comp
        ((LinearMap.snd ℝ S₀ _).comp φe.symm.toLinearMap))).toContinuousLinearMap
  refine ⟨π₀, πu, πv, πuv, fun x => (φe.apply_symm_apply x).symm,
    fun x => (φe.symm x).1.2, fun x => (φe.symm x).2.1.2,
    fun x => (φe.symm x).2.2.1.2, fun x => (φe.symm x).2.2.2.2, fun x => ?_⟩
  have heq : φe (φe.symm (πv x + πuv x)) =
      φ ⟨0, 0, (φe.symm x).2.2.1, (φe.symm x).2.2.2⟩ := by
    rw [φe.apply_symm_apply]
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, πv, πuv]
    simp
  have hpair := hφ_inj heq
  exact ⟨congrArg (fun t => (t.2.2.1 : H)) hpair, congrArg (fun t => (t.2.2.2 : H)) hpair⟩

/-- Finite-dimensional ODE Projection Lemma (Lemma 1, of Braghini,
Tognetti, and Peet, `arXiv:2605.16631v1`; Pipeleers et al., 2009): for a symmetric matrix
$Q \in \mathbb{R}^{m \times m}$ and matrices $U \in \mathbb{R}^{p \times m}$ and
$V \in \mathbb{R}^{q \times m}$, there exists a matrix $F \in \mathbb{R}^{q \times p}$ with
$-(Q + U^T F^T V + V^T F U) \succcurlyeq \delta I$ for some $\delta > 0$ if and only if
$x^T Q x < 0$ for every nonzero $x \in \ker U$ and every nonzero $x \in \ker V$. -/
theorem ode_projection_lemma {m p q : ℕ}
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.transpose = Q)
    (U : Matrix (Fin p) (Fin m) ℝ) (V : Matrix (Fin q) (Fin m) ℝ) :
    (∃ (F : Matrix (Fin q) (Fin p) ℝ) (δ : ℝ), 0 < δ ∧
      OpCoercive (-(Matrix.toEuclideanLin
        (Q + U.transpose * F.transpose * V + V.transpose * F * U)).toContinuousLinearMap) δ) ↔
    ((∀ x : EuclideanSpace ℝ (Fin m), Matrix.toEuclideanLin U x = 0 → x ≠ 0 →
        ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ < 0) ∧
     (∀ x : EuclideanSpace ℝ (Fin m), Matrix.toEuclideanLin V x = 0 → x ≠ 0 →
        ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ < 0)) := by
  constructor
  · rintro ⟨F, δ, hδ, hcoerc⟩
    exact ⟨ode_projection_nec Q U V U F δ hδ hcoerc (fun _ h => Or.inl h),
      ode_projection_nec Q U V V F δ hδ hcoerc (fun _ h => Or.inr h)⟩
  · rintro ⟨hU, hV⟩
    let H := EuclideanSpace ℝ (Fin m)
    let Hu := EuclideanSpace ℝ (Fin p)
    let Hv := EuclideanSpace ℝ (Fin q)
    generalize hQop : matCLM Q = Qop
    generalize hUop : matCLM U = Uop
    generalize hVop : matCLM V = Vop
    have hQsa : Qop.adjoint = Qop := hQop ▸ matCLM_selfAdjoint hQ
    have hQsymm : ∀ a b : H, ⟪a, Qop b⟫_ℝ = ⟪Qop a, b⟫_ℝ := by
      intro a b
      rw [← ContinuousLinearMap.adjoint_inner_left Qop, hQsa]
    let Ku : Submodule ℝ H := LinearMap.ker Uop.toLinearMap
    let Kv : Submodule ℝ H := LinearMap.ker Vop.toLinearMap
    obtain ⟨δu, hδu, hQu⟩ := exists_coercive_on_submodule Qop Ku fun x hx hx0 => by
      rw [← hQop]; exact hU x (by rw [LinearMap.mem_ker, ← hUop] at hx; exact hx) hx0
    obtain ⟨δv, hδv, hQv⟩ := exists_coercive_on_submodule Qop Kv fun x hx hx0 => by
      rw [← hQop]; exact hV x (by rw [LinearMap.mem_ker, ← hVop] at hx; exact hx) hx0
    generalize hS₀ : (Ku ⊓ Kv : Submodule ℝ H) = S₀
    let Su : Submodule ℝ H := Ku ⊓ S₀ᗮ
    let Sv : Submodule ℝ H := Kv ⊓ S₀ᗮ
    let Suv : Submodule ℝ H := (Ku ⊔ Kv)ᗮ
    obtain ⟨Qs, Cz, hCz0, hQs_symm, hQs_Su, hQs_Sv, hSchur_ex⟩ :=
      schur_complement_exists Qop hQsymm Ku Kv S₀ hS₀ hδu hδv hQu hQv
    obtain ⟨Upinv, hUpinv⟩ := left_inv_on_sup Uop Sv Suv (by
      rw [Submodule.eq_bot_iff]; intro z hz; obtain ⟨hz1, hz2⟩ := hz
      obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hz1
      have hsub : w₂ = z - w₁ := by rw [← hsum]; abel
      have hw₂0 : w₂ = 0 := by
        have hmem : w₂ ∈ (Ku ⊔ Kv) ⊓ (Ku ⊔ Kv)ᗮ := by
          refine ⟨?_, hw₂⟩
          rw [hsub]
          exact (Ku ⊔ Kv).sub_mem (Submodule.mem_sup_left hz2) (Submodule.mem_sup_right hw₁.1)
        rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      have hz_eq : z = w₁ := by rw [← hsum, hw₂0, add_zero]
      have hw₁0 : w₁ = 0 := by
        have hmem : w₁ ∈ S₀ ⊓ S₀ᗮ := ⟨hS₀ ▸ ⟨hz_eq ▸ hz2, hw₁.1⟩, hw₁.2⟩
        rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      exact hz_eq.trans hw₁0)
    obtain ⟨Vpinv, hVpinv⟩ := left_inv_on_sup Vop Su Suv (by
      rw [Submodule.eq_bot_iff]; intro z hz; obtain ⟨hz1, hz2⟩ := hz
      obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hz1
      have hsub : w₂ = z - w₁ := by rw [← hsum]; abel
      have hw₂0 : w₂ = 0 := by
        have hmem : w₂ ∈ (Ku ⊔ Kv) ⊓ (Ku ⊔ Kv)ᗮ := by
          refine ⟨?_, hw₂⟩
          rw [hsub]
          exact (Ku ⊔ Kv).sub_mem (Submodule.mem_sup_right hz2) (Submodule.mem_sup_left hw₁.1)
        rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      have hz_eq : z = w₁ := by rw [← hsum, hw₂0, add_zero]
      have hw₁0 : w₁ = 0 := by
        have hmem : w₁ ∈ S₀ ⊓ S₀ᗮ := ⟨hS₀ ▸ ⟨hw₁.1, hz_eq ▸ hz2⟩, hw₁.2⟩
        rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      exact hz_eq.trans hw₁0)
    obtain ⟨π₀, πu, πv, πuv, hdecomp, hπ₀_mem, hπu_mem, hπv_mem, hπuv_mem, hπ_idem⟩ :=
      four_way_proj_exists Ku Kv S₀ hS₀
    let σ : ℝ := ‖Qs‖ + 1
    obtain ⟨Mop, hMop⟩ :
        ∃ Mop : H →L[ℝ] H, Mop = -Qs.comp πv - Qs.comp πuv - (σ / 2) • πuv := ⟨_, rfl⟩
    let Fop : Hu →L[ℝ] Hv := Vpinv.adjoint.comp (Mop.comp Upinv)
    let F : Matrix (Fin q) (Fin p) ℝ := Matrix.toEuclideanLin.symm Fop.toLinearMap
    have hFop : matCLM F = Fop := by
      ext x i
      exact congrArg (fun v : Hv => v.ofLp i)
        (congrArg (fun (f : Hu →ₗ[ℝ] Hv) => f x)
          (LinearEquiv.apply_symm_apply Matrix.toEuclideanLin Fop.toLinearMap))
    let δw : ℝ := min (min δu δv) 1
    have hδw : 0 < δw := lt_min (lt_min hδu hδv) zero_lt_one
    let δ : ℝ := min (δu / 2) ((δw / 3) / (4 + 4 * Cz ^ 2))
    have hδ : 0 < δ := by
      refine lt_min (half_pos hδu) (div_pos (div_pos hδw (by norm_num)) ?_)
      nlinarith only [sq_nonneg Cz]
    refine ⟨F, δ, hδ, fun x => ?_⟩
    simp only [neg_apply, inner_neg_right]
    have hquad_exp : (Matrix.toEuclideanLin
        (Q + U.transpose * F.transpose * V + V.transpose * F * U)).toContinuousLinearMap x =
        Qop x + Uop.adjoint (Fop.adjoint (Vop x)) + Vop.adjoint (Fop (Uop x)) := by
      change matCLM (Q + U.transpose * F.transpose * V + V.transpose * F * U) x = _
      rw [matCLM_add, matCLM_add, matCLM_mul, matCLM_mul, matCLM_mul, matCLM_mul,
        matCLM_transpose_adjoint, matCLM_transpose_adjoint, matCLM_transpose_adjoint,
        hQop, hUop, hVop, hFop]
      rfl
    rw [hquad_exp, inner_add_right, inner_add_right]
    have hcross : ⟪x, Uop.adjoint (Fop.adjoint (Vop x))⟫_ℝ + ⟪x, Vop.adjoint (Fop (Uop x))⟫_ℝ =
        2 * ⟪Vop x, Fop (Uop x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right Uop,
        ContinuousLinearMap.adjoint_inner_right Fop,
        ContinuousLinearMap.adjoint_inner_right Vop,
        real_inner_comm (Fop (Uop x)) (Vop x)]
      ring
    rw [add_assoc ⟪x, Qop x⟫_ℝ, hcross]
    let x₀ := π₀ x
    let xu := πu x
    let xv := πv x
    let xuv := πuv x
    let w := xu + xv + xuv
    have hx_split : x = x₀ + w := by
      change x = π₀ x + (πu x + πv x + πuv x)
      conv_lhs => rw [hdecomp x]
      abel
    have hUx : Uop x = Uop (xv + xuv) := by
      have hx₀Ku : x₀ ∈ Ku := (hS₀ ▸ hπ₀_mem x).1
      have h0 : Uop (x₀ + xu) = 0 := Ku.add_mem hx₀Ku (hπu_mem x).1
      have hxeq : x = (x₀ + xu) + (xv + xuv) := by
        rw [hx_split]; change x₀ + (xu + xv + xuv) = _; abel
      rw [hxeq, map_add, h0, zero_add]
    have hVx : Vop x = Vop (xu + xuv) := by
      have hx₀Kv : x₀ ∈ Kv := (hS₀ ▸ hπ₀_mem x).2
      have h0 : Vop (x₀ + xv) = 0 := Kv.add_mem hx₀Kv (hπv_mem x).1
      have hxeq : x = (x₀ + xv) + (xu + xuv) := by
        rw [hx_split]; change x₀ + (xu + xv + xuv) = _; abel
      rw [hxeq, map_add, h0, zero_add]
    have hUp : Upinv (Uop x) = xv + xuv := by
      rw [hUx]
      exact hUpinv (xv + xuv) (Submodule.add_mem_sup (hπv_mem x) (hπuv_mem x))
    have hVp : Vpinv (Vop x) = xu + xuv := by
      rw [hVx]
      exact hVpinv (xu + xuv) (Submodule.add_mem_sup (hπu_mem x) (hπuv_mem x))
    have hVF : ⟪Vop x, Fop (Uop x)⟫_ℝ = ⟪xu + xuv, Mop (xv + xuv)⟫_ℝ := by
      simp only [Fop, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right Vpinv, hVp, hUp]
    have hMop_apply : Mop (xv + xuv) = -Qs xv - Qs xuv - (σ / 2) • xuv := by
      obtain ⟨hv_id, huv_id⟩ := hπ_idem x
      rw [hMop]
      simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
        show xv = πv x from rfl, show xuv = πuv x from rfl, hv_id, huv_id]
    have horth_u_uv : ⟪xu, xuv⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_left (hπu_mem x).1) (hπuv_mem x)
    have h23 : ⟪xuv, Qs xv⟫_ℝ = ⟪xv, Qs xuv⟫_ℝ :=
      (real_inner_comm _ _).trans (hQs_symm xv xuv).symm
    have hcross_M : 2 * ⟪xu + xuv, Mop (xv + xuv)⟫_ℝ =
        -2 * ⟪xu, Qs xv⟫_ℝ - 2 * ⟪xu, Qs xuv⟫_ℝ - 2 * ⟪xv, Qs xuv⟫_ℝ -
        2 * ⟪xuv, Qs xuv⟫_ℝ - σ * ‖xuv‖ ^ 2 := by
      rw [hMop_apply]
      simp only [inner_add_left, inner_sub_right, inner_neg_right, inner_smul_right,
        horth_u_uv, real_inner_self_eq_norm_sq, h23]
      ring
    have hQsw : ⟪w, Qs w⟫_ℝ =
        ⟪xu, Qs xu⟫_ℝ + ⟪xv, Qs xv⟫_ℝ + ⟪xuv, Qs xuv⟫_ℝ +
        2 * ⟪xu, Qs xv⟫_ℝ + 2 * ⟪xu, Qs xuv⟫_ℝ + 2 * ⟪xv, Qs xuv⟫_ℝ := by
      have h12 : ⟪xv, Qs xu⟫_ℝ = ⟪xu, Qs xv⟫_ℝ :=
        (real_inner_comm _ _).trans (hQs_symm xu xv).symm
      have h13 : ⟪xuv, Qs xu⟫_ℝ = ⟪xu, Qs xuv⟫_ℝ :=
        (real_inner_comm _ _).trans (hQs_symm xu xuv).symm
      dsimp only [w]
      simp only [map_add, inner_add_left, inner_add_right, h12, h13, h23]
      ring
    have huv_bound : -⟪xuv, Qs xuv⟫_ℝ - σ * ‖xuv‖ ^ 2 ≤ -1 * ‖xuv‖ ^ 2 := by
      have hcs : |⟪xuv, Qs xuv⟫_ℝ| ≤ ‖Qs‖ * ‖xuv‖ ^ 2 := by
        calc |⟪xuv, Qs xuv⟫_ℝ| ≤ ‖xuv‖ * ‖Qs xuv‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖xuv‖ * (‖Qs‖ * ‖xuv‖) :=
              mul_le_mul_of_nonneg_left (Qs.le_opNorm xuv) (norm_nonneg xuv)
          _ = ‖Qs‖ * ‖xuv‖ ^ 2 := by ring
      have hneg : -⟪xuv, Qs xuv⟫_ℝ ≤ ‖Qs‖ * ‖xuv‖ ^ 2 :=
        (neg_le_abs _).trans hcs
      have hσ : σ = ‖Qs‖ + 1 := rfl
      rw [hσ]
      nlinarith only [hneg, sq_nonneg ‖xuv‖]
    have hw_est : ⟪w, Qs w⟫_ℝ + 2 * ⟪xu + xuv, Mop (xv + xuv)⟫_ℝ ≤ -(δw / 3) * ‖w‖ ^ 2 := by
      have hid_sum : ⟪w, Qs w⟫_ℝ + 2 * ⟪xu + xuv, Mop (xv + xuv)⟫_ℝ =
          ⟪xu, Qs xu⟫_ℝ + ⟪xv, Qs xv⟫_ℝ - ⟪xuv, Qs xuv⟫_ℝ - σ * ‖xuv‖ ^ 2 := by
        rw [hQsw, hcross_M]
        ring
      have h1 : ⟪xu, Qs xu⟫_ℝ ≤ -δw * ‖xu‖ ^ 2 := by
        have hle := hQs_Su xu (hπu_mem x)
        have hδle : δw ≤ δu := le_trans (min_le_left _ _) (min_le_left _ _)
        nlinarith only [hle, hδle, sq_nonneg ‖xu‖]
      have h2 : ⟪xv, Qs xv⟫_ℝ ≤ -δw * ‖xv‖ ^ 2 := by
        have hle := hQs_Sv xv (hπv_mem x)
        have hδle : δw ≤ δv := le_trans (min_le_left _ _) (min_le_right _ _)
        nlinarith only [hle, hδle, sq_nonneg ‖xv‖]
      have h3 : -⟪xuv, Qs xuv⟫_ℝ - σ * ‖xuv‖ ^ 2 ≤ -δw * ‖xuv‖ ^ 2 := by
        have hδle : δw ≤ 1 := min_le_right _ _
        nlinarith only [huv_bound, hδle, sq_nonneg ‖xuv‖]
      have hwnorm : ‖w‖ ≤ ‖xu‖ + ‖xv‖ + ‖xuv‖ := by
        have h1 := norm_add_le (xu + xv) xuv
        have h2 := norm_add_le xu xv
        linarith only [h1, h2]
      have hwsq : ‖w‖ ^ 2 ≤ 3 * (‖xu‖ ^ 2 + ‖xv‖ ^ 2 + ‖xuv‖ ^ 2) := by
        have hnonneg : 0 ≤ ‖w‖ := norm_nonneg w
        have hsum_nn : 0 ≤ ‖xu‖ + ‖xv‖ + ‖xuv‖ :=
          add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        nlinarith only [hwnorm, hnonneg, hsum_nn,
          sq_nonneg (‖xu‖ - ‖xv‖), sq_nonneg (‖xu‖ - ‖xuv‖), sq_nonneg (‖xv‖ - ‖xuv‖)]
      rw [hid_sum]
      nlinarith only [h1, h2, h3, hwsq, hδw]
    obtain ⟨z₀, hz_norm, hSchur⟩ := hSchur_ex ⟨x₀, hπ₀_mem x⟩ w
    have hxz : ⟪(((⟨x₀, hπ₀_mem x⟩ : S₀) + z₀ : S₀) : H),
        Qop (((⟨x₀, hπ₀_mem x⟩ : S₀) + z₀ : S₀) : H)⟫_ℝ ≤ -δu * ‖x₀ + (z₀ : H)‖ ^ 2 := by
      have hmem : (((⟨x₀, hπ₀_mem x⟩ : S₀) + z₀ : S₀) : H) ∈ Ku ⊓ Kv := by
        rw [hS₀]; exact ((⟨x₀, hπ₀_mem x⟩ : S₀) + z₀).2
      exact hQu _ hmem.1
    have hx_norm_sq : ‖x‖ ^ 2 ≤ 2 * ‖x₀ + (z₀ : H)‖ ^ 2 + (4 + 4 * Cz ^ 2) * ‖w‖ ^ 2 := by
      have htri : ‖x‖ ≤ ‖x₀ + (z₀ : H)‖ + (‖w‖ + ‖(z₀ : H)‖) := by
        have hxeq : x = (x₀ + (z₀ : H)) + (w - (z₀ : H)) := by
          rw [hx_split]
          abel
        rw [hxeq]
        have h1 := norm_add_le (x₀ + (z₀ : H)) (w - (z₀ : H))
        have h2 := norm_sub_le w (z₀ : H)
        linarith only [h1, h2]
      have hzsq : ‖(z₀ : H)‖ ^ 2 ≤ Cz ^ 2 * ‖w‖ ^ 2 := by
        nlinarith only [hz_norm, norm_nonneg (z₀ : H), norm_nonneg w, hCz0]
      nlinarith only [htri, hzsq, norm_nonneg x, norm_nonneg (x₀ + (z₀ : H)),
        norm_nonneg w, norm_nonneg (z₀ : H),
        sq_nonneg (‖x₀ + (z₀ : H)‖ - (‖w‖ + ‖(z₀ : H)‖)), sq_nonneg (‖w‖ - ‖(z₀ : H)‖)]
    have hδ1 : δ ≤ δu / 2 := min_le_left _ _
    have hδ2 : δ * (4 + 4 * Cz ^ 2) ≤ δw / 3 := by
      have hpos : 0 < 4 + 4 * Cz ^ 2 := by nlinarith only [sq_nonneg Cz]
      exact (le_div_iff₀ hpos).mp (min_le_right _ _)
    have hQ_schur : ⟪x, Qop x⟫_ℝ =
        ⟪(((⟨x₀, hπ₀_mem x⟩ : S₀) + z₀ : S₀) : H),
          Qop (((⟨x₀, hπ₀_mem x⟩ : S₀) + z₀ : S₀) : H)⟫_ℝ + ⟪w, Qs w⟫_ℝ := by
      conv_lhs => rw [hx_split]
      exact hSchur
    rw [hQ_schur, hVF]
    nlinarith only [hxz, hw_est, hx_norm_sq, hδ1, hδ2, hδ,
      sq_nonneg ‖x₀ + (z₀ : H)‖, sq_nonneg ‖w‖, sq_nonneg ‖x‖]

/-- Null-space basis formulation of the finite-dimensional ODE Projection Lemma (Lemma 1): given
matrices $N_u$ and $N_v$ whose columns form bases of $\ker U$
and $\ker V$, respectively, feasibility of $Q + U^T F^T V + V^T F U \prec 0$ is equivalent to
$N_u^T Q N_u \prec 0$ and $N_v^T Q N_v \prec 0$. -/
theorem ode_projection_lemma_basis {m p q r_u r_v : ℕ}
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.transpose = Q)
    (U : Matrix (Fin p) (Fin m) ℝ) (V : Matrix (Fin q) (Fin m) ℝ)
    (N_u : Matrix (Fin m) (Fin r_u) ℝ)
    (hNu_inj : Function.Injective (Matrix.toEuclideanLin N_u))
    (hNu_ker : LinearMap.range (Matrix.toEuclideanLin N_u) =
      LinearMap.ker (Matrix.toEuclideanLin U))
    (N_v : Matrix (Fin m) (Fin r_v) ℝ)
    (hNv_inj : Function.Injective (Matrix.toEuclideanLin N_v))
    (hNv_ker : LinearMap.range (Matrix.toEuclideanLin N_v) =
      LinearMap.ker (Matrix.toEuclideanLin V)) :
    (∃ (F : Matrix (Fin q) (Fin p) ℝ) (δ : ℝ), 0 < δ ∧
      OpCoercive (-(Matrix.toEuclideanLin
        (Q + U.transpose * F.transpose * V + V.transpose * F * U)).toContinuousLinearMap) δ) ↔
    ((∃ δ_u > 0, OpCoercive
        (-(Matrix.toEuclideanLin (N_u.transpose * Q * N_u)).toContinuousLinearMap) δ_u) ∧
     (∃ δ_v > 0, OpCoercive
        (-(Matrix.toEuclideanLin (N_v.transpose * Q * N_v)).toContinuousLinearMap) δ_v)) := by
  have h_equiv : ∀ {r : ℕ} {c : ℕ} (W : Matrix (Fin c) (Fin m) ℝ)
      (N : Matrix (Fin m) (Fin r) ℝ),
      Function.Injective (Matrix.toEuclideanLin N) →
      LinearMap.range (Matrix.toEuclideanLin N) = LinearMap.ker (Matrix.toEuclideanLin W) →
      ((∃ δ > 0, OpCoercive
          (-(Matrix.toEuclideanLin (N.transpose * Q * N)).toContinuousLinearMap) δ) ↔
        (∀ x : EuclideanSpace ℝ (Fin m), Matrix.toEuclideanLin W x = 0 → x ≠ 0 →
          ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ < 0)) := by
    intro r c W N hN_inj hN_ker
    constructor
    · rintro ⟨δ, hδ, hcoerc⟩ x hWx hx0
      have hx_mem : x ∈ LinearMap.range (Matrix.toEuclideanLin N) := by
        rw [hN_ker, LinearMap.mem_ker]
        exact hWx
      obtain ⟨y, rfl⟩ := hx_mem
      have hy0 : y ≠ 0 := by
        intro h0
        apply hx0
        simp [h0]
      have h1 := hcoerc y
      simp only [neg_apply, inner_neg_right] at h1
      have hquad : (Matrix.toEuclideanLin (N.transpose * Q * N)).toContinuousLinearMap y =
          (matCLM N).adjoint (matCLM Q (matCLM N y)) := by
        change matCLM (N.transpose * Q * N) y = _
        rw [matCLM_mul, matCLM_mul, matCLM_transpose_adjoint]
        rfl
      rw [hquad, ContinuousLinearMap.adjoint_inner_right (matCLM N)] at h1
      have hpos : 0 < δ * ‖y‖ ^ 2 := mul_pos hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy0))
      by_contra hnonneg
      push Not at hnonneg
      change 0 ≤ ⟪matCLM N y, matCLM Q (matCLM N y)⟫_ℝ at hnonneg
      linarith
    · intro hW
      obtain ⟨δ, hδ, hcoerc⟩ := exists_coercive_on_submodule
        (matCLM (N.transpose * Q * N)) ⊤ fun y _ hy0 => by
          have hNy0 : Matrix.toEuclideanLin N y ≠ 0 := fun h0 =>
            hy0 (hN_inj (h0.trans (map_zero _).symm))
          have hWNy : Matrix.toEuclideanLin W (Matrix.toEuclideanLin N y) = 0 := by
            rw [← LinearMap.mem_ker, ← hN_ker]
            exact ⟨y, rfl⟩
          have hquad : ⟪y, matCLM (N.transpose * Q * N) y⟫_ℝ =
              ⟪Matrix.toEuclideanLin N y,
                Matrix.toEuclideanLin Q (Matrix.toEuclideanLin N y)⟫_ℝ := by
            rw [matCLM_mul, matCLM_mul, matCLM_transpose_adjoint]
            simp only [ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.adjoint_inner_right (matCLM N)]
            rfl
          rw [hquad]
          exact hW (Matrix.toEuclideanLin N y) hWNy hNy0
      refine ⟨δ, hδ, fun y => ?_⟩
      simp only [neg_apply, inner_neg_right]
      have h1 := hcoerc y trivial
      dsimp only [matCLM] at h1
      linarith
  rw [ode_projection_lemma Q hQ U V, h_equiv U N_u hNu_inj hNu_ker, h_equiv V N_v hNv_inj hNv_ker]

end

end Papers.arxiv_2605_16631
