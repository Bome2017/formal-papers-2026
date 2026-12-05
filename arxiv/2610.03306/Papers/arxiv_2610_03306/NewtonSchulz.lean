module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Roy and Souvik Chakraborty, "Training-Loss Guarantees for Muon with Finite-Step
Newton--Schulz Orthogonalization", arXiv:2610.03306 (v1), https://arxiv.org/abs/2610.03306.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2610_03306.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Newton--Schulz Singular-Value Action, Polynomial Bounds, and Polar Optimality

Singular-value characterization of polynomial Newton--Schulz orthogonalization, explicit scalar
schedule bounds for Muon's tuned five-step quintic polynomial and classical Taylor polynomials,
and polar-factor alignment optimality.

## Main declarations

* `Papers.arxiv_2610_03306.nsMap_bounds_of_colVec_mem_span`: matrix alignment, spectral norm, and
  rank-constrained Frobenius norm bounds for `nsMap`.
* `Papers.arxiv_2610_03306.tunedPoly_nsPolyPhi_le_and_ge`,
  `Papers.arxiv_2610_03306.tunedPoly_nsPolyPhi_ge_of_mem_Icc`,
  `Papers.arxiv_2610_03306.tunedPoly_nsPolyPhi_bounds`: scalar composition bounds `κ = 2/3`,
  `M = 5/4` on `[0, 1]` and `Φ(z) ≥ 0.68` on `[1/400, 1]` for Muon's tuned five-step quintic
  schedule.
* `Papers.arxiv_2610_03306.classicalPoly_nsPolyPhi_bounds`,
  `Papers.arxiv_2610_03306.classicalPoly_nsPolyPhi_mem_Icc`: scalar monotonicity, `[0, 1]`
  invariance, error-contraction rate, and five-step lower bounds on `[1/7, 1]` (`d = 1`) and
  `[1/19, 1]` (`d = 2`) for classical Newton--Schulz polynomials.
* `Papers.arxiv_2610_03306.frobInner_le_nucNorm_mul_opNorm`,
  `Papers.arxiv_2610_03306.frobInner_div_opNorm_le_nucNorm`,
  `Papers.arxiv_2610_03306.exists_polarFactor_optimal`,
  `Papers.arxiv_2610_03306.mul_frobNorm_le_frobInner_nsMap_div_opNorm`,
  `Papers.arxiv_2610_03306.mul_nucNorm_le_frobInner_nsMap_tunedPoly`,
  `Papers.arxiv_2610_03306.mul_nucNorm_le_frobInner_nsMap_tunedPoly_div_opNorm`: nuclear-norm
  optimality of the exact polar factor per unit spectral norm and finite-step Newton--Schulz
  alignment ratios.

## Source correspondence

* `\label{lem:ns5}` (`\eqref{eq:appendix_scalar_ns_bounds}`--`\eqref{eq:appendix_ns_alignment}`):
  `Papers.arxiv_2610_03306.nsMap_bounds_of_colVec_mem_span`.
* `\label{prop:jordan_constants}` (`\eqref{eq:appendix_jordan_claims}`):
  `Papers.arxiv_2610_03306.tunedPoly_nsPolyPhi_le_and_ge`,
  `Papers.arxiv_2610_03306.tunedPoly_nsPolyPhi_ge_of_mem_Icc`,
  `Papers.arxiv_2610_03306.tunedPoly_nsPolyPhi_bounds`.
* `\label{prop:classical_ns}` (`\eqref{eq:appendix_classical_claims}`):
  `Papers.arxiv_2610_03306.classicalPoly_nsPolyPhi_bounds`,
  `Papers.arxiv_2610_03306.classicalPoly_nsPolyPhi_mem_Icc`.
* `\label{prop:polar_optimal}` (`\eqref{eq:polar_optimal}`):
  `Papers.arxiv_2610_03306.frobInner_le_nucNorm_mul_opNorm`,
  `Papers.arxiv_2610_03306.frobInner_div_opNorm_le_nucNorm`,
  `Papers.arxiv_2610_03306.exists_polarFactor_optimal`,
  `Papers.arxiv_2610_03306.mul_frobNorm_le_frobInner_nsMap_div_opNorm`,
  `Papers.arxiv_2610_03306.mul_nucNorm_le_frobInner_nsMap_tunedPoly`,
  `Papers.arxiv_2610_03306.mul_nucNorm_le_frobInner_nsMap_tunedPoly_div_opNorm`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_03306

section SingularValueAction

private lemma toEuclideanLin_add_apply {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    (A + B).toEuclideanLin w = A.toEuclideanLin w + B.toEuclideanLin w := by
  ext k
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply {d m r : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (w : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := by
  ext k
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma toEuclideanLin_smul_apply {d m : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    (c • A).toEuclideanLin w = c • A.toEuclideanLin w := by
  ext k
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]

private lemma toEuclideanLin_one_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w = w := by
  ext k
  rw [Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

private lemma frobInner_eq_sum_inner_orthonormalBasis {d m : ℕ} {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin m)))
    (B O : Matrix (Fin d) (Fin m) ℝ) :
    frobInner B O = ∑ i, ⟪B.toEuclideanLin (v i), O.toEuclideanLin (v i)⟫_ℝ := by
  have hsq (A : Matrix (Fin d) (Fin m) ℝ) :
      frobInner A A = ∑ i, ‖A.toEuclideanLin (v i)‖ ^ 2 := by
    rw [← frobNorm_sq, frobNorm_eq_tauceti_frobenius,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v]
  have h1 := hsq (B + O)
  have h2 := hsq B
  have h3 := hsq O
  have hsum :
      ∑ i, ‖(B + O).toEuclideanLin (v i)‖ ^ 2 =
        (∑ i, ‖B.toEuclideanLin (v i)‖ ^ 2) +
          2 * (∑ i, ⟪B.toEuclideanLin (v i), O.toEuclideanLin (v i)⟫_ℝ) +
          (∑ i, ‖O.toEuclideanLin (v i)‖ ^ 2) := by
    simp_rw [toEuclideanLin_add_apply, norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfrob :
      frobInner (B + O) (B + O) = frobInner B B + 2 * frobInner B O + frobInner O O := by
    simp only [frobInner_add_left, frobInner_add_right]
    rw [frobInner_comm O B]
    ring
  linarith

private lemma toEuclideanLin_aeval_apply_of_apply_eq_smul {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (q : Polynomial ℝ)
    {z : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hM : M.toEuclideanLin z = μ • z) :
    (Polynomial.aeval M q).toEuclideanLin z = q.eval μ • z := by
  induction q using Polynomial.induction_on with
  | C a =>
      rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, toEuclideanLin_smul_apply,
        toEuclideanLin_one_apply, Polynomial.eval_C]
  | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, toEuclideanLin_add_apply, ih₁, ih₂, Polynomial.eval_add, add_smul]
  | monomial n a ih =>
      have hpow : Polynomial.C a * Polynomial.X ^ (n + 1) =
          (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
      rw [hpow, map_mul, Polynomial.aeval_X, toEuclideanLin_mul_apply, hM, map_smul, ih,
        smul_smul]
      congr 1
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
      ring

private lemma toEuclideanLin_aeval_mul_self_transpose_mul {d m ι : ℕ}
    (v : OrthonormalBasis (Fin ι) ℝ (EuclideanSpace ℝ (Fin m)))
    (u : Fin ι → EuclideanSpace ℝ (Fin d)) (s c : Fin ι → ℝ)
    (hu : ∀ i j, ⟪u i, u j⟫_ℝ = if i = j ∧ s i ≠ 0 then 1 else 0)
    (hc : ∀ i, s i = 0 → c i = 0)
    (Y : Matrix (Fin d) (Fin m) ℝ)
    (hY : ∀ i, Y.toEuclideanLin (v i) = c i • u i)
    (q : Polynomial ℝ) (i : Fin ι) :
    ((Polynomial.aeval (Y * Yᵀ) q) * Y).toEuclideanLin (v i) =
      nsStepPolyEval q (c i) • u i := by
  have hYT : Yᵀ.toEuclideanLin (u i) = c i • v i := by
    rcases eq_or_ne (s i) 0 with hsi | hsi
    · have hui : u i = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), hu i i]
        simp [hsi]
      rw [hui, map_zero, hc i hsi, zero_smul]
    · rw [← v.sum_repr' (Yᵀ.toEuclideanLin (u i))]
      refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)).trans ?_
      · have hadj : Yᵀ.toEuclideanLin (u i) = LinearMap.adjoint Y.toEuclideanLin (u i) := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        rw [hadj, LinearMap.adjoint_inner_right, hY j, inner_smul_left,
          RCLike.conj_to_real, hu j i, ite_eq_right (by tauto), mul_zero, zero_smul]
      · have hadj : Yᵀ.toEuclideanLin (u i) = LinearMap.adjoint Y.toEuclideanLin (u i) := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        rw [hadj, LinearMap.adjoint_inner_right, hY i, inner_smul_left,
          RCLike.conj_to_real, hu i i, ite_eq_left ⟨rfl, hsi⟩, mul_one]
  have hYYT : (Y * Yᵀ).toEuclideanLin (u i) = (c i ^ 2) • u i := by
    rw [toEuclideanLin_mul_apply, hYT, map_smul, hY i, smul_smul, sq]
  rw [toEuclideanLin_mul_apply, hY i, map_smul,
    toEuclideanLin_aeval_apply_of_apply_eq_smul (Y * Yᵀ) q hYYT, smul_smul, nsStepPolyEval_def]

private lemma toEuclideanLin_nsIterAux_rightSingularBasis {d m : ℕ}
    {B : Matrix (Fin d) (Fin m) ℝ} (hB : B ≠ 0) :
    ∀ (K : ℕ) (p : Fin K → Polynomial ℝ)
      (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))),
      (nsIterAux K p ((frobNorm B)⁻¹ • B)).toEuclideanLin (B.toEuclideanLin.rightSingularBasis i) =
        nsPolyPhi K p (B.toEuclideanLin.singularValues i / frobNorm B) •
          B.toEuclideanLin.leftSingularVector i
  | 0, _, i => by
      simp only [nsIterAux_zero, nsPolyPhi_zero, toEuclideanLin_smul_apply,
        B.toEuclideanLin.apply_rightSingularBasis, smul_smul, div_eq_inv_mul,
        RCLike.ofReal_real_eq_id, id_eq]
  | k + 1, p, i => by
      rw [nsIterAux_succ, nsPolyPhi_succ]
      refine toEuclideanLin_aeval_mul_self_transpose_mul
        B.toEuclideanLin.rightSingularBasis B.toEuclideanLin.leftSingularVector
        (fun j ↦ B.toEuclideanLin.singularValues j)
        (fun j ↦ nsPolyPhi k (fun r ↦ p r.castSucc)
          (B.toEuclideanLin.singularValues j / frobNorm B))
        (fun j l ↦ B.toEuclideanLin.inner_leftSingularVector j l)
        (fun j hj ↦ by rw [hj, zero_div, nsPolyPhi_zero_arg])
        (nsIterAux k (fun r ↦ p r.castSucc) ((frobNorm B)⁻¹ • B))
        (fun j ↦ toEuclideanLin_nsIterAux_rightSingularBasis hB k (fun r ↦ p r.castSucc) j)
        (p (Fin.last k)) i

private lemma toEuclideanLin_nsMap_rightSingularBasis {d m K : ℕ}
    {p : Fin K → Polynomial ℝ} {B : Matrix (Fin d) (Fin m) ℝ} (hB : B ≠ 0)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    (nsMap K p B).toEuclideanLin (B.toEuclideanLin.rightSingularBasis i) =
      nsPolyPhi K p (B.toEuclideanLin.singularValues i / frobNorm B) •
        B.toEuclideanLin.leftSingularVector i := by
  rw [nsMap_of_ne_zero K p hB]
  exact toEuclideanLin_nsIterAux_rightSingularBasis hB K p i

private lemma singularValue_div_frobNorm_mem_Icc {d m : ℕ}
    {B : Matrix (Fin d) (Fin m) ℝ} (hB : B ≠ 0)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    B.toEuclideanLin.singularValues i / frobNorm B ∈ Set.Icc (0 : ℝ) 1 := by
  have hB_pos : 0 < frobNorm B := frobNorm_pos_of_ne_zero hB
  refine ⟨div_nonneg (B.toEuclideanLin.singularValues_nonneg i) hB_pos.le,
    (div_le_one hB_pos).mpr ?_⟩
  have hsq : B.toEuclideanLin.singularValues i ^ 2 ≤ frobNorm B ^ 2 := by
    rw [frobNorm_eq_tauceti_frobenius,
      LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues B.toEuclideanLin]
    exact Finset.single_le_sum
      (f := fun j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ↦
        B.toEuclideanLin.singularValues j ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact (sq_le_sq₀ (B.toEuclideanLin.singularValues_nonneg i) hB_pos.le).mp hsq

private lemma frobInner_nsMap_eq_sum_singularValues {d m K : ℕ}
    {p : Fin K → Polynomial ℝ} {B : Matrix (Fin d) (Fin m) ℝ} (hB : B ≠ 0) :
    frobInner B (nsMap K p B) =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
        B.toEuclideanLin.singularValues i *
          nsPolyPhi K p (B.toEuclideanLin.singularValues i / frobNorm B) := by
  rw [frobInner_eq_sum_inner_orthonormalBasis B.toEuclideanLin.rightSingularBasis B (nsMap K p B)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B.toEuclideanLin.apply_rightSingularBasis i, toEuclideanLin_nsMap_rightSingularBasis hB i,
    inner_smul_left, inner_smul_right, B.toEuclideanLin.inner_leftSingularVector i i]
  rcases eq_or_ne (B.toEuclideanLin.singularValues i) 0 with hσ | hσ
  · simp [hσ]
  · simp [hσ]

private lemma finrank_range_toEuclideanLin_le_of_colVec_mem_span {d m n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin m) ℝ)
    (hB : ∀ r : Fin m, colVec B r ∈ Submodule.span ℝ (Set.range x)) :
    Module.finrank ℝ (LinearMap.range B.toEuclideanLin) ≤ n := by
  have hrange : LinearMap.range B.toEuclideanLin ≤ Submodule.span ℝ (Set.range x) := by
    rintro _ ⟨w, rfl⟩
    have hvec : B.toEuclideanLin w = ∑ r : Fin m, w r • colVec B r := by
      ext k
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvec]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hB r)
  calc
    Module.finrank ℝ (LinearMap.range B.toEuclideanLin)
      ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range x)) := Submodule.finrank_mono hrange
    _ = Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ x)) := by
        rw [Fintype.range_linearCombination]
    _ ≤ Module.finrank ℝ (Fin n → ℝ) := (Fintype.linearCombination ℝ x).finrank_range_le
    _ = n := by simp

/-- Lemma B.3 (`\label{lem:ns5}`): if `κ z ≤ Φ(z) ≤ M` on `[0, 1]` and every column of `B` lies
in `span {x_1, ..., x_n}`, then `⟨B, NS_K(B)⟩ ≥ κ ‖B‖_F`, `‖NS_K(B)‖_2 ≤ M`, and
`‖NS_K(B)‖_F ≤ M √n`. -/
theorem nsMap_bounds_of_colVec_mem_span {d m n K : ℕ} {p : Fin K → Polynomial ℝ} {κ M : ℝ}
    (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin m) ℝ)
    (hB : ∀ r : Fin m, colVec B r ∈ Submodule.span ℝ (Set.range x)) :
    κ * frobNorm B ≤ frobInner B (nsMap K p B) ∧
      opNorm (nsMap K p B) ≤ M ∧
      frobNorm (nsMap K p B) ≤ M * √(n : ℝ) := by
  rcases eq_or_ne B 0 with rfl | hB_ne
  · simp only [frobNorm_zero, mul_zero, nsMap_zero, frobInner_zero_left, opNorm_zero, le_rfl,
      true_and]
    exact ⟨hM, mul_nonneg hM (Real.sqrt_nonneg _)⟩
  let A := B.toEuclideanLin
  let v := A.rightSingularBasis
  let u := A.leftSingularVector
  let σ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) → ℝ := fun i ↦ A.singularValues i
  have hB_pos : 0 < frobNorm B := frobNorm_pos_of_ne_zero hB_ne
  have hσ_mem : ∀ i, σ i / frobNorm B ∈ Set.Icc (0 : ℝ) 1 :=
    singularValue_div_frobNorm_mem_Icc hB_ne
  refine ⟨?_, ?_, ?_⟩
  · rw [frobInner_nsMap_eq_sum_singularValues hB_ne]
    calc
      κ * frobNorm B = (κ / frobNorm B) * frobNorm B ^ 2 := by
        have hne : frobNorm B ≠ 0 := hB_pos.ne'
        field_simp
      _ = (κ / frobNorm B) * ∑ i, σ i ^ 2 := by
        rw [frobNorm_eq_tauceti_frobenius, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues A]
      _ = ∑ i, σ i * (κ * (σ i / frobNorm B)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ ≤ ∑ i, σ i * nsPolyPhi K p (σ i / frobNorm B) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hΦ _ (hσ_mem i)).1 (A.singularValues_nonneg i)
  · refine opNorm_le_of_forall_norm_mulVec hM fun w ↦ ?_
    have hw_exp : (nsMap K p B).toEuclideanLin w =
        ∑ i, (⟪v i, w⟫_ℝ * nsPolyPhi K p (σ i / frobNorm B)) • u i := by
      conv_lhs => rw [← v.sum_repr' w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, toEuclideanLin_nsMap_rightSingularBasis hB_ne i, smul_smul]
    have hnorm_sq : ‖(nsMap K p B).toEuclideanLin w‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
      rw [hw_exp, ← real_inner_self_eq_norm_sq]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hdiag :
          (∑ i, (⟪v i, w⟫_ℝ * nsPolyPhi K p (σ i / frobNorm B)) *
              ∑ j, (⟪v j, w⟫_ℝ * nsPolyPhi K p (σ j / frobNorm B)) * ⟪u j, u i⟫_ℝ) ≤
            ∑ i, (⟪v i, w⟫_ℝ * nsPolyPhi K p (σ i / frobNorm B)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)]
        · rw [A.inner_leftSingularVector i i]
          split_ifs
          · nlinarith
          · nlinarith [sq_nonneg (⟪v i, w⟫_ℝ * nsPolyPhi K p (σ i / frobNorm B))]
        · rw [A.inner_leftSingularVector j i, ite_eq_right (by tauto)]
          ring
      have hterm :
          (∑ i, (⟪v i, w⟫_ℝ * nsPolyPhi K p (σ i / frobNorm B)) ^ 2) ≤
            M ^ 2 * ∑ i, ⟪v i, w⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hphi0 : 0 ≤ nsPolyPhi K p (σ i / frobNorm B) :=
          (mul_nonneg hκ (hσ_mem i).1).trans (hΦ _ (hσ_mem i)).1
        have hphiM : nsPolyPhi K p (σ i / frobNorm B) ≤ M := (hΦ _ (hσ_mem i)).2
        have hphisq : nsPolyPhi K p (σ i / frobNorm B) ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ hphi0 hphiM 2
        calc
          (⟪v i, w⟫_ℝ * nsPolyPhi K p (σ i / frobNorm B)) ^ 2
            = ⟪v i, w⟫_ℝ ^ 2 * nsPolyPhi K p (σ i / frobNorm B) ^ 2 := by ring
          _ ≤ ⟪v i, w⟫_ℝ ^ 2 * M ^ 2 :=
              mul_le_mul_of_nonneg_left hphisq (sq_nonneg _)
          _ = M ^ 2 * ⟪v i, w⟫_ℝ ^ 2 := by ring
      have hparseval : ∑ i, ⟪v i, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using v.sum_sq_norm_inner_right w
      exact hdiag.trans (hterm.trans_eq (by rw [hparseval]; ring))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg w)) two_ne_zero).mp
      hnorm_sq
  · have hrank : Module.finrank ℝ (LinearMap.range A) ≤ n :=
      finrank_range_toEuclideanLin_le_of_colVec_mem_span x B hB
    have hsq : frobNorm (nsMap K p B) ^ 2 ≤ (M * √(n : ℝ)) ^ 2 := by
      rw [frobNorm_eq_tauceti_frobenius,
        TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v]
      have hterm :
          ∑ i, ‖(nsMap K p B).toEuclideanLin (v i)‖ ^ 2 ≤
            ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
              if (i : ℕ) < n then M ^ 2 else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [toEuclideanLin_nsMap_rightSingularBasis hB_ne i]
        split_ifs with hin
        · rw [norm_smul, Real.norm_eq_abs]
          have hphi0 : 0 ≤ nsPolyPhi K p (σ i / frobNorm B) :=
            (mul_nonneg hκ (hσ_mem i).1).trans (hΦ _ (hσ_mem i)).1
          have hphiM : nsPolyPhi K p (σ i / frobNorm B) ≤ M := (hΦ _ (hσ_mem i)).2
          have habs : |nsPolyPhi K p (σ i / frobNorm B)| ≤ M :=
            (abs_of_nonneg hphi0).le.trans hphiM
          have hu_le : ‖u i‖ ≤ 1 := A.norm_leftSingularVector_le_one i
          have hmul : |nsPolyPhi K p (σ i / frobNorm B)| * ‖u i‖ ≤ M * 1 :=
            mul_le_mul habs hu_le (norm_nonneg _) hM
          simpa using pow_le_pow_left₀ (by positivity) hmul 2
        · have hσ0 : A.singularValues i = 0 :=
            A.singularValues_eq_zero_iff_le_finrank_range.mpr (hrank.trans (not_lt.mp hin))
          rw [hσ0, zero_div, nsPolyPhi_zero_arg, zero_smul, norm_zero]
          norm_num
      have hcard :
          (Finset.univ.filter fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ↦
            (i : ℕ) < n).card ≤ n := by
        let s := Finset.univ.filter fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ↦
          (i : ℕ) < n
        let f : s → Fin n := fun i ↦ ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
        have hf : Function.Injective f := fun a b hab ↦
          Subtype.ext (Fin.ext (Fin.mk.inj hab))
        change s.card ≤ n
        rw [← Fintype.card_coe]
        exact (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_fin n)
      calc
        ∑ i, ‖(nsMap K p B).toEuclideanLin (v i)‖ ^ 2
          ≤ ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
              if (i : ℕ) < n then M ^ 2 else 0 := hterm
        _ = ((Finset.univ.filter fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) ↦
              (i : ℕ) < n).card : ℝ) * M ^ 2 := by
            simp [Finset.sum_ite]
        _ ≤ (n : ℝ) * M ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg M)
        _ = (M * √(n : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
    exact (pow_le_pow_iff_left₀ (frobNorm_nonneg _)
      (mul_nonneg hM (Real.sqrt_nonneg _)) two_ne_zero).mp hsq

end SingularValueAction

section TunedPolynomial

private def bernsteinQuintic (a b c0 c1 c2 c3 c4 c5 x : ℝ) : ℝ :=
  c0 * (b - x) ^ 5 + 5 * c1 * (x - a) * (b - x) ^ 4 +
    10 * c2 * (x - a) ^ 2 * (b - x) ^ 3 + 10 * c3 * (x - a) ^ 3 * (b - x) ^ 2 +
    5 * c4 * (x - a) ^ 4 * (b - x) + c5 * (x - a) ^ 5

private lemma nonneg_of_bernsteinQuintic {a b c0 c1 c2 c3 c4 c5 x P : ℝ}
    (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5)
    (hid : (b - a) ^ 5 * P = bernsteinQuintic a b c0 c1 c2 c3 c4 c5 x) :
    0 ≤ P := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 ≤ x - a := sub_nonneg.mpr hxa
  have h2 : 0 ≤ b - x := sub_nonneg.mpr hxb
  have hbern : 0 ≤ bernsteinQuintic a b c0 c1 c2 c3 c4 c5 x := by
    dsimp only [bernsteinQuintic]
    positivity
  rw [← hid] at hbern
  exact nonneg_of_mul_nonneg_right hbern (pow_pos hba 5)

private lemma tunedStep_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ nsStepPolyEval tunedPoly x := by
  rw [nsStepPolyEval_def, tunedPoly_eval]
  have hp : 0 ≤ 34445 / 10000 - (47750 / 10000) * x ^ 2 + (20315 / 10000) * (x ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2 - 4775 / 4063)]
  exact mul_nonneg hx hp

private lemma tunedStep_le_five_fourths {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 5 / 4) :
    nsStepPolyEval tunedPoly x ≤ 5 / 4 := by
  rw [nsStepPolyEval_def, tunedPoly_eval]
  suffices h : 0 ≤ 5 / 4 - x * (34445 / 10000 - (47750 / 10000) * x ^ 2 +
      (20315 / 10000) * (x ^ 2) ^ 2) by linarith
  rcases le_or_gt x (1 / 2) with h1 | h1
  · exact nonneg_of_bernsteinQuintic (a := 0) (b := 1 / 2)
      (c0 := 5 / 4) (c1 := 18111 / 20000) (c2 := 5611 / 10000)
      (c3 := 22107 / 80000) (c4 := 2219 / 20000) (c5 := 3913 / 64000)
      (by norm_num) hx0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by dsimp only [bernsteinQuintic]; ring)
  · rcases le_or_gt x (3 / 4) with h2 | h2
    · exact nonneg_of_bernsteinQuintic (a := 1 / 2) (b := 3 / 4)
        (c0 := 3913 / 64000) (c1 := 23191 / 640000) (c2 := 51489 / 1280000)
        (c3 := 185947 / 2560000) (c4 := 660597 / 5120000) (c5 := 407539 / 2048000)
        (by norm_num) h1.le h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by dsimp only [bernsteinQuintic]; ring)
    · exact nonneg_of_bernsteinQuintic (a := 3 / 4) (b := 5 / 4)
        (c0 := 407539 / 2048000) (c1 := 3470697 / 10240000) (c2 := 5460079 / 10240000)
        (c3 := 7154361 / 10240000) (c4 := 6726943 / 10240000) (c5 := 29041 / 409600)
        (by norm_num) h2.le hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by dsimp only [bernsteinQuintic]; ring)

private lemma tunedStep_ge_68_100 {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 5 / 4) :
    68 / 100 ≤ nsStepPolyEval tunedPoly x := by
  rw [nsStepPolyEval_def, tunedPoly_eval]
  suffices h : 0 ≤ x * (34445 / 10000 - (47750 / 10000) * x ^ 2 +
      (20315 / 10000) * (x ^ 2) ^ 2) - 68 / 100 by linarith
  rcases le_or_gt x (9 / 10) with h1 | h1
  · exact nonneg_of_bernsteinQuintic (a := 1 / 2) (b := 9 / 10)
      (c0 := 32567 / 64000) (c1 := 877931 / 1600000) (c2 := 164667 / 320000)
      (c3 := 3267487 / 8000000) (c4 := 10328343 / 40000000) (c5 := 27731087 / 200000000)
      (by norm_num) hx0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by dsimp only [bernsteinQuintic]; ring)
  · rcases le_or_gt x (21 / 20) with h2 | h2
    · exact nonneg_of_bernsteinQuintic (a := 9 / 10) (b := 21 / 20)
        (c0 := 27731087 / 200000000) (c1 := 37529203 / 400000000) (c2 := 42643307 / 800000000)
        (c3 := 33665383 / 1600000000) (c4 := 6082727 / 3200000000) (c5 := 11722363 / 6400000000)
        (by norm_num) h1.le h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by dsimp only [bernsteinQuintic]; ring)
    · exact nonneg_of_bernsteinQuintic (a := 21 / 20) (b := 5 / 4)
        (c0 := 11722363 / 6400000000) (c1 := 445263 / 256000000) (c2 := 1820191 / 51200000)
        (c3 := 6009003 / 51200000) (c4 := 13552039 / 51200000) (c5 := 204431 / 409600)
        (by norm_num) h2.le hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by dsimp only [bernsteinQuintic]; ring)

private lemma tunedStep_ge_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ nsStepPolyEval tunedPoly x := by
  rw [nsStepPolyEval_def, tunedPoly_eval]
  have hp : 2 ≤ 34445 / 10000 - (47750 / 10000) * x ^ 2 + (20315 / 10000) * (x ^ 2) ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  nlinarith

private lemma tunedStep_mono_on_half {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1 / 2) :
    nsStepPolyEval tunedPoly x ≤ nsStepPolyEval tunedPoly y := by
  rw [nsStepPolyEval_def, nsStepPolyEval_def, tunedPoly_eval, tunedPoly_eval]
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hx1 : x ≤ 1 / 2 := hxy.trans hy1
  let u := y ^ 2 + x * y + x ^ 2
  let s4 := y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u ≤ 3 / 4 := by dsimp only [u]; nlinarith
  have hs4 : u ^ 2 ≤ 3 * s4 := by
    have hdiff : 3 * s4 - u ^ 2 = 2 * y ^ 4 + y ^ 3 * x + y * x ^ 3 + 2 * x ^ 4 := by
      dsimp only [u, s4]; ring
    have hpos : 0 ≤ 2 * y ^ 4 + y ^ 3 * x + y * x ^ 3 + 2 * x ^ 4 := by positivity
    linarith
  have hderiv : 0 ≤ 34445 / 10000 - (47750 / 10000) * u + (20315 / 10000) * s4 := by
    nlinarith
  have hfac :
      y * (34445 / 10000 - (47750 / 10000) * y ^ 2 + (20315 / 10000) * (y ^ 2) ^ 2) -
        x * (34445 / 10000 - (47750 / 10000) * x ^ 2 + (20315 / 10000) * (x ^ 2) ^ 2) =
        (y - x) * (34445 / 10000 - (47750 / 10000) * u + (20315 / 10000) * s4) := by
    dsimp only [u, s4]; ring
  have hprod : 0 ≤ (y - x) * (34445 / 10000 - (47750 / 10000) * u + (20315 / 10000) * s4) :=
    mul_nonneg (sub_nonneg.mpr hxy) hderiv
  linarith

private lemma tunedPoly_nsPolyPhi_succ (k : ℕ) (z : ℝ) :
    nsPolyPhi (k + 1) (fun _ ↦ tunedPoly) z =
      nsStepPolyEval tunedPoly (nsPolyPhi k (fun _ ↦ tunedPoly) z) :=
  rfl

private lemma tunedPoly_nsPolyPhi_add (a b : ℕ) (z : ℝ) :
    nsPolyPhi (a + b) (fun _ ↦ tunedPoly) z =
      nsPolyPhi b (fun _ ↦ tunedPoly) (nsPolyPhi a (fun _ ↦ tunedPoly) z) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, tunedPoly_nsPolyPhi_succ, tunedPoly_nsPolyPhi_succ, ih]

private lemma tunedPoly_nsPolyPhi_mem_Icc_five_fourths (k : ℕ) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 5 / 4) :
    0 ≤ nsPolyPhi k (fun _ ↦ tunedPoly) z ∧ nsPolyPhi k (fun _ ↦ tunedPoly) z ≤ 5 / 4 := by
  induction k with
  | zero => exact ⟨hz0, hz1⟩
  | succ k ih =>
      rw [tunedPoly_nsPolyPhi_succ]
      exact ⟨tunedStep_nonneg ih.1, tunedStep_le_five_fourths ih.1 ih.2⟩

private lemma tunedPoly_nsPolyPhi_mem_Icc_68_100 (m : ℕ) {w : ℝ}
    (hw0 : 1 / 2 ≤ w) (hw1 : w ≤ 5 / 4) :
    68 / 100 ≤ nsPolyPhi (m + 1) (fun _ ↦ tunedPoly) w ∧
      nsPolyPhi (m + 1) (fun _ ↦ tunedPoly) w ≤ 5 / 4 := by
  induction m with
  | zero =>
      rw [tunedPoly_nsPolyPhi_succ, nsPolyPhi_zero]
      exact ⟨tunedStep_ge_68_100 hw0 hw1,
        tunedStep_le_five_fourths ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hw0) hw1⟩
  | succ m ih =>
      rw [tunedPoly_nsPolyPhi_succ]
      have hhalf : 1 / 2 ≤ nsPolyPhi (m + 1) (fun _ ↦ tunedPoly) w :=
        (by norm_num : (1 / 2 : ℝ) ≤ 68 / 100).trans ih.1
      exact ⟨tunedStep_ge_68_100 hhalf ih.2,
        tunedStep_le_five_fourths ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hhalf) ih.2⟩

private lemma tunedPoly_nsPolyPhi_ge_of_exists_ge_half {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 5 / 4)
    (hex : ∃ k ≤ 4, 1 / 2 ≤ nsPolyPhi k (fun _ ↦ tunedPoly) z) :
    68 / 100 ≤ nsPolyPhi 5 (fun _ ↦ tunedPoly) z := by
  obtain ⟨k, hk4, hkhalf⟩ := hex
  have hk_le : nsPolyPhi k (fun _ ↦ tunedPoly) z ≤ 5 / 4 :=
    (tunedPoly_nsPolyPhi_mem_Icc_five_fourths k hz0 hz1).2
  have h5 : 5 = k + ((4 - k) + 1) := by omega
  rw [h5, tunedPoly_nsPolyPhi_add]
  exact (tunedPoly_nsPolyPhi_mem_Icc_68_100 (4 - k) hkhalf hk_le).1

/-- Proposition 1 (`\label{prop:jordan_constants}`), part 1: Muon's tuned five-step quintic
schedule satisfies `(2/3) z ≤ Φ(z) ≤ 5/4` for all `z ∈ [0, 1]`. -/
theorem tunedPoly_nsPolyPhi_le_and_ge :
    ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (2 / 3 : ℝ) * z ≤ nsPolyPhi 5 (fun _ ↦ tunedPoly) z ∧
        nsPolyPhi 5 (fun _ ↦ tunedPoly) z ≤ 5 / 4 := by
  intro z hz
  have hz54 : z ≤ 5 / 4 := hz.2.trans (by norm_num)
  refine ⟨?_, (tunedPoly_nsPolyPhi_mem_Icc_five_fourths 5 hz.1 hz54).2⟩
  by_cases hex : ∃ k ≤ 4, 1 / 2 ≤ nsPolyPhi k (fun _ ↦ tunedPoly) z
  · have h68 := tunedPoly_nsPolyPhi_ge_of_exists_ge_half hz.1 hz54 hex
    nlinarith [hz.2]
  · push Not at hex
    have hstep (k : ℕ) (hk : k ≤ 4) :
        2 * nsPolyPhi k (fun _ ↦ tunedPoly) z ≤ nsPolyPhi (k + 1) (fun _ ↦ tunedPoly) z := by
      rw [tunedPoly_nsPolyPhi_succ]
      exact tunedStep_ge_two_mul (tunedPoly_nsPolyPhi_mem_Icc_five_fourths k hz.1 hz54).1
        (hex k hk).le
    have h0 := hstep 0 (by omega)
    have h1 := hstep 1 (by omega)
    have h2 := hstep 2 (by omega)
    have h3 := hstep 3 (by omega)
    have h4 := hstep 4 (by omega)
    rw [nsPolyPhi_zero] at h0
    nlinarith [hz.1]

/-- Proposition 1 (`\label{prop:jordan_constants}`), part 2: Muon's tuned five-step quintic
schedule satisfies `Φ(z) ≥ 0.68` for all `z ∈ [1/400, 1]`. -/
theorem tunedPoly_nsPolyPhi_ge_of_mem_Icc :
    ∀ z ∈ Set.Icc (1 / 400 : ℝ) 1,
      (68 / 100 : ℝ) ≤ nsPolyPhi 5 (fun _ ↦ tunedPoly) z := by
  intro z hz
  have hz0 : 0 ≤ z := (by norm_num : (0 : ℝ) ≤ 1 / 400).trans hz.1
  have hz54 : z ≤ 5 / 4 := hz.2.trans (by norm_num)
  by_cases hex : ∃ k ≤ 4, 1 / 2 ≤ nsPolyPhi k (fun _ ↦ tunedPoly) z
  · exact tunedPoly_nsPolyPhi_ge_of_exists_ge_half hz0 hz54 hex
  · push Not at hex
    have hs0 : 1 / 125 ≤ nsStepPolyEval tunedPoly (1 / 400) := by
      rw [nsStepPolyEval_def, tunedPoly_eval]; norm_num
    have hs1 : 27 / 1000 ≤ nsStepPolyEval tunedPoly (1 / 125) := by
      rw [nsStepPolyEval_def, tunedPoly_eval]; norm_num
    have hs2 : 9 / 100 ≤ nsStepPolyEval tunedPoly (27 / 1000) := by
      rw [nsStepPolyEval_def, tunedPoly_eval]; norm_num
    have hs3 : 3 / 10 ≤ nsStepPolyEval tunedPoly (9 / 100) := by
      rw [nsStepPolyEval_def, tunedPoly_eval]; norm_num
    have hs4 : 68 / 100 ≤ nsStepPolyEval tunedPoly (3 / 10) := by
      rw [nsStepPolyEval_def, tunedPoly_eval]; norm_num
    have hx1 : 1 / 125 ≤ nsPolyPhi 1 (fun _ ↦ tunedPoly) z := by
      rw [tunedPoly_nsPolyPhi_succ, nsPolyPhi_zero]
      exact hs0.trans (tunedStep_mono_on_half (by norm_num) hz.1 (hex 0 (by omega)).le)
    have hx2 : 27 / 1000 ≤ nsPolyPhi 2 (fun _ ↦ tunedPoly) z := by
      rw [tunedPoly_nsPolyPhi_succ]
      exact hs1.trans (tunedStep_mono_on_half (by norm_num) hx1 (hex 1 (by omega)).le)
    have hx3 : 9 / 100 ≤ nsPolyPhi 3 (fun _ ↦ tunedPoly) z := by
      rw [tunedPoly_nsPolyPhi_succ]
      exact hs2.trans (tunedStep_mono_on_half (by norm_num) hx2 (hex 2 (by omega)).le)
    have hx4 : 3 / 10 ≤ nsPolyPhi 4 (fun _ ↦ tunedPoly) z := by
      rw [tunedPoly_nsPolyPhi_succ]
      exact hs3.trans (tunedStep_mono_on_half (by norm_num) hx3 (hex 3 (by omega)).le)
    rw [tunedPoly_nsPolyPhi_succ]
    exact hs4.trans (tunedStep_mono_on_half (by norm_num) hx4 (hex 4 (by omega)).le)

/-- Proposition 1 (`\label{prop:jordan_constants}`): combined bounds for Muon's tuned five-step
quintic schedule on `[0, 1]` and `[1/400, 1]`. -/
theorem tunedPoly_nsPolyPhi_bounds :
    (∀ z ∈ Set.Icc (0 : ℝ) 1,
      (2 / 3 : ℝ) * z ≤ nsPolyPhi 5 (fun _ ↦ tunedPoly) z ∧
        nsPolyPhi 5 (fun _ ↦ tunedPoly) z ≤ 5 / 4) ∧
      (∀ z ∈ Set.Icc (1 / 400 : ℝ) 1,
        (68 / 100 : ℝ) ≤ nsPolyPhi 5 (fun _ ↦ tunedPoly) z) :=
  ⟨tunedPoly_nsPolyPhi_le_and_ge, tunedPoly_nsPolyPhi_ge_of_mem_Icc⟩

end TunedPolynomial

section ClassicalPolynomial

private lemma classicalCoeff_succ_le (s : ℕ) :
    classicalCoeff (s + 1) ≤ classicalCoeff s := by
  rw [classicalCoeff_succ]
  have hfrac : (2 * (s : ℝ) + 1) / (2 * ((s : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  exact mul_le_of_le_one_left (classicalCoeff_pos s).le hfrac

private lemma sum_classicalCoeff_mul :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), classicalCoeff i * classicalCoeff (k - i) = 1
  | 0 => by simp
  | k + 1 => by
      have ih := sum_classicalCoeff_mul k
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsplit :
          ((k : ℝ) + 1) *
              (∑ i ∈ Finset.range (k + 2), classicalCoeff i * classicalCoeff (k + 1 - i)) =
            (∑ i ∈ Finset.range (k + 2), (i : ℝ) * classicalCoeff i * classicalCoeff (k + 1 - i)) +
              (∑ i ∈ Finset.range (k + 2),
                classicalCoeff i * (((k + 1 - i : ℕ) : ℝ) * classicalCoeff (k + 1 - i))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hcast : ((i : ℝ) + ((k + 1 - i : ℕ) : ℝ)) = (k : ℝ) + 1 := by
          exact_mod_cast Nat.add_sub_of_le hik
        calc
          ((k : ℝ) + 1) * (classicalCoeff i * classicalCoeff (k + 1 - i))
            = ((i : ℝ) + ((k + 1 - i : ℕ) : ℝ)) *
                (classicalCoeff i * classicalCoeff (k + 1 - i)) := by rw [hcast]
          _ = (i : ℝ) * classicalCoeff i * classicalCoeff (k + 1 - i) +
                classicalCoeff i * (((k + 1 - i : ℕ) : ℝ) * classicalCoeff (k + 1 - i)) := by ring
      have hfirst :
          (∑ i ∈ Finset.range (k + 2), (i : ℝ) * classicalCoeff i * classicalCoeff (k + 1 - i)) =
            ∑ j ∈ Finset.range (k + 1),
              ((2 * (j : ℝ) + 1) / 2) * (classicalCoeff j * classicalCoeff (k - j)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.reduceSubDiff]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [classicalCoeff_succ j]
        push_cast
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      have hsecond :
          (∑ i ∈ Finset.range (k + 2),
              classicalCoeff i * (((k + 1 - i : ℕ) : ℝ) * classicalCoeff (k + 1 - i))) =
            ∑ j ∈ Finset.range (k + 1),
              ((2 * ((k - j : ℕ) : ℝ) + 1) / 2) * (classicalCoeff j * classicalCoeff (k - j)) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, classicalCoeff_succ (k - j)]
        push_cast
        have hkj1 : ((k - j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      have hsum_eq :
          (∑ i ∈ Finset.range (k + 2), (i : ℝ) * classicalCoeff i * classicalCoeff (k + 1 - i)) +
              (∑ i ∈ Finset.range (k + 2),
                classicalCoeff i * (((k + 1 - i : ℕ) : ℝ) * classicalCoeff (k + 1 - i))) =
            ((k : ℝ) + 1) *
              ∑ j ∈ Finset.range (k + 1), classicalCoeff j * classicalCoeff (k - j) := by
        rw [hfirst, hsecond, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcast : ((j : ℝ) + ((k - j : ℕ) : ℝ)) = (k : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hjk
        have hcoeff :
            ((2 * (j : ℝ) + 1) / 2) + ((2 * ((k - j : ℕ) : ℝ) + 1) / 2) = (k : ℝ) + 1 := by
          linarith
        calc
          ((2 * (j : ℝ) + 1) / 2) * (classicalCoeff j * classicalCoeff (k - j)) +
              ((2 * ((k - j : ℕ) : ℝ) + 1) / 2) * (classicalCoeff j * classicalCoeff (k - j))
            = (((2 * (j : ℝ) + 1) / 2) + ((2 * ((k - j : ℕ) : ℝ) + 1) / 2)) *
                (classicalCoeff j * classicalCoeff (k - j)) := by ring
          _ = ((k : ℝ) + 1) * (classicalCoeff j * classicalCoeff (k - j)) := by rw [hcoeff]
      have hcomb :
          ((k : ℝ) + 1) *
              (∑ i ∈ Finset.range (k + 2), classicalCoeff i * classicalCoeff (k + 1 - i)) =
            ((k : ℝ) + 1) * 1 := by
        rw [hsplit, hsum_eq, ih]
      exact mul_left_cancel₀ hk1.ne' hcomb

private def classicalTruncPoly (d : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (d + 1), Polynomial.C (classicalCoeff s) * Polynomial.X ^ s

private lemma classicalTruncPoly_eval (d : ℕ) (u : ℝ) :
    (classicalTruncPoly d).eval u = ∑ s ∈ Finset.range (d + 1), classicalCoeff s * u ^ s := by
  rw [classicalTruncPoly]
  refine Finset.induction_on (Finset.range (d + 1)) (by simp) fun a s ha ih ↦ ?_
  simp [Finset.sum_insert ha, ih]

private lemma classicalTruncPoly_coeff (d k : ℕ) :
    (classicalTruncPoly d).coeff k = if k ≤ d then classicalCoeff k else 0 := by
  rw [classicalTruncPoly]
  induction d with
  | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        Polynomial.coeff_C, Nat.le_zero]
      by_cases hk : k = 0 <;> simp [hk]
  | succ d ih =>
      rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hk1 : k = d + 1
      · subst hk1
        simp
      · have hiff : k ≤ d + 1 ↔ k ≤ d := by omega
        simp [hk1, hiff]

private lemma classicalTruncPoly_natDegree_le (d : ℕ) :
    (classicalTruncPoly d).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [classicalTruncPoly_coeff, ite_eq_right (not_le.mpr hk)]

private lemma classicalTruncPoly_sq_coeff_nonneg (d k : ℕ) :
    0 ≤ (classicalTruncPoly d * classicalTruncPoly d).coeff k := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (classicalTruncPoly d).coeff i * (classicalTruncPoly d).coeff j)]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [classicalTruncPoly_coeff, classicalTruncPoly_coeff]
  split_ifs
  · exact mul_nonneg (classicalCoeff_pos _).le (classicalCoeff_pos _).le
  · simp
  · simp
  · simp

private lemma classicalTruncPoly_sq_coeff_eq_one {d k : ℕ} (hk : k ≤ d) :
    (classicalTruncPoly d * classicalTruncPoly d).coeff k = 1 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (classicalTruncPoly d).coeff i * (classicalTruncPoly d).coeff j),
    ← sum_classicalCoeff_mul k]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [classicalTruncPoly_coeff, classicalTruncPoly_coeff,
    ite_eq_left (hik.trans hk), ite_eq_left ((Nat.sub_le k i).trans hk)]

private lemma classicalTruncPoly_sq_coeff_antitone {d k : ℕ} (hk : d ≤ k) :
    (classicalTruncPoly d * classicalTruncPoly d).coeff (k + 1) ≤
      (classicalTruncPoly d * classicalTruncPoly d).coeff k := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (classicalTruncPoly d).coeff i * (classicalTruncPoly d).coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (classicalTruncPoly d).coeff i * (classicalTruncPoly d).coeff j),
    Finset.sum_range_succ']
  have hzero :
      (classicalTruncPoly d).coeff 0 * (classicalTruncPoly d).coeff (k + 1 - 0) = 0 := by
    rw [Nat.sub_zero, classicalTruncPoly_coeff (k := k + 1), ite_eq_right (by omega), mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - (j + 1) = k - j := by omega
  rw [hsub]
  simp only [classicalTruncPoly_coeff]
  have h2_nonneg : 0 ≤ if k - j ≤ d then classicalCoeff (k - j) else 0 := by
    split_ifs
    · exact (classicalCoeff_pos _).le
    · exact le_rfl
  refine mul_le_mul_of_nonneg_right ?_ h2_nonneg
  split_ifs with h1 h2
  · exact classicalCoeff_succ_le j
  · omega
  · exact (classicalCoeff_pos j).le
  · exact le_rfl

private lemma geom_sum_mul_one_sub (u : ℝ) :
    ∀ d : ℕ, (1 - u) * ∑ k ∈ Finset.range (d + 1), u ^ k = 1 - u ^ (d + 1)
  | 0 => by simp
  | d + 1 => by
      rw [Finset.sum_range_succ, mul_add, geom_sum_mul_one_sub u d]
      ring

private lemma one_sub_mul_sum_antitone_le {a : ℕ → ℝ} {u : ℝ} (hu0 : 0 ≤ u)
    (ha_nonneg : ∀ m, 0 ≤ a m) (ha_anti : ∀ m, a (m + 1) ≤ a m) :
    ∀ d : ℕ, (1 - u) * ∑ m ∈ Finset.range d, a m * u ^ (d + 1 + m) ≤ a 0 * u ^ (d + 1)
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_one]
      exact mul_nonneg (ha_nonneg 0) hu0
  | d + 1 => by
      have hre :
          (1 - u) * ∑ m ∈ Finset.range (d + 1), a m * u ^ (d + 1 + 1 + m) =
            a 0 * u ^ (d + 1 + 1) +
              (∑ m ∈ Finset.range d, (a (m + 1) - a m) * u ^ (d + 1 + 1 + (m + 1))) -
              a d * u ^ (d + 1 + 1 + (d + 1)) := by
        have hsplit1 :
            ∑ m ∈ Finset.range (d + 1), a m * u ^ (d + 1 + 1 + m) =
              a 0 * u ^ (d + 1 + 1) +
                ∑ m ∈ Finset.range d, a (m + 1) * u ^ (d + 1 + 1 + (m + 1)) := by
          rw [Finset.sum_range_succ']
          simp [add_comm]
        have hsplit2 :
            u * ∑ m ∈ Finset.range (d + 1), a m * u ^ (d + 1 + 1 + m) =
              (∑ m ∈ Finset.range d, a m * u ^ (d + 1 + 1 + (m + 1))) +
                a d * u ^ (d + 1 + 1 + (d + 1)) := by
          rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hexp : d + 1 + 1 + (m + 1) = (d + 1 + 1 + m) + 1 := by omega
            rw [hexp, pow_succ]
            ring
          · have hexp : d + 1 + 1 + (d + 1) = (d + 1 + 1 + d) + 1 := by omega
            rw [hexp, pow_succ]
            ring
        have hsub :
            (∑ m ∈ Finset.range d, a (m + 1) * u ^ (d + 1 + 1 + (m + 1))) -
              (∑ m ∈ Finset.range d, a m * u ^ (d + 1 + 1 + (m + 1))) =
              ∑ m ∈ Finset.range d, (a (m + 1) - a m) * u ^ (d + 1 + 1 + (m + 1)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        have hlin :
            (1 - u) * ∑ m ∈ Finset.range (d + 1), a m * u ^ (d + 1 + 1 + m) =
              (∑ m ∈ Finset.range (d + 1), a m * u ^ (d + 1 + 1 + m)) -
                u * ∑ m ∈ Finset.range (d + 1), a m * u ^ (d + 1 + 1 + m) := by ring
        linarith
      have hmid :
          ∑ m ∈ Finset.range d, (a (m + 1) - a m) * u ^ (d + 1 + 1 + (m + 1)) ≤ 0 :=
        Finset.sum_nonpos fun m _ ↦
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha_anti m)) (pow_nonneg hu0 _)
      have htail : 0 ≤ a d * u ^ (d + 1 + 1 + (d + 1)) :=
        mul_nonneg (ha_nonneg d) (pow_nonneg hu0 _)
      linarith

private lemma classicalTruncPoly_sq_bounds (d : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u ^ (d + 1) ≤ (1 - u) * (classicalTruncPoly d).eval u ^ 2 ∧
      (1 - u) * (classicalTruncPoly d).eval u ^ 2 ≤ 1 := by
  let Q := classicalTruncPoly d * classicalTruncPoly d
  have hdeg : Q.natDegree < (d + 1) + d := by
    have h1 : Q.natDegree ≤ (classicalTruncPoly d).natDegree + (classicalTruncPoly d).natDegree :=
      Polynomial.natDegree_mul_le
    have h2 := classicalTruncPoly_natDegree_le d
    omega
  have heval : (classicalTruncPoly d).eval u ^ 2 =
      (∑ k ∈ Finset.range (d + 1), u ^ k) +
        ∑ m ∈ Finset.range d, Q.coeff (d + 1 + m) * u ^ (d + 1 + m) := by
    rw [sq, ← Polynomial.eval_mul, Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [classicalTruncPoly_sq_coeff_eq_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), one_mul]
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hrem_nonneg :
      0 ≤ (1 - u) * ∑ m ∈ Finset.range d, Q.coeff (d + 1 + m) * u ^ (d + 1 + m) :=
    mul_nonneg h1u (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (classicalTruncPoly_sq_coeff_nonneg d _) (pow_nonneg hu0 _))
  have hrem_le :
      (1 - u) * ∑ m ∈ Finset.range d, Q.coeff (d + 1 + m) * u ^ (d + 1 + m) ≤ u ^ (d + 1) := by
    have hle := one_sub_mul_sum_antitone_le (a := fun m ↦ Q.coeff (d + 1 + m)) hu0
      (fun m ↦ classicalTruncPoly_sq_coeff_nonneg d (d + 1 + m))
      (fun m ↦ by
        have hidx : d + 1 + (m + 1) = (d + 1 + m) + 1 := by omega
        rw [hidx]
        exact classicalTruncPoly_sq_coeff_antitone (by omega)) d
    have ha0 : Q.coeff (d + 1 + 0) ≤ 1 := by
      rw [Nat.add_zero, ← classicalTruncPoly_sq_coeff_eq_one (d := d) (k := d) le_rfl]
      exact classicalTruncPoly_sq_coeff_antitone le_rfl
    exact hle.trans ((mul_le_mul_of_nonneg_right ha0 (pow_nonneg hu0 (d + 1))).trans_eq (one_mul _))
  rw [heval, mul_add, geom_sum_mul_one_sub u d]
  exact ⟨by linarith, by linarith⟩

private lemma classicalStep_bounds {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ≤ nsStepPolyEval (classicalPoly d) x ∧
      nsStepPolyEval (classicalPoly d) x ≤ 1 ∧
      1 - nsStepPolyEval (classicalPoly d) x ^ 2 ≤ (1 - x ^ 2) ^ (d + 1) := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hxsq0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hxsq1 : x ^ 2 ≤ 1 := by nlinarith
  have hu0 : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr hxsq1
  have hu1 : 1 - x ^ 2 ≤ 1 := by linarith
  have heval : (classicalPoly d).eval (x ^ 2) = (classicalTruncPoly d).eval (1 - x ^ 2) := by
    rw [classicalPoly_eval, classicalTruncPoly_eval]
  have hge1 : 1 ≤ (classicalPoly d).eval (x ^ 2) := by
    rw [heval, classicalTruncPoly_eval]
    have hsub : Finset.range 2 ⊆ Finset.range (d + 1) := Finset.range_mono (by omega)
    have hsum :
        ∑ s ∈ Finset.range 2, classicalCoeff s * (1 - x ^ 2) ^ s ≤
          ∑ s ∈ Finset.range (d + 1), classicalCoeff s * (1 - x ^ 2) ^ s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦
        mul_nonneg (classicalCoeff_pos s).le (pow_nonneg hu0 s)
    have h2 : ∑ s ∈ Finset.range 2, classicalCoeff s * (1 - x ^ 2) ^ s =
        1 + (1 / 2 : ℝ) * (1 - x ^ 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hc1 : classicalCoeff 1 = 1 / 2 := by
        rw [classicalCoeff_succ 0, classicalCoeff_zero]
        norm_num
      simp [hc1]
    linarith
  have hsq := classicalTruncPoly_sq_bounds d hu0 hu1
  have h1u : 1 - (1 - x ^ 2) = x ^ 2 := by ring
  rw [h1u, ← heval] at hsq
  have hstep_sq :
      nsStepPolyEval (classicalPoly d) x ^ 2 = x ^ 2 * (classicalPoly d).eval (x ^ 2) ^ 2 := by
    rw [nsStepPolyEval_def]
    ring
  have hstep_nonneg : 0 ≤ nsStepPolyEval (classicalPoly d) x := by
    rw [nsStepPolyEval_def]
    exact mul_nonneg hx0 ((zero_le_one (α := ℝ)).trans hge1)
  refine ⟨?_, ?_, ?_⟩
  · rw [nsStepPolyEval_def]
    exact le_mul_of_one_le_right hx0 hge1
  · exact (sq_le_one_iff₀ hstep_nonneg).mp (hstep_sq.trans_le hsq.2)
  · rw [hstep_sq]
    linarith [hsq.1]

/-- Proposition 2 (`\label{prop:classical_ns}`), part 1: for classical Newton--Schulz
polynomials of degrees `d_0, ..., d_{K-1} ≥ 1` and `x ∈ [0, 1]`, the composition `Φ` satisfies
`x ≤ Φ(x) ≤ 1` and `1 - Φ(x)² ≤ (1 - x²)^{∏_k (d_k + 1)}`. -/
theorem classicalPoly_nsPolyPhi_bounds :
    ∀ {K : ℕ} {d : Fin K → ℕ}, (∀ k : Fin K, 1 ≤ d k) →
      ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
        x ≤ nsPolyPhi K (fun k ↦ classicalPoly (d k)) x ∧
          nsPolyPhi K (fun k ↦ classicalPoly (d k)) x ≤ 1 ∧
          1 - nsPolyPhi K (fun k ↦ classicalPoly (d k)) x ^ 2 ≤
            (1 - x ^ 2) ^ (∏ k : Fin K, (d k + 1))
  | 0, _, _, x, hx => by simp [hx.2]
  | k + 1, d, hd, x, hx => by
      have ih := classicalPoly_nsPolyPhi_bounds (fun i : Fin k ↦ hd i.castSucc) hx
      set y := nsPolyPhi k (fun i ↦ classicalPoly (d i.castSucc)) x
      have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans ih.1, ih.2.1⟩
      have hstep := classicalStep_bounds (hd (Fin.last k)) hy_mem
      have h1y_nonneg : 0 ≤ 1 - y ^ 2 := sub_nonneg.mpr (by nlinarith [hy_mem.1, hy_mem.2])
      rw [nsPolyPhi_succ, Fin.prod_univ_castSucc, pow_mul]
      refine ⟨ih.1.trans hstep.1, hstep.2.1, hstep.2.2.trans ?_⟩
      exact pow_le_pow_left₀ h1y_nonneg ih.2.2 (d (Fin.last k) + 1)

/-- Proposition 2 (`\label{prop:classical_ns}`), part 2: five steps of the degree-1 classical
polynomial satisfy `Φ(x) ≥ 0.68` on `[1/7, 1]`, and five steps of the degree-2 classical
polynomial satisfy `Φ(x) ≥ 0.68` on `[1/19, 1]`. -/
theorem classicalPoly_nsPolyPhi_mem_Icc :
    (∀ x ∈ Set.Icc (1 / 7 : ℝ) 1,
      (68 / 100 : ℝ) ≤ nsPolyPhi 5 (fun _ ↦ classicalPoly 1) x) ∧
    (∀ x ∈ Set.Icc (1 / 19 : ℝ) 1,
      (68 / 100 : ℝ) ≤ nsPolyPhi 5 (fun _ ↦ classicalPoly 2) x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 7).trans hx.1, hx.2⟩
    have hb := classicalPoly_nsPolyPhi_bounds (K := 5) (d := fun _ ↦ 1) (fun _ ↦ le_rfl) hx01
    set y := nsPolyPhi 5 (fun _ ↦ classicalPoly 1) x
    have hy0 : 0 ≤ y := hx01.1.trans hb.1
    have hprod : (∏ _k : Fin 5, (1 + 1)) = 32 := by decide
    have h1x_nonneg : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr (by nlinarith [hx01.1, hx01.2])
    have h1x_le : 1 - x ^ 2 ≤ 48 / 49 := by nlinarith [hx.1]
    have hpow : (1 - x ^ 2) ^ 32 ≤ 336 / 625 :=
      (pow_le_pow_left₀ h1x_nonneg h1x_le 32).trans (by norm_num)
    have h1y : 1 - y ^ 2 ≤ 336 / 625 := by
      have h := hb.2.2
      rw [hprod] at h
      exact h.trans hpow
    nlinarith
  · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 19).trans hx.1, hx.2⟩
    have hb := classicalPoly_nsPolyPhi_bounds (K := 5) (d := fun _ ↦ 2) (fun _ ↦ by omega) hx01
    set y := nsPolyPhi 5 (fun _ ↦ classicalPoly 2) x
    have hy0 : 0 ≤ y := hx01.1.trans hb.1
    have hprod : (∏ _k : Fin 5, (2 + 1)) = 243 := by decide
    have h1x_nonneg : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr (by nlinarith [hx01.1, hx01.2])
    have h1x_le : 1 - x ^ 2 ≤ 360 / 361 := by nlinarith [hx.1]
    have h27 : (360 / 361 : ℝ) ^ 27 ≤ 93 / 100 := by norm_num
    have h243 : (360 / 361 : ℝ) ^ 243 ≤ 336 / 625 := by
      have heq : (360 / 361 : ℝ) ^ 243 = ((360 / 361 : ℝ) ^ 27) ^ 9 := by ring
      rw [heq]
      exact (pow_le_pow_left₀ (by positivity) h27 9).trans (by norm_num)
    have hpow : (1 - x ^ 2) ^ 243 ≤ 336 / 625 :=
      (pow_le_pow_left₀ h1x_nonneg h1x_le 243).trans h243
    have h1y : 1 - y ^ 2 ≤ 336 / 625 := by
      have h := hb.2.2
      rw [hprod] at h
      exact h.trans hpow
    nlinarith

end ClassicalPolynomial

section PolarOptimality

private lemma opNorm_pos_of_ne_zero {d m : ℕ} {O : Matrix (Fin d) (Fin m) ℝ} (hO : O ≠ 0) :
    0 < opNorm O := by
  refine lt_of_le_of_ne (opNorm_nonneg O) fun h0 ↦ hO (colVec_inj fun r ↦ ?_)
  have hvec : O.toEuclideanLin (EuclideanSpace.single r 1) = colVec O r := by
    ext k
    simp [Matrix.toLpLin_apply, Matrix.mulVec_single]
  have hle := norm_toEuclideanLin_le_opNorm O (EuclideanSpace.single r 1)
  rw [hvec, ← h0, zero_mul] at hle
  exact norm_le_zero_iff.mp hle

private lemma nucNorm_eq_sum_singularValues {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) :
    nucNorm B =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
        B.toEuclideanLin.singularValues i := by
  rw [nucNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
    B.toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl]

/-- Proposition 3 (`\label{prop:polar_optimal}`), inequality: `⟨B, O⟩ ≤ ‖B‖_* ‖O‖_2` for all
matrices `B, O` of matching dimensions. -/
theorem frobInner_le_nucNorm_mul_opNorm {d m : ℕ} (B O : Matrix (Fin d) (Fin m) ℝ) :
    frobInner B O ≤ nucNorm B * opNorm O := by
  let A := B.toEuclideanLin
  let v := A.rightSingularBasis
  let u := A.leftSingularVector
  let σ := A.singularValues
  rw [frobInner_eq_sum_inner_orthonormalBasis v B O, nucNorm_eq_sum_singularValues B,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [A.apply_rightSingularBasis i, inner_smul_left, RCLike.conj_to_real]
  have hinner : ⟪u i, O.toEuclideanLin (v i)⟫_ℝ ≤ opNorm O := by
    calc
      ⟪u i, O.toEuclideanLin (v i)⟫_ℝ
        ≤ ‖u i‖ * ‖O.toEuclideanLin (v i)‖ := real_inner_le_norm _ _
      _ ≤ 1 * (opNorm O * ‖v i‖) :=
          mul_le_mul (A.norm_leftSingularVector_le_one i)
            (norm_toEuclideanLin_le_opNorm O (v i)) (norm_nonneg _) zero_le_one
      _ = opNorm O := by rw [v.norm_eq_one i, mul_one, one_mul]
  exact mul_le_mul_of_nonneg_left hinner (A.singularValues_nonneg i)

/-- Proposition 3 (`\label{prop:polar_optimal}`), ratio bound `\eqref{eq:polar_optimal}`:
`⟨B, O⟩ / ‖O‖_2 ≤ ‖B‖_*` for every nonzero matrix `O`. -/
theorem frobInner_div_opNorm_le_nucNorm {d m : ℕ} (B O : Matrix (Fin d) (Fin m) ℝ)
    (hO : O ≠ 0) :
    frobInner B O / opNorm O ≤ nucNorm B :=
  (div_le_iff₀ (opNorm_pos_of_ne_zero hO)).mpr (frobInner_le_nucNorm_mul_opNorm B O)

/-- Proposition 3 (`\label{prop:polar_optimal}`), attainment: for every nonzero matrix `B`, the
exact polar factor `O = U Vᵀ` satisfies `‖O‖_2 = 1` and `⟨B, O⟩ = ‖B‖_*`. -/
theorem exists_polarFactor_optimal {d m : ℕ} {B : Matrix (Fin d) (Fin m) ℝ} (hB : B ≠ 0) :
    ∃ O : Matrix (Fin d) (Fin m) ℝ, opNorm O = 1 ∧ frobInner B O = nucNorm B := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact absurd (by ext k r; exact Fin.elim0 r) hB
  rcases eq_or_ne d 0 with rfl | hd0
  · exact absurd (by ext k r; exact Fin.elim0 k) hB
  let A := B.toEuclideanLin
  obtain ⟨v', w', hv', hw', hA_svd⟩ := A.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let p := min (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
  have hp_pos : 0 < p := by
    dsimp only [p]
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ i : Fin p, (InnerProductSpace.rankOne ℝ (w' i) (v' i)).toLinearMap
  let O : Matrix (Fin d) (Fin m) ℝ :=
    T.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hO_lin : O.toEuclideanLin = T := by
    ext x k
    have hx : x = ∑ r : Fin m, x r • (EuclideanSpace.basisFun (Fin m) ℝ).toBasis r := by
      ext j
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hTx :
        (T x) k = ∑ r : Fin m, x r * (T ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis r)) k := by
      conv_lhs => rw [hx]
      simp [map_sum, map_smul]
    rw [hTx]
    simp [O, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, mul_comm]
  refine ⟨O, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine opNorm_le_of_forall_norm_mulVec zero_le_one fun x ↦ ?_
      have hOx : O.toEuclideanLin x = ∑ i : Fin p, ⟪v' i, x⟫_ℝ • w' i := by
        rw [hO_lin]
        simp [T]
      have hsq : ‖O.toEuclideanLin x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
        rw [hOx, ← real_inner_self_eq_norm_sq, one_mul]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hsum :
            (∑ i : Fin p, ⟪v' i, x⟫_ℝ * ∑ j : Fin p, ⟪v' j, x⟫_ℝ * ⟪w' j, w' i⟫_ℝ) =
              ∑ i : Fin p, ‖⟪v' i, x⟫_ℝ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)]
          · rw [orthonormal_iff_ite.mp hw' i i, ite_eq_left rfl, Real.norm_eq_abs, sq_abs]
            ring
          · rw [orthonormal_iff_ite.mp hw' j i, ite_eq_right hji]
            ring
        rw [hsum]
        exact hv'.sum_inner_products_le x
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg x))
        two_ne_zero).mp hsq
    · let i₀ : Fin p := ⟨0, hp_pos⟩
      have hOv : O.toEuclideanLin (v' i₀) = w' i₀ := by
        rw [hO_lin]
        simp only [T, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
          InnerProductSpace.rankOne_apply]
        rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ ?_) (by simp)]
        · rw [orthonormal_iff_ite.mp hv' i₀ i₀, ite_eq_left rfl, one_smul]
        · rw [orthonormal_iff_ite.mp hv' j i₀, ite_eq_right hji, zero_smul]
      have hle := norm_toEuclideanLin_le_opNorm O (v' i₀)
      rw [hOv, hw'.1 i₀, hv'.1 i₀, mul_one] at hle
      exact hle
  · let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin m))
    rw [frobInner_eq_sum_inner_orthonormalBasis b B O, hO_lin, nucNorm_eq_sum_singularValues B]
    have hinner_sum :
        (∑ k, ⟪A (b k), T (b k)⟫_ℝ) = ∑ i : Fin p, A.singularValues i := by
      have hterm :
          ∀ k, ⟪A (b k), T (b k)⟫_ℝ =
            ∑ i : Fin p, ∑ j : Fin p,
              A.singularValues i * (⟪v' i, b k⟫_ℝ * ⟪v' j, b k⟫_ℝ) * ⟪w' i, w' j⟫_ℝ := by
        intro k
        conv_lhs => rw [hA_svd]
        simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          InnerProductSpace.rankOne_apply]
        simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          RCLike.ofReal_real_eq_id, id_eq]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      have hparseval :
          ∀ j : Fin p, (∑ k, ⟪v' i, b k⟫_ℝ * ⟪v' j, b k⟫_ℝ) = ⟪v' i, v' j⟫_ℝ := by
        intro j
        conv_rhs => rw [← b.sum_repr' (v' j)]
        simp only [inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_comm (b k) (v' j), mul_comm]
      have hinner_j :
          (∑ j : Fin p, ∑ k,
              A.singularValues i * (⟪v' i, b k⟫_ℝ * ⟪v' j, b k⟫_ℝ) * ⟪w' i, w' j⟫_ℝ) =
            ∑ j : Fin p, A.singularValues i * ⟪v' i, v' j⟫_ℝ * ⟪w' i, w' j⟫_ℝ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [show ∀ k,
          A.singularValues i * (⟪v' i, b k⟫_ℝ * ⟪v' j, b k⟫_ℝ) * ⟪w' i, w' j⟫_ℝ =
            (A.singularValues i * ⟪w' i, w' j⟫_ℝ) * (⟪v' i, b k⟫_ℝ * ⟪v' j, b k⟫_ℝ) by
          intro k; ring]
        rw [← Finset.mul_sum, hparseval j]
        ring
      rw [hinner_j, Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)]
      · rw [orthonormal_iff_ite.mp hv' i i, orthonormal_iff_ite.mp hw' i i, ite_eq_left rfl]
        ring
      · rw [orthonormal_iff_ite.mp hv' i j, ite_eq_right hji.symm]
        ring
    rw [hinner_sum, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
    refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun i hi hni ↦ ?_
    have hi_lt : i < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := Finset.mem_range.mp hi
    have hp_le : p ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hni)
    have hd_le : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ i := by
      dsimp only [p] at hp_le
      omega
    exact A.singularValues_of_finrank_le_right hd_le

/-- Appendix D (`\label{prop:polar_optimal}`), finite-step alignment ratio: under Assumption 1,
`⟨B, NS_K(B)⟩ / ‖NS_K(B)‖_2 ≥ (κ / M) ‖B‖_F` for every nonzero matrix `B`. -/
theorem mul_frobNorm_le_frobInner_nsMap_div_opNorm {d m K : ℕ} {p : Fin K → Polynomial ℝ}
    {κ M : ℝ} (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    {B : Matrix (Fin d) (Fin m) ℝ} (hB : B ≠ 0) :
    (κ / M) * frobNorm B ≤ frobInner B (nsMap K p B) / opNorm (nsMap K p B) := by
  have hns := nsMap_bounds_of_colVec_mem_span hκ.le hM.le hΦ (colVec B) B
    (fun r ↦ Submodule.subset_span (Set.mem_range_self r))
  have hB_pos : 0 < frobNorm B := frobNorm_pos_of_ne_zero hB
  have hinner_pos : 0 < frobInner B (nsMap K p B) := (mul_pos hκ hB_pos).trans_le hns.1
  have hO_ne : nsMap K p B ≠ 0 := by
    intro h0
    rw [h0, frobInner_zero_right] at hinner_pos
    exact lt_irrefl 0 hinner_pos
  have hO_pos : 0 < opNorm (nsMap K p B) := opNorm_pos_of_ne_zero hO_ne
  calc
    (κ / M) * frobNorm B = (κ * frobNorm B) / M := div_mul_eq_mul_div κ M (frobNorm B)
    _ ≤ (κ * frobNorm B) / opNorm (nsMap K p B) :=
        div_le_div_of_nonneg_left (mul_nonneg hκ.le hB_pos.le) hO_pos hns.2.1
    _ ≤ frobInner B (nsMap K p B) / opNorm (nsMap K p B) :=
        div_le_div_of_nonneg_right hns.1 hO_pos.le

/-- Appendix D (`\label{prop:polar_optimal}`), tuned five-step nuclear-norm alignment: if every
nonzero singular value of `B` is at least `‖B‖_F / 400`, then `⟨B, NS_5(B)⟩ ≥ 0.68 ‖B‖_*`. -/
theorem mul_nucNorm_le_frobInner_nsMap_tunedPoly {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ i : ℕ, B.toEuclideanLin.singularValues i ≠ 0 →
      frobNorm B / 400 ≤ B.toEuclideanLin.singularValues i) :
    (68 / 100 : ℝ) * nucNorm B ≤ frobInner B (nsMap 5 (fun _ ↦ tunedPoly) B) := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp [nucNorm_def]
  have hB_pos : 0 < frobNorm B := frobNorm_pos_of_ne_zero hB
  rw [frobInner_nsMap_eq_sum_singularValues hB, nucNorm_eq_sum_singularValues B, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_ne (B.toEuclideanLin.singularValues i) 0 with hσ0 | hσ_ne
  · simp [hσ0]
  · have hmem : B.toEuclideanLin.singularValues i / frobNorm B ∈ Set.Icc (1 / 400 : ℝ) 1 := by
      refine ⟨?_, (singularValue_div_frobNorm_mem_Icc hB i).2⟩
      rw [le_div_iff₀ hB_pos]
      have h := hσ i hσ_ne
      linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (tunedPoly_nsPolyPhi_ge_of_mem_Icc _ hmem)
      (B.toEuclideanLin.singularValues_nonneg i)

/-- Appendix D (`\label{prop:polar_optimal}`), tuned five-step alignment-per-norm ratio: if `B ≠ 0`
and every nonzero singular value of `B` is at least `‖B‖_F / 400`, then
`⟨B, NS_5(B)⟩ / ‖NS_5(B)‖_2 ≥ 0.544 ‖B‖_*`. -/
theorem mul_nucNorm_le_frobInner_nsMap_tunedPoly_div_opNorm {d m : ℕ}
    {B : Matrix (Fin d) (Fin m) ℝ} (hB : B ≠ 0)
    (hσ : ∀ i : ℕ, B.toEuclideanLin.singularValues i ≠ 0 →
      frobNorm B / 400 ≤ B.toEuclideanLin.singularValues i) :
    (544 / 1000 : ℝ) * nucNorm B ≤
      frobInner B (nsMap 5 (fun _ ↦ tunedPoly) B) / opNorm (nsMap 5 (fun _ ↦ tunedPoly) B) := by
  have halign := mul_nucNorm_le_frobInner_nsMap_tunedPoly B hσ
  have hns := nsMap_bounds_of_colVec_mem_span (by norm_num) (by norm_num)
    tunedPoly_nsPolyPhi_le_and_ge (colVec B) B
    (fun r ↦ Submodule.subset_span (Set.mem_range_self r))
  have hB_pos : 0 < frobNorm B := frobNorm_pos_of_ne_zero hB
  have hinner_pos : 0 < frobInner B (nsMap 5 (fun _ ↦ tunedPoly) B) :=
    (mul_pos (by norm_num) hB_pos).trans_le hns.1
  have hO_ne : nsMap 5 (fun _ ↦ tunedPoly) B ≠ 0 := by
    intro h0
    rw [h0, frobInner_zero_right] at hinner_pos
    exact lt_irrefl 0 hinner_pos
  have hO_pos : 0 < opNorm (nsMap 5 (fun _ ↦ tunedPoly) B) := opNorm_pos_of_ne_zero hO_ne
  have hnuc_nonneg : 0 ≤ nucNorm B := by
    rw [nucNorm_eq_sum_singularValues B]
    exact Finset.sum_nonneg fun i _ ↦ B.toEuclideanLin.singularValues_nonneg i
  calc
    (544 / 1000 : ℝ) * nucNorm B = ((68 / 100 : ℝ) * nucNorm B) / (5 / 4) := by ring
    _ ≤ ((68 / 100 : ℝ) * nucNorm B) / opNorm (nsMap 5 (fun _ ↦ tunedPoly) B) :=
        div_le_div_of_nonneg_left (by positivity) hO_pos hns.2.1
    _ ≤ frobInner B (nsMap 5 (fun _ ↦ tunedPoly) B) / opNorm (nsMap 5 (fun _ ↦ tunedPoly) B) :=
        div_le_div_of_nonneg_right halign hO_pos.le

end PolarOptimality

end Papers.arxiv_2610_03306
