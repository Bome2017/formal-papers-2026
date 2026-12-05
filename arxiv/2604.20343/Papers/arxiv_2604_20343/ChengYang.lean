module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "New inequalities for eigenvalues
   of the Dirichlet Laplacian on the hyperbolic space", arXiv:2604.20343,
   https://arxiv.org/abs/2604.20343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import Papers.arxiv_2604_20343.WeakIntegrationByParts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Cheng–Yang Eigenvalue Inequality on `SobolevH10`

Formalizes Proposition (`\cite{CY}`, `L154–165`, `\ref{main ine}`) of `arXiv:2604.20343`
(`Luo-2026_V2.tex`) directly on
`TauCeti.Manifold.SobolevH10 I Ω` without assuming $H^2$ eigenfunction regularity, using the weak
integration-by-parts operators from `WeakIntegrationByParts.lean` and a division-free
antisymmetric double-sum argument that holds for arbitrary eigenvalue multiplicities.

## Main declarations

* `chengYang_ineq_of_bounded`: Cheng–Yang inequality for any $C^2$ function $f$ with bounded
  value, gradient, and Laplacian on `Ω`.
* `gradNormMul`, `chengYangDiv`: canonical closure-bounded operators $w \mapsto w \|\nabla f\|$ and
  $w \mapsto 2 \langle \nabla f, \nabla w \rangle + w \Delta f$ on domains with compact closure.
* `gradNormMul_eq_gradNormMulLp`, `chengYangDiv_eq_chengYangDivOp`: independence of bound
  constants.
* `chengYang_ineq`: Cheng–Yang inequality (`\ref{main ine}`) for any $C^2$ function on a domain
  with compact closure (covering $C^3$).

## Source correspondence

* Proposition (`\cite{CY}`, `L154–165`, `\ref{main ine}`): `chengYang_ineq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2604_20343

section ChengYangInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma dirichletForm_comm {Ω : Opens M} (w v : SobolevH10 I Ω) :
    SobolevH10.dirichletForm w v = SobolevH10.dirichletForm v w := by
  simp only [SobolevH10.dirichletForm_apply, real_inner_comm]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma massForm_comm {Ω : Opens M} (w v : SobolevH10 I Ω) :
    SobolevH10.massForm w v = SobolevH10.massForm v w := by
  simp only [SobolevH10.massForm_apply, real_inner_comm]

/-- **Cheng–Yang inequality (bounded-coefficients form)** on `SobolevH10 I Ω`, proved without
assuming $H^2$ eigenfunction regularity or distinct eigenvalues. -/
theorem chengYang_ineq_of_bounded (Ω : Opens M)
    {k : ℕ} {u : Fin k → SobolevH10 I Ω} {μ : Fin k → ℝ} {μ_next : ℝ}
    (hμ_le : ∀ i : Fin k, μ i ≤ μ_next)
    (h_ortho : ∀ i j : Fin k, SobolevH10.massForm (u i) (u j) = if i = j then 1 else 0)
    (h_eig : ∀ i : Fin k, ∀ v : SobolevH10 I Ω,
      SobolevH10.dirichletForm (u i) v = μ i * SobolevH10.massForm (u i) v)
    (h_orth_compl : ∀ v : SobolevH10 I Ω,
      (∀ i : Fin k, SobolevH10.massForm (u i) v = 0) →
      μ_next * SobolevH10.massForm v v ≤ SobolevH10.dirichletForm v v)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {Cf Cg Cl : ℝ}
    (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hf_b : ∀ x ∈ (Ω : Set M), |f x| ≤ Cf)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl) :
    ∑ i : Fin k, (μ_next - μ i) ^ 2 *
        ‖gradNormMulLp Ω (hf.of_le (by simp)) hCg hg_b (u i)‖ ^ 2 ≤
      ∑ i : Fin k, (μ_next - μ i) *
        ‖chengYangDivOp Ω hf hCg hCl hg_b hl_b (u i)‖ ^ 2 := by
  let f_op := mulCLM Ω (hf.of_le (by simp)) hf_b hg_b
  let G_op := gradNormMulLp Ω (hf.of_le (by simp)) hCg hg_b
  let B_op := chengYangDivOp Ω hf hCg hCl hg_b hl_b
  let a : Fin k → Fin k → ℝ := fun i j ↦ SobolevH10.massForm (f_op (u i)) (u j)
  let φ : Fin k → SobolevH10 I Ω := fun i ↦ f_op (u i) - ∑ j : Fin k, a i j • u j
  let b : Fin k → Fin k → ℝ := fun i j ↦ ⟪SobolevH10.toLp (u j), B_op (u i)⟫_ℝ
  have ha_symm : ∀ i j : Fin k, a i j = a j i := fun i j ↦ by
    dsimp only [a]
    rw [SobolevH10.massForm_apply, SobolevH10.massForm_apply,
      real_inner_comm (SobolevH10.toLp (u i))]
    exact inner_toLp_mulCLM Ω (hf.of_le (by simp)) hf_b hg_b (u i) (u j)
  have hφ_ortho : ∀ i j : Fin k, SobolevH10.massForm (u j) (φ i) = 0 := fun i j ↦ by
    dsimp only [φ]
    rw [map_sub, map_sum]
    simp only [map_smul, smul_eq_mul, h_ortho]
    have hsum : ∑ l : Fin k, a i l * (if j = l then (1 : ℝ) else 0) = a i j := by
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm])
        (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
      simp
    rw [hsum, massForm_comm (u j)]
    exact sub_self (a i j)
  have hφ_mass : ∀ i : Fin k,
      SobolevH10.massForm (φ i) (φ i) =
        SobolevH10.massForm (f_op (u i)) (f_op (u i)) - ∑ j : Fin k, a i j ^ 2 := fun i ↦ by
    have h1 : SobolevH10.massForm (φ i) (φ i) =
        SobolevH10.massForm (f_op (u i)) (φ i) := by
      calc SobolevH10.massForm (φ i) (φ i)
          = SobolevH10.massForm (φ i) (f_op (u i) - ∑ j : Fin k, a i j • u j) := rfl
        _ = SobolevH10.massForm (φ i) (f_op (u i)) -
              ∑ j : Fin k, a i j * SobolevH10.massForm (φ i) (u j) := by
            rw [map_sub, map_sum]
            simp only [map_smul, smul_eq_mul]
        _ = SobolevH10.massForm (f_op (u i)) (φ i) := by
            have hsum0 : ∑ j : Fin k, a i j * SobolevH10.massForm (φ i) (u j) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                rw [massForm_comm, hφ_ortho i j, mul_zero]
            rw [hsum0, sub_zero, massForm_comm]
    rw [h1]
    calc SobolevH10.massForm (f_op (u i)) (φ i)
        = SobolevH10.massForm (f_op (u i)) (f_op (u i)) -
            ∑ j : Fin k, a i j * SobolevH10.massForm (f_op (u i)) (u j) := by
          dsimp only [φ]
          rw [map_sub, map_sum]
          simp only [map_smul, smul_eq_mul]
      _ = SobolevH10.massForm (f_op (u i)) (f_op (u i)) - ∑ j : Fin k, a i j ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← sq]
  have hD_fuj : ∀ i j : Fin k, SobolevH10.dirichletForm (f_op (u i)) (u j) = μ j * a i j :=
    fun i j ↦ by
      rw [dirichletForm_comm, h_eig j, massForm_comm]
  have hD_uφ : ∀ i j : Fin k, SobolevH10.dirichletForm (u j) (φ i) = 0 := fun i j ↦ by
    rw [h_eig j, hφ_ortho i j, mul_zero]
  have hφ_dir : ∀ i : Fin k,
      SobolevH10.dirichletForm (φ i) (φ i) =
        μ i * SobolevH10.massForm (f_op (u i)) (f_op (u i)) + ‖G_op (u i)‖ ^ 2 -
          ∑ j : Fin k, μ j * a i j ^ 2 := fun i ↦ by
    have h1 : SobolevH10.dirichletForm (φ i) (φ i) =
        SobolevH10.dirichletForm (f_op (u i)) (φ i) := by
      calc SobolevH10.dirichletForm (φ i) (φ i)
          = SobolevH10.dirichletForm (φ i) (f_op (u i) - ∑ j : Fin k, a i j • u j) := rfl
        _ = SobolevH10.dirichletForm (φ i) (f_op (u i)) -
              ∑ j : Fin k, a i j * SobolevH10.dirichletForm (φ i) (u j) := by
            rw [map_sub, map_sum]
            simp only [map_smul, smul_eq_mul]
        _ = SobolevH10.dirichletForm (f_op (u i)) (φ i) := by
            have hsum0 : ∑ j : Fin k, a i j * SobolevH10.dirichletForm (φ i) (u j) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                rw [dirichletForm_comm, hD_uφ i j, mul_zero]
            rw [hsum0, sub_zero, dirichletForm_comm]
    have h2 : SobolevH10.dirichletForm (f_op (u i)) (φ i) =
        SobolevH10.dirichletForm (f_op (u i)) (f_op (u i)) -
          ∑ j : Fin k, μ j * a i j ^ 2 := by
      dsimp only [φ]
      rw [map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, hD_fuj]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hself := dirichletForm_mulCLM_self Ω (hf.of_le (by simp)) hCg hf_b hg_b (u i)
    have heig_ff : SobolevH10.dirichletForm (u i) (f_op (f_op (u i))) =
        μ i * SobolevH10.massForm (f_op (u i)) (f_op (u i)) := by
      rw [h_eig i, SobolevH10.massForm_apply, SobolevH10.massForm_apply]
      exact congrArg (μ i * ·)
        (inner_toLp_mulCLM Ω (hf.of_le (by simp)) hf_b hg_b (u i) (f_op (u i))).symm
    change SobolevH10.dirichletForm (f_op (u i)) (f_op (u i)) -
      SobolevH10.dirichletForm (u i) (f_op (f_op (u i))) = ‖G_op (u i)‖ ^ 2 at hself
    rw [h1, h2]
    linarith
  have hb_eq : ∀ i j : Fin k, b i j = (μ i - μ j) * a i j := fun i j ↦ by
    dsimp only [b]
    rw [← dirichletForm_mulCLM_sub Ω hf hCg hCl hf_b hg_b hl_b (u i) (u j)]
    change SobolevH10.dirichletForm (u i) (f_op (u j)) -
      SobolevH10.dirichletForm (f_op (u i)) (u j) = _
    have hm : SobolevH10.massForm (u i) (f_op (u j)) = a i j := by
      rw [massForm_comm]
      exact ha_symm j i
    rw [h_eig i, hm, hD_fuj i j]
    ring
  have hP_eq : ∀ i : Fin k,
      -⟪SobolevH10.toLp (φ i), B_op (u i)⟫_ℝ =
        ‖G_op (u i)‖ ^ 2 + ∑ j : Fin k, (μ i - μ j) * a i j ^ 2 := fun i ↦ by
    have hinner := inner_toLp_mulCLM_chengYangDivOp Ω hf hCg hCl hf_b hg_b hl_b (u i)
    change ⟪SobolevH10.toLp (f_op (u i)), B_op (u i)⟫_ℝ = -‖G_op (u i)‖ ^ 2 at hinner
    have hdecomp : SobolevH10.toLp (f_op (u i)) =
        SobolevH10.toLp (φ i) + ∑ j : Fin k, a i j • SobolevH10.toLp (u j) := by
      dsimp only [φ]
      rw [map_sub, map_sum]
      simp only [map_smul, sub_add_cancel]
    rw [hdecomp, inner_add_left, sum_inner] at hinner
    have hsum_eq : ∑ j : Fin k, ⟪a i j • SobolevH10.toLp (u j), B_op (u i)⟫_ℝ =
        ∑ j : Fin k, (μ i - μ j) * a i j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left]
      change a i j * b i j = _
      rw [hb_eq i j]
      ring
    rw [hsum_eq] at hinner
    linarith
  have h_step : ∀ i : Fin k,
      (μ_next - μ i) ^ 2 * ‖G_op (u i)‖ ^ 2 ≤
        (μ_next - μ i) * ‖B_op (u i)‖ ^ 2 -
          ((μ_next - μ i) ^ 2 * ∑ j : Fin k, (μ i - μ j) * a i j ^ 2 +
            (μ_next - μ i) * ∑ j : Fin k, b i j ^ 2) := fun i ↦ by
    set D := μ_next - μ i
    set X := ‖G_op (u i)‖ ^ 2
    set S := ∑ j : Fin k, (μ i - μ j) * a i j ^ 2
    set T := ∑ j : Fin k, b i j ^ 2
    set Y := ‖B_op (u i)‖ ^ 2
    set P := -⟪SobolevH10.toLp (φ i), B_op (u i)⟫_ℝ
    set N := ‖SobolevH10.toLp (φ i)‖ ^ 2
    let R_vec : Lp ℝ 2 (riemannianVolume I M) :=
      B_op (u i) - ∑ j : Fin k, b i j • SobolevH10.toLp (u j)
    have hD_nn : 0 ≤ D := sub_nonneg.mpr (hμ_le i)
    have hN_nn : 0 ≤ N := sq_nonneg _
    have hDN : D * N ≤ P := by
      have hcomp := h_orth_compl (φ i) fun j ↦ hφ_ortho i j
      rw [hφ_mass i, hφ_dir i] at hcomp
      have hN_eq : N = SobolevH10.massForm (f_op (u i)) (f_op (u i)) -
          ∑ j : Fin k, a i j ^ 2 := by
        rw [← hφ_mass i, SobolevH10.massForm_apply, real_inner_self_eq_norm_sq]
      have hP_eq_i : P = X + S := hP_eq i
      rw [hN_eq, hP_eq_i]
      have hS_eq : S = ∑ j : Fin k, μ i * a i j ^ 2 - ∑ j : Fin k, μ j * a i j ^ 2 := by
        dsimp only [S]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hμ_sum : ∑ j : Fin k, μ i * a i j ^ 2 = μ i * ∑ j : Fin k, a i j ^ 2 := by
        rw [← Finset.mul_sum]
      linarith
    have hP_nn : 0 ≤ P := (mul_nonneg hD_nn hN_nn).trans hDN
    have hRu_ortho : ∀ j : Fin k, ⟪SobolevH10.toLp (u j), R_vec⟫_ℝ = 0 := fun j ↦ by
      dsimp only [R_vec]
      rw [inner_sub_right, inner_sum]
      simp only [real_inner_smul_right]
      have hsum_j : ∑ l : Fin k, b i l * ⟪SobolevH10.toLp (u j), SobolevH10.toLp (u l)⟫_ℝ =
          b i j := by
        have h_ord : ∀ l : Fin k, ⟪SobolevH10.toLp (u j), SobolevH10.toLp (u l)⟫_ℝ =
            if j = l then 1 else 0 := fun l ↦
          (SobolevH10.massForm_apply (u j) (u l)).symm.trans (h_ortho j l)
        simp only [h_ord, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      rw [hsum_j]
      exact sub_self _
    have hR_norm : ‖R_vec‖ ^ 2 = Y - T := by
      have h1 : ‖R_vec‖ ^ 2 = ⟪B_op (u i), R_vec⟫_ℝ := by
        have hself_eq : ‖R_vec‖ ^ 2 =
            ⟪B_op (u i) - ∑ j : Fin k, b i j • SobolevH10.toLp (u j), R_vec⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq]
        rw [hself_eq, inner_sub_left, sum_inner]
        simp only [real_inner_smul_left, hRu_ortho, mul_zero, Finset.sum_const_zero, sub_zero]
      rw [h1]
      dsimp only [R_vec, Y, T]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm (SobolevH10.toLp (u j))]
      change b i j * b i j = b i j ^ 2
      ring
    have hR_nn : 0 ≤ Y - T := hR_norm ▸ sq_nonneg _
    have hP_cs : P ^ 2 ≤ N * (Y - T) := by
      have hinner_R : ⟪SobolevH10.toLp (φ i), R_vec⟫_ℝ = -P := by
        dsimp only [R_vec]
        rw [inner_sub_right, inner_sum]
        have hφu : ∀ j : Fin k, ⟪SobolevH10.toLp (φ i), SobolevH10.toLp (u j)⟫_ℝ = 0 :=
          fun j ↦ (SobolevH10.massForm_apply (φ i) (u j)).symm.trans
            ((massForm_comm (φ i) (u j)).trans (hφ_ortho i j))
        simp only [real_inner_smul_right, hφu, mul_zero, Finset.sum_const_zero, sub_zero]
        dsimp only [P]
        ring
      have hcs := abs_real_inner_le_norm (SobolevH10.toLp (φ i)) R_vec
      rw [hinner_R, abs_neg] at hcs
      have hsq := pow_le_pow_left₀ (abs_nonneg P) hcs 2
      rw [sq_abs, mul_pow, hR_norm] at hsq
      exact hsq
    have hDP_le : D * P ≤ Y - T := by
      rcases eq_or_lt_of_le hP_nn with hP0 | hPpos
      · rw [← hP0, mul_zero]; exact hR_nn
      · have h1 : P * (D * P) ≤ P * (Y - T) := by
          calc P * (D * P) = D * P ^ 2 := by ring
            _ ≤ D * (N * (Y - T)) := mul_le_mul_of_nonneg_left hP_cs hD_nn
            _ = (D * N) * (Y - T) := by ring
            _ ≤ P * (Y - T) := mul_le_mul_of_nonneg_right hDN hR_nn
        exact le_of_mul_le_mul_left h1 hPpos
    have hD2P : D ^ 2 * P ≤ D * (Y - T) := by
      calc D ^ 2 * P = D * (D * P) := by ring
        _ ≤ D * (Y - T) := mul_le_mul_of_nonneg_left hDP_le hD_nn
    have hP_val : P = X + S := hP_eq i
    rw [hP_val] at hD2P
    linarith
  have hsum_step := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_step i
  have hcancel :
      ∑ i : Fin k, ((μ_next - μ i) ^ 2 * ∑ j : Fin k, (μ i - μ j) * a i j ^ 2 +
        (μ_next - μ i) * ∑ j : Fin k, b i j ^ 2) = 0 := by
    let F : Fin k → Fin k → ℝ := fun i j ↦
      (μ_next - μ i) * (μ_next - μ j) * (μ i - μ j) * a i j ^ 2
    have hterm : ∀ i : Fin k,
        (μ_next - μ i) ^ 2 * ∑ j : Fin k, (μ i - μ j) * a i j ^ 2 +
          (μ_next - μ i) * ∑ j : Fin k, b i j ^ 2 = ∑ j : Fin k, F i j := fun i ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [F]
      rw [hb_eq i j]
      ring
    simp_rw [hterm]
    have hswap : ∑ i : Fin k, ∑ j : Fin k, F i j = ∑ i : Fin k, ∑ j : Fin k, F j i :=
      Finset.sum_comm
    have hneg : ∀ i j : Fin k, F j i = -F i j := fun i j ↦ by
      dsimp only [F]
      rw [ha_symm j i]
      ring
    have hsum_neg : ∑ i : Fin k, ∑ j : Fin k, F j i = -∑ i : Fin k, ∑ j : Fin k, F i j := by
      calc ∑ i : Fin k, ∑ j : Fin k, F j i
          = ∑ i : Fin k, ∑ j : Fin k, -F i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hneg i j
        _ = -∑ i : Fin k, ∑ j : Fin k, F i j := by simp only [Finset.sum_neg_distrib]
    linarith [hswap, hsum_neg]
  rw [Finset.sum_sub_distrib, hcancel, sub_zero] at hsum_step
  exact hsum_step

end ChengYangInequality

section CanonicalOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [SigmaCompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma exists_grad_bound_of_isCompact_closure (Ω : Opens M)
    (hcomp : IsCompact (closure (Ω : Set M))) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg := by
  rcases (closure (Ω : Set M)).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, le_rfl, fun x hx ↦ False.elim ?_⟩
    have hcl := subset_closure hx
    rw [hemp] at hcl
    exact hcl
  · obtain ⟨x₀, _, hx₀⟩ :=
      hcomp.exists_isMaxOn hne (continuous_norm_mgradient hf).continuousOn
    exact ⟨‖mgradient I f x₀‖, norm_nonneg _, fun x hx ↦ hx₀ (subset_closure hx)⟩

/-- Canonical continuous $L^2$-operator `w ↦ w ‖∇f‖` on `SobolevH10 I Ω` for any `C¹` function
`f` when `closure Ω` is compact. -/
def gradNormMul (Ω : Opens M) (hcomp : IsCompact (closure (Ω : Set M))) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  let hb := exists_grad_bound_of_isCompact_closure Ω hcomp hf
  gradNormMulLp Ω hf hb.choose_spec.1 hb.choose_spec.2

/-- `gradNormMul` agrees with `gradNormMulLp` for any choice of gradient bound. -/
theorem gradNormMul_eq_gradNormMulLp (Ω : Opens M) (hcomp : IsCompact (closure (Ω : Set M)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg) :
    gradNormMul Ω hcomp hf = gradNormMulLp Ω hf hCg hg_b := by
  let hb := exists_grad_bound_of_isCompact_closure Ω hcomp hf
  ext1 w
  apply Lp.ext
  exact (gradNormMulLp_ae_eq Ω hf hb.choose_spec.1 hb.choose_spec.2 w).trans
    (gradNormMulLp_ae_eq Ω hf hCg hg_b w).symm

/-- Almost everywhere, `gradNormMul f w` equals `‖∇f‖ * toLp w`. -/
theorem gradNormMul_ae_eq (Ω : Opens M) (hcomp : IsCompact (closure (Ω : Set M))) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (w : SobolevH10 I Ω) :
    gradNormMul Ω hcomp hf w =ᵐ[riemannianVolume I M]
      fun x ↦ ‖mgradient I f x‖ * SobolevH10.toLp w x := by
  let hb := exists_grad_bound_of_isCompact_closure Ω hcomp hf
  exact gradNormMulLp_ae_eq Ω hf hb.choose_spec.1 hb.choose_spec.2 w

/-- `‖gradNormMul f w‖² = ∫ (toLp w)² ‖∇f‖² dV`. -/
theorem norm_sq_gradNormMul_eq (Ω : Opens M) (hcomp : IsCompact (closure (Ω : Set M))) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (w : SobolevH10 I Ω) :
    ‖gradNormMul Ω hcomp hf w‖ ^ 2 =
      ∫ x, SobolevH10.toLp w x ^ 2 * ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M := by
  let hb := exists_grad_bound_of_isCompact_closure Ω hcomp hf
  exact norm_sq_gradNormMulLp_eq Ω hf hb.choose_spec.1 hb.choose_spec.2 w

section ChengYangDivCanonical

variable [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
private lemma exists_laplace_bound_of_isCompact_closure (Ω : Opens M)
    (hcomp : IsCompact (closure (Ω : Set M))) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl := by
  rcases (closure (Ω : Set M)).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, le_rfl, fun x hx ↦ False.elim ?_⟩
    have hcl := subset_closure hx
    rw [hemp] at hcl
    exact hcl
  · obtain ⟨x₀, _, hx₀⟩ :=
      hcomp.exists_isMaxOn hne ((continuous_laplaceBeltrami hf).abs).continuousOn
    exact ⟨|laplaceBeltrami I f x₀|, abs_nonneg _, fun x hx ↦ hx₀ (subset_closure hx)⟩

/-- Canonical continuous Cheng–Yang divergence operator `w ↦ 2 ⟪∇f, ∇w⟫ + w Δf` on
`SobolevH10 I Ω` for any `C²` function `f` when `closure Ω` is compact. -/
def chengYangDiv (Ω : Opens M) (hcomp : IsCompact (closure (Ω : Set M))) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  let hbg := exists_grad_bound_of_isCompact_closure Ω hcomp (hf.of_le (by simp))
  let hbl := exists_laplace_bound_of_isCompact_closure Ω hcomp hf
  chengYangDivOp Ω hf hbg.choose_spec.1 hbl.choose_spec.1 hbg.choose_spec.2 hbl.choose_spec.2

/-- `chengYangDiv` agrees with `chengYangDivOp` for any choice of bounds `(Cg, Cl)`. -/
theorem chengYangDiv_eq_chengYangDivOp (Ω : Opens M) (hcomp : IsCompact (closure (Ω : Set M)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl) :
    chengYangDiv Ω hcomp hf = chengYangDivOp Ω hf hCg hCl hg_b hl_b := by
  let hbg := exists_grad_bound_of_isCompact_closure Ω hcomp (hf.of_le (by simp))
  let hbl := exists_laplace_bound_of_isCompact_closure Ω hcomp hf
  exact chengYangDivOp_eq_of_bounds Ω hf hbg.choose_spec.1 hCg hbl.choose_spec.1 hCl
    hbg.choose_spec.2 hg_b hbl.choose_spec.2 hl_b

/-- On `SmoothCompactSupport`, `chengYangDiv f` equals `2 ⟪∇f, ∇φ⟫ + φ Δf` a.e. -/
theorem chengYangDiv_ofSmoothCompact_ae_eq (Ω : Opens M)
    (hcomp : IsCompact (closure (Ω : Set M))) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (φ : SmoothCompactSupport I Ω) :
    chengYangDiv Ω hcomp hf (SobolevH10.ofSmoothCompact φ) =ᵐ[riemannianVolume I M]
      fun x ↦ 2 * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ +
        φ x * laplaceBeltrami I f x := by
  let hbg := exists_grad_bound_of_isCompact_closure Ω hcomp (hf.of_le (by simp))
  let hbl := exists_laplace_bound_of_isCompact_closure Ω hcomp hf
  exact chengYangDivOp_ofSmoothCompact_ae_eq Ω hf hbg.choose_spec.1 hbl.choose_spec.1
    hbg.choose_spec.2 hbl.choose_spec.2 φ

/-- **Cheng–Yang inequality** (`\cite{CY}`, Proposition `\ref{main ine}`):
for any `C²` function `f` on a domain `Ω` with compact closure,
`∑ i, (μ_next - μ i)^2 ‖u_i ∇f‖² ≤ ∑ i, (μ_next - μ i) ‖2 ⟪∇f, ∇u_i⟫ + u_i Δf‖²`
(covering `C³` functions without assuming `H²` regularity on eigenfunctions). -/
theorem chengYang_ineq [I.Boundaryless] (Ω : Opens M) (hcomp : IsCompact (closure (Ω : Set M)))
    {k : ℕ} {u : Fin k → SobolevH10 I Ω} {μ : Fin k → ℝ} {μ_next : ℝ}
    (hμ_le : ∀ i : Fin k, μ i ≤ μ_next)
    (h_ortho : ∀ i j : Fin k, SobolevH10.massForm (u i) (u j) = if i = j then 1 else 0)
    (h_eig : ∀ i : Fin k, ∀ v : SobolevH10 I Ω,
      SobolevH10.dirichletForm (u i) v = μ i * SobolevH10.massForm (u i) v)
    (h_orth_compl : ∀ v : SobolevH10 I Ω,
      (∀ i : Fin k, SobolevH10.massForm (u i) v = 0) →
      μ_next * SobolevH10.massForm v v ≤ SobolevH10.dirichletForm v v)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∑ i : Fin k, (μ_next - μ i) ^ 2 * ‖gradNormMul Ω hcomp (hf.of_le (by simp)) (u i)‖ ^ 2 ≤
      ∑ i : Fin k, (μ_next - μ i) * ‖chengYangDiv Ω hcomp hf (u i)‖ ^ 2 := by
  have hbf : ∃ Cf : ℝ, ∀ x ∈ (Ω : Set M), |f x| ≤ Cf := by
    rcases (closure (Ω : Set M)).eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, fun x hx ↦ False.elim ?_⟩
      have hcl := subset_closure hx
      rw [hemp] at hcl
      exact hcl
    · obtain ⟨x₀, _, hx₀⟩ :=
        hcomp.exists_isMaxOn hne ((hf.continuous).abs).continuousOn
      exact ⟨|f x₀|, fun x hx ↦ hx₀ (subset_closure hx)⟩
  let hbg := exists_grad_bound_of_isCompact_closure Ω hcomp (hf.of_le (by simp))
  let hbl := exists_laplace_bound_of_isCompact_closure Ω hcomp hf
  rw [gradNormMul_eq_gradNormMulLp Ω hcomp (hf.of_le (by simp))
      hbg.choose_spec.1 hbg.choose_spec.2,
    chengYangDiv_eq_chengYangDivOp Ω hcomp hf
      hbg.choose_spec.1 hbl.choose_spec.1 hbg.choose_spec.2 hbl.choose_spec.2]
  exact chengYang_ineq_of_bounded Ω hμ_le h_ortho h_eig h_orth_compl hf
    hbg.choose_spec.1 hbl.choose_spec.1
    hbf.choose_spec hbg.choose_spec.2 hbl.choose_spec.2

end ChengYangDivCanonical

end CanonicalOperators

end Papers.arxiv_2604_20343

end
