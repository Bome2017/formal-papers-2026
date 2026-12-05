module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muñoz-Cabello, T. Nishimura, R. Oset
   Sinha, "Recovery problem of parametrizations from Legendre data", arXiv:2602.19924v1,
   https://arxiv.org/abs/2602.19924v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19924.Defs
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Density of Regular Real-Analytic Maps in Analytic Maps (Lemma 4.1)

This module formalizes Section 4.2 (Part 1) of C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha,
*Recovery problem of parametrizations from Legendre data* (`arXiv:2602.19924`):

* **Fact 2 (Identity Theorem)**: a real-analytic mapping on a connected open subset `V ⊆ ℝ^p`
  vanishing on an open subset of `V` vanishes identically on `V`, so any non-identically-zero
  real-analytic map on `V` has dense nonvanishing locus (`fact2_identity_theorem`,
  `dense_ne_zero_of_analyticOnNhd_of_exists_ne_zero`);
* **Cofactor normal and `Φ_f` regularity**: orthogonality of `cofactorNormal f x` to the Jacobian
  columns, the Cauchy–Binet identity `det((Jf x)ᵀ Jf x) = Φ_f(x)` (`gram_det_eq_phiMap`),
  regularity characterization `x ∈ Reg(f) ↔ Φ_f(x) ≠ 0` (`mem_regularSet_iff_phiMap_ne_zero`),
  and real-analyticity of `jacobianMinor`, `cofactorNormal`, and `phiMap`;
* **Sublemma 4.1**: for any `x₀` at which `f` is differentiable, the locus of linear
  perturbations `C ∈ ℝ^{(n+1)n}` with `Ψ_{f, x₀}(C) = Φ_{f+C}(x₀) = 0` is closed and of
  Lebesgue measure zero (`sublemma4_1_isClosed`, `sublemma4_1_measure_zero`);
* **Weak Whitney convergence helpers**: uniform convergence of all derivatives on compact subsets
  of `U` implies convergence in `SmoothMapSpace U` (`tendsto_smoothMapSpace_of_iteratedFDeriv`,
  `tendsto_smoothMapSpace_add_finset_smul`);
* **Lemma 4.1**: `RM(U_n, ℝ^{n+1})` is dense in `A(U_n, ℝ^{n+1})` for arbitrary (not
  necessarily connected) open subsets `U_n ⊆ ℝ^n` (`exists_seq_regularMapSet_tendsto`,
  `lemma4_1_regularMapSet_dense`).
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter MeasureTheory
open scoped Matrix Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace Papers.arxiv_2602_19924

section IdentityTheorem

/-- **Fact 2 (Identity Theorem)** (`_23022026_recovery.tex:1103-1109`): If `F : V → E` is
real-analytic on a preconnected subset `V ⊆ ℝ^p` (in particular, any connected open subset) and
the zero locus `{x ∈ V | F x = 0}` has nonempty interior, then `F` vanishes identically on `V`. -/
theorem fact2_identity_theorem {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set (EuclideanSpace ℝ (Fin p))} (hV_conn : IsPreconnected V)
    {F : EuclideanSpace ℝ (Fin p) → E} (hF : AnalyticOnNhd ℝ F V)
    (hint : (interior {x ∈ V | F x = 0}).Nonempty) :
    ∀ x ∈ V, F x = 0 := by
  obtain ⟨z₀, hz₀⟩ := hint
  have hz₀_in : z₀ ∈ V := (interior_subset hz₀).1
  have hev : F =ᶠ[𝓝 z₀] 0 :=
    eventually_of_mem (mem_interior_iff_mem_nhds.mp hz₀) fun _ hx => hx.2
  exact hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn hz₀_in hev

/-- A real-analytic map on a connected open subset `V ⊆ ℝ^p` that does not vanish identically
on `V` has dense nonvanishing locus in `V`. -/
theorem dense_ne_zero_of_analyticOnNhd_of_exists_ne_zero {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set (EuclideanSpace ℝ (Fin p))}
    (hV_open : IsOpen V) (hV_conn : IsPreconnected V) {F : EuclideanSpace ℝ (Fin p) → E}
    (hF : AnalyticOnNhd ℝ F V) (hx₀ : ∃ x₀ ∈ V, F x₀ ≠ 0) :
    V ⊆ closure {x ∈ V | F x ≠ 0} := by
  obtain ⟨x₀, hx₀_in, hx₀_ne⟩ := hx₀
  intro x hx
  rw [mem_closure_iff]
  intro W hW_open hxW
  by_contra h_empty
  have hzero : ∀ y ∈ W ∩ V, F y = 0 := by
    intro y ⟨hyW, hyV⟩
    by_contra hy_ne
    exact h_empty ⟨y, hyW, hyV, hy_ne⟩
  have hsub : W ∩ V ⊆ {y ∈ V | F y = 0} := fun y hy => ⟨hy.2, hzero y hy⟩
  have hsub_int : W ∩ V ⊆ interior {y ∈ V | F y = 0} :=
    (hW_open.inter hV_open).interior_eq ▸ interior_mono hsub
  exact hx₀_ne (fact2_identity_theorem hV_conn hF ⟨x, hsub_int ⟨hxW, hx⟩⟩ x₀ hx₀_in)

end IdentityTheorem

section CofactorAndPhi

variable {n m : ℕ}

/-- The cofactor normal vector `N_f(x)` is orthogonal to every Jacobian column
`∂f/∂x_i(x)` (`_23022026_recovery.tex:1239-1258`). -/
theorem inner_cofactorNormal_col_eq_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    inner ℝ (cofactorNormal f x) (fderiv ℝ f x (EuclideanSpace.single i 1)) = 0 := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c => c.cases (jacobianMatrix f x r i) (fun j => jacobianMatrix f x r j)
  have hdet0 : A.det = 0 :=
    Matrix.det_zero_of_column_eq (Fin.succ_ne_zero i).symm fun r => by simp [A]
  have hexp : A.det =
      ∑ k : Fin (n + 1),
        (-1 : ℝ) ^ (k : ℕ) * jacobianMatrix f x k i * jacobianMinor f k x := by
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub :
        A.submatrix k.succAbove Fin.succ = (jacobianMatrix f x).submatrix k.succAbove id := by
      ext r c
      simp [A]
    have hA0 : A k 0 = jacobianMatrix f x k i := by simp [A]
    rw [hA0, hsub, ← jacobianMinor_apply f k x]
  have hinner :
      inner ℝ (cofactorNormal f x) (fderiv ℝ f x (EuclideanSpace.single i 1)) = A.det := by
    rw [hexp, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cofactorNormal_apply, jacobianMatrix_apply]
    ring
  rw [hinner, hdet0]

/-- The cofactor normal vector `N_f(x)` is orthogonal to the entire differential image
`df_x(v)` for all `v ∈ ℝ^n`. -/
theorem inner_cofactorNormal_fderiv_eq_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fderiv ℝ f x v) (cofactorNormal f x) = 0 := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_comm, inner_cofactorNormal_col_eq_zero, mul_zero]

/-- The squared Euclidean norm of `cofactorNormal f x` equals `phiMap f x`. -/
theorem norm_sq_cofactorNormal_eq_phiMap
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖cofactorNormal f x‖ ^ 2 = phiMap f x := by
  rw [EuclideanSpace.norm_sq_eq, phiMap_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [cofactorNormal_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  have hpow : ((-1 : ℝ) ^ (k : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  rw [hpow, one_mul]

/-- If the Gram matrix `Jᵀ * J` of an `(n + 1) × n` matrix `J` is nonsingular, then at least one
`n × n` minor obtained by deleting a row of `J` is nonzero. -/
private theorem exists_minor_det_ne_zero_of_gram_det_ne_zero
    {J : Matrix (Fin (n + 1)) (Fin n) ℝ} (hdet : (Jᵀ * J).det ≠ 0) :
    ∃ k : Fin (n + 1), (J.submatrix k.succAbove id).det ≠ 0 := by
  have hrank_gram : (Jᵀ * J).rank = n := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hrank_J : J.rank = n := by
    simpa [Matrix.rank_transpose_mul_self] using hrank_gram
  have hspan_top : Submodule.span ℝ (Set.range J.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank_J, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range J.row)
  have : Finite b := (Set.finite_range J.row).subset hb_sub
  have : Fintype b := Fintype.ofFinite b
  have hbasis_span : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : b → Fin n → ℝ)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, hspan_top]
  let bas : Module.Basis b ℝ (Fin n → ℝ) := Module.Basis.mk hb_li hbasis_span
  have hcard_b : Fintype.card b = n := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_pi, Fintype.card_fin]
  have hidx_ex : ∀ v : b, ∃ i : Fin (n + 1), J.row i = v.1 := fun v => hb_sub v.2
  choose idx hidx using hidx_ex
  have hidx_inj : Function.Injective idx := by
    intro v₁ v₂ h
    apply Subtype.ext
    rw [← hidx v₁, ← hidx v₂, h]
  let S : Finset (Fin (n + 1)) := Finset.univ.image idx
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hcard_b]
  have hSc_card : Sᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card, Nat.add_sub_cancel_left]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hSc_card
  refine ⟨k, ?_⟩
  have hk_mem : ∀ r : Fin n, k.succAbove r ∈ S := by
    intro r
    by_contra hr
    have hmem : k.succAbove r ∈ Sᶜ := Finset.mem_compl.mpr hr
    rw [hk, Finset.mem_singleton] at hmem
    exact Fin.succAbove_ne k r hmem
  have hφ_ex : ∀ r : Fin n, ∃ v : b, idx v = k.succAbove r := fun r =>
    let ⟨v, _, hv⟩ := Finset.mem_image.mp (hk_mem r)
    ⟨v, hv⟩
  choose φ hφ using hφ_ex
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ h
    apply Fin.succAbove_right_injective (p := k)
    rw [← hφ r₁, ← hφ r₂, h]
  have hli_rows : LinearIndependent ℝ (J.submatrix k.succAbove id).row := by
    have hrow_eq : (J.submatrix k.succAbove id).row = (fun v : b => v.1) ∘ φ := by
      ext r j
      simp only [Matrix.row_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      have hr : J.row (k.succAbove r) = (φ r).1 := by rw [← hφ r, hidx (φ r)]
      exact congr_fun hr j
    rw [hrow_eq]
    exact hb_li.comp φ hφ_inj
  exact Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_row hli_rows)

/-- **Cauchy–Binet identity** for the `(n + 1) × n` Jacobian matrix:
`det((Jf(x))ᵀ Jf(x)) = Φ_f(x)` (`_23022026_recovery.tex:1265-1275`). -/
theorem gram_det_eq_phiMap
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ((jacobianMatrix f x)ᵀ * jacobianMatrix f x).det = phiMap f x := by
  let J := jacobianMatrix f x
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c => c.cases (cofactorNormal f x r) (fun i => J r i)
  have hB_det : B.det = phiMap f x := by
    rw [Matrix.det_succ_column_zero, phiMap_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : B.submatrix k.succAbove Fin.succ = J.submatrix k.succAbove id := by
      ext r c
      simp [B]
    have hB0 : B k 0 = (-1 : ℝ) ^ (k : ℕ) * jacobianMinor f k x := by
      simp [B, cofactorNormal_apply]
    have hpow : (-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    rw [hB0, hsub, ← jacobianMinor_apply f k x]
    calc
      (-1 : ℝ) ^ (k : ℕ) * ((-1 : ℝ) ^ (k : ℕ) * jacobianMinor f k x) * jacobianMinor f k x =
          ((-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ)) *
            (jacobianMinor f k x * jacobianMinor f k x) := by ring
      _ = (jacobianMinor f k x) ^ 2 := by rw [hpow, one_mul, sq]
  have hBB_00 : (Bᵀ * B) 0 0 = phiMap f x := by
    rw [← norm_sq_cofactorNormal_eq_phiMap, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hB0 : B k 0 = cofactorNormal f x k := by simp [B]
    rw [hB0, Real.norm_eq_abs, sq_abs, sq]
  have hBB_succ_0 : ∀ i : Fin n, (Bᵀ * B) i.succ 0 = 0 := by
    intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hcol : ∑ k : Fin (n + 1), B k i.succ * B k 0 =
        inner ℝ (cofactorNormal f x) (fderiv ℝ f x (EuclideanSpace.single i 1)) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [B, J, jacobianMatrix_apply, mul_comm]
    rw [hcol, inner_cofactorNormal_col_eq_zero]
  have hBB_sub : (Bᵀ * B).submatrix Fin.succ Fin.succ = Jᵀ * J := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, B,
      Matrix.of_apply, Fin.cases_succ]
  have hBB_det : (Bᵀ * B).det = phiMap f x * (Jᵀ * J).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hrest :
        ∑ i : Fin n, (-1 : ℝ) ^ (i.succ : ℕ) * (Bᵀ * B) i.succ 0 *
          ((Bᵀ * B).submatrix i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hBB_succ_0 i]
    rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hBB_00, Fin.succAbove_zero, hBB_sub]
  have hsq : phiMap f x * phiMap f x = phiMap f x * (Jᵀ * J).det := by
    calc
      phiMap f x * phiMap f x = Bᵀ.det * B.det := by rw [Matrix.det_transpose, hB_det]
      _ = (Bᵀ * B).det := (Matrix.det_mul Bᵀ B).symm
      _ = phiMap f x * (Jᵀ * J).det := hBB_det
  by_cases hphi : phiMap f x = 0
  · have hminors : ∀ k : Fin (n + 1), (J.submatrix k.succAbove id).det = 0 := by
      intro k
      have hsum0 : ∑ r : Fin (n + 1), (jacobianMinor f r x) ^ 2 = 0 := by
        simpa [phiMap_apply] using hphi
      have hsq0 : (jacobianMinor f k x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (jacobianMinor f r x)).mp
          hsum0 k (Finset.mem_univ k)
      simpa [jacobianMinor_apply] using sq_eq_zero_iff.mp hsq0
    have hJ0 : (Jᵀ * J).det = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := exists_minor_det_ne_zero_of_gram_det_ne_zero hne
      exact hk (hminors k)
    rw [hJ0, hphi]
  · exact (mul_left_cancel₀ hphi hsq).symm

/-- Regularity characterization in terms of `Φ_f`: for `x ∈ U`, `x ∈ Reg(f)` if and only if
`Φ_f(x) ≠ 0` (`_23022026_recovery.tex:1265-1275`). -/
theorem mem_regularSet_iff_phiMap_ne_zero {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    x ∈ regularSet U f ↔ phiMap f x ≠ 0 := by
  simp [hx, injective_fderiv_iff_gram_det_ne_zero, gram_det_eq_phiMap]

/-- If `f` is real-analytic on an open set `U`, then `x ↦ df_x(v)` is real-analytic on `U` for
every direction `v`. -/
theorem analyticOnNhd_fderiv_apply {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : AnalyticOnNhd ℝ f U) (v : EuclideanSpace ℝ (Fin n)) :
    AnalyticOnNhd ℝ (fun x => fderiv ℝ f x v) U := by
  have hf' : AnalyticOnNhd ℝ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU
  have hev :
      AnalyticOnNhd ℝ
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) v) Set.univ :=
    ContinuousLinearMap.analyticOnNhd _ _
  exact fun x hx => (hev (fderiv ℝ f x) (mem_univ _)).comp (hf' x hx)

/-- Each Jacobian matrix entry `x ↦ ∂f_j/∂x_i(x)` is real-analytic on `U` when `f` is
real-analytic on open `U`. -/
theorem analyticOnNhd_jacobianMatrix_entry {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : AnalyticOnNhd ℝ f U) (j : Fin m) (i : Fin n) :
    AnalyticOnNhd ℝ (fun x => jacobianMatrix f x j i) U := by
  have hf' : AnalyticOnNhd ℝ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1))
  have heq : (fun x => jacobianMatrix f x j i) = fun x => ev (fderiv ℝ f x) := by
    ext x
    simp [ev, jacobianMatrix_apply, PiLp.proj_apply]
  rw [heq]
  exact fun x hx => (ev.analyticAt (fderiv ℝ f x)).comp (hf' x hx)

/-- Each `n × n` Jacobian minor `x ↦ M_{f, k}(x)` is real-analytic on `U` when `f` is
real-analytic on open `U`. -/
theorem analyticOnNhd_jacobianMinor {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) (k : Fin (n + 1)) :
    AnalyticOnNhd ℝ (fun x => jacobianMinor f k x) U := by
  have heq : (fun x => jacobianMinor f k x) = fun x =>
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, jacobianMatrix f x (k.succAbove (σ i)) i := by
    ext x
    simp [jacobianMinor_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun σ _ => ?_
  refine analyticOnNhd_const.mul ?_
  exact Finset.analyticOnNhd_fun_prod Finset.univ fun i _ =>
    analyticOnNhd_jacobianMatrix_entry hU hf (k.succAbove (σ i)) i

/-- The cofactor normal field `N_f` is real-analytic on `U` when `f` is real-analytic on
open `U`. -/
theorem analyticOnNhd_cofactorNormal {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (cofactorNormal f) U := by
  have heq : cofactorNormal f = fun x =>
      ∑ k : Fin (n + 1),
        ((-1 : ℝ) ^ (k : ℕ) * jacobianMinor f k x) • EuclideanSpace.single k (1 : ℝ) := by
    ext x r
    simp [cofactorNormal_apply, Pi.single_apply]
  rw [heq]
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun k _ => ?_
  exact (analyticOnNhd_const.mul (analyticOnNhd_jacobianMinor hU hf k)).smul analyticOnNhd_const

/-- The regularity function `Φ_f` is real-analytic on `U` when `f` is real-analytic on
open `U` (`_23022026_recovery.tex:1259-1263`). -/
theorem analyticOnNhd_phiMap {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (phiMap f) U := by
  have heq : phiMap f = fun x => ∑ k : Fin (n + 1), (jacobianMinor f k x) ^ 2 := by
    ext x
    exact phiMap_apply f x
  rw [heq]
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun k _ => ?_
  exact (analyticOnNhd_jacobianMinor hU hf k).pow 2

end CofactorAndPhi

section LinearPerturbAndSublemma41

variable {n : ℕ}

/-- The continuous linear map `x ↦ C x` associated to a matrix `C ∈ Mat_{(n+1) × n}(ℝ)`. -/
private def linearPerturbMap (C : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ j : Fin (n + 1), ∑ i : Fin n,
    C j i • ((EuclideanSpace.proj i).smulRight (EuclideanSpace.single j (1 : ℝ)))

private theorem linearPerturbMap_apply (C : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin (n + 1)) :
    linearPerturbMap C x k = C.mulVec (fun i => x i) k := by
  simp [linearPerturbMap, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The linear perturbation `(f + C)(x) = f(x) + C x` of `f : ℝ^n → ℝ^{n+1}` by a matrix
`C ∈ Mat_{(n+1) × n}(ℝ)` (`_23022026_recovery.tex:1311-1317`). -/
def linearPerturb (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (C : Matrix (Fin (n + 1)) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  f x + (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (C.mulVec (fun i => x i))

/-- Definition lemma for `linearPerturb`. -/
theorem linearPerturb_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (C : Matrix (Fin (n + 1)) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearPerturb f C x =
      f x + (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (C.mulVec (fun i => x i)) := by rfl

/-- Coordinate evaluation of `linearPerturb`. -/
@[simp]
theorem linearPerturb_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (C : Matrix (Fin (n + 1)) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 1)) :
    linearPerturb f C x j = f x j + ∑ i : Fin n, C j i * x i := by
  simp [linearPerturb_def, Matrix.mulVec, dotProduct]

private theorem linearPerturb_eq_add_map
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (C : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    linearPerturb f C = fun x => f x + linearPerturbMap C x := by
  ext x j
  simp [linearPerturbMap_apply, Matrix.mulVec, dotProduct]

/-- A linear perturbation of a real-analytic mapping on `U` remains real-analytic on `U`. -/
theorem analyticOnNhd_linearPerturb {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) (C : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    AnalyticOnNhd ℝ (linearPerturb f C) U := by
  rw [linearPerturb_eq_add_map]
  exact hf.add ((ContinuousLinearMap.analyticOnNhd (linearPerturbMap C) Set.univ).mono
    (subset_univ U))

/-- The Jacobian matrix of a linear perturbation `f + C` at a differentiability point `x` equals
`Jf(x) + C`. -/
theorem jacobianMatrix_linearPerturb
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (C : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    jacobianMatrix (linearPerturb f C) x = jacobianMatrix f x + C := by
  rw [linearPerturb_eq_add_map]
  ext j i
  have hfderiv : fderiv ℝ (fun y => f y + linearPerturbMap C y) x =
      fderiv ℝ f x + linearPerturbMap C := by
    rw [fderiv_fun_add hf (linearPerturbMap C).differentiableAt, (linearPerturbMap C).fderiv]
  simp only [jacobianMatrix_apply, hfderiv, Matrix.add_apply, add_apply,
    PiLp.add_apply, linearPerturbMap_apply, Matrix.mulVec, dotProduct]
  simp [PiLp.single_apply]

/-- The polynomial function `Ψ_{f, x₀}(C) = Φ_{f + C}(x₀)` on `ℝ^{(n+1)n}`
(`_23022026_recovery.tex:1320-1323`). -/
def psiRM (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (C : Fin (n + 1) × Fin n → ℝ) : ℝ :=
  phiMap (linearPerturb f (Matrix.of fun j i => C (j, i))) x₀

/-- Evaluation of `psiRM`. -/
theorem psiRM_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (C : Fin (n + 1) × Fin n → ℝ) :
    psiRM f x₀ C = phiMap (linearPerturb f (Matrix.of fun j i => C (j, i))) x₀ := by rfl

private def psiPoly (J : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    MvPolynomial (Fin (n + 1) × Fin n) ℝ :=
  ∑ k : Fin (n + 1),
    ((Matrix.of fun (r : Fin n) (i : Fin n) =>
        MvPolynomial.C (J (k.succAbove r) i) + MvPolynomial.X (k.succAbove r, i)).det) ^ 2

private theorem eval_psiPoly (J : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (C : Fin (n + 1) × Fin n → ℝ) :
    MvPolynomial.eval C (psiPoly J) =
      ∑ k : Fin (n + 1),
        (((J + Matrix.of fun j i => C (j, i)).submatrix k.succAbove id).det) ^ 2 := by
  rw [psiPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_pow, RingHom.map_det]
  have hm :
      (RingHom.mapMatrix (MvPolynomial.eval C))
          (Matrix.of fun r i =>
            MvPolynomial.C (J (k.succAbove r) i) + MvPolynomial.X (k.succAbove r, i)) =
        (J + Matrix.of fun j i => C (j, i)).submatrix k.succAbove id := by
    ext r i
    simp [RingHom.mapMatrix_apply]
  rw [hm]

private theorem psiRM_eq_eval_psiPoly
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x₀)
    (C : Fin (n + 1) × Fin n → ℝ) :
    psiRM f x₀ C = MvPolynomial.eval C (psiPoly (jacobianMatrix f x₀)) := by
  rw [eval_psiPoly, psiRM_apply, phiMap_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [jacobianMinor_apply, jacobianMatrix_linearPerturb hf]

private theorem psiPoly_ne_zero (J : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    psiPoly J ≠ 0 := by
  let C₀ : Fin (n + 1) × Fin n → ℝ := fun p =>
    (if (p.1 : ℕ) = (p.2 : ℕ) then (1 : ℝ) else 0) - J p.1 p.2
  have hid :
      (J + Matrix.of fun j i => C₀ (j, i)).submatrix (Fin.last n).succAbove id =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext r i
    simp [C₀, Matrix.one_apply, Fin.ext_iff]
  have hlast :
      (((J + Matrix.of fun j i => C₀ (j, i)).submatrix (Fin.last n).succAbove id).det) ^ 2 =
        1 := by
    rw [hid, Matrix.det_one, one_pow]
  have hev : 1 ≤ MvPolynomial.eval C₀ (psiPoly J) := by
    have hle := Finset.single_le_sum
      (f := fun k : Fin (n + 1) =>
        (((J + Matrix.of fun j i => C₀ (j, i)).submatrix k.succAbove id).det) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (Fin.last n))
    rw [hlast, ← eval_psiPoly] at hle
    exact hle
  intro hzero
  rw [hzero, map_zero] at hev
  linarith

private theorem continuous_mvPolynomial_eval {ι : Type*} (P : MvPolynomial ι ℝ) :
    Continuous fun C : ι → ℝ => MvPolynomial.eval C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hP.mul (continuous_apply i)

/-- **Sublemma 4.1 (closedness)** (`_23022026_recovery.tex:1328-1337`): The zero locus
`{C ∈ ℝ^{(n+1)n} | Ψ_{f, x₀}(C) = 0}` is closed. -/
theorem sublemma4_1_isClosed (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsClosed {C : Fin (n + 1) × Fin n → ℝ | psiRM f x₀ C = 0} := by
  by_cases hf : DifferentiableAt ℝ f x₀
  · have hcont : Continuous (psiRM f x₀) := by
      simpa only [funext (psiRM_eq_eval_psiPoly hf)] using
        continuous_mvPolynomial_eval (psiPoly (jacobianMatrix f x₀))
    exact isClosed_singleton.preimage hcont
  · have hnot : ∀ C : Matrix (Fin (n + 1)) (Fin n) ℝ,
        ¬ DifferentiableAt ℝ (linearPerturb f C) x₀ := by
      intro C hC
      rw [linearPerturb_eq_add_map] at hC
      have hf' : DifferentiableAt ℝ f x₀ := by
        have hsub := hC.sub (linearPerturbMap C).differentiableAt
        simpa using hsub
      exact hf hf'
    have hconst : ∀ C : Fin (n + 1) × Fin n → ℝ, psiRM f x₀ C = phiMap 0 x₀ := by
      intro C
      have hfd : fderiv ℝ (linearPerturb f (Matrix.of fun j i => C (j, i))) x₀ = 0 :=
        fderiv_zero_of_not_differentiableAt (hnot _)
      have hfd0 :
          fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) x₀ = 0 :=
        fderiv_const_apply (0 : EuclideanSpace ℝ (Fin (n + 1)))
      have hJ : jacobianMatrix (linearPerturb f (Matrix.of fun j i => C (j, i))) x₀ =
          jacobianMatrix 0 x₀ := by
        ext j i
        simp only [jacobianMatrix_apply, hfd, hfd0]
      simp only [psiRM_apply, phiMap_apply, jacobianMinor_apply, hJ]
    by_cases h0 : phiMap (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) x₀ = 0
    · have huniv : {C : Fin (n + 1) × Fin n → ℝ | psiRM f x₀ C = 0} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun C => by
          rw [Set.mem_ofPred_eq, hconst C, h0]
      rw [huniv]
      exact isClosed_univ
    · have hempty : {C : Fin (n + 1) × Fin n → ℝ | psiRM f x₀ C = 0} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun C => by
          rw [Set.mem_ofPred_eq, hconst C]
          exact h0
      rw [hempty]
      exact isClosed_empty

/-- **Sublemma 4.1 (measure zero)** (`_23022026_recovery.tex:1328-1337`): If `f` is
differentiable at `x₀`, the set `{C ∈ ℝ^{(n+1)n} | Ψ_{f, x₀}(C) = 0}` has Lebesgue measure
zero. -/
theorem sublemma4_1_measure_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x₀) :
    MeasureTheory.volume {C : Fin (n + 1) × Fin n → ℝ | psiRM f x₀ C = 0} = 0 := by
  have heq : {C : Fin (n + 1) × Fin n → ℝ | psiRM f x₀ C = 0} =
      {C | MvPolynomial.eval C (psiPoly (jacobianMatrix f x₀)) = 0} := by
    simp_rw [psiRM_eq_eval_psiPoly hf]
  rw [heq]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero _ (psiPoly_ne_zero (jacobianMatrix f x₀))

end LinearPerturbAndSublemma41

section WeakWhitneyConvergence

variable {n : ℕ}

private theorem eqOn_extZero_extend {U : Opens (EuclideanSpace ℝ (Fin n))}
    (f : SmoothMapSpace U) :
    EqOn (extZero U f) (Function.extend Subtype.val f (fun _ => 0)) (U : Set _) := by
  intro x hx
  rw [extZero_apply U f ⟨x, hx⟩, Subtype.val_injective.extend_apply f (fun _ => 0) ⟨x, hx⟩]

private theorem contDiffOn_extZero {U : Opens (EuclideanSpace ℝ (Fin n))} (f : SmoothMapSpace U) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (extZero U f) (U : Set _) := by
  have h := (ContMDiffMap.contMDiffOn_extend U f (fun _ => 0)).contDiffOn
  exact h.congr (eqOn_extZero_extend f)

private theorem contDiffAt_extZero {U : Opens (EuclideanSpace ℝ (Fin n))} (f : SmoothMapSpace U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (U : Set _)) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (extZero U f) x :=
  (contDiffOn_extZero f).contDiffAt (U.isOpen.mem_nhds hx)

/-- Convergence of a sequence `f_l` to `f` in `SmoothMapSpace U` (with the weak Whitney `C^∞`
topology) follows from uniform convergence of all derivatives `iteratedFDeriv ℝ m` on every
compact subset of `U`. -/
theorem tendsto_smoothMapSpace_of_iteratedFDeriv
    {U : Opens (EuclideanSpace ℝ (Fin n))} {f_l : ℕ → SmoothMapSpace U}
    {f : SmoothMapSpace U}
    (h : ∀ (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → K ⊆ (U : Set _) →
        TendstoUniformlyOn (fun l x => iteratedFDeriv ℝ m (extZero U (f_l l)) x)
          (iteratedFDeriv ℝ m (extZero U f)) atTop K) :
    Tendsto f_l atTop (𝓝 f) := by
  rw [(ContMDiffMap.isInducing_openWeakWhitneyJet
    (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin (n + 1))) (n := (∞ : ℕ∞ω)) U).tendsto_nhds_iff,
    tendsto_pi_nhds]
  intro m
  simp_rw [Function.comp_apply, ContMDiffMap.openWeakWhitneyJet_apply]
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K_U hK_U
  let K : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' K_U
  have hK_cpt : IsCompact K := hK_U.image continuous_subtype_val
  have hK_sub : K ⊆ (U : Set _) := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hunif := h m.1 K hK_cpt hK_sub
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with l hl z hz
  have hzx : z.1 ∈ K := ⟨z, hz, rfl⟩
  have heq_f : ContMDiffMap.openIteratedFDerivContinuousMap U f m.1 m.2 z =
      iteratedFDeriv ℝ m.1 (extZero U f) z.1 := by
    rw [ContMDiffMap.openIteratedFDerivContinuousMap_apply,
      iteratedFDerivWithin_congr (eqOn_extZero_extend f).symm z.2,
      iteratedFDerivWithin_of_isOpen m.1 U.isOpen z.2]
  have heq_fl : ContMDiffMap.openIteratedFDerivContinuousMap U (f_l l) m.1 m.2 z =
      iteratedFDeriv ℝ m.1 (extZero U (f_l l)) z.1 := by
    rw [ContMDiffMap.openIteratedFDerivContinuousMap_apply,
      iteratedFDerivWithin_congr (eqOn_extZero_extend (f_l l)).symm z.2,
      iteratedFDerivWithin_of_isOpen m.1 U.isOpen z.2]
  rw [heq_f, heq_fl]
  exact hl z.1 hzx

/-- Finite linear perturbations `f + ∑ i, c l i • h i` converge to `f` in `SmoothMapSpace U`
whenever all scalar coefficients `c l i` tend to `0`. -/
theorem tendsto_smoothMapSpace_add_finset_smul
    {U : Opens (EuclideanSpace ℝ (Fin n))} {ι : Type*} [Fintype ι]
    (f : SmoothMapSpace U) (h : ι → SmoothMapSpace U) (c : ℕ → ι → ℝ)
    (hc : ∀ i, Tendsto (fun l => c l i) atTop (𝓝 0))
    (g : ℕ → SmoothMapSpace U)
    (hg : ∀ l (x : U), g l x = f x + ∑ i : ι, c l i • h i x) :
    Tendsto g atTop (𝓝 f) := by
  refine tendsto_smoothMapSpace_of_iteratedFDeriv fun m K hK_cpt hK_sub => ?_
  have hm_le : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hM : ∀ i : ι, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ K, ‖iteratedFDeriv ℝ m (extZero U (h i)) x‖ ≤ M := by
    intro i
    have hcont : ContinuousOn (fun x => iteratedFDeriv ℝ m (extZero U (h i)) x) (U : Set _) := by
      have hc0 := (contDiffOn_extZero (h i)).continuousOn_iteratedFDerivWithin
        hm_le U.isOpen.uniqueDiffOn
      exact hc0.congr fun x hx => (iteratedFDerivWithin_of_isOpen m U.isOpen hx).symm
    obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hcont.mono hK_sub)
    exact ⟨max M₀ 0, le_max_right _ _, fun x hx => (hM₀ x hx).trans (le_max_left _ _)⟩
  choose M hM_nonneg hM_bound using hM
  have hnorm_sum_tend : Tendsto (fun l => ∑ i : ι, |c l i| * M i) atTop (𝓝 0) := by
    suffices ∀ s : Finset ι, Tendsto (fun l => ∑ i ∈ s, |c l i| * M i) atTop (𝓝 0) from
      this Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (((hc a).abs).mul_const (M a)).add ih
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hnorm_sum_tend.eventually (Metric.ball_mem_nhds 0 hε)] with l hl x hxK
  have hxU : x ∈ (U : Set _) := hK_sub hxK
  let F_l : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => extZero U f y + ∑ i : ι, c l i • extZero U (h i) y
  have hev : extZero U (g l) =ᶠ[𝓝 x] F_l := by
    refine eventually_of_mem (U.isOpen.mem_nhds hxU) fun y hyU => ?_
    simp only [F_l, extZero_apply U _ ⟨y, hyU⟩]
    exact hg l ⟨y, hyU⟩
  have hderiv_eq : iteratedFDeriv ℝ m (extZero U (g l)) x = iteratedFDeriv ℝ m F_l x :=
    (hev.iteratedFDeriv ℝ m).eq_of_nhds
  have hf_cd : ContDiffAt ℝ m (extZero U f) x := (contDiffAt_extZero f hxU).of_le hm_le
  have hh_cd : ∀ i : ι, ContDiffAt ℝ m (extZero U (h i)) x := fun i =>
    (contDiffAt_extZero (h i) hxU).of_le hm_le
  have hsum_cd : ∀ s : Finset ι,
      ContDiffAt ℝ m (fun y => ∑ i ∈ s, c l i • extZero U (h i) y) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using contDiffAt_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hh_cd a).const_smul (c l a)).add ih
  have hsum_deriv : ∀ s : Finset ι,
      iteratedFDeriv ℝ m (fun y => ∑ i ∈ s, c l i • extZero U (h i) y) x =
        ∑ i ∈ s, c l i • iteratedFDeriv ℝ m (extZero U (h i)) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq_s : (fun y => ∑ i ∈ insert a s, c l i • extZero U (h i) y) =
          (fun y => c l a • extZero U (h a) y) + (fun y => ∑ i ∈ s, c l i • extZero U (h i) y) :=
        funext fun y => Finset.sum_insert ha
      rw [heq_s, iteratedFDeriv_add_apply ((hh_cd a).const_smul (c l a)) (hsum_cd s),
        iteratedFDeriv_const_smul_apply' (hh_cd a), ih, Finset.sum_insert ha]
  have hF_deriv : iteratedFDeriv ℝ m F_l x =
      iteratedFDeriv ℝ m (extZero U f) x +
        ∑ i : ι, c l i • iteratedFDeriv ℝ m (extZero U (h i)) x := by
    change iteratedFDeriv ℝ m
        (extZero U f + fun y => ∑ i : ι, c l i • extZero U (h i) y) x = _
    rw [iteratedFDeriv_add_apply hf_cd (hsum_cd Finset.univ), hsum_deriv Finset.univ]
  have hdist :
      dist (iteratedFDeriv ℝ m (extZero U f) x) (iteratedFDeriv ℝ m (extZero U (g l)) x) ≤
        ∑ i : ι, |c l i| * M i := by
    rw [hderiv_eq, hF_deriv, dist_eq_norm, sub_add_cancel_left, norm_neg]
    calc
      ‖∑ i : ι, c l i • iteratedFDeriv ℝ m (extZero U (h i)) x‖ ≤
          ∑ i : ι, ‖c l i • iteratedFDeriv ℝ m (extZero U (h i)) x‖ := norm_sum_le _ _
      _ = ∑ i : ι, |c l i| * ‖iteratedFDeriv ℝ m (extZero U (h i)) x‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : ι, |c l i| * M i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM_bound i x hxK) (abs_nonneg _)
  have hlt : ∑ i : ι, |c l i| * M i < ε := by
    have hnonneg : 0 ≤ ∑ i : ι, |c l i| * M i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hM_nonneg i)
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hl
  exact hdist.trans_lt hlt

end WeakWhitneyConvergence

section Lemma41

variable {n : ℕ}

private def rationalEmbed (q : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => (q i : ℝ)

private theorem exists_rationalEmbed_mem_of_isOpen_nonempty
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW_open : IsOpen W) (hW_ne : W.Nonempty) :
    ∃ q : Fin n → ℚ, rationalEmbed q ∈ W := by
  obtain ⟨z, hz⟩ := hW_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open z hz
  let δ : ℝ := ε / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hrat : ∀ i : Fin n, ∃ q : ℚ, z i - δ < (q : ℝ) ∧ (q : ℝ) < z i + δ := fun i =>
    exists_rat_btwn (by linarith)
  choose q hq using hrat
  refine ⟨q, hball ?_⟩
  have hdiff : rationalEmbed q - z =
      ∑ i : Fin n, ((q i : ℝ) - z i) • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [rationalEmbed, Pi.single_apply]
  have hnorm : ‖rationalEmbed q - z‖ ≤ ∑ i : Fin n, |(q i : ℝ) - z i| := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have hsum_lt : ∑ i : Fin n, |(q i : ℝ) - z i| < ε := by
    have hterm : ∀ i : Fin n, |(q i : ℝ) - z i| < δ := fun i =>
      abs_lt.mpr ⟨by linarith [(hq i).1], by linarith [(hq i).2]⟩
    calc
      ∑ i : Fin n, |(q i : ℝ) - z i| ≤ ∑ _i : Fin n, δ :=
        Finset.sum_le_sum fun i _ => (hterm i).le
      _ = ((n : ℝ) / ((n : ℝ) + 1)) * ε := by simp [δ]; ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
      _ = ε := one_mul ε
  simpa [Metric.mem_ball, dist_eq_norm] using hnorm.trans_lt hsum_lt

private theorem eqOn_phiMap_of_eqOn {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (heq : EqOn g₁ g₂ U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    phiMap g₁ x = phiMap g₂ x := by
  have hev : g₁ =ᶠ[𝓝 x] g₂ := eventually_of_mem (hU.mem_nhds hx) heq
  have hfd : fderiv ℝ g₁ x = fderiv ℝ g₂ x := hev.fderiv_eq
  have hJ : jacobianMatrix g₁ x = jacobianMatrix g₂ x := by
    ext j i
    simp only [jacobianMatrix_apply, hfd]
  simp only [phiMap_apply, jacobianMinor_apply, hJ]

private def basisCLM (j : Fin (n + 1)) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single j (1 : ℝ))

private theorem basisCLM_apply (j : Fin (n + 1)) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    basisCLM j i x = x i • EuclideanSpace.single j (1 : ℝ) := rfl

/-- Sequential form of **Lemma 4.1** (`_23022026_recovery.tex:1079-1082, 1209-1381`): every
real-analytic mapping `f ∈ A(U_n, ℝ^{n+1})` is the weak Whitney `C^∞` limit of a sequence of
mappings in `RM(U_n, ℝ^{n+1})`. -/
theorem exists_seq_regularMapSet_tendsto (U : Opens (EuclideanSpace ℝ (Fin n)))
    {f : SmoothMapSpace U} (hf : f ∈ analyticMapSet U) :
    ∃ g : ℕ → SmoothMapSpace U, (∀ l, g l ∈ regularMapSet U) ∧ Tendsto g atTop (𝓝 f) := by
  have hf_an : AnalyticOnNhd ℝ (extZero U f) (U : Set _) := (mem_analyticMapSet_iff.mp hf)
  let Q_U : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ∈ (U : Set _) ∧ ∃ q : Fin n → ℚ, x = rationalEmbed q}
  have hQ_count : Q_U.Countable := by
    refine (Set.countable_range (rationalEmbed (n := n))).mono ?_
    rintro x ⟨_, q, rfl⟩
    exact ⟨q, rfl⟩
  let Bad : Set (Fin (n + 1) × Fin n → ℝ) :=
    ⋃ x ∈ Q_U, {C : Fin (n + 1) × Fin n → ℝ | psiRM (extZero U f) x C = 0}
  have hBad_null : MeasureTheory.volume Bad = 0 := by
    refine (measure_biUnion_null_iff hQ_count).mpr fun x hxQ => ?_
    have hdiff : DifferentiableAt ℝ (extZero U f) x := (hf_an x hxQ.1).differentiableAt
    exact sublemma4_1_measure_zero hdiff
  have hC_ex : ∀ l : ℕ, ∃ C : Fin (n + 1) × Fin n → ℝ,
      (∀ p, |C p| < 1 / ((l : ℝ) + 1)) ∧ C ∉ Bad := by
    intro l
    let r : ℝ := 1 / ((l : ℝ) + 1)
    have hr : 0 < r := by positivity
    let Box : Set (Fin (n + 1) × Fin n → ℝ) :=
      Set.pi Set.univ fun _ => Metric.ball (0 : ℝ) r
    have hBox_open : IsOpen Box :=
      isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
    have hBox_ne : Box.Nonempty := ⟨0, fun _ _ => Metric.mem_ball_self hr⟩
    have hBox_pos : 0 < MeasureTheory.volume Box := hBox_open.measure_pos _ hBox_ne
    have hnot_sub : ¬ (Box ⊆ Bad) := by
      intro hsub
      have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
      rw [hBad_null, nonpos_iff_eq_zero] at hle
      exact hBox_pos.ne' hle
    obtain ⟨C, hC_box, hC_not⟩ := Set.not_subset.mp hnot_sub
    refine ⟨C, fun p => ?_, hC_not⟩
    simpa [Box, r, Real.dist_eq] using hC_box p (Set.mem_univ p)
  choose C hC_bound hC_good using hC_ex
  let g_fn : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun l => linearPerturb (extZero U f) (Matrix.of fun j i => C l (j, i))
  have hg_an : ∀ l, AnalyticOnNhd ℝ (g_fn l) (U : Set _) :=
    fun l => analyticOnNhd_linearPerturb hf_an _
  let g : ℕ → SmoothMapSpace U := fun l => smoothMapOfAnalyticOnNhd U (g_fn l) (hg_an l)
  refine ⟨g, ?_, ?_⟩
  · intro l
    rw [mem_regularMapSet_iff]
    refine ⟨mem_analyticMapSet_iff.mp
      (smoothMapOfAnalyticOnNhd_mem_analyticMapSet U _ (hg_an l)), ?_⟩
    have : LocallyConnectedSpace (EuclideanSpace ℝ (Fin n)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.locallyConnectedSpace
    intro x hxU
    let W := connectedComponentIn (U : Set _) x
    have hW_open : IsOpen W := U.isOpen.connectedComponentIn
    have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
    have hxW : x ∈ W := mem_connectedComponentIn hxU
    have hW_sub : W ⊆ (U : Set _) := connectedComponentIn_subset _ _
    obtain ⟨q, hqW⟩ := exists_rationalEmbed_mem_of_isOpen_nonempty hW_open ⟨x, hxW⟩
    have hqQ : rationalEmbed q ∈ Q_U := ⟨hW_sub hqW, q, rfl⟩
    have hpsi_ne : psiRM (extZero U f) (rationalEmbed q) (C l) ≠ 0 := by
      intro h0
      exact hC_good l (Set.mem_biUnion hqQ h0)
    have hphi_ne : phiMap (extZero U (g l)) (rationalEmbed q) ≠ 0 := by
      have heq := eqOn_phiMap_of_eqOn U.isOpen
        (extZero_smoothMapOfAnalyticOnNhd_eqOn U (g_fn l) (hg_an l)) (hW_sub hqW)
      rw [heq]
      exact hpsi_ne
    have hphi_an : AnalyticOnNhd ℝ (phiMap (extZero U (g l))) W :=
      (analyticOnNhd_phiMap U.isOpen
        (mem_analyticMapSet_iff.mp
          (smoothMapOfAnalyticOnNhd_mem_analyticMapSet U _ (hg_an l)))).mono hW_sub
    have hdenseW : W ⊆ closure {y ∈ W | phiMap (extZero U (g l)) y ≠ 0} :=
      dense_ne_zero_of_analyticOnNhd_of_exists_ne_zero hW_open hW_conn hphi_an
        ⟨rationalEmbed q, hqW, hphi_ne⟩
    have hsub_reg :
        {y ∈ W | phiMap (extZero U (g l)) y ≠ 0} ⊆
          regularSet (U : Set _) (extZero U (g l)) := by
      intro y ⟨hyW, hyne⟩
      exact (mem_regularSet_iff_phiMap_ne_zero (hW_sub hyW)).mpr hyne
    exact closure_mono hsub_reg (hdenseW hxW)
  · let h_basis : Fin (n + 1) × Fin n → SmoothMapSpace U := fun p =>
      smoothMapOfAnalyticOnNhd U (basisCLM p.1 p.2)
        (ContinuousLinearMap.analyticOnNhd (basisCLM p.1 p.2) (U : Set _))
    have hc_tend : ∀ p : Fin (n + 1) × Fin n, Tendsto (fun l => C l p) atTop (𝓝 0) := by
      intro p
      have hinv : Tendsto (fun l : ℕ => 1 / ((l : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) hinv)
      simpa [Real.norm_eq_abs] using (hC_bound l p).le
    refine tendsto_smoothMapSpace_add_finset_smul f h_basis C hc_tend g fun l x => ?_
    ext k
    have hsum_prod :
        (∑ p : Fin (n + 1) × Fin n, (C l p • h_basis p x) k) =
          ∑ i : Fin n, C l (k, i) * x.1 i := by
      simp only [h_basis, smoothMapOfAnalyticOnNhd_apply, basisCLM_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k (fun j _ hj => by simp [hj.symm])
        (fun hk => absurd (Finset.mem_univ k) hk)]
      refine Finset.sum_congr rfl fun i _ => by simp
    simp only [g, g_fn, smoothMapOfAnalyticOnNhd_apply, linearPerturb_apply,
      extZero_apply, Matrix.of_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      hsum_prod]

/-- **Lemma 4.1** (`_23022026_recovery.tex:1079-1082`): `RM(U_n, ℝ^{n+1})` is dense in
`A(U_n, ℝ^{n+1})` with respect to the weak Whitney `C^∞` topology. -/
theorem lemma4_1_regularMapSet_dense (U : Opens (EuclideanSpace ℝ (Fin n))) :
    analyticMapSet U ⊆ closure (regularMapSet U) := by
  intro f hf
  obtain ⟨g, hg_mem, hg_tend⟩ := exists_seq_regularMapSet_tendsto U hf
  exact mem_closure_of_tendsto hg_tend (Filter.Eventually.of_forall hg_mem)

end Lemma41

end Papers.arxiv_2602_19924

end
end
