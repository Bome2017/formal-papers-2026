module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Güttel, Lauri Nyman, "Flexible
   GMRES converges in two phases", arXiv:2604.27971, https://arxiv.org/abs/2604.27971.
   Original paper copyright (c) 2026 Stefan Güttel, Lauri Nyman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27971.Recurrence
public import Papers.arxiv_2604_27971.FgmresProcess
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

/-!
# Sharpness of Flexible GMRES Convergence Bounds

This module formalizes Section 4 of Güttel and Nyman (2026), proving that the recursive and
Chebyshev convergence bounds for Flexible GMRES (and the explicit characteristic-root bound for
`μ < 1 / 2`) are sharp for arbitrary nonsingular linear systems with general variable
preconditioners as well as for `FGMRES-GMRES(k)` on constructed nonsingular systems. It also
records the open sharpness conjecture for arbitrary invertible matrix preconditioners and
auxiliary Lean counterexamples illustrating the `μ = 1 / 2` endpoint behavior of the
characteristic-root expressions and the index structure of the `FGMRES-GMRES(k)` construction.

## Main declarations

* `sharpness_general`: for any `1 ≤ m < N`, invertible `A`, `b ≠ 0`, and `0 < μ ≤ 1 / 2`,
  constructs invertible matrix preconditioners `(M_j)` (`P := matrixPrecondSolver M`) achieving
  `‖r_j^P‖ = μ`, invertibility of `H_j`, equality in the FGMRES–FFOM bound, equality in the
  `ω_j` recurrence bound, equality in the Chebyshev bound, and (for `μ < 1 / 2`) equality in the
  characteristic-root bound for all `1 ≤ j ≤ m`.
* `sharpness_gmres`: for any `0 < μ ≤ 1 / 2`, `1 ≤ m`, `1 ≤ k` with `m * k < N`, and `b ≠ 0`,
  constructs an invertible matrix `A` such that `FGMRES-GMRES(k)` achieves all the same
  equalities for `1 ≤ j ≤ m`.
* `MatrixPrecondSharpnessConjecture`: open conjecture asserting sharpness for arbitrary fixed
  sequences of invertible matrix preconditioners `(M_j)`.
* `explicit_bound_counterexample_at_half`, `ffom_full_explicit_counterexample_at_half`,
  `gmres_sharpness_formula_typo_counterexample`: auxiliary counterexamples showing that the
  characteristic-root expressions collapse to `0 / 0 = 0` at `μ = 1 / 2` (requiring `μ < 1 / 2`
  in `norm_fgmresResidual_le_explicit_bound` and `norm_ffomResidual_le_explicit_bound`) and that
  `A d_{j, i} = d_{j, i + 1}` (rather than `d_{j + 1, i}`) is essential for the Krylov subspace
  identity in `sharpness_gmres`.

## Source correspondence

* `main_rev1.tex` (`arXiv:2604.27971v2`):
  * Section 4 (`\label{thm:sharpness}`): `sharpness_general`.
  * Section 4 (`\label{thm:sharpness_gmres}`): `sharpness_gmres`.
  * Section 4 (Conjecture on matrix preconditioners): `MatrixPrecondSharpnessConjecture`.
-/

public section

namespace Papers.arxiv_2604_27971

open scoped Matrix InnerProductSpace

/-! ### Section 1: Linear-Algebra and Inner-Product Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {p q r : ℕ}
    (M₁ : Matrix (Fin p) (Fin q) ℂ) (M₂ : Matrix (Fin q) (Fin r) ℂ)
    (x : EuclideanSpace ℂ (Fin r)) :
    (M₁ * M₂).toEuclideanLin x = M₁.toEuclideanLin (M₂.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp M₁ M₂).symm

private lemma toEuclideanLin_one_apply {p : ℕ} (x : EuclideanSpace ℂ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℂ).toEuclideanLin x = x :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec x.ofLp)

private lemma inv_toEuclideanLin_apply {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : IsUnit A)
    (v : EuclideanSpace ℂ (Fin N)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A hdet,
      toEuclideanLin_one_apply],
    by rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hdet,
      toEuclideanLin_one_apply]⟩

private lemma exists_isUnit_matrix_toEuclideanLin_eq {N : ℕ} {ι : Type*}
    {x y : ι → EuclideanSpace ℂ (Fin N)}
    (hx : LinearIndependent ℂ x) (hy : LinearIndependent ℂ y) :
    ∃ M : Matrix (Fin N) (Fin N) ℂ, IsUnit M ∧ ∀ i, M.toEuclideanLin (x i) = y i := by
  let Wx := Submodule.span ℂ (Set.range x)
  let Wy := Submodule.span ℂ (Set.range y)
  let bx : Module.Basis ι ℂ Wx := Module.Basis.span hx
  let by_ : Module.Basis ι ℂ Wy := Module.Basis.span hy
  let f : Wx ≃ₗ[ℂ] Wy := bx.equiv by_ (Equiv.refl ι)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.toEuclideanLin.symm g.toLinearMap
  let M' : Matrix (Fin N) (Fin N) ℂ := Matrix.toEuclideanLin.symm g.symm.toLinearMap
  have hM_apply : ∀ v : EuclideanSpace ℂ (Fin N), M.toEuclideanLin v = g v := fun v ↦ by simp [M]
  have hM'_apply : ∀ v : EuclideanSpace ℂ (Fin N), M'.toEuclideanLin v = g.symm v :=
    fun v ↦ by simp [M']
  have hMM' : M * M' = 1 := by
    apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro v
    change (M * M').toEuclideanLin v = (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin v
    rw [toEuclideanLin_mul_apply, hM'_apply, hM_apply, g.apply_symm_apply, toEuclideanLin_one_apply]
  have hM'M : M' * M = 1 := by
    apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro v
    change (M' * M).toEuclideanLin v = (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin v
    rw [toEuclideanLin_mul_apply, hM_apply, hM'_apply, g.symm_apply_apply, toEuclideanLin_one_apply]
  refine ⟨M, ⟨⟨M, M', hMM', hM'M⟩, rfl⟩, fun i ↦ ?_⟩
  have hxi : x i ∈ Wx := Submodule.subset_span ⟨i, rfl⟩
  have hgi := hg ⟨x i, hxi⟩
  have hbx : (⟨x i, hxi⟩ : Wx) = bx i := (Module.Basis.span_apply hx i).symm
  have hby : (by_ i : EuclideanSpace ℂ (Fin N)) = y i :=
    congrArg Subtype.val (Module.Basis.span_apply hy i)
  rw [hM_apply, ← hgi]
  change (f ⟨x i, hxi⟩ : EuclideanSpace ℂ (Fin N)) = y i
  rw [hbx]; dsimp only [f]; rw [Module.Basis.equiv_apply, Equiv.refl_apply, hby]

private lemma eq_zero_of_mem_span_of_inner_eq_zero {N : ℕ} {n : ℕ}
    {q : Fin n → EuclideanSpace ℂ (Fin N)} {d : EuclideanSpace ℂ (Fin N)}
    (hd : d ∈ Submodule.span ℂ (Set.range q))
    (horth : ∀ s : Fin n, inner ℂ (q s) d = 0) : d = 0 := by
  have hall : ∀ u ∈ Submodule.span ℂ (Set.range q), inner ℂ u d = 0 := fun u hu ↦
    Submodule.span_induction (fun _ hmem ↦ by rcases hmem with ⟨s, rfl⟩; exact horth s)
      (inner_zero_left d)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  exact inner_self_eq_zero.mp (hall d hd)

private lemma mgsFinalRes_add_mem_span_eq {N n : ℕ}
    {q : Fin n → EuclideanSpace ℂ (Fin N)} (hq : Orthonormal ℂ q)
    {x r : EuclideanSpace ℂ (Fin N)}
    (hx : x ∈ Submodule.span ℂ (Set.range q))
    (hr : r ∈ (Submodule.span ℂ (Set.range q))ᗮ) :
    InnerProductSpace.mgsFinalRes ℂ q (x + r) = r := by
  set res := InnerProductSpace.mgsFinalRes ℂ q (x + r)
  have hmem : res - r ∈ Submodule.span ℂ (Set.range q) := by
    have hsub : res - r = x - ∑ i : Fin n, InnerProductSpace.mgsCoeff ℂ q (x + r) i • q i := by
      rw [show res = (x + r) - ∑ i : Fin n, InnerProductSpace.mgsCoeff ℂ q (x + r) i • q i from
        InnerProductSpace.mgsFinalRes_eq_sub_sum ℂ q (x + r)]
      abel
    rw [hsub]
    exact Submodule.sub_mem _ hx (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have horth : ∀ s : Fin n, inner ℂ (q s) (res - r) = 0 := fun s ↦ by
    have hq_mem : q s ∈ Submodule.span ℂ (Set.range q) := Submodule.subset_span ⟨s, rfl⟩
    rw [inner_sub_right, InnerProductSpace.inner_mgsFinalRes_eq_zero hq (x + r) s,
      Submodule.inner_right_of_mem_orthogonal hq_mem hr, sub_zero]
  exact sub_eq_zero.mp (eq_zero_of_mem_span_of_inner_eq_zero hmem horth)

private lemma mem_orthogonal_sup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S T : Submodule ℂ E} {x : E} (hS : x ∈ Sᗮ) (hT : x ∈ Tᗮ) : x ∈ (S ⊔ T)ᗮ := by
  intro u hu
  rcases Submodule.mem_sup.mp hu with ⟨s, hs, t, ht, rfl⟩
  rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal hs hS,
    Submodule.inner_right_of_mem_orthogonal ht hT, add_zero]

private lemma mem_orthogonal_span_range {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {q : ι → E} {x : E}
    (hx : ∀ i, inner ℂ (q i) x = 0) : x ∈ (Submodule.span ℂ (Set.range q))ᗮ := by
  intro u hu
  refine Submodule.span_induction (fun _ hmem ↦ ?_) (inner_zero_left x)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
  rcases hmem with ⟨i, rfl⟩; exact hx i

private lemma span_fin_succ_eq_sup {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : ℕ → E) (k : ℕ) :
    Submodule.span ℂ (Set.range fun i : Fin (k + 1) ↦ f i) =
      Submodule.span ℂ (Set.range fun i : Fin k ↦ f i) ⊔ Submodule.span ℂ {f k} := by
  have hrange : (Set.range fun i : Fin (k + 1) ↦ f i) =
      insert (f k) (Set.range fun i : Fin k ↦ f i) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      cases i using Fin.lastCases with
      | last => left; simp
      | cast s => right; exact ⟨s, rfl⟩
    · rintro (rfl | ⟨s, rfl⟩)
      · exact ⟨Fin.last k, rfl⟩
      · exact ⟨s.castSucc, rfl⟩
  rw [hrange, Submodule.span_insert, sup_comm]

private lemma finrank_sup_le {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (S T : Submodule ℂ E) :
    Module.finrank ℂ ↥(S ⊔ T) ≤ Module.finrank ℂ S + Module.finrank ℂ T := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T; omega

end Helpers

/-! ### Section 2: Geometric Sharpness Vectors and FGMRES Attainment Engine -/

section SharpnessCore

private def spanW {N : ℕ} (w : ℕ → EuclideanSpace ℂ (Fin N)) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  Submodule.span ℂ (Set.range fun i : Fin k ↦ w i)

private def spanV {N : ℕ} (v : ℕ → EuclideanSpace ℂ (Fin N)) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  Submodule.span ℂ (Set.range fun i : Fin (k + 1) ↦ v i)

private lemma spanW_zero {N : ℕ} (w : ℕ → EuclideanSpace ℂ (Fin N)) : spanW w 0 = ⊥ := by
  simp [spanW]

private lemma spanW_succ {N : ℕ} (w : ℕ → EuclideanSpace ℂ (Fin N)) (k : ℕ) :
    spanW w (k + 1) = spanW w k ⊔ Submodule.span ℂ {w k} := span_fin_succ_eq_sup w k

private lemma spanV_zero {N : ℕ} (v : ℕ → EuclideanSpace ℂ (Fin N)) :
    spanV v 0 = Submodule.span ℂ {v 0} := by simp [spanV]

private lemma spanV_succ {N : ℕ} (v : ℕ → EuclideanSpace ℂ (Fin N)) (k : ℕ) :
    spanV v (k + 1) = spanV v k ⊔ Submodule.span ℂ {v (k + 1)} := span_fin_succ_eq_sup v (k + 1)

private lemma spanW_mono {N : ℕ} (w : ℕ → EuclideanSpace ℂ (Fin N)) {a b : ℕ} (hab : a ≤ b) :
    spanW w a ≤ spanW w b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨i.castLE hab, rfl⟩

private lemma spanV_mono {N : ℕ} (v : ℕ → EuclideanSpace ℂ (Fin N)) {a b : ℕ} (hab : a ≤ b) :
    spanV v a ≤ spanV v b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨i.castLE (Nat.succ_le_succ hab), rfl⟩

private lemma exists_sharpnessVectors_aux {N : ℕ} (b : EuclideanSpace ℂ (Fin N)) (hb : b ≠ 0)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) {m : ℕ} (hmN : m < N) :
    ∀ k ≤ m, ∃ (v w : ℕ → EuclideanSpace ℂ (Fin N)) (β : ℕ → ℝ),
      v 0 = (‖b‖ : ℂ)⁻¹ • b ∧
      Orthonormal ℂ (fun s : Fin (k + 1) ↦ v s) ∧
      spanV v k ≤ spanW w k ⊔ Submodule.span ℂ {v k - (spanW w k).starProjection (v k)} ∧
      spanW w k ≤ spanV v k ∧
      ‖v k - (spanW w k).starProjection (v k)‖ = Real.sqrt (1 - omegaSeq μ k ^ 2) ∧
      ∀ j < k,
        0 < β j ∧
        w j ∈ spanV v (j + 1) ∧
        InnerProductSpace.mgsFinalRes ℂ (fun s : Fin (j + 1) ↦ v s) (w j) =
          (β j : ℂ) • v (j + 1) ∧
        ‖v j - w j‖ = μ ∧
        v j - w j ∈ (spanW w (j + 1))ᗮ := by
  intro k hk
  induction k with
  | zero =>
    let v0 : EuclideanSpace ℂ (Fin N) := (‖b‖ : ℂ)⁻¹ • b
    have hv0_norm : ‖v0‖ = 1 := norm_smul_inv_norm hb
    refine ⟨fun i ↦ if i = 0 then v0 else 0, 0, 0, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun s ↦ ?_, fun {s t} hst ↦ ?_⟩
      · simp [Fin.eq_zero s, hv0_norm]
      · exfalso
        exact hst (Fin.ext (by omega))
    · simp only [spanV_zero, spanW_zero, Submodule.starProjection_bot, zero_apply,
        sub_zero, bot_sup_eq]
      rfl
    · simp [spanW_zero]
    · simp [spanW_zero, hv0_norm]
    · intro j hj; omega
  | succ k ih =>
    obtain ⟨v, w, β, hv0, hv_orth, hVW, hWV, huk_norm, hlt⟩ := ih (Nat.le_of_succ_le hk)
    let Kk := spanW w k
    let Vk := spanV v k
    let pk := Kk.starProjection (v k)
    let uk := v k - pk
    have hω_nonneg : 0 ≤ omegaSeq μ k := omegaSeq_nonneg hμ0.le k
    have hω_lt : omegaSeq μ k < 1 / Real.sqrt 2 := omegaSeq_lt_inv_sqrt_two hμ0.le hμ1 k
    have hsqrt2_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hω_sq_lt : omegaSeq μ k ^ 2 < 1 / 2 := by nlinarith
    have hrad_gt : 1 / 2 < 1 - omegaSeq μ k ^ 2 := by linarith
    have huk_sq : ‖uk‖ ^ 2 = 1 - omegaSeq μ k ^ 2 := by
      rw [huk_norm, Real.sq_sqrt (by linarith)]
    have hμ_sq_le : μ ^ 2 ≤ 1 / 4 := by nlinarith
    have hdiff_pos : 0 < ‖uk‖ ^ 2 - μ ^ 2 := by linarith
    have huk_pos : 0 < ‖uk‖ := by
      have hsq : 0 < ‖uk‖ ^ 2 := by linarith
      exact norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; linarith
    have huk_ne : uk ≠ 0 := norm_pos_iff.mp huk_pos
    have hfin_sup : Module.finrank ℂ ↥(Kk ⊔ Submodule.span ℂ {uk}) ≤ k + 1 := by
      have hKk : Module.finrank ℂ Kk ≤ k :=
        (finrank_range_le_card (fun i : Fin k ↦ w i)).trans_eq (Fintype.card_fin k)
      have hUk : Module.finrank ℂ (Submodule.span ℂ {uk}) ≤ 1 := (finrank_span_singleton huk_ne).le
      exact (finrank_sup_le Kk (Submodule.span ℂ {uk})).trans (by omega)
    have hfin_lt : Module.finrank ℂ ↥(Kk ⊔ Submodule.span ℂ {uk}) <
        Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) := by
      rw [finrank_euclideanSpace_fin]
      omega
    have hperp_pos : 0 < Module.finrank ℂ (Kk ⊔ Submodule.span ℂ {uk})ᗮ := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (Kk ⊔ Submodule.span ℂ {uk})
      omega
    have hperp_ne : (Kk ⊔ Submodule.span ℂ {uk})ᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hperp_pos
      exact Nat.lt_irrefl 0 hperp_pos
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
    let e2 : EuclideanSpace ℂ (Fin N) := (‖z‖ : ℂ)⁻¹ • z
    have he2_norm : ‖e2‖ = 1 := norm_smul_inv_norm hz_ne
    have he2_mem : e2 ∈ (Kk ⊔ Submodule.span ℂ {uk})ᗮ := Submodule.smul_mem _ _ hz_mem
    have he2_Kk : e2 ∈ Kkᗮ := Submodule.orthogonal_le le_sup_left he2_mem
    have he2_uk : inner ℂ uk e2 = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (le_sup_right (a := Kk) (Submodule.mem_span_singleton_self uk)) he2_mem
    have he2_Vk : e2 ∈ Vkᗮ := Submodule.orthogonal_le hVW he2_mem
    let e1 : EuclideanSpace ℂ (Fin N) := (‖uk‖ : ℂ)⁻¹ • uk
    have he1_norm : ‖e1‖ = 1 := norm_smul_inv_norm huk_ne
    have huk_eq_smul : uk = (‖uk‖ : ℂ) • e1 := by
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr huk_pos.ne'), one_smul]
    have he1_Kk : e1 ∈ Kkᗮ :=
      Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal (K := Kk) (v k))
    have he1_e2 : inner ℂ e1 e2 = 0 := by
      rw [inner_smul_left, he2_uk, mul_zero]
    have he2_e1 : inner ℂ e2 e1 = 0 := by
      rw [← inner_conj_symm, he1_e2, map_zero]
    let α : ℝ := (‖uk‖ ^ 2 - μ ^ 2) / ‖uk‖
    let βk : ℝ := (μ / ‖uk‖) * Real.sqrt (‖uk‖ ^ 2 - μ ^ 2)
    have hα_pos : 0 < α := div_pos hdiff_pos huk_pos
    have hβk_pos : 0 < βk := mul_pos (div_pos hμ0 huk_pos) (Real.sqrt_pos.mpr hdiff_pos)
    let yk : EuclideanSpace ℂ (Fin N) := (α : ℂ) • e1 + (βk : ℂ) • e2
    let wk : EuclideanSpace ℂ (Fin N) := pk + yk
    have hyk_Kk : yk ∈ Kkᗮ :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ he1_Kk) (Submodule.smul_mem _ _ he2_Kk)
    have hyk_sq : ‖yk‖ ^ 2 = α ^ 2 + βk ^ 2 := by
      have horth : inner ℂ ((α : ℂ) • e1) ((βk : ℂ) • e2) = 0 := by
        rw [inner_smul_left, inner_smul_right, he1_e2, mul_zero, mul_zero]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      have hn1 : ‖(α : ℂ) • e1‖ = α := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, he1_norm, mul_one]
      have hn2 : ‖(βk : ℂ) • e2‖ = βk := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβk_pos.le, he2_norm, mul_one]
      simp only [sq] at hpyth ⊢
      rw [hpyth, hn1, hn2]
    have hαβ_eq : α ^ 2 + βk ^ 2 = α * ‖uk‖ := by
      have hsq : Real.sqrt (‖uk‖ ^ 2 - μ ^ 2) ^ 2 = ‖uk‖ ^ 2 - μ ^ 2 :=
        Real.sq_sqrt hdiff_pos.le
      dsimp only [α, βk]
      field_simp [huk_pos.ne']
      nlinarith [hsq]
    have hyk_norm_sq : ‖yk‖ ^ 2 = ‖uk‖ ^ 2 - μ ^ 2 := by
      rw [hyk_sq, hαβ_eq]
      dsimp only [α]
      field_simp [huk_pos.ne']
    have hyk_ne : yk ≠ 0 := by
      intro hyk0
      rw [hyk0, norm_zero, zero_pow two_ne_zero] at hyk_norm_sq
      linarith
    let v' : ℕ → EuclideanSpace ℂ (Fin N) := fun i ↦ if i = k + 1 then e2 else v i
    let w' : ℕ → EuclideanSpace ℂ (Fin N) := fun i ↦ if i = k then wk else w i
    let β' : ℕ → ℝ := fun i ↦ if i = k then βk else β i
    have hv'_prefix : ∀ s ≤ k, v' s = v s := fun s hs ↦ by
      simp [v', show s ≠ k + 1 by omega]
    have hw'_prefix : ∀ i < k, w' i = w i := fun i hi ↦ by
      simp [w', show i ≠ k by omega]
    have hK_eq : spanW w' k = Kk := by
      apply congrArg (Submodule.span ℂ)
      ext x
      simp only [Set.mem_range]
      constructor <;> rintro ⟨i, rfl⟩
      · exact ⟨i, (hw'_prefix i i.isLt).symm⟩
      · exact ⟨i, hw'_prefix i i.isLt⟩
    have hK_succ : spanW w' (k + 1) = Kk ⊔ Submodule.span ℂ {wk} := by
      rw [spanW_succ, hK_eq]
      simp [w']
    have hK_succ_yk : spanW w' (k + 1) = Kk ⊔ Submodule.span ℂ {yk} := by
      rw [hK_succ]
      have hpk : pk ∈ Kk := Submodule.starProjection_apply_mem Kk (v k)
      refine le_antisymm
        (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
        (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
      · exact Submodule.add_mem _ (Submodule.mem_sup_left hpk)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self yk))
      · have hy_eq : yk = wk - pk := by dsimp only [wk]; rw [add_sub_cancel_left]
        rw [hy_eq]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self wk))
          (Submodule.mem_sup_left hpk)
    have hV_eq : spanV v' k = Vk := by
      apply congrArg (Submodule.span ℂ)
      ext x
      simp only [Set.mem_range]
      constructor <;> rintro ⟨i, rfl⟩
      · exact ⟨i, (hv'_prefix i (Nat.lt_succ_iff.mp i.isLt)).symm⟩
      · exact ⟨i, hv'_prefix i (Nat.lt_succ_iff.mp i.isLt)⟩
    have hV_succ : spanV v' (k + 1) = Vk ⊔ Submodule.span ℂ {e2} := by
      rw [spanV_succ, hV_eq]
      simp [v']
    have hv'_orth : Orthonormal ℂ (fun s : Fin (k + 2) ↦ v' s) := by
      refine ⟨fun s ↦ ?_, fun {s t} hst ↦ ?_⟩
      · cases s using Fin.lastCases with
        | last => simp [v', he2_norm]
        | cast s' =>
          have hs' : v' s'.castSucc = v s' := hv'_prefix s' (Nat.lt_succ_iff.mp s'.isLt)
          dsimp only
          rw [hs']
          exact hv_orth.1 s'
      · cases s using Fin.lastCases with
        | last =>
          cases t using Fin.lastCases with
          | last => exact absurd rfl hst
          | cast t' =>
            have ht' : v' t'.castSucc = v t' := hv'_prefix t' (Nat.lt_succ_iff.mp t'.isLt)
            have hv_mem : v t' ∈ Vk := Submodule.subset_span ⟨t', rfl⟩
            have hlast : v' (Fin.last (k + 1)) = e2 := by simp [v']
            dsimp only
            rw [hlast, ht', ← inner_conj_symm,
              Submodule.inner_right_of_mem_orthogonal hv_mem he2_Vk, map_zero]
        | cast s' =>
          cases t using Fin.lastCases with
          | last =>
            have hs' : v' s'.castSucc = v s' := hv'_prefix s' (Nat.lt_succ_iff.mp s'.isLt)
            have hv_mem : v s' ∈ Vk := Submodule.subset_span ⟨s', rfl⟩
            have hlast : v' (Fin.last (k + 1)) = e2 := by simp [v']
            dsimp only
            rw [hs', hlast]
            exact Submodule.inner_right_of_mem_orthogonal hv_mem he2_Vk
          | cast t' =>
            have hne : s' ≠ t' := fun h ↦ hst (congrArg Fin.castSucc h)
            have hs' : v' s'.castSucc = v s' := hv'_prefix s' (Nat.lt_succ_iff.mp s'.isLt)
            have ht' : v' t'.castSucc = v t' := hv'_prefix t' (Nat.lt_succ_iff.mp t'.isLt)
            dsimp only
            rw [hs', ht']
            exact hv_orth.2 hne
    have hwk_mem : wk ∈ spanV v' (k + 1) := by
      rw [hV_succ]
      have hpk_Vk : pk ∈ Vk := hWV (Submodule.starProjection_apply_mem Kk (v k))
      have hvk_Vk : v k ∈ Vk := Submodule.subset_span ⟨Fin.last k, rfl⟩
      have huk_Vk : uk ∈ Vk := Submodule.sub_mem Vk hvk_Vk hpk_Vk
      have he1_Vk : e1 ∈ Vk := Submodule.smul_mem Vk _ huk_Vk
      have hleft : pk + (α : ℂ) • e1 ∈ Vk :=
        Submodule.add_mem Vk hpk_Vk (Submodule.smul_mem Vk _ he1_Vk)
      have hwk_eq : wk = (pk + (α : ℂ) • e1) + (βk : ℂ) • e2 := by
        dsimp only [wk, yk]; abel
      rw [hwk_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hleft)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e2)))
    have hWV' : spanW w' (k + 1) ≤ spanV v' (k + 1) := by
      rw [hK_succ]
      refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwk_mem))
      exact hWV.trans (by rw [hV_succ]; exact le_sup_left)
    let c : ℂ := (βk : ℂ) / ((‖yk‖ ^ 2 : ℝ) : ℂ)
    have hpk1_eq : (spanW w' (k + 1)).starProjection (v' (k + 1)) = c • yk := by
      have hv_last : v' (k + 1) = e2 := by simp [v']
      rw [hv_last]
      refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
      · rw [hK_succ_yk]
        exact Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self yk))
      · rw [hK_succ_yk]
        refine mem_orthogonal_sup (Submodule.sub_mem _ he2_Kk (Submodule.smul_mem _ _ hyk_Kk)) ?_
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hy_e2 : inner ℂ yk e2 = (βk : ℂ) := by
          dsimp only [yk]
          rw [inner_add_left, inner_smul_left, he1_e2, mul_zero, zero_add,
            inner_smul_left, inner_self_eq_norm_sq_to_K, he2_norm]
          simp
        have hy_y : inner ℂ yk yk = ((‖yk‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        have hden : ((‖yk‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
          simpa only [← hyk_norm_sq] using Complex.ofReal_ne_zero.mpr hdiff_pos.ne'
        rw [inner_sub_right, hy_e2, inner_smul_right, hy_y]
        dsimp only [c]
        rw [div_mul_cancel₀ _ hden, sub_self]
    have huk1_norm :
        ‖v' (k + 1) - (spanW w' (k + 1)).starProjection (v' (k + 1))‖ =
          Real.sqrt (1 - omegaSeq μ (k + 1) ^ 2) := by
      have hv_last : v' (k + 1) = e2 := by simp [v']
      have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection e2 (spanW w' (k + 1))
      rw [Submodule.starProjection_orthogonal_val, he2_norm, one_pow] at hpyth
      have hpk_e2 : (spanW w' (k + 1)).starProjection e2 = c • yk := by
        simpa only [hv_last] using hpk1_eq
      rw [hpk_e2] at hpyth
      have hcyk_sq : ‖c • yk‖ ^ 2 = omegaSeq μ (k + 1) ^ 2 := by
        have hcnorm : ‖c‖ = βk / ‖yk‖ ^ 2 := by
          dsimp only [c]
          rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβk_pos.le,
            Real.norm_of_nonneg (sq_nonneg ‖yk‖)]
        have hy_ne : ‖yk‖ ^ 2 ≠ 0 := by linarith [hyk_norm_sq, hdiff_pos]
        have hstep1 : ‖c • yk‖ ^ 2 = βk ^ 2 / ‖yk‖ ^ 2 := by
          rw [norm_smul, hcnorm]
          field_simp [hy_ne]
        rw [hstep1, hyk_norm_sq]
        have hβsq : βk ^ 2 = (μ ^ 2 / ‖uk‖ ^ 2) * (‖uk‖ ^ 2 - μ ^ 2) := by
          dsimp only [βk]
          rw [mul_pow, div_pow, Real.sq_sqrt hdiff_pos.le]
        rw [hβsq, mul_div_cancel_right₀ _ hdiff_pos.ne', huk_sq, omegaSeq_succ, div_pow,
          Real.sq_sqrt (by linarith)]
      have huk1_sq : ‖e2 - c • yk‖ ^ 2 = 1 - omegaSeq μ (k + 1) ^ 2 := by linarith
      rw [hv_last, hpk_e2, ← Real.sqrt_sq (norm_nonneg (e2 - c • yk)), huk1_sq]
    have hVW' : spanV v' (k + 1) ≤
        spanW w' (k + 1) ⊔
          Submodule.span ℂ {v' (k + 1) - (spanW w' (k + 1)).starProjection (v' (k + 1))} := by
      let S := spanW w' (k + 1) ⊔
        Submodule.span ℂ {v' (k + 1) - (spanW w' (k + 1)).starProjection (v' (k + 1))}
      have he2_S : e2 ∈ S := by
        have hv_last : v' (k + 1) = e2 := by simp [v']
        have hsum : e2 = (spanW w' (k + 1)).starProjection (v' (k + 1)) +
            (v' (k + 1) - (spanW w' (k + 1)).starProjection (v' (k + 1))) := by
          rw [hv_last, add_sub_cancel]
        rw [hsum]
        exact Submodule.add_mem S
          (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      have huk_S : uk ∈ S := by
        have hy_S : yk ∈ S := by
          refine Submodule.mem_sup_left ?_
          rw [hK_succ_yk]
          exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self yk)
        let s : ℂ := ((α / ‖uk‖ : ℝ) : ℂ)
        have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hα_pos huk_pos).ne'
        have hyk_u : yk = s • uk + (βk : ℂ) • e2 := by
          rw [huk_eq_smul, smul_smul]
          dsimp only [yk, s]
          push_cast
          have huk_c : (‖uk‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huk_pos.ne'
          rw [div_mul_cancel₀ _ huk_c]
        have huk_eq : uk = s⁻¹ • (yk - (βk : ℂ) • e2) := by
          rw [hyk_u, add_sub_cancel_right, inv_smul_smul₀ hs_ne]
        rw [huk_eq]
        exact Submodule.smul_mem S _ (Submodule.sub_mem S hy_S (Submodule.smul_mem S _ he2_S))
      have hVk_S : Vk ≤ S := by
        refine hVW.trans (sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huk_S)))
        change Kk ≤ S
        rw [← hK_eq]
        exact (spanW_mono w' (Nat.le_succ k)).trans le_sup_left
      rw [hV_succ]
      exact sup_le hVk_S (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he2_S))
    refine ⟨v', w', β', ?_, hv'_orth, hVW', hWV', huk1_norm, fun j hj ↦ ?_⟩
    · simp [v', hv0]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hjk
      · obtain ⟨hbj, hwj, hresj, hnormj, horthj⟩ := hlt j hj_lt
        have hj_ne : j ≠ k := hj_lt.ne
        have hv'_eq : (fun s : Fin (j + 1) ↦ v' s) = fun s : Fin (j + 1) ↦ v s :=
          funext fun s ↦ hv'_prefix s (by omega)
        have hK_j : spanW w' (j + 1) = spanW w (j + 1) := by
          apply congrArg (Submodule.span ℂ)
          ext x
          simp only [Set.mem_range]
          constructor <;> rintro ⟨i, rfl⟩
          · exact ⟨i, (hw'_prefix i (by omega)).symm⟩
          · exact ⟨i, hw'_prefix i (by omega)⟩
        have hV_j : spanV v' (j + 1) = spanV v (j + 1) := by
          apply congrArg (Submodule.span ℂ)
          ext x
          simp only [Set.mem_range]
          constructor <;> rintro ⟨i, rfl⟩
          · exact ⟨i, (hv'_prefix i (by omega)).symm⟩
          · exact ⟨i, hv'_prefix i (by omega)⟩
        refine ⟨by simp [β', hj_ne, hbj], ?_, ?_, ?_, ?_⟩
        · simpa [w', hj_ne, hV_j] using hwj
        · rw [hv'_eq, show w' j = w j from hw'_prefix j hj_lt,
            show β' j = β j from by simp [β', hj_ne],
            hv'_prefix (j + 1) (Nat.succ_le_of_lt hj_lt)]
          exact hresj
        · simpa [v', w', show j ≠ k + 1 by omega, hj_ne] using hnormj
        · simpa [v', w', show j ≠ k + 1 by omega, hj_ne, hK_j] using horthj
      · rw [hjk]
        refine ⟨by simp [β', hβk_pos], by simpa [w'] using hwk_mem, ?_, ?_, ?_⟩
        · have hv'_eq : (fun s : Fin (k + 1) ↦ v' s) = fun s : Fin (k + 1) ↦ v s :=
            funext fun s ↦ hv'_prefix s (Nat.lt_succ_iff.mp s.isLt)
          rw [hv'_eq, show w' k = wk from by simp [w'], show β' k = βk from by simp [β'],
            show v' (k + 1) = e2 from by simp [v']]
          have hleft : pk + (α : ℂ) • e1 ∈ Vk :=
            Submodule.add_mem Vk (hWV (Submodule.starProjection_apply_mem Kk (v k)))
              (Submodule.smul_mem Vk _ (Submodule.smul_mem Vk _
                (Submodule.sub_mem Vk (Submodule.subset_span ⟨Fin.last k, rfl⟩)
                  (hWV (Submodule.starProjection_apply_mem Kk (v k))))))
          have hright : (βk : ℂ) • e2 ∈ Vkᗮ := Submodule.smul_mem _ _ he2_Vk
          rw [show wk = (pk + (α : ℂ) • e1) + (βk : ℂ) • e2 by dsimp only [wk, yk]; abel]
          exact mgsFinalRes_add_mem_span_eq hv_orth hleft hright
        · rw [show v' k = v k from hv'_prefix k (le_refl k),
            show w' k = wk from by simp [w'], show v k - wk = uk - yk by dsimp only [wk, uk]; abel]
          have hdiff_eq : uk - yk = ((‖uk‖ - α : ℝ) : ℂ) • e1 - (βk : ℂ) • e2 := by
            have h1 : uk - yk = ((‖uk‖ : ℂ) • e1) - ((α : ℂ) • e1 + (βk : ℂ) • e2) := by
              conv_lhs => rw [huk_eq_smul]
            rw [h1, sub_add_eq_sub_sub, ← sub_smul]
            push_cast
            rfl
          rw [hdiff_eq]
          have horth : inner ℂ (((‖uk‖ - α : ℝ) : ℂ) • e1) (-((βk : ℂ) • e2)) = 0 := by
            rw [inner_neg_right, inner_smul_left, inner_smul_right, he1_e2, mul_zero, mul_zero,
              neg_zero]
          have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
          have hn1 : ‖((‖uk‖ - α : ℝ) : ℂ) • e1‖ = |‖uk‖ - α| := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, he1_norm, mul_one]
          have hn2 : ‖-((βk : ℂ) • e2)‖ = βk := by
            rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβk_pos.le, he2_norm,
              mul_one]
          have hsq : ‖((‖uk‖ - α : ℝ) : ℂ) • e1 - (βk : ℂ) • e2‖ ^ 2 = μ ^ 2 := by
            have h1 : ‖((‖uk‖ - α : ℝ) : ℂ) • e1 - (βk : ℂ) • e2‖ ^ 2 =
                (‖uk‖ - α) ^ 2 + βk ^ 2 := by
              have hpyth2 :
                  ‖((‖uk‖ - α : ℝ) : ℂ) • e1 - (βk : ℂ) • e2‖ ^ 2 =
                    ‖((‖uk‖ - α : ℝ) : ℂ) • e1‖ ^ 2 + ‖-((βk : ℂ) • e2)‖ ^ 2 := by
                simpa only [sq, sub_eq_add_neg] using hpyth
              rw [hpyth2, hn1, hn2, sq_abs]
            have hrad : Real.sqrt (‖uk‖ ^ 2 - μ ^ 2) ^ 2 = ‖uk‖ ^ 2 - μ ^ 2 :=
              Real.sq_sqrt hdiff_pos.le
            have halg : (‖uk‖ - α) ^ 2 + βk ^ 2 = μ ^ 2 := by
              dsimp only [α, βk]
              rw [mul_pow, div_pow, hrad]
              field_simp [huk_pos.ne']
              ring
            rw [h1, halg]
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hμ0.le]
        · rw [show v' k = v k from hv'_prefix k (le_refl k),
            show w' k = wk from by simp [w'], show v k - wk = uk - yk by dsimp only [wk, uk]; abel,
            hK_succ]
          refine mem_orthogonal_sup
            (Submodule.sub_mem _ (Submodule.sub_starProjection_mem_orthogonal (v k)) hyk_Kk) ?_
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          have hpk_orth : inner ℂ pk (uk - yk) = 0 :=
            Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem Kk (v k))
              (Submodule.sub_mem _ (Submodule.sub_starProjection_mem_orthogonal (v k)) hyk_Kk)
          have hy_uk : inner ℂ yk uk = ((α * ‖uk‖ : ℝ) : ℂ) := by
            have ht1 : inner ℂ ((α : ℂ) • e1) ((‖uk‖ : ℂ) • e1) = ((α * ‖uk‖ : ℝ) : ℂ) := by
              rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he1_norm]
              simp [mul_comm]
            have ht2 : inner ℂ ((βk : ℂ) • e2) ((‖uk‖ : ℂ) • e1) = 0 := by
              rw [inner_smul_left, inner_smul_right, he2_e1, mul_zero, mul_zero]
            calc
              inner ℂ yk uk = inner ℂ ((α : ℂ) • e1 + (βk : ℂ) • e2) ((‖uk‖ : ℂ) • e1) := by
                conv_lhs => rw [huk_eq_smul]
              _ = inner ℂ ((α : ℂ) • e1) ((‖uk‖ : ℂ) • e1) +
                    inner ℂ ((βk : ℂ) • e2) ((‖uk‖ : ℂ) • e1) := inner_add_left _ _ _
              _ = ((α * ‖uk‖ : ℝ) : ℂ) := by rw [ht1, ht2, add_zero]
          have hy_y : inner ℂ yk yk = ((α ^ 2 + βk ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]
            norm_cast
            rw [hyk_sq]
            simp
          dsimp only [wk]
          rw [inner_add_left, hpk_orth, zero_add, inner_sub_right, hy_uk, hy_y, hαβ_eq, sub_self]

private lemma exists_sharpnessVectors {N m : ℕ} (hmN : m < N)
    (b : EuclideanSpace ℂ (Fin N)) (hb : b ≠ 0) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) :
    ∃ (v w : ℕ → EuclideanSpace ℂ (Fin N)) (β : ℕ → ℝ),
      v 0 = (‖b‖ : ℂ)⁻¹ • b ∧
      Orthonormal ℂ (fun s : Fin (m + 1) ↦ v s) ∧
      ∀ j < m,
        0 < β j ∧
        w j ∈ spanV v (j + 1) ∧
        InnerProductSpace.mgsFinalRes ℂ (fun s : Fin (j + 1) ↦ v s) (w j) =
          (β j : ℂ) • v (j + 1) ∧
        ‖v j - w j‖ = μ ∧
        v j - w j ∈ (spanW w (j + 1))ᗮ := by
  obtain ⟨v, w, β, hv0, hv_orth, _, _, _, hlt⟩ :=
    exists_sharpnessVectors_aux b hb hμ0 hμ1 hmN m (le_refl m)
  exact ⟨v, w, β, hv0, hv_orth, hlt⟩

private lemma fgmresZ_toEuclideanLin_eq_sum {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (b x₀ : EuclideanSpace ℂ (Fin N))
    (P : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N))
    (m : ℕ) (y : EuclideanSpace ℂ (Fin m)) :
    (fgmresZ A b x₀ P m).toEuclideanLin y =
      ∑ j : Fin m, y.ofLp j • fgmresZVec A b x₀ P j := by
  apply WithLp.ofLp_injective 2
  ext i
  have hof : (∑ j : Fin m, y.ofLp j • fgmresZVec A b x₀ P j).ofLp i =
      ∑ j : Fin m, y.ofLp j * (fgmresZVec A b x₀ P j).ofLp i := by
    change (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)
      (∑ j : Fin m, y.ofLp j • fgmresZVec A b x₀ P j)) i = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [hof]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, fgmresZ_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma fgmresResidual_succ_eq_smul_precondResidual_of_orthogonal
    {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {b : EuclideanSpace ℂ (Fin N)}
    {P : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N)}
    {k : ℕ} (hunit : IsUnit (fgmresH A b 0 P k))
    (horth : precondResidual A b 0 P k ∈
      (Submodule.span ℂ
        (Set.range fun j : Fin (k + 1) ↦ A.toEuclideanLin (fgmresZVec A b 0 P j)))ᗮ) :
    ‖fgmresResidual A b 0 P (k + 1)‖ =
      ‖ffomResidual A b 0 P k‖ * ‖precondResidual A b 0 P k‖ := by
  obtain ⟨c, hc_eq, hc_norm⟩ := ffomResidual_eq_smul_fgmresVVec_of_isUnit A b 0 P hunit
  let y_tilde : EuclideanSpace ℂ (Fin (k + 1)) :=
    WithLp.toLp 2 fun j : Fin (k + 1) ↦
      Fin.lastCases c (fun s : Fin k ↦ (ffomCoeff A b 0 P k).ofLp s) j
  have hZ_tilde : (fgmresZ A b 0 P (k + 1)).toEuclideanLin y_tilde =
      (fgmresZ A b 0 P k).toEuclideanLin (ffomCoeff A b 0 P k) + c • fgmresZVec A b 0 P k := by
    rw [fgmresZ_toEuclideanLin_eq_sum, fgmresZ_toEuclideanLin_eq_sum, Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun s _ ↦ by simp [y_tilde]
    · simp [y_tilde]
  have hres_tilde : b - A.toEuclideanLin (0 + (fgmresZ A b 0 P (k + 1)).toEuclideanLin y_tilde) =
      c • precondResidual A b 0 P k := by
    rw [hZ_tilde, zero_add, map_add, map_smul,
      ← zero_add ((fgmresZ A b 0 P k).toEuclideanLin (ffomCoeff A b 0 P k)),
      ← ffomIter_def, ← sub_sub, ← ffomResidual_def, hc_eq, precondResidual_def, smul_sub]
  let r_tilde := c • precondResidual A b 0 P k
  let r_FG := fgmresResidual A b 0 P (k + 1)
  let S := Submodule.span ℂ
    (Set.range fun j : Fin (k + 1) ↦ A.toEuclideanLin (fgmresZVec A b 0 P j))
  have hdiff_S : r_tilde - r_FG ∈ S := by
    let ym := Matrix.fgmresCoeff (fgmresRectH A b 0 P (k + 1))
      (‖b - A.toEuclideanLin 0‖ : ℂ)
    have hFG_eq :
        r_FG = b - A.toEuclideanLin (0 + (fgmresZ A b 0 P (k + 1)).toEuclideanLin ym) := by
      dsimp only [r_FG]
      rw [fgmresResidual_def, fgmresIter_def, Matrix.fgmresUpdate_def]
    dsimp only [r_tilde]
    rw [← hres_tilde, hFG_eq]
    have hsub : b - A.toEuclideanLin (0 + (fgmresZ A b 0 P (k + 1)).toEuclideanLin y_tilde) -
        (b - A.toEuclideanLin (0 + (fgmresZ A b 0 P (k + 1)).toEuclideanLin ym)) =
        A.toEuclideanLin ((fgmresZ A b 0 P (k + 1)).toEuclideanLin (ym - y_tilde)) := by
      rw [zero_add, zero_add, map_sub, map_sub]
      abel
    rw [hsub, fgmresZ_toEuclideanLin_eq_sum, map_sum]
    refine Submodule.sum_mem S fun j _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem S _ (Submodule.subset_span ⟨j, rfl⟩)
  have hdiff_orth : r_tilde - r_FG ∈ Sᗮ := by
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ horth) ?_
    intro u hu
    exact fgmresResidual_orthogonal_to_span_AZ A b 0 P (k + 1) u hu
  have heq : r_tilde = r_FG := by
    have h0 : r_tilde - r_FG = 0 := by
      have hinner : inner ℂ (r_tilde - r_FG) (r_tilde - r_FG) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hdiff_S hdiff_orth
      exact inner_self_eq_zero.mp hinner
    exact sub_eq_zero.mp h0
  change ‖r_FG‖ = ‖ffomResidual A b 0 P k‖ * ‖precondResidual A b 0 P k‖
  rw [← heq]
  dsimp only [r_tilde]
  rw [norm_smul, hc_norm]

private lemma sharpness_of_eq {N m : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} {b : EuclideanSpace ℂ (Fin N)} (hb : b ≠ 0)
    {P : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N)}
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    {v w : ℕ → EuclideanSpace ℂ (Fin N)} {β : ℕ → ℝ}
    (hv0 : v 0 = (‖b‖ : ℂ)⁻¹ • b)
    (hv_norm : ∀ j < m, ‖v (j + 1)‖ = 1)
    (hstep : ∀ j < m,
      0 < β j ∧
      InnerProductSpace.mgsFinalRes ℂ (fun s : Fin (j + 1) ↦ v s) (w j) =
        (β j : ℂ) • v (j + 1) ∧
      ‖v j - w j‖ = μ ∧
      v j - w j ∈ (spanW w (j + 1))ᗮ ∧
      A.toEuclideanLin (P j (v j)) = w j) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ‖precondResidual A b 0 P (j - 1)‖ = μ ∧
      IsUnit (fgmresH A b 0 P j) ∧
      ‖fgmresResidual A b 0 P j‖ =
        ‖ffomResidual A b 0 P (j - 1)‖ * ‖precondResidual A b 0 P (j - 1)‖ ∧
      ‖fgmresResidual A b 0 P j‖ =
        omegaSeq μ j * ‖fgmresResidual A b 0 P (j - 1)‖ ∧
      ‖fgmresResidual A b 0 P j‖ =
        ‖fgmresResidual A b 0 P 0‖ *
          (μ ^ ((j : ℝ) / 2) /
            Real.sqrt ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (1 / (2 * μ)))) ∧
      (μ < 1 / 2 →
        ‖fgmresResidual A b 0 P j‖ =
          ‖fgmresResidual A b 0 P 0‖ *
            (μ ^ j *
              Real.sqrt
                ((rPlus μ - rMinus μ) /
                  (rPlus μ ^ (j + 1) - rMinus μ ^ (j + 1))))) := by
  have hr₀ : b - A.toEuclideanLin 0 ≠ 0 := by simpa using hb
  have hv0' : v 0 = (‖b - A.toEuclideanLin 0‖ : ℂ)⁻¹ • (b - A.toEuclideanLin 0) := by
    simpa using hv0
  let z : ℕ → EuclideanSpace ℂ (Fin N) := fun j ↦ P j (v j)
  have hfgmres := fgmresVVec_eq_of_step A b 0 P v z β hv0' (fun _ _ ↦ rfl)
    (fun j hj ↦ (hstep j hj).1) hv_norm (fun j hj ↦ by
      simpa [z, (hstep j hj).2.2.2.2] using (hstep j hj).2.1)
  have hV_eq : ∀ j ≤ m, fgmresVVec A b 0 P j = v j := hfgmres.1
  have hZ_eq : ∀ j < m, fgmresZVec A b 0 P j = z j := fun j hj ↦ (hfgmres.2 j hj).1
  have hsub_eq : ∀ j < m, fgmresSubdiag A b 0 P j = β j := fun j hj ↦ (hfgmres.2 j hj).2
  have hAz_eq : ∀ j < m, A.toEuclideanLin (fgmresZVec A b 0 P j) = w j := fun j hj ↦ by
    rw [hZ_eq j hj]
    exact (hstep j hj).2.2.2.2
  have hprecond : ∀ k < m, ‖precondResidual A b 0 P k‖ = μ := fun k hk ↦ by
    rw [precondResidual_def, hV_eq k hk.le, hAz_eq k hk]
    exact (hstep k hk).2.2.1
  have hind : ∀ j ≤ m,
      IsUnit (fgmresH A b 0 P j) ∧
      0 < ‖fgmresResidual A b 0 P j‖ ∧
      (1 ≤ j →
        ‖fgmresResidual A b 0 P j‖ =
          ‖ffomResidual A b 0 P (j - 1)‖ * ‖precondResidual A b 0 P (j - 1)‖ ∧
        ‖fgmresResidual A b 0 P j‖ = omegaSeq μ j * ‖fgmresResidual A b 0 P (j - 1)‖) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨isUnit_fgmresH_zero A b 0 P, ?_, fun h1 ↦ by omega⟩
      rw [fgmresResidual_zero, map_zero, sub_zero]
      exact norm_pos_iff.mpr hb
    | succ k ih =>
      have hk_lt : k < m := hj
      obtain ⟨hunit_k, hpos_k, hrec_k⟩ := ih (Nat.le_of_succ_le hj)
      have hS_eq :
          Submodule.span ℂ
            (Set.range fun i : Fin (k + 1) ↦ A.toEuclideanLin (fgmresZVec A b 0 P i)) =
            spanW w (k + 1) := by
        apply congrArg (Submodule.span ℂ)
        ext x
        simp only [Set.mem_range]
        constructor <;> rintro ⟨i, rfl⟩
        · exact ⟨i, (hAz_eq i (i.isLt.trans_le hj)).symm⟩
        · exact ⟨i, hAz_eq i (i.isLt.trans_le hj)⟩
      have horth_k : precondResidual A b 0 P k ∈
          (Submodule.span ℂ
            (Set.range fun i : Fin (k + 1) ↦ A.toEuclideanLin (fgmresZVec A b 0 P i)))ᗮ := by
        rw [hS_eq, precondResidual_def, hV_eq k hk_lt.le, hAz_eq k hk_lt]
        exact (hstep k hk_lt).2.2.2.1
      have heq_ffom : ‖fgmresResidual A b 0 P (k + 1)‖ =
          ‖ffomResidual A b 0 P k‖ * ‖precondResidual A b 0 P k‖ :=
        fgmresResidual_succ_eq_smul_precondResidual_of_orthogonal hunit_k horth_k
      have heq_omega : ‖fgmresResidual A b 0 P (k + 1)‖ =
          omegaSeq μ (k + 1) * ‖fgmresResidual A b 0 P k‖ := by
        cases k with
        | zero =>
          rw [heq_ffom, ffomResidual_zero, fgmresResidual_zero, hprecond 0 hk_lt, omegaSeq_one,
            mul_comm]
        | succ r =>
          have h1 := (hrec_k (Nat.succ_pos r)).2
          rw [Nat.add_sub_cancel] at h1
          have hr_ne : ‖fgmresResidual A b 0 P r‖ ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at h1
            linarith
          have hratio :
              ‖fgmresResidual A b 0 P (r + 1)‖ / ‖fgmresResidual A b 0 P r‖ =
                omegaSeq μ (r + 1) := by
            rw [h1]
            exact mul_div_cancel_right₀ _ hr_ne
          have hffom := norm_ffomResidual_eq A b 0 P (Nat.succ_pos r) hunit_k
          rw [Nat.succ_sub_one] at hffom
          have hω_succ : omegaSeq μ (r + 2) = μ / Real.sqrt (1 - omegaSeq μ (r + 1) ^ 2) :=
            omegaSeq_succ μ (r + 1)
          rw [heq_ffom, hffom, hratio, hprecond (r + 1) hk_lt, show r.succ = r + 1 from rfl,
            show r + 1 + 1 = r + 2 from rfl, hω_succ]
          ring
      have hω_pos : 0 < omegaSeq μ (k + 1) := omegaSeq_pos hμ0 hμ1 (Nat.succ_pos k)
      have hω_lt_one : omegaSeq μ (k + 1) < 1 := by
        have h12 : (1 / Real.sqrt 2 : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]
          simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two
        exact (omegaSeq_lt_inv_sqrt_two hμ0.le hμ1 (k + 1)).trans h12
      have hpos_succ : 0 < ‖fgmresResidual A b 0 P (k + 1)‖ := by
        rw [heq_omega]
        exact mul_pos hω_pos hpos_k
      have hlt_succ : ‖fgmresResidual A b 0 P (k + 1)‖ < ‖fgmresResidual A b 0 P k‖ := by
        rw [heq_omega]
        nlinarith
      have hsub_ne : ∀ r < k, fgmresSubdiag A b 0 P r ≠ 0 := fun r hr ↦ by
        rw [hsub_eq r (hr.trans hk_lt)]
        exact (hstep r (hr.trans hk_lt)).1.ne'
      have hunit_succ : IsUnit (fgmresH A b 0 P (k + 1)) :=
        (isUnit_fgmresH_iff_norm_fgmresResidual_lt A b 0 P (Nat.succ_pos k) hr₀
          (by rw [Nat.succ_sub_one]; exact hsub_ne)).mpr
          (by rw [Nat.succ_sub_one]; exact hlt_succ)
      refine ⟨hunit_succ, hpos_succ, fun _ ↦ ?_⟩
      simpa only [Nat.add_sub_cancel] using ⟨heq_ffom, heq_omega⟩
  have hprod : ∀ j ≤ m,
      ‖fgmresResidual A b 0 P j‖ =
        ‖fgmresResidual A b 0 P 0‖ * ∏ i ∈ Finset.Icc 1 j, omegaSeq μ i := by
    intro j hj
    induction j with
    | zero => simp
    | succ k ih =>
      have hk_eq := ((hind (k + 1) hj).2.2 (Nat.succ_pos k)).2
      rw [Nat.add_sub_cancel] at hk_eq
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), hk_eq, ih (Nat.le_of_succ_le hj)]
      ring
  intro j hj1 hjm
  obtain ⟨hunit_j, _, hrec_j⟩ := hind j hjm
  obtain ⟨hffom_j, hω_j⟩ := hrec_j hj1
  have hcheb_j : ‖fgmresResidual A b 0 P j‖ =
      ‖fgmresResidual A b 0 P 0‖ *
        (μ ^ ((j : ℝ) / 2) /
          Real.sqrt ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (1 / (2 * μ)))) := by
    rw [hprod j hjm, prod_omegaSeq_eq_div_sqrt_chebU hμ0 hμ1 j]
  refine ⟨hprecond (j - 1) (by omega), hunit_j, hffom_j, hω_j, hcheb_j, fun hμ_lt ↦ ?_⟩
  rw [hprod j hjm, prod_omegaSeq_eq_mul_sqrt_rPlus_rMinus hμ0.le hμ_lt j]

end SharpnessCore

/-! ### Section 3: Main Sharpness Theorems -/

section MainSharpness

/-- **Sharpness of the Flexible GMRES convergence bounds for general preconditioners**: for any
`1 ≤ m < N`, invertible matrix `A`, nonzero `b`, and contraction factor `0 < μ ≤ 1 / 2`, there
exists a sequence of invertible matrix preconditioners `M_j` (`P := matrixPrecondSolver M`)
satisfying `‖r_j^P‖ = μ`, `IsUnit (H_j)`, and exact equality in the FGMRES–FFOM bound, the
`ω_j` recurrence bound, the Chebyshev bound, and (when `μ < 1 / 2`) the characteristic-root bound
for all `1 ≤ j ≤ m`. -/
theorem sharpness_general {N m : ℕ} : 1 ≤ m → m < N →
    ∀ {A : Matrix (Fin N) (Fin N) ℂ}, IsUnit A →
    ∀ (b : EuclideanSpace ℂ (Fin N)), b ≠ 0 →
    ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 / 2 →
    ∃ M : ℕ → Matrix (Fin N) (Fin N) ℂ, (∀ j, IsUnit (M j)) ∧
      let P := matrixPrecondSolver M
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        ‖precondResidual A b 0 P (j - 1)‖ = μ ∧
        IsUnit (fgmresH A b 0 P j) ∧
        ‖fgmresResidual A b 0 P j‖ =
          ‖ffomResidual A b 0 P (j - 1)‖ * ‖precondResidual A b 0 P (j - 1)‖ ∧
        ‖fgmresResidual A b 0 P j‖ =
          omegaSeq μ j * ‖fgmresResidual A b 0 P (j - 1)‖ ∧
        ‖fgmresResidual A b 0 P j‖ =
          ‖fgmresResidual A b 0 P 0‖ *
            (μ ^ ((j : ℝ) / 2) /
              Real.sqrt ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (1 / (2 * μ)))) ∧
        (μ < 1 / 2 →
          ‖fgmresResidual A b 0 P j‖ =
            ‖fgmresResidual A b 0 P 0‖ *
              (μ ^ j *
                Real.sqrt
                  ((rPlus μ - rMinus μ) /
                    (rPlus μ ^ (j + 1) - rMinus μ ^ (j + 1))))) := by
  intro _hm hmN A hA b hb μ hμ0 hμ1
  obtain ⟨v, w, β, hv0, hv_orth, hlt⟩ := exists_sharpnessVectors hmN b hb hμ0 hμ1
  have hM_step : ∀ j : ℕ, ∃ Mj : Matrix (Fin N) (Fin N) ℂ,
      IsUnit Mj ∧ (j < m → A.toEuclideanLin (Mj⁻¹.toEuclideanLin (v j)) = w j) := by
    intro j
    by_cases hj : j < m
    · obtain ⟨hβ_pos, _, hres_j, _, _⟩ := hlt j hj
      have hw_ne : w j ≠ 0 := by
        intro hw0
        have hres0 : InnerProductSpace.mgsFinalRes ℂ (fun s : Fin (j + 1) ↦ v s) (w j) = 0 := by
          have hz_res : ∀ s : Fin (j + 2),
              InnerProductSpace.mgsRes ℂ (fun t : Fin (j + 1) ↦ v t) 0 s = 0 := by
            intro s
            induction s using Fin.induction with
            | zero => simp
            | succ i hi =>
              rw [InnerProductSpace.mgsRes_succ, InnerProductSpace.mgsCoeff_def, hi,
                inner_zero_right, zero_smul, sub_zero]
          rw [hw0, InnerProductSpace.mgsFinalRes_def]
          exact hz_res (Fin.last (j + 1))
        rw [hres0] at hres_j
        have hv_norm1 : ‖v (j + 1)‖ = 1 := hv_orth.1 ⟨j + 1, by omega⟩
        have hnorm0 : ‖(β j : ℂ) • v (j + 1)‖ = 0 := by rw [← hres_j, norm_zero]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le, hv_norm1,
          mul_one] at hnorm0
        exact hβ_pos.ne' hnorm0
      let zj := A⁻¹.toEuclideanLin (w j)
      have hzj_ne : zj ≠ 0 := by
        intro hz0
        apply hw_ne
        calc
          w j = A.toEuclideanLin zj := (inv_toEuclideanLin_apply hA (w j)).2.symm
          _ = 0 := by rw [hz0, map_zero]
      have hvj_ne : v j ≠ 0 := by
        have hnorm1 : ‖v j‖ = 1 := hv_orth.1 ⟨j, by omega⟩
        exact norm_ne_zero_iff.mp (by rw [hnorm1]; exact one_ne_zero)
      have hli_z : LinearIndependent ℂ (fun _ : Fin 1 ↦ zj) :=
        linearIndependent_unique_iff.mpr hzj_ne
      have hli_v : LinearIndependent ℂ (fun _ : Fin 1 ↦ v j) :=
        linearIndependent_unique_iff.mpr hvj_ne
      obtain ⟨Mj, hMj_unit, hMj_eq⟩ := exists_isUnit_matrix_toEuclideanLin_eq hli_z hli_v
      refine ⟨Mj, hMj_unit, fun _ ↦ ?_⟩
      have hinv_z : Mj⁻¹.toEuclideanLin (v j) = zj := by
        rw [← hMj_eq 0, (inv_toEuclideanLin_apply hMj_unit zj).1]
      rw [hinv_z]
      exact (inv_toEuclideanLin_apply hA (w j)).2
    · exact ⟨1, isUnit_one, fun hlt' ↦ absurd hlt' hj⟩
  choose M hM_unit hM_eq using hM_step
  refine ⟨M, hM_unit, ?_⟩
  dsimp only
  refine sharpness_of_eq hb hμ0 hμ1 (w := w) (β := β) hv0
    (fun j hj ↦ hv_orth.1 ⟨j + 1, by omega⟩) (fun j hj ↦ ?_)
  obtain ⟨hβj, _, hresj, hnormj, horthj⟩ := hlt j hj
  refine ⟨hβj, hresj, hnormj, horthj, ?_⟩
  rw [matrixPrecondSolver_apply]
  exact hM_eq j hj

/-- **Sharpness for `FGMRES-GMRES(k)`**: for any `0 < μ ≤ 1 / 2`, positive integers `m, k` with
`m * k < N`, and nonzero right-hand side `b`, there exists an invertible matrix `A` such that
running FGMRES with `k`-step GMRES preconditioning (`fun _ v ↦ A.gmresIterate v 0 k`) satisfies
`‖r_j^P‖ = μ`, `IsUnit (H_j)`, and equality in the FGMRES–FFOM bound, the `ω_j` recurrence bound,
the Chebyshev bound, and (when `μ < 1 / 2`) the characteristic-root bound for all `1 ≤ j ≤ m`. -/
theorem sharpness_gmres {N m k : ℕ} : 1 ≤ m → 1 ≤ k → m * k < N →
    ∀ (b : EuclideanSpace ℂ (Fin N)), b ≠ 0 →
    ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 / 2 →
    ∃ A : Matrix (Fin N) (Fin N) ℂ, IsUnit A ∧
      let P : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N) :=
        fun _ v ↦ A.gmresIterate v 0 k
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        ‖precondResidual A b 0 P (j - 1)‖ = μ ∧
        IsUnit (fgmresH A b 0 P j) ∧
        ‖fgmresResidual A b 0 P j‖ =
          ‖ffomResidual A b 0 P (j - 1)‖ * ‖precondResidual A b 0 P (j - 1)‖ ∧
        ‖fgmresResidual A b 0 P j‖ =
          omegaSeq μ j * ‖fgmresResidual A b 0 P (j - 1)‖ ∧
        ‖fgmresResidual A b 0 P j‖ =
          ‖fgmresResidual A b 0 P 0‖ *
            (μ ^ ((j : ℝ) / 2) /
              Real.sqrt ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (1 / (2 * μ)))) ∧
        (μ < 1 / 2 →
          ‖fgmresResidual A b 0 P j‖ =
            ‖fgmresResidual A b 0 P 0‖ *
              (μ ^ j *
                Real.sqrt
                  ((rPlus μ - rMinus μ) /
                    (rPlus μ ^ (j + 1) - rMinus μ ^ (j + 1))))) := by
  intro _hm hk hmk b hb μ hμ0 hμ1
  have hmN : m < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right m hk) hmk
  obtain ⟨v, w, β, hv0, hv_orth, hlt⟩ := exists_sharpnessVectors hmN b hb hμ0 hμ1
  have hw_li : LinearIndependent ℂ (fun j : Fin m ↦ w j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hS_ne : S.Nonempty := by
      rcases hne with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ := S.max' hS_ne
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hc_gt : ∀ i : Fin m, j₀ < i → c i = 0 := fun i hi ↦ by
      by_contra hci
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      exact absurd (Finset.le_max' S i hi_mem) (not_le_of_gt hi)
    let vj1 : EuclideanSpace ℂ (Fin N) := v (j₀.1 + 1)
    have hinner_sum : inner ℂ vj1 (∑ i : Fin m, c i • w i) = 0 := by
      rw [hc, inner_zero_right]
    have hinner_i : ∀ i : Fin m, i ≠ j₀ → inner ℂ vj1 (c i • w i) = 0 := fun i hi ↦ by
      rcases lt_or_gt_of_ne hi with hlt_i | hgt_i
      · have hwi_mem : w i ∈ spanV v (i.1 + 1) := (hlt i.1 i.isLt).2.1
        have hvj_orth : vj1 ∈ (spanV v (i.1 + 1))ᗮ := by
          refine mem_orthogonal_span_range fun s ↦ ?_
          have hs_ne : (s : ℕ) ≠ j₀.1 + 1 := by
            have : i.1 + 1 ≤ j₀.1 := hlt_i
            omega
          exact hv_orth.2 (Fin.mk.inj.mt (by intro h; exact hs_ne h) :
            (⟨s.1, by omega⟩ : Fin (m + 1)) ≠ ⟨j₀.1 + 1, by omega⟩)
        rw [inner_smul_right, ← inner_conj_symm,
          Submodule.inner_right_of_mem_orthogonal hwi_mem hvj_orth, map_zero, mul_zero]
      · rw [hc_gt i hgt_i, zero_smul, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single j₀ (fun i _ hi ↦ hinner_i i hi)
      (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem), inner_smul_right] at hinner_sum
    have hvw_j0 : inner ℂ vj1 (w j₀) = (β j₀ : ℂ) := by
      have hexp := InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes ℂ
        (fun s : Fin (j₀.1 + 1) ↦ v s) (w j₀)
      rw [(hlt j₀.1 j₀.isLt).2.2.1] at hexp
      conv_lhs => rw [hexp]
      rw [inner_add_right, inner_sum]
      have hsum0 : ∑ s : Fin (j₀.1 + 1),
          inner ℂ vj1 (InnerProductSpace.mgsCoeff ℂ (fun t : Fin (j₀.1 + 1) ↦ v t) (w j₀) s •
            v s) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [inner_smul_right]
        have hs_ne : (⟨j₀.1 + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨s.1, by omega⟩ := by
          intro h
          have : j₀.1 + 1 = s.1 := congrArg Fin.val h
          omega
        rw [hv_orth.2 hs_ne, mul_zero]
      rw [hsum0, zero_add, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hv_orth.1 ⟨j₀.1 + 1, by omega⟩]
      simp
    rw [hvw_j0, mul_eq_zero] at hinner_sum
    exact hinner_sum.elim hj₀_ne (Complex.ofReal_ne_zero.mpr (hlt j₀.1 j₀.isLt).1.ne')
  let S : Set (Fin N) := {i : Fin N | (i : ℕ) < m + 1}
  let vInit : Fin N → EuclideanSpace ℂ (Fin N) := fun i ↦ if (i : ℕ) < m + 1 then v i else 0
  have hvInit_orth : Orthonormal ℂ (S.domRestrict vInit) := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun {a b'} hab ↦ ?_⟩
    · have hi' : (i : ℕ) < m + 1 := hi
      change ‖vInit i‖ = 1
      simp only [vInit, hi', ↓reduceIte]
      exact hv_orth.1 ⟨i.1, hi'⟩
    · have ha' : (a.1 : ℕ) < m + 1 := a.2
      have hb' : (b'.1 : ℕ) < m + 1 := b'.2
      change inner ℂ (vInit a.1) (vInit b'.1) = 0
      simp only [vInit, ha', hb', ↓reduceIte]
      have hne : (⟨a.1.1, ha'⟩ : Fin (m + 1)) ≠ ⟨b'.1.1, hb'⟩ := fun h ↦ by
        have hval : a.1.1 = b'.1.1 := congrArg (Fin.val : Fin (m + 1) → ℕ) h
        exact hab (Subtype.ext (Fin.ext hval))
      exact hv_orth.2 hne
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = Fintype.card (Fin N) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b₀, hb₀_ext⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hvInit_orth
  have hb₀_v : ∀ s : Fin (m + 1), b₀ ⟨s.1, lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt hmN)⟩ = v s :=
    fun s ↦ by
      have hs : (⟨s.1, lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt hmN)⟩ : Fin N) ∈ S := s.isLt
      have h := hb₀_ext _ hs
      dsimp only [vInit] at h
      split_ifs at h with hlt'
      · exact h
      · exact absurd s.isLt hlt'
  have hm_mul_le : m + 1 + m * (k - 1) ≤ N := by
    have : m + 1 + m * (k - 1) = m * k + 1 := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      calc
        m + 1 + m * (k - 1) = m * (k - 1) + m + 1 := by ring
        _ = m * ((k - 1) + 1) + 1 := by ring
        _ = m * k + 1 := by rw [← hk_eq]
    omega
  let idxD (j : Fin m) (i : Fin (k - 1)) : Fin N :=
    ⟨m + 1 + j.1 * (k - 1) + i.1, by
      have h1 : j.1 * (k - 1) + i.1 < m * (k - 1) := by
        calc
          j.1 * (k - 1) + i.1 < j.1 * (k - 1) + (k - 1) := Nat.add_lt_add_left i.isLt _
          _ = (j.1 + 1) * (k - 1) := by ring
          _ ≤ m * (k - 1) := Nat.mul_le_mul_right _ j.isLt
      omega⟩
  have hidxD_inj : ∀ j₁ i₁ j₂ i₂, idxD j₁ i₁ = idxD j₂ i₂ → j₁ = j₂ ∧ i₁ = i₂ := by
    intro j₁ i₁ j₂ i₂ heq
    have hval : m + 1 + j₁.1 * (k - 1) + i₁.1 = m + 1 + j₂.1 * (k - 1) + i₂.1 :=
      congrArg Fin.val heq
    have hmul : j₁.1 * (k - 1) + i₁.1 = j₂.1 * (k - 1) + i₂.1 := by omega
    have hj_eq : j₁.1 = j₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hle : (j₁.1 + 1) * (k - 1) ≤ j₂.1 * (k - 1) := Nat.mul_le_mul_right _ hlt'
        nlinarith [i₁.isLt]
      · have hle : (j₂.1 + 1) * (k - 1) ≤ j₁.1 * (k - 1) := Nat.mul_le_mul_right _ hgt'
        nlinarith [i₂.isLt]
    have hi_eq : i₁.1 = i₂.1 := by nlinarith
    exact ⟨Fin.ext hj_eq, Fin.ext hi_eq⟩
  let d : Fin m → Fin (k - 1) → EuclideanSpace ℂ (Fin N) := fun j i ↦ b₀ (idxD j i)
  have hd_orth_v : ∀ (j : Fin m) (i : Fin (k - 1)) (s : Fin (m + 1)),
      inner ℂ (d j i) (v s) = 0 := fun j i s ↦ by
    rw [← hb₀_v s]
    apply b₀.inner_eq_zero
    intro heq
    have hval : m + 1 + j.1 * (k - 1) + i.1 = s.1 := congrArg Fin.val heq
    omega
  have hd_orth_spanV : ∀ (j : Fin m) (i : Fin (k - 1)) (r : ℕ), r ≤ m →
      d j i ∈ (spanV v r)ᗮ := fun j i r hr ↦ by
    refine mem_orthogonal_span_range fun s ↦ ?_
    rw [← inner_conj_symm, hd_orth_v j i ⟨s.1, by omega⟩, map_zero]
  let idxX : Fin m × Fin k → Fin N := fun p ↦
    match p.2 with
    | ⟨0, _⟩ => ⟨p.1.1, lt_trans p.1.isLt hmN⟩
    | ⟨i + 1, hi⟩ => idxD p.1 ⟨i, by omega⟩
  have hidxX_inj : Function.Injective idxX := by
    rintro ⟨j₁, ⟨_ | i₁, hi₁⟩⟩ ⟨j₂, ⟨_ | i₂, hi₂⟩⟩ heq
    · have hval : j₁.1 = j₂.1 := congrArg (Fin.val : Fin N → ℕ) heq
      ext <;> simp [hval]
    · have hval : j₁.1 = m + 1 + j₂.1 * (k - 1) + i₂ := congrArg (Fin.val : Fin N → ℕ) heq
      omega
    · have hval : m + 1 + j₁.1 * (k - 1) + i₁ = j₂.1 := congrArg (Fin.val : Fin N → ℕ) heq
      omega
    · obtain ⟨hj, hi⟩ := hidxD_inj j₁ ⟨i₁, by omega⟩ j₂ ⟨i₂, by omega⟩ heq
      have hj' : j₁.1 = j₂.1 := congrArg Fin.val hj
      have hi' : i₁ = i₂ := congrArg Fin.val hi
      ext <;> simp [hj', hi']
  let Xfun : Fin m × Fin k → EuclideanSpace ℂ (Fin N) := fun p ↦ b₀ (idxX p)
  have hXfun_zero : ∀ j : Fin m, Xfun (j, ⟨0, hk⟩) = v j := fun j ↦ by
    dsimp only [Xfun, idxX]
    exact hb₀_v ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩
  let Yfun : Fin m × Fin k → EuclideanSpace ℂ (Fin N) := fun p ↦
    if h : p.2.1 + 1 < k then d p.1 ⟨p.2.1, by omega⟩ else w p.1
  have hX_orth : Orthonormal ℂ Xfun := b₀.orthonormal.comp idxX hidxX_inj
  have hX_li : LinearIndependent ℂ Xfun := hX_orth.linearIndependent
  have hY_li : LinearIndependent ℂ Yfun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨j₀, i₀⟩
    have hc_lt : ∀ (j' : Fin m) (i' : Fin k), i'.1 + 1 < k → c (j', i') = 0 := by
      intro j' i' hi'
      have hi'_lt : i'.1 < k - 1 := by omega
      have hd_orth_Y : ∀ q : Fin m × Fin k, q ≠ (j', i') →
          inner ℂ (d j' ⟨i'.1, hi'_lt⟩) (Yfun q) = 0 := by
        rintro ⟨jq, iq⟩ hne
        dsimp only [Yfun]
        split_ifs with hiq
        · apply b₀.inner_eq_zero
          intro heq
          obtain ⟨hj, hi⟩ := hidxD_inj j' ⟨i'.1, hi'_lt⟩ jq ⟨iq.1, by omega⟩ heq
          exact hne (Prod.ext hj.symm (Fin.ext (congrArg Fin.val hi).symm))
        · have hw_mem : w jq ∈ spanV v m := spanV_mono v (Nat.succ_le_of_lt jq.isLt)
            (hlt jq.1 jq.isLt).2.1
          rw [← inner_conj_symm,
            Submodule.inner_right_of_mem_orthogonal hw_mem
              (hd_orth_spanV j' ⟨i'.1, hi'_lt⟩ m (le_refl m)),
            map_zero]
      have hinner :
          inner ℂ (d j' ⟨i'.1, hi'_lt⟩) (∑ q : Fin m × Fin k, c q • Yfun q) = 0 := by
        rw [hc, inner_zero_right]
      rw [inner_sum, Finset.sum_eq_single (j', i') (fun q _ hq ↦ by
        rw [inner_smul_right, hd_orth_Y q hq, mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem), inner_smul_right] at hinner
      have hY_self : Yfun (j', i') = d j' ⟨i'.1, hi'_lt⟩ := by
        simp only [Yfun, hi', ↓reduceDIte]
      rw [hY_self, inner_self_eq_norm_sq_to_K, b₀.norm_eq_one] at hinner
      simpa using hinner
    by_cases hi₀ : i₀.1 + 1 < k
    · exact hc_lt j₀ i₀ hi₀
    · have hc_sum : ∑ j : Fin m, c (j, ⟨k - 1, by omega⟩) • w j = 0 := by
        rw [← hc]
        symm
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
        · have hnot : ¬ ((⟨k - 1, by omega⟩ : Fin k).1 + 1 < k) := by dsimp; omega
          simp only [Yfun, hnot, ↓reduceDIte]
        · intro i _ hi_ne
          have hilt : i.1 + 1 < k := by
            have hne_val : i.1 ≠ k - 1 := fun h ↦ hi_ne (Fin.ext h)
            omega
          rw [hc_lt j i hilt, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hi₀_eq : i₀ = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi₀_eq]
      exact (Fintype.linearIndependent_iff.mp hw_li) (fun j ↦ c (j, ⟨k - 1, by omega⟩)) hc_sum j₀
  obtain ⟨A, hA_unit, hA_eq⟩ := exists_isUnit_matrix_toEuclideanLin_eq hX_li hY_li
  refine ⟨A, hA_unit, ?_⟩
  have hpow_lt : ∀ (j : Fin m) (r : ℕ) (hr : r < k),
      (A.toEuclideanLin ^ r) (v j) = Xfun (j, ⟨r, hr⟩) := by
    intro j r
    induction r with
    | zero =>
      intro hr
      rw [pow_zero]
      change v j = Xfun (j, ⟨0, hr⟩)
      exact (hXfun_zero j).symm
    | succ r ih =>
      intro hr
      have hr' : r < k := Nat.lt_of_succ_lt hr
      rw [pow_succ']
      change A.toEuclideanLin ((A.toEuclideanLin ^ r) (v j)) = _
      rw [ih hr', hA_eq (j, ⟨r, hr'⟩)]
      simp only [Yfun, hr, ↓reduceDIte]
      rfl
  have hgmres_eq : ∀ j : Fin m, A.toEuclideanLin (A.gmresIterate (v j) 0 k) = w j := by
    intro j
    rw [Matrix.gmresIterate_def]
    simp only [map_zero, sub_zero, zero_add]
    rw [(inv_toEuclideanLin_apply hA_unit _).2]
    let W := (Module.End.krylovSubspace A.toEuclideanLin (v j) k).map A.toEuclideanLin
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · have hk1 : k - 1 < k := by omega
      have hmem_K : (A.toEuclideanLin ^ (k - 1)) (v j) ∈
          Module.End.krylovSubspace A.toEuclideanLin (v j) k :=
        Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin (v j) hk1
      have hAw : A.toEuclideanLin ((A.toEuclideanLin ^ (k - 1)) (v j)) = w j := by
        rw [hpow_lt j (k - 1) hk1, hA_eq (j, ⟨k - 1, hk1⟩)]
        have hnot : ¬ (k - 1 + 1 < k) := by omega
        simp only [Yfun, hnot, ↓reduceDIte]
      rw [← hAw]
      exact Submodule.mem_map_of_mem hmem_K
    · have hW_span : W = Submodule.span ℂ
          (Set.range fun r : Fin k ↦ A.toEuclideanLin ((A.toEuclideanLin ^ (r : ℕ)) (v j))) := by
        dsimp only [W]
        rw [Module.End.krylovSubspace_def, Submodule.map_span]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
          exact ⟨⟨r, hr⟩, rfl⟩
        · rintro ⟨r, rfl⟩
          exact ⟨(A.toEuclideanLin ^ (r : ℕ)) (v j), ⟨r.1, r.isLt, rfl⟩, rfl⟩
      change v j - w j ∈ Wᗮ
      rw [hW_span]
      refine mem_orthogonal_span_range fun r ↦ ?_
      rw [hpow_lt j r.1 r.isLt, hA_eq (j, r)]
      dsimp only [Yfun]
      split_ifs with hr_lt
      · have hvw_mem : v j - w j ∈ spanV v m := by
          have hv_mem : v j ∈ spanV v m :=
            Submodule.subset_span ⟨⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, rfl⟩
          have hw_mem : w j ∈ spanV v m :=
            spanV_mono v (Nat.succ_le_of_lt j.isLt) (hlt j.1 j.isLt).2.1
          exact Submodule.sub_mem _ hv_mem hw_mem
        rw [← inner_conj_symm,
          Submodule.inner_right_of_mem_orthogonal hvw_mem
            (hd_orth_spanV j ⟨r.1, by omega⟩ m (le_refl m)),
          map_zero]
      · have hwj_mem : w j ∈ spanW w (j.1 + 1) := Submodule.subset_span ⟨Fin.last j.1, rfl⟩
        have hvw_orth : v j - w j ∈ (spanW w (j.1 + 1))ᗮ := (hlt j.1 j.isLt).2.2.2.2
        exact Submodule.inner_right_of_mem_orthogonal hwj_mem hvw_orth
  dsimp only
  refine sharpness_of_eq hb hμ0 hμ1 (w := w) (β := β) hv0
    (fun j hj ↦ hv_orth.1 ⟨j + 1, by omega⟩) (fun j hj ↦ ?_)
  obtain ⟨hβj, _, hresj, hnormj, horthj⟩ := hlt j hj
  exact ⟨hβj, hresj, hnormj, horthj, hgmres_eq ⟨j, hj⟩⟩

end MainSharpness

/-! ### Section 4: Matrix-Preconditioner Conjecture and Auxiliary Counterexamples -/

section ConjectureAndErrata

/-- Open sharpness conjecture from Section 4 of Güttel and Nyman (2026): for every `0 < μ ≤ 1 / 2`,
every `b ≠ 0`, and every sequence of invertible preconditioner matrices `(M_j)`, there exists an
invertible matrix `A` attaining the Chebyshev bound with `‖r_j^P‖ ≤ μ` for all `1 ≤ j < N`. -/
def MatrixPrecondSharpnessConjecture : Prop :=
  ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 / 2 →
    ∀ (b : EuclideanSpace ℂ (Fin N)), b ≠ 0 →
    ∀ (M : ℕ → Matrix (Fin N) (Fin N) ℂ), (∀ j, IsUnit (M j)) →
      ∃ A : Matrix (Fin N) (Fin N) ℂ, IsUnit A ∧
        ∀ j : ℕ, 1 ≤ j → j < N →
          ‖precondResidual A b 0 (matrixPrecondSolver M) (j - 1)‖ ≤ μ ∧
            ‖fgmresResidual A b 0 (matrixPrecondSolver M) j‖ =
              ‖fgmresResidual A b 0 (matrixPrecondSolver M) 0‖ *
                (μ ^ ((j : ℝ) / 2) /
                  Real.sqrt ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (1 / (2 * μ))))

/-- Definitional characterization of `MatrixPrecondSharpnessConjecture`. -/
theorem matrixPrecondSharpnessConjecture_def :
    MatrixPrecondSharpnessConjecture ↔
      ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 / 2 →
        ∀ (b : EuclideanSpace ℂ (Fin N)), b ≠ 0 →
        ∀ (M : ℕ → Matrix (Fin N) (Fin N) ℂ), (∀ j, IsUnit (M j)) →
          ∃ A : Matrix (Fin N) (Fin N) ℂ, IsUnit A ∧
            ∀ j : ℕ, 1 ≤ j → j < N →
              ‖precondResidual A b 0 (matrixPrecondSolver M) (j - 1)‖ ≤ μ ∧
                ‖fgmresResidual A b 0 (matrixPrecondSolver M) j‖ =
                  ‖fgmresResidual A b 0 (matrixPrecondSolver M) 0‖ *
                    (μ ^ ((j : ℝ) / 2) /
                      Real.sqrt ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (1 / (2 * μ)))) := by
  rfl

/-- Concrete `N = 2`, `m = 1`, `μ = 1 / 2` counterexample showing that the literal
characteristic-root formula in the explicit FGMRES residual bound collapses to `0 / 0 = 0` at
`μ = 1 / 2` while the actual FGMRES residual norm is strictly positive (`1 / 2`). -/
theorem explicit_bound_counterexample_at_half :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b : EuclideanSpace ℂ (Fin 2))
      (M : ℕ → Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit A ∧ b ≠ 0 ∧ (∀ j, IsUnit (M j)) ∧
      let P := matrixPrecondSolver M
      let μ : ℝ := 1 / 2
      ‖precondResidual A b 0 P 0‖ ≤ μ ∧
      0 < ‖fgmresResidual A b 0 P 1‖ ∧
      ‖fgmresResidual A b 0 P 0‖ * μ ^ (1 : ℕ) *
        (Real.sqrt (1 - 4 * μ ^ 2) /
          (((1 + Real.sqrt (1 - 4 * μ ^ 2)) / 2) ^ (1 + 1) -
            ((1 - Real.sqrt (1 - 4 * μ ^ 2)) / 2) ^ (1 + 1))) ^ (1 / 2 : ℝ) = 0 ∧
      ¬ (‖fgmresResidual A b 0 P 1‖ ≤
        ‖fgmresResidual A b 0 P 0‖ * μ ^ (1 : ℕ) *
          (Real.sqrt (1 - 4 * μ ^ 2) /
            (((1 + Real.sqrt (1 - 4 * μ ^ 2)) / 2) ^ (1 + 1) -
              ((1 - Real.sqrt (1 - 4 * μ ^ 2)) / 2) ^ (1 + 1))) ^ (1 / 2 : ℝ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hb : b ≠ 0 := by
    intro h0
    have h := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    simp [b] at h
  obtain ⟨M, hM_unit, hsharp⟩ :=
    sharpness_general (N := 2) (m := 1) (le_refl 1) (by decide) isUnit_one b hb
      (μ := 1 / 2) (by norm_num) (le_refl _)
  obtain ⟨hP, -, -, hω, -, -⟩ := hsharp 1 (le_refl 1) (le_refl 1)
  have hr0_norm : ‖fgmresResidual A b 0 (matrixPrecondSolver M) 0‖ = 1 := by
    simp [A, b]
  have hr1_pos : 0 < ‖fgmresResidual A b 0 (matrixPrecondSolver M) 1‖ := by
    rw [hω, Nat.sub_self, hr0_norm, omegaSeq_one, mul_one]
    norm_num
  have hrhs0 :
      ‖fgmresResidual A b 0 (matrixPrecondSolver M) 0‖ * (1 / 2 : ℝ) ^ (1 : ℕ) *
        (Real.sqrt (1 - 4 * (1 / 2 : ℝ) ^ 2) /
          (((1 + Real.sqrt (1 - 4 * (1 / 2 : ℝ) ^ 2)) / 2) ^ (1 + 1) -
            ((1 - Real.sqrt (1 - 4 * (1 / 2 : ℝ) ^ 2)) / 2) ^ (1 + 1))) ^ (1 / 2 : ℝ) = 0 := by
    norm_num
  refine ⟨A, b, M, isUnit_one, hb, hM_unit, hP.le, hr1_pos, hrhs0, ?_⟩
  rw [hrhs0]
  exact not_le_of_gt hr1_pos

/-- Concrete `N = 2`, `m = 1`, `μ = 1 / 2` counterexample showing that the literal
characteristic-root formula in the explicit FFOM residual bound vanishes at `μ = 1 / 2`
(`0 / 0 = 0`) while `H_1` is invertible and the actual FFOM residual norm is strictly positive. -/
theorem ffom_full_explicit_counterexample_at_half :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b : EuclideanSpace ℂ (Fin 2))
      (M : ℕ → Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit A ∧ b ≠ 0 ∧ (∀ j, IsUnit (M j)) ∧
      let P := matrixPrecondSolver M
      let μ : ℝ := 1 / 2
      ‖precondResidual A b 0 P 0‖ ≤ μ ∧
      IsUnit (fgmresH A b 0 P 1) ∧
      0 < ‖ffomResidual A b 0 P 1‖ ∧
      ‖ffomResidual A b 0 P 0‖ * μ ^ (1 : ℕ) *
        ((rPlus μ - rMinus μ) / (rPlus μ ^ (1 + 2) - rMinus μ ^ (1 + 2))) ^ (1 / 2 : ℝ) = 0 ∧
      ¬ (‖ffomResidual A b 0 P 1‖ ≤
        ‖ffomResidual A b 0 P 0‖ * μ ^ (1 : ℕ) *
          ((rPlus μ - rMinus μ) / (rPlus μ ^ (1 + 2) - rMinus μ ^ (1 + 2))) ^ (1 / 2 : ℝ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hb : b ≠ 0 := by
    intro h0
    have h := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    simp [b] at h
  obtain ⟨M, hM_unit, hsharp⟩ :=
    sharpness_general (N := 2) (m := 1) (le_refl 1) (by decide) isUnit_one b hb
      (μ := 1 / 2) (by norm_num) (le_refl _)
  obtain ⟨hP, hH1, -, hω, -, -⟩ := hsharp 1 (le_refl 1) (le_refl 1)
  have hr0_norm : ‖fgmresResidual A b 0 (matrixPrecondSolver M) 0‖ = 1 := by
    simp [A, b]
  have hr1_eq : ‖fgmresResidual A b 0 (matrixPrecondSolver M) 1‖ = 1 / 2 := by
    rw [hω, Nat.sub_self, hr0_norm, omegaSeq_one, mul_one]
  have hffom1_pos : 0 < ‖ffomResidual A b 0 (matrixPrecondSolver M) 1‖ := by
    rw [norm_ffomResidual_eq A b 0 (matrixPrecondSolver M) (le_refl 1) hH1,
      Nat.sub_self, hr1_eq, hr0_norm]
    norm_num
  have hrhs0 :
      ‖ffomResidual A b 0 (matrixPrecondSolver M) 0‖ * (1 / 2 : ℝ) ^ (1 : ℕ) *
        ((rPlus (1 / 2) - rMinus (1 / 2)) /
          (rPlus (1 / 2) ^ (1 + 2) - rMinus (1 / 2) ^ (1 + 2))) ^ (1 / 2 : ℝ) = 0 := by
    rw [rPlus_half, rMinus_half]
    norm_num
  refine ⟨A, b, M, isUnit_one, hb, hM_unit, hP.le, hH1, hffom1_pos, hrhs0, ?_⟩
  rw [hrhs0]
  exact not_le_of_gt hffom1_pos

/-- Counterexample for `m = 2, k = 3, N = 7` showing that the literal displayed formula
`A d_{j, i} = d_{j+1, i}` (instead of `A d_{j, i} = d_{j, i+1}`) sends `A^2 v_0` to `d_{1, 0}`,
which lies outside `span{v_0, d_{0, 0}, d_{0, 1}}`, contradicting the claimed Krylov subspace
description `K_3(A, v_0) = span{v_0, d_{0, 0}, d_{0, 1}}`. -/
theorem gmres_sharpness_formula_typo_counterexample :
    ∃ (A : Matrix (Fin 7) (Fin 7) ℂ) (v₀ d₀₀ d₀₁ d₁₀ : EuclideanSpace ℂ (Fin 7)),
      IsUnit A ∧
      Orthonormal ℂ ![v₀, d₀₀, d₀₁, d₁₀] ∧
      A.toEuclideanLin v₀ = d₀₀ ∧
      A.toEuclideanLin d₀₀ = d₁₀ ∧
      (A.toEuclideanLin ^ 2) v₀ ∈ Module.End.krylovSubspace A.toEuclideanLin v₀ 3 ∧
      (A.toEuclideanLin ^ 2) v₀ ∉ Submodule.span ℂ ({v₀, d₀₀, d₀₁} : Set _) ∧
      Module.End.krylovSubspace A.toEuclideanLin v₀ 3 ≠
        Submodule.span ℂ ({v₀, d₀₀, d₀₁} : Set _) := by
  let v₀ : EuclideanSpace ℂ (Fin 7) := EuclideanSpace.single 0 1
  let d₀₀ : EuclideanSpace ℂ (Fin 7) := EuclideanSpace.single 2 1
  let d₀₁ : EuclideanSpace ℂ (Fin 7) := EuclideanSpace.single 3 1
  let d₁₀ : EuclideanSpace ℂ (Fin 7) := EuclideanSpace.single 4 1
  let σ : Equiv.Perm (Fin 7) :=
    Equiv.swap 0 2 * Equiv.swap 2 4
  let A : Matrix (Fin 7) (Fin 7) ℂ :=
    Matrix.of fun i j ↦ if i = σ j then 1 else 0
  let B : Matrix (Fin 7) (Fin 7) ℂ :=
    Matrix.of fun i j ↦ if i = σ.symm j then 1 else 0
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
    · by_cases hij : i = j
      · simp [A, B, hij, Matrix.one_apply]
      · simp [A, B, hij]
    · intro r _ hr; simp [B, hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hBA : B * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · by_cases hij : i = j
      · simp [A, B, hij, Matrix.one_apply]
      · simp [A, B, hij]
    · intro r _ hr; simp [A, hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hA_unit : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  have hAsingle : ∀ j : Fin 7,
      A.toEuclideanLin (EuclideanSpace.single j 1) = EuclideanSpace.single (σ j) 1 := fun j ↦ by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      EuclideanSpace.single, PiLp.ofLp_single]
    rw [Finset.sum_eq_single j]
    · by_cases hij : i = σ j <;> simp [hij]
    · intro r _ hr; simp [hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hAv₀ : A.toEuclideanLin v₀ = d₀₀ := by
    have hσ0 : σ 0 = 2 := by decide
    simpa [v₀, d₀₀, hσ0] using hAsingle 0
  have hAd₀₀ : A.toEuclideanLin d₀₀ = d₁₀ := by
    have hσ2 : σ 2 = 4 := by decide
    simpa [d₀₀, d₁₀, hσ2] using hAsingle 2
  have hpow2 : (A.toEuclideanLin ^ 2) v₀ = d₁₀ := by
    rw [pow_two]
    change A.toEuclideanLin (A.toEuclideanLin v₀) = d₁₀
    rw [hAv₀, hAd₀₀]
  have hmem_K : (A.toEuclideanLin ^ 2) v₀ ∈ Module.End.krylovSubspace A.toEuclideanLin v₀ 3 :=
    Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin v₀ (by omega)
  have hnot_mem : (A.toEuclideanLin ^ 2) v₀ ∉ Submodule.span ℂ ({v₀, d₀₀, d₀₁} : Set _) := by
    rw [hpow2]
    intro hmem
    have hcoord4 : ∀ x ∈ Submodule.span ℂ ({v₀, d₀₀, d₀₁} : Set (EuclideanSpace ℂ (Fin 7))),
        x 4 = 0 := fun x hx ↦ by
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun c _ _ ha ↦ by simp [ha]) hx
      rcases hy with rfl | rfl | rfl <;> simp [v₀, d₀₀, d₀₁]
    have h1 := hcoord4 d₁₀ hmem
    simp [d₁₀] at h1
  have horth : Orthonormal ℂ ![v₀, d₀₀, d₀₁, d₁₀] := by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · fin_cases i <;> simp [v₀, d₀₀, d₀₁, d₁₀]
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simp [v₀, d₀₀, d₀₁, d₁₀, EuclideanSpace.inner_single_left]
  refine ⟨A, v₀, d₀₀, d₀₁, d₁₀, hA_unit, horth, hAv₀, hAd₀₀, hmem_K, hnot_mem, fun heq ↦ ?_⟩
  exact hnot_mem (heq ▸ hmem_K)

end ConjectureAndErrata

end Papers.arxiv_2604_27971
