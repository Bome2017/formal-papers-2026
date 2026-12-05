module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14157.ArrowApproxPreconditioning
public import Papers.arxiv_2605_14157.ArrowDiagPreconditioning
public import Papers.arxiv_2605_14157.ArrowPrecondExtensions
public import Papers.arxiv_2605_14157.ArrowTriPreconditioning
public import Papers.arxiv_2605_14157.ErrataModels
public import Papers.arxiv_2605_14157.TridiagPreconditioning

/-!
# Preconditioning Discrepancy Counterexamples

Genuine-carrier counterexamples for all Section 5 preconditioning discrepancies in Susanne
Bradley and Chen Greif (`arXiv:2605.14157v2`), under standard Lean axioms:

1. **Section 5.1.1 Theorem 7** (`\label{thm:beik_benzi_prec_bounds}`, `bg_arxiv_R.tex:1548–1560`):
   `erratum_arrowDiagPrecond₁_endpoint_attained`,
   `erratum_arrowDiagPrecond₁_unrestricted_gamma_zero`,
   `erratum_arrowDiagPrecond₁_overlapping_range_counterexample`.
2. **Section 5.1.1 Theorem 9** (`\label{thm:prec_eig_new}`, `bg_arxiv_R.tex:1640–1652`):
   `erratum_arrowDiagPrecond₃_thm9_missing_disjoint_range` (genuine `IsS3Arrow` multiplicity
   counterexample with overlapping ranges and $n_2 + n_3 < n_1$).
3. **Section 5.1.2 Theorem 10** (`bg_arxiv_R.tex:1824–1836`):
   `erratum_approxArrowDiagPrecond₁_thm10_alpha1`.
4. **Section 5.1.3 Proposition 2** (`bg_arxiv_R.tex:1850–1852`):
   `erratum_arrowTriPrecond₁_prop2_minpoly_ne_cube`.
5. **Section 5.2.1 Theorem 12** (`\label{thm:bounds_prec_c10}`, `bg_arxiv_R.tex:1926–1936`):
   `erratum_tridiagDiagPrecond_thm12_nullity`.

## References

- Susanne Bradley and Chen Greif, *Classification of Double Saddle-Point Systems*,
  `bg_arxiv_R.tex` (`arXiv:2605.14157v2`): §§5.1.1
  (`\label{thm:beik_benzi_prec_bounds}`, lines 1548–1560; `\label{thm:prec_eig_new}`, lines
  1640–1652), 5.1.2 (lines 1824–1836), 5.1.3 (lines 1850–1852), and 5.2.1
  (`\label{thm:bounds_prec_c10}`, lines 1926–1936); see `Papers/arxiv-2605.14157/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial

private lemma minpoly_eq_sq_and_ne_cube_of_sub_one_sq_eq_zero_of_ne_one
    {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℝ}
    (hsq : (T - 1) ^ 2 = 0) (hne : T ≠ 1) :
    minpoly ℝ T = (Polynomial.X - 1) ^ 2 ∧ minpoly ℝ T ≠ (Polynomial.X - 1) ^ 3 := by
  have hNontriv : Nontrivial (Matrix n n ℝ) := ⟨⟨T, 1, hne⟩⟩
  have hdeg : (minpoly ℝ T).natDegree = 2 :=
    Matrix.minpoly_natDegree_eq_two_of_sub_one_sq_eq_zero_of_ne_one hsq hne
  have hdvd : minpoly ℝ T ∣ (Polynomial.X - 1) ^ 2 := by
    refine minpoly.dvd ℝ T ?_
    simpa only [map_pow, map_sub, aeval_X, map_one] using hsq
  have hmon : (minpoly ℝ T).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
  have hprime : Prime (Polynomial.X - 1 : ℝ[X]) := (Polynomial.irreducible_X_sub_C 1).prime
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow hprime 2).mp hdvd
  have heq_p : minpoly ℝ T = (Polynomial.X - 1) ^ k :=
    Polynomial.eq_of_monic_of_associated hmon ((Polynomial.monic_X_sub_C 1).pow k) hassoc
  have hXsub1 : (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 := by simp
  have hlc : (Polynomial.X - Polynomial.C (1 : ℝ)).leadingCoeff = 1 :=
    (Polynomial.monic_X_sub_C (1 : ℝ)).leadingCoeff
  have hdeg_pow : ∀ m : ℕ, ((Polynomial.X - 1 : ℝ[X]) ^ m).natDegree = m := fun m ↦ by
    rw [hXsub1, Polynomial.natDegree_pow' (by rw [hlc]; norm_num),
      Polynomial.natDegree_X_sub_C, mul_one]
  have hk2 : k = 2 := by
    have hk := hdeg.symm.trans (congr_arg Polynomial.natDegree heq_p)
    rw [hdeg_pow k] at hk; exact hk.symm
  have hmin : minpoly ℝ T = (Polynomial.X - 1) ^ 2 := heq_p.trans (by rw [hk2])
  refine ⟨hmin, fun h3 ↦ ?_⟩
  have h23 := congr_arg Polynomial.natDegree (hmin.symm.trans h3)
  rw [hdeg_pow 2, hdeg_pow 3] at h23; omega

private lemma inv_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma eq_of_mem_spectrum_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {c μ : ℝ} (hμ : μ ∈ spectrum ℝ (c • (1 : Matrix n n ℝ))) : μ = c := by
  obtain ⟨v, hv, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  rw [smul_mulVec, one_mulVec] at heig
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hci : c * v i = μ * v i := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congr_fun heig i
  exact (mul_right_cancel₀ hi hci).symm

private lemma fin2_coord_rows_rank_and_disjoint :
    let B₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ := by
  intro B₁ B₂
  refine ⟨hasFullRowRank_fin_one_of_ne 0 (by norm_num [B₁]),
    hasFullRowRank_fin_one_of_ne 1 (by norm_num [B₂]),
    disjoint_range_of_eq_zero fun y₁ y₂ h ↦ by
      ext i; fin_cases i; simpa [B₁, B₂, mulVec, dotProduct] using congr_fun h 0⟩

/-! ### 1. Section 5.1.1 Theorem 7 Counterexamples -/

/-- **§5.1.1 Theorem 7 endpoint-attainment witness (`bg_arxiv_R.tex:1548–1560`)**: both endpoints
$(1 \pm \sqrt{1 + 4\gamma^*})/2$ lie in the spectrum of $(\mathcal{P}_{D,1}^a)^{-1}\mathcal{A}_0$,
refuting open intervals in Theorem 7. -/
theorem erratum_arrowDiagPrecond₁_endpoint_attained :
    ∃ (A₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₁ B₂ : Matrix (Fin 1) (Fin 2) ℝ),
      A₁.PosDef ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ ∧
      let γStar := arrowDiagPrecond₁GammaStar A₁ B₁ B₂
      let K := (arrowDiagPrecond₁ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂
      let μ₁ := (1 - Real.sqrt (1 + 4 * γStar)) / 2
      let μ₂ := (1 + Real.sqrt (1 + 4 * γStar)) / 2
      ∃ v₁ v₂ : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
        K *ᵥ v₁ = μ₁ • v₁ ∧ K *ᵥ v₂ = μ₂ • v₂ ∧
        μ₁ ∉ Set.Ioo (-1) μ₁ ∪ {(1 : ℝ)} ∪ Set.Ioo μ₂ 2 ∧
        μ₂ ∉ Set.Ioo (-1) μ₁ ∪ {(1 : ℝ)} ∪ Set.Ioo μ₂ 2 := by
  obtain ⟨A₁, B₁, B₂, hA₁, hB₁, hB₂, hdisj, hγ, v₁, v₂, hv₁, hv₂, he₁, he₂⟩ :=
    exists_arrowDiagPrecond₁_endpoint_attained_fin_two
  have hμ₁ : (1 - Real.sqrt (1 + 4 * arrowDiagPrecond₁GammaStar A₁ B₁ B₂)) / 2 =
      (1 - Real.sqrt 5) / 2 := by rw [hγ]; norm_num
  have hμ₂ : (1 + Real.sqrt (1 + 4 * arrowDiagPrecond₁GammaStar A₁ B₁ B₂)) / 2 =
      (1 + Real.sqrt 5) / 2 := by rw [hγ]; norm_num
  have hsqrt5 : 1 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨A₁, B₁, B₂, hA₁, hB₁, hB₂, hdisj, v₁, v₂, hv₁, hv₂, hμ₁ ▸ he₁, hμ₂ ▸ he₂, ?_, ?_⟩
  · rintro ((⟨_, hlt⟩ | h1) | ⟨hlt, _⟩); · linarith
    · rw [Set.mem_singleton_iff, hμ₁] at h1; linarith
    · rw [hμ₁, hμ₂] at hlt; linarith
  · rintro ((⟨_, hlt⟩ | h1) | ⟨hlt, _⟩); · rw [hμ₁, hμ₂] at hlt; linarith
    · rw [Set.mem_singleton_iff, hμ₂] at h1; linarith
    · linarith

/-- **§5.1.1 Theorem 7 unrestricted $\gamma^*$ counterexample**: on `(Fin 3 ⊕ Fin 1) ⊕ Fin 1`,
all Theorem 7 hypotheses hold, yet the unrestricted Rayleigh quotient infimum over $x \neq 0$ is
`0`. -/
theorem erratum_arrowDiagPrecond₁_unrestricted_gamma_zero :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let B₁ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
    let B₂ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 1, 0]]
    IsS3Arrow A₁ 0 0 B₁ B₂ ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ ∧
      (∃ x : Fin 3 → ℝ, x ≠ 0 ∧ arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x = 0) ∧
      sInf {γ : ℝ | ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ γ = arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x} = 0 := by
  intro A₁ B₁ B₂
  have hB₁ : B₁.HasFullRowRank := hasFullRowRank_fin_one_of_ne 0 (by norm_num [B₁])
  have hB₂ : B₂.HasFullRowRank := hasFullRowRank_fin_one_of_ne 1 (by norm_num [B₂])
  have hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ :=
    disjoint_range_of_eq_zero fun y₁ y₂ h ↦ by
      ext i; fin_cases i; simpa [B₁, B₂, mulVec, dotProduct] using congr_fun h 0
  have hBB₁ : B₁ * A₁⁻¹ * B₁ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A₁, B₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hBB₂ : B₂ * A₁⁻¹ * B₂ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A₁, B₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hRay_nn : ∀ x : Fin 3 → ℝ, 0 ≤ arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x := fun x ↦ by
    rw [arrowDiagPrecond₁Rayleigh_def, hBB₁, hBB₂, inv_one, Matrix.mul_one, Matrix.mul_one]
    have hquad : ∀ M : Matrix (Fin 1) (Fin 3) ℝ, 0 ≤ x ⬝ᵥ ((Mᵀ * M) *ᵥ x) := fun M ↦ by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hnum : 0 ≤ x ⬝ᵥ ((B₁ᵀ * B₁ + B₂ᵀ * B₂) *ᵥ x) := by
      rw [add_mulVec, dotProduct_add]; exact add_nonneg (hquad B₁) (hquad B₂)
    exact div_nonneg hnum (by simpa [A₁, star_trivial] using
      (PosDef.one (n := Fin 3)).posSemidef.dotProduct_mulVec_nonneg x)
  let x₀ : Fin 3 → ℝ := ![0, 0, 1]
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by have := congr_fun h0 2; norm_num [x₀] at this
  have hB₁x₀ : B₁ *ᵥ x₀ = 0 := by
    ext i; fin_cases i; simp [B₁, x₀, mulVec, dotProduct, Fin.sum_univ_three]
  have hB₂x₀ : B₂ *ᵥ x₀ = 0 := by
    ext i; fin_cases i; simp [B₂, x₀, mulVec, dotProduct, Fin.sum_univ_three]
  have hRay0 : arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x₀ = 0 := by
    rw [arrowDiagPrecond₁Rayleigh_def, hBB₁, hBB₂, inv_one, Matrix.mul_one, Matrix.mul_one,
      add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hB₁x₀, hB₂x₀,
      mulVec_zero, mulVec_zero, dotProduct_zero, add_zero, zero_div]
  refine ⟨isS3Arrow_of_posDef₃_or_disjoint_range PosDef.one PosSemidef.zero PosSemidef.zero
      hB₁ hB₂ (Or.inr hdisj), hB₁, hB₂, hdisj, ⟨x₀, hx₀, hRay0⟩, le_antisymm
    (csInf_le ⟨0, by rintro γ ⟨y, _, rfl⟩; exact hRay_nn y⟩ ⟨x₀, hx₀, hRay0.symm⟩)
    (le_csInf ⟨0, ⟨x₀, hx₀, hRay0.symm⟩⟩ (by rintro γ ⟨y, _, rfl⟩; exact hRay_nn y))⟩

/-- **§5.1.1 Theorem 7 missing disjoint-range counterexample**: with $B_1 = B_2 = [1, 0]$, both
have full row rank and $A_1 \succ 0$, yet `0`, `-1`, and `2` are all eigenvalues of
$(\mathcal{P}_{D,1}^a)^{-1} \mathcal{A}_0$. -/
theorem erratum_arrowDiagPrecond₁_overlapping_range_counterexample :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let K := (arrowDiagPrecond₁ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂
    A₁.PosDef ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin ≠ ⊥ ∧
      ∃ v₀ v₁ v₂ : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ, v₀ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
        K *ᵥ v₀ = (0 : ℝ) • v₀ ∧ K *ᵥ v₁ = (-1 : ℝ) • v₁ ∧ K *ᵥ v₂ = (2 : ℝ) • v₂ := by
  intro A₁ B₁ B₂ K
  have hB : B₁.HasFullRowRank := hasFullRowRank_fin_one_of_ne 0 (by norm_num [B₁])
  have hP : arrowDiagPrecond₁ A₁ B₁ B₂ = 1 := by
    have hBB : B₁ * A₁⁻¹ * B₁ᵀ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [A₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
    rw [arrowDiagPrecond₁_def, hBB, show A₁ = 1 from rfl, blockDiag₃_one]
  let v₀ : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ := Matrix.vec3 ![0, 0] ![1] ![-1]
  let v₁ : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ := Matrix.vec3 ![-1, 0] ![1] ![1]
  let v₂ : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ := Matrix.vec3 ![2, 0] ![1] ![1]
  refine ⟨PosDef.one, hB, hB, fun hbot ↦ ?_, v₀, v₁, v₂,
    fun h ↦ by have := congr_fun h (Sum.inl (Sum.inr 0)); norm_num [v₀] at this,
    fun h ↦ by have := congr_fun h (Sum.inl (Sum.inl 0)); norm_num [v₁] at this,
    fun h ↦ by have := congr_fun h (Sum.inl (Sum.inl 0)); norm_num [v₂] at this, ?_, ?_, ?_⟩
  · have hmem : B₁ᵀ *ᵥ ![1] ∈ LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin :=
      ⟨LinearMap.mem_range_self _ _, ![1], rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congr_fun hmem 0; simp [B₁, mulVec, dotProduct] at h0
  · dsimp only [K]; rw [hP, inv_one, Matrix.one_mul]
    ext r; fin_cases r <;> simp [v₀, unregArrowMatrix_def, arrowMatrix_def, A₁, B₁, B₂, mulVec,
      dotProduct, Fin.sum_univ_two]
  · dsimp only [K]; rw [hP, inv_one, Matrix.one_mul]
    ext r; fin_cases r <;> simp [v₁, unregArrowMatrix_def, arrowMatrix_def, A₁, B₁, B₂, mulVec,
      dotProduct, Fin.sum_univ_two]
  · dsimp only [K]; rw [hP, inv_one, Matrix.one_mul]
    ext r; fin_cases r <;> simp [v₂, unregArrowMatrix_def, arrowMatrix_def, A₁, B₁, B₂, mulVec,
      dotProduct, Fin.sum_univ_two]
    norm_num

/-! ### 2. Section 5.1.1 Theorem 9 Counterexample -/

/-- **§5.1.1 Theorem 9 missing disjoint-range counterexample (`bg_arxiv_R.tex:1640–1652`)**: on
`(Fin 3 ⊕ Fin 1) ⊕ Fin 1` with $A_1 = I_3$, $A_2 = I_1$, $A_3 = I_1$, and
$B_1 = B_2 = [1, 0, 0]$, all Definition 2 (`IsS3Arrow`) and literal Theorem 9 hypotheses hold with
$n_2 + n_3 < n_1$, yet $\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) \neq \{0\}$ and `1` has
algebraic multiplicity `2 ≠ n₁ - (n₂ + n₃) = 1`. -/
theorem erratum_arrowDiagPrecond₃_thm9_missing_disjoint_range :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₁ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
    let B₂ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
    let K := (arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂
    IsS3Arrow A₁ A₂ A₃ B₁ B₂ ∧ A₁.PosDef ∧ A₂.PosSemidef ∧ A₃.PosSemidef ∧
      B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      Fintype.card (Fin 1) + Fintype.card (Fin 1) < Fintype.card (Fin 3) ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin ≠ ⊥ ∧
      K.charpoly.rootMultiplicity 1 = 2 ∧
      K.charpoly.rootMultiplicity 1 ≠
        Fintype.card (Fin 3) - (Fintype.card (Fin 1) + Fintype.card (Fin 1)) := by
  intro A₁ A₂ A₃ B₁ B₂ K
  have hB : B₁.HasFullRowRank := hasFullRowRank_fin_one_of_ne 0 (by norm_num [B₁])
  have hS3 : IsS3Arrow A₁ A₂ A₃ B₁ B₂ :=
    isS3Arrow_of_posDef₃_or_disjoint_range PosDef.one PosSemidef.one PosSemidef.one hB hB
      (Or.inl PosDef.one)
  let P := arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂
  have hP_pos : P.PosDef :=
    posDef_arrowDiagPrecond₃ PosDef.one PosSemidef.one PosSemidef.one hB hB
  have hBB : B₁ * A₁⁻¹ * B₁ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A₁, B₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hP_eq : P = blockDiag₃ 1 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [show P = arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂ from rfl, arrowDiagPrecond₃_def,
      arrowSchur₁_def, arrowBarSchur₂_def, show A₂ = 1 from rfl, show A₃ = 1 from rfl,
      show B₂ = B₁ from rfl, hBB, show A₁ = 1 from rfl, two_smul]
  have hAs : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsSymm :=
    isSymm_arrowMatrix isSymm_one isSymm_one isSymm_one B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP_pos hAs
  have hmult := rootMultiplicity_charpoly_eq_finrank_of_conj_hermitian hS hMsym hconj 1
  let _ : Invertible P := hP_pos.isUnit.invertible
  let eEig : (Fin 2 → ℝ) ≃ₗ[ℝ] Module.End.eigenspace K.mulVecLin 1 :=
    { toFun := fun t ↦ ⟨Matrix.vec3 ![0, t 0, t 1] ![0] ![0], by
        rw [Module.End.mem_eigenspace_iff, one_smul]
        have hAv : arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 ![0, t 0, t 1] ![0] ![0] =
            P *ᵥ Matrix.vec3 ![0, t 0, t 1] ![0] ![0] := by
          rw [hP_eq, arrowMatrix_def, blockDiag₃_def]
          ext r; fin_cases r <;>
            simp [A₁, A₂, A₃, B₁, B₂, mulVec, dotProduct, Fin.sum_univ_three]
        change K *ᵥ Matrix.vec3 ![0, t 0, t 1] ![0] ![0] =
          Matrix.vec3 ![0, t 0, t 1] ![0] ![0]
        rw [← mulVec_mulVec, hAv, mulVec_mulVec, inv_mul_of_invertible, one_mulVec]⟩
      map_add' := fun t₁ t₂ ↦ by ext r; fin_cases r <;> simp
      map_smul' := fun c t ↦ by ext r; fin_cases r <;> simp
      invFun := fun w i ↦ w.1 (Sum.inl (Sum.inl ⟨i.1 + 1, by omega⟩))
      left_inv := fun t ↦ by ext i; fin_cases i <;> simp
      right_inv := fun w ↦ by
        have hw : K *ᵥ w.1 = w.1 := by
          have h := Module.End.mem_eigenspace_iff.mp w.2
          rwa [one_smul] at h
        have hw' : arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ w.1 = P *ᵥ w.1 := by
          calc arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ w.1
              = (P * (P⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂)) *ᵥ w.1 := by
                  rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
            _ = P *ᵥ (K *ᵥ w.1) := by rw [mulVec_mulVec]
            _ = P *ᵥ w.1 := by rw [hw]
        rw [hP_eq, arrowMatrix_def, blockDiag₃_def] at hw'
        have h00 := congr_fun hw' (Sum.inl (Sum.inl 0))
        have h30 := congr_fun hw' (Sum.inl (Sum.inr 0))
        have h40 := congr_fun hw' (Sum.inr 0)
        simp [A₁, A₂, A₃, B₁, B₂, mulVec, dotProduct, Fin.sum_univ_three] at h00 h30 h40
        ext r; fin_cases r <;> simp <;> linarith }
  have hm1 : K.charpoly.rootMultiplicity 1 = 2 := by
    rw [hmult, ← eEig.finrank_eq, Module.finrank_fin_fun]
  refine ⟨hS3, PosDef.one, PosSemidef.one, PosSemidef.one, hB, hB, by simp, fun hbot ↦ ?_,
    hm1, by rw [hm1]; simp only [Fintype.card_fin]; omega⟩
  have hmem : B₁ᵀ *ᵥ ![1] ∈
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin :=
    ⟨LinearMap.mem_range_self _ _, ![1], rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congr_fun hmem 0; simp [B₁, mulVec, dotProduct] at h0

/-! ### 3. Section 5.1.2 Theorem 10 Counterexample -/

/-- **§5.1.2 Theorem 10 printed $\alpha_1$ counterexample (`bg_arxiv_R.tex:1824–1836`)**: on
`(Fin 2 ⊕ Fin 1) ⊕ Fin 1` with $A_1 = I_2$, $B_1 = [1, 0]$, $B_2 = [0, 1]$,
$\tilde{A}_1 = \frac{1}{3} I_2$, $\tilde{S}_1 = I_1$, $\tilde{S}_2 = \frac{1}{6} I_1$, and
$(\alpha_0, \beta_0, \alpha_1, \beta_1, \alpha_2, \beta_2) = (1, 3, 1, 1, 1, 6)$, all hypotheses
of Assumption 1 and Theorem 10 hold, yet `6` is an eigenvalue of
$(\tilde{\mathcal{P}}_{D,1}^a)^{-1} \mathcal{A}_0$ lying strictly above the printed upper
positive bound $(\alpha_1 + \sqrt{\alpha_1^2 + 4(\beta_0\beta_1 + \beta_0\beta_2)}) / 2
= (1 + \sqrt{85}) / 2 < 6$. -/
theorem erratum_approxArrowDiagPrecond₁_thm10_alpha1 :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let tildeA₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let tildeS₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let tildeS₂ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let α₀ : ℝ := 1
    let β₀ : ℝ := 3
    let α₁ : ℝ := 1
    let β₁ : ℝ := 1
    let α₂ : ℝ := 1
    let β₂ : ℝ := 6
    let K := (approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂
    A₁.PosDef ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ ∧
      SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂ ∧
      (∃ v : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ, v ≠ 0 ∧ K *ᵥ v = (6 : ℝ) • v) ∧
      (6 : ℝ) ∉
        Set.Icc ((α₀ - Real.sqrt (α₀ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂))) / 2)
          ((β₀ - Real.sqrt
            (β₀ ^ 2 + 4 * (approxTau tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ α₁ α₂) ^ 2)) / 2) ∪
        Set.Icc α₀ ((α₁ + Real.sqrt (α₁ ^ 2 + 4 * (β₀ * β₁ + β₀ * β₂))) / 2) := by
  intro A₁ B₁ B₂ tildeA₁ tildeS₁ tildeS₂ α₀ β₀ α₁ β₁ α₂ β₂ K
  obtain ⟨hB₁, hB₂, hdisj⟩ := fin2_coord_rows_rank_and_disjoint
  have htildeA₁ : tildeA₁.PosDef := posDef_smul_of_pos PosDef.one (by norm_num)
  have htildeS₁ : tildeS₁.PosDef := PosDef.one
  have htildeS₂ : tildeS₂.PosDef := posDef_smul_of_pos PosDef.one (by norm_num)
  have htildeA₁_inv : tildeA₁⁻¹ = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show tildeA₁ = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      inv_smul_one (by norm_num), one_div, inv_inv]
  have htildeS₂_inv : tildeS₂⁻¹ = (6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show tildeS₂ = (1 / 6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
      inv_smul_one (by norm_num), one_div, inv_inv]
  have hBB₁ : B₁ * A₁⁻¹ * B₁ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hBB₂ : B₂ * A₁⁻¹ * B₂ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A₁, B₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hspec₀ : ∀ μ ∈ spectrum ℝ (tildeA₁⁻¹ * A₁), μ ∈ Set.Icc α₀ β₀ := fun μ hμ ↦ by
    rw [htildeA₁_inv, show A₁ = 1 from rfl, Matrix.mul_one] at hμ
    rw [eq_of_mem_spectrum_smul_one hμ]
    exact ⟨by norm_num [α₀], by norm_num [β₀]⟩
  have hspec₁ : ∀ μ ∈ spectrum ℝ (tildeS₁⁻¹ * (B₁ * A₁⁻¹ * B₁ᵀ)), μ ∈ Set.Icc α₁ β₁ :=
    fun μ hμ ↦ by
      rw [show tildeS₁ = 1 from rfl, inv_one, hBB₁, Matrix.mul_one,
        ← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)] at hμ
      rw [eq_of_mem_spectrum_smul_one hμ]
      exact ⟨by norm_num [α₁], by norm_num [β₁]⟩
  have hspec₂ : ∀ μ ∈ spectrum ℝ (tildeS₂⁻¹ * (B₂ * A₁⁻¹ * B₂ᵀ)), μ ∈ Set.Icc α₂ β₂ :=
    fun μ hμ ↦ by
      rw [htildeS₂_inv, hBB₂, Matrix.mul_one] at hμ
      rw [eq_of_mem_spectrum_smul_one hμ]
      exact ⟨by norm_num [α₂], by norm_num [β₂]⟩
  have hSpec : SpecEquivAssump A₁ tildeA₁ tildeS₁ tildeS₂ B₁ B₂ α₀ β₀ α₁ β₁ α₂ β₂ :=
    ⟨htildeA₁, htildeS₁, htildeS₂, by norm_num [α₀], by norm_num [α₀], by norm_num [β₀],
      by norm_num [α₁], by norm_num [α₁], by norm_num [β₁],
      by norm_num [α₂], by norm_num [α₂], by norm_num [β₂],
      hspec₀, hspec₁, hspec₂⟩
  have hPinv : (approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂)⁻¹ =
      blockDiag₃ ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ((6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [approxArrowDiagPrecond₁_def, blockDiag₃_mul,
      show tildeA₁ = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      show tildeS₁ = 1 from rfl,
      show tildeS₂ = (1 / 6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl]
    have h1 : ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((3 : ℝ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul]
    have h3 : ((1 / 6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((6 : ℝ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        show (1 / 6 : ℝ) * 6 = 1 by norm_num, one_smul]
    rw [h1, Matrix.mul_one, h3, blockDiag₃_one]
  let v : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ := Matrix.vec3 ![0, 1] ![0] ![1]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have := congr_fun h (Sum.inr 0); simp [v] at this
  have hv_eig : K *ᵥ v = (6 : ℝ) • v := by
    dsimp only [K]
    rw [hPinv, ← mulVec_mulVec]
    have hAv : unregArrowMatrix A₁ B₁ B₂ *ᵥ v = Matrix.vec3 ![0, 2] ![0] ![1] := by
      ext r; fin_cases r <;>
        simp [v, unregArrowMatrix_def, arrowMatrix_def, A₁, B₁, B₂, mulVec, dotProduct,
          Fin.sum_univ_two]
      norm_num
    rw [hAv, blockDiag₃_def, Matrix.fromBlocks3_mulVec_vec3]
    simp only [zero_mulVec, add_zero, zero_add, smul_mulVec, one_mulVec]
    ext r; fin_cases r <;> simp [v]; norm_num
  refine ⟨PosDef.one, hB₁, hB₂, hdisj, hSpec, ⟨v, hv_ne, hv_eig⟩, ?_⟩
  rintro (⟨_, hle⟩ | ⟨_, hle⟩)
  · dsimp only [β₀] at hle
    have hle' := hle.trans
      (div_le_div_of_nonneg_right (sub_le_self _ (Real.sqrt_nonneg _)) (by norm_num))
    norm_num at hle'
  · dsimp only [α₁, β₀, β₁, β₂] at hle
    have hsqrt85 : Real.sqrt (1 ^ 2 + 4 * (3 * 1 + 3 * 6)) < 11 := by
      rw [show (11 : ℝ) = Real.sqrt (11 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num at hle hsqrt85
    linarith

/-! ### 4. Section 5.1.3 Proposition 2 Counterexample -/

/-- **§5.1.3 Proposition 2 counterexample (`bg_arxiv_R.tex:1850–1852`)**: on
`(Fin 2 ⊕ Fin 1) ⊕ Fin 1` with $A_1 = I_2, A_2 = A_3 = I_1$, $B_1 = [1, 0]$, $B_2 = [0, 1]$, all
$\mathcal{S}^3$, full row rank, disjoint range, and Schur invertibility hypotheses hold, yet
$B_2 A_1^{-1} B_1^T = 0$ so the minimal polynomial of $\mathcal{A}(\mathcal{P}_{T,1}^a)^{-1}$ is
$(\lambda - 1)^2 \ne (\lambda - 1)^3$. -/
theorem erratum_arrowTriPrecond₁_prop2_minpoly_ne_cube :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let T := arrowMatrix A₁ A₂ A₃ B₁ B₂ * (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂)⁻¹
    IsS3Arrow A₁ A₂ A₃ B₁ B₂ ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ ∧
      IsUnit (arrowSchur₁ A₁ A₂ B₁) ∧ IsUnit (arrowSchur₂ A₁ A₂ A₃ B₁ B₂) ∧
      IsUnit (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂) ∧
      B₂ * A₁⁻¹ * B₁ᵀ = 0 ∧
      minpoly ℝ T = (Polynomial.X - 1) ^ 2 ∧
      minpoly ℝ T ≠ (Polynomial.X - 1) ^ 3 := by
  intro A₁ A₂ A₃ B₁ B₂ T
  obtain ⟨hB₁, hB₂, hdisj⟩ := fin2_coord_rows_rank_and_disjoint
  have hS3 := isS3Arrow_of_posDef₃_or_disjoint_range PosDef.one PosSemidef.one PosSemidef.one
    hB₁ hB₂ (Or.inr hdisj)
  have hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁) :=
    (posDef_arrowSchur₁ PosDef.one PosSemidef.one hB₁).isUnit
  have hS₂ : IsUnit (arrowSchur₂ A₁ A₂ A₃ B₁ B₂) :=
    ((posDef_arrowSchur₂_iff_isUnit_arrowMatrix PosDef.one PosSemidef.one PosSemidef.one hB₁).mpr
      hS3.isUnit_matrix).isUnit
  have hP : IsUnit (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂) :=
    isUnit_arrowTriPrecond₁ isUnit_one hS₁ hS₂
  have hcross : B₂ * A₁⁻¹ * B₁ᵀ = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [A₁, B₁, B₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hT_eq : T = arrowL A₁ A₂ B₁ B₂ :=
    arrowMatrix_mul_arrowTriPrecond₁_inv isSymm_one isSymm_one isUnit_one hS₁ hS₂
  have hsq : (T - 1) ^ 2 = 0 := by
    rw [hT_eq, arrowL_def, ← Matrix.fromBlocks3_one]
    simp only [Matrix.fromBlocks3_sub, sub_self, sub_zero, sq, Matrix.fromBlocks3_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hcross, Matrix.zero_mul, Matrix.zero_mul, Matrix.fromBlocks3_zero]
  have hne : T ≠ 1 := fun h1 ↦ by
    have h21 := congr_fun (congr_fun h1 (Sum.inl (Sum.inr 0))) (Sum.inl (Sum.inl 0))
    rw [hT_eq, arrowL_def] at h21
    simp [A₁, B₁] at h21
  obtain ⟨hmin2, hmin_ne3⟩ := minpoly_eq_sq_and_ne_cube_of_sub_one_sq_eq_zero_of_ne_one hsq hne
  exact ⟨hS3, hB₁, hB₂, hdisj, hS₁, hS₂, hP, hcross, hmin2, hmin_ne3⟩

/-! ### 5. Section 5.2.1 Theorem 12 Nullity Discrepancy -/

/-- **§5.2.1 Theorem 12 nullity counterexample (`bg_arxiv_R.tex:1926–1936`)**: on
`(Fin 2 ⊕ Fin 2) ⊕ Fin 1` with $A_1 = I_2$, $A_2 = 0$, $A_3 = I_1$, $B_1 = I_2$, $B_2 = 0$, the
literal nullity $k_{\mathrm{lit}} = 2$ differs from `rowRankDeficiency B₂ = 1`, yielding wrong
eigenvalue multiplicities and $n_3 - k_{\mathrm{lit}} < 0$. -/
theorem erratum_tridiagDiagPrecond_thm12_nullity :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := 0
    let K := (tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ A₂ A₃ B₁ B₂
    IsS3Tridiag A₁ A₂ A₃ B₁ B₂ ∧ B₁.HasFullRowRank ∧ Fintype.card (Fin 1) ≤ Fintype.card (Fin 2) ∧
      Module.finrank ℝ (LinearMap.ker B₂.mulVecLin) = 2 ∧ rowRankDeficiency B₂ = 1 ∧
      K.charpoly.rootMultiplicity 1 = 1 ∧
      K.charpoly.rootMultiplicity 1 ≠ Fintype.card (Fin 2) - Fintype.card (Fin 2) + 2 ∧
      K.charpoly.rootMultiplicity ((1 - Real.sqrt 5) / 2) = 2 ∧
      K.charpoly.rootMultiplicity ((1 - Real.sqrt 5) / 2) ≠
        Fintype.card (Fin 2) - Fintype.card (Fin 1) + 2 ∧
      K.charpoly.rootMultiplicity ((1 + Real.sqrt 5) / 2) = 2 ∧
      K.charpoly.rootMultiplicity ((1 + Real.sqrt 5) / 2) ≠
        Fintype.card (Fin 2) - Fintype.card (Fin 1) + 2 ∧
      (Fintype.card (Fin 1) : ℤ) - 2 < 0 := by
  intro A₁ A₂ A₃ B₁ B₂ K
  have hB₁ : B₁.HasFullRowRank := hasFullRowRank_one
  have hs2 : tridiagSchur₂ A₁ A₂ A₃ B₁ B₂ = 1 := by
    rw [tridiagSchur₂_def]; simp only [B₂, Matrix.zero_mul, add_zero]; rfl
  have hS3 : IsS3Tridiag A₁ A₂ A₃ B₁ B₂ := ⟨by decide, by decide, by decide, PosDef.one,
    PosSemidef.zero, PosSemidef.one, (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix PosDef.one
      PosSemidef.zero PosSemidef.one hB₁).mp (by rw [hs2]; exact PosDef.one)⟩
  have hP : tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂ = 1 := by
    have hs1 : tridiagSchur₁ A₁ A₂ B₁ = 1 := by rw [tridiagSchur₁_def]; simp [A₁, A₂, B₁]
    rw [tridiagDiagPrecond_def, hs1, hs2, show A₁ = 1 from rfl, blockDiag₃_one]
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0]]
  let f₁ : (Fin 2 ⊕ Fin 2) ⊕ Fin 1 → Fin 2 ⊕ (Fin 2 ⊕ Fin 1) :=
    Sum.elim
      (Sum.elim (fun i : Fin 2 ↦ if i = 0 then Sum.inl 0 else Sum.inr (Sum.inl 0))
        (fun j : Fin 2 ↦ if j = 0 then Sum.inl 1 else Sum.inr (Sum.inl 1)))
      (Sum.inr ∘ Sum.inr)
  let f₂ : Fin 2 ⊕ (Fin 2 ⊕ Fin 1) → (Fin 2 ⊕ Fin 2) ⊕ Fin 1 :=
    Sum.elim (fun i : Fin 2 ↦ if i = 0 then Sum.inl (Sum.inl 0) else Sum.inl (Sum.inr 0))
      (Sum.elim (fun j : Fin 2 ↦ if j = 0 then Sum.inl (Sum.inl 1) else Sum.inl (Sum.inr 1))
        Sum.inr)
  let e : ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) ≃ Fin 2 ⊕ (Fin 2 ⊕ Fin 1) :=
    ⟨f₁, f₂, fun r ↦ by fin_cases r <;> rfl, fun r ↦ by fin_cases r <;> rfl⟩
  have hreidx : Matrix.reindex e e K =
      Matrix.fromBlocks F 0 0 (Matrix.fromBlocks F 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    dsimp [K]; rw [hP, inv_one, Matrix.one_mul]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [e, f₁, f₂, F, tridiagMatrix_def, A₁, A₂, A₃, B₁, B₂]
  set r₁ : ℝ := (1 - Real.sqrt 5) / 2; set r₂ : ℝ := (1 + Real.sqrt 5) / 2
  have hF_char : F.charpoly = (X - C r₁) * (X - C r₂) := by
    apply Polynomial.funext; intro x; rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [F, r₁, r₂]; linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hK_char : K.charpoly =
      ((X - C r₁) * (X - C r₂)) * (((X - C r₁) * (X - C r₂)) * (X - C 1)) := by
    rw [← Matrix.charpoly_reindex e, hreidx, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_fromBlocks_zero₁₂, hF_char,
      show (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X - C 1 by
        apply Polynomial.funext; intro x; rw [Matrix.eval_charpoly]; simp]
  have hF_ne : (X - C r₁) * (X - C r₂) ≠ 0 := hF_char ▸ (Matrix.charpoly_monic F).ne_zero
  have hI_ne : (X - C (1 : ℝ)) ≠ 0 := X_sub_C_ne_zero 1
  have hsqrt5 : 1 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr₁1 : r₁ ≠ 1 := by dsimp [r₁]; linarith
  have hr₂1 : r₂ ≠ 1 := by dsimp [r₂]; linarith
  have hr₁₂ : r₁ ≠ r₂ := by dsimp [r₁, r₂]; linarith
  have hmult : ∀ μ : ℝ, K.charpoly.rootMultiplicity μ =
      2 * ((if μ = r₁ then 1 else 0) + (if μ = r₂ then 1 else 0)) +
        (if μ = 1 then 1 else 0) := fun μ ↦ by
    rw [hK_char, Polynomial.rootMultiplicity_mul (mul_ne_zero hF_ne (mul_ne_zero hF_ne hI_ne)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hF_ne hI_ne),
      Polynomial.rootMultiplicity_mul hF_ne, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]; omega
  have hm1 : K.charpoly.rootMultiplicity 1 = 1 := by
    rw [hmult 1]; simp [hr₁1.symm, hr₂1.symm]
  have hmr₁ : K.charpoly.rootMultiplicity r₁ = 2 := by
    rw [hmult r₁]; simp [hr₁₂, hr₁1]
  have hmr₂ : K.charpoly.rootMultiplicity r₂ = 2 := by
    rw [hmult r₂]; simp [hr₁₂.symm, hr₂1]
  refine ⟨hS3, hB₁, by decide,
    by rw [LinearMap.ker_eq_top.mpr (by ext x i; simp [B₂]), finrank_top, Module.finrank_pi,
      Fintype.card_fin], by rw [rowRankDeficiency_def]; simp [B₂],
    hm1, by rw [hm1]; simp only [Fintype.card_fin]; omega,
    hmr₁, by rw [hmr₁]; simp only [Fintype.card_fin]; omega,
    hmr₂, by rw [hmr₂]; simp only [Fintype.card_fin]; omega, by decide⟩

end Papers.arxiv_2605_14157
