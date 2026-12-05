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

public import Papers.arxiv_2605_14157.ArrowEigenvalueBounds
public import Papers.arxiv_2605_14157.ErrataModels
public import Papers.arxiv_2605_14157.TridiagEigenvalueBounds

/-!
# Spectral Bound Counterexamples and Intended-Domain $\mathcal{S}^3$ Witnesses

Genuine-carrier counterexamples for Section 4.3.3 and joint non-degenerate intended-domain
$\mathcal{S}^3$ witnesses from Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`), under
standard Lean axioms:

1. **Section 4.3.3 Equation `\label{eq:s}` and Theorem 6**: `erratum_tridiagPaperCubicS_ne`,
   `erratum_tridiagEigenvalue_thm6_swapped`.
2. **Joint non-degenerate intended-domain $\mathcal{S}^3$ witnesses**:
   `intendedDomain_arrow_witness`, `intendedDomain_tridiag_witness`.

## References

- Susanne Bradley and Chen Greif, *Classification of Double Saddle-Point Systems*,
  `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 4.3.3
  (`\label{eq:s}`, lines 1480–1484; Theorem 6, lines 1499–1505); see
  `Papers/arxiv-2605.14157/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped Finset

/-! ### 1. Section 4.3.3 `eq:s` and Theorem 6 Counterexamples -/

/-- **§4.3.3 Equation `\label{eq:s}` counterexample (`bg_arxiv_R.tex`, lines 1480–1484)**: on
`(Fin 2 ⊕ Fin 2) ⊕ Fin 2`, the literal `tridiagPaperCubicS` differs from both `tridiagUpperCubic`
and `(tridiagReducedUpper ...).charpoly`. -/
theorem erratum_tridiagPaperCubicS_ne :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let A₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 5]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hA₃ : A₃.PosDef),
      IsS3Tridiag A₁ A₂ A₃ B₁ B₂ ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      let μ₁max := maxEig hA₁.isHermitian
      let μ₂min := minEig hA₂.isHermitian
      let μ₂max := maxEig hA₂.isHermitian
      let μ₃max := maxEig hA₃.isHermitian
      let σ₁max := maxRowSingularValue B₁
      let σ₂max := maxRowSingularValue B₂
      tridiagPaperCubicS μ₁max μ₂min μ₂max μ₃max σ₁max σ₂max ≠
          tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max ∧
        (tridiagReducedUpper μ₁max μ₂min μ₃max σ₁max σ₂max).charpoly ≠
          tridiagPaperCubicS μ₁max μ₂min μ₂max μ₃max σ₁max σ₂max := by
  intro A₁ A₂ A₃ B₁ B₂
  have hA₁ : A₁.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hA₂ : A₂.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hA₃ : A₃.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hB : (1 : Matrix (Fin 2) (Fin 2) ℝ).HasFullRowRank := hasFullRowRank_one
  have hne : tridiagPaperCubicS (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
      (maxEig hA₂.isHermitian) (maxEig hA₃.isHermitian)
      (maxRowSingularValue B₁) (maxRowSingularValue B₂) ≠
      tridiagUpperCubic (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
        (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂) := by
    intro heq; have h0 := congr_arg (Polynomial.eval 0) heq
    rw [maxEig_eq_of_eq_diagonal hA₁.isHermitian rfl (i₀ := 1)
        (fun i ↦ by fin_cases i <;> norm_num),
      minEig_eq_of_eq_diagonal hA₂.isHermitian rfl (i₀ := 0)
        (fun i ↦ by fin_cases i <;> norm_num),
      maxEig_eq_of_eq_diagonal hA₂.isHermitian rfl (i₀ := 1)
        (fun i ↦ by fin_cases i <;> norm_num),
      maxEig_eq_of_eq_diagonal hA₃.isHermitian rfl (i₀ := 1)
        (fun i ↦ by fin_cases i <;> norm_num),
      show B₁ = 1 from rfl, show B₂ = 1 from rfl, maxRowSingularValue_one, tridiagPaperCubicS_def,
      tridiagUpperCubic_def] at h0; simp at h0
  refine ⟨hA₁, hA₂, hA₃, isS3Tridiag_of_hasFullRowRank hA₁ hA₂.posSemidef hA₃.posSemidef hB hB,
    hB, hB, hne, ?_⟩
  rw [charpoly_tridiagReducedUpper]; exact hne.symm

/-- **§4.3.3 Theorem 6 swapped-endpoints counterexample (`bg_arxiv_R.tex`, lines 1499–1505)**: on
`(Fin 2 ⊕ Fin 2) ⊕ Fin 2` with $A_1 = A_3 = \mathrm{diag}(1, 10)$, $A_2 = \mathrm{diag}(5, 0)$,
and $B_1 = B_2 = I_2$, $\mathcal{T}$ has eigenvalues strictly below $s^-$ and strictly above
$t^+_{\max}$. -/
theorem erratum_tridiagEigenvalue_thm6_swapped :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 0]
    let A₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosDef)
      (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian),
      IsS3Tridiag A₁ A₂ A₃ B₁ B₂ ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      let s := tridiagUpperCubic (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
        (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)
      let t := tridiagLowerCubic (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
        (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)
      tridiagPaperCubicS (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
          (maxEig hA₂.isHermitian) (maxEig hA₃.isHermitian)
          (maxRowSingularValue B₁) (maxRowSingularValue B₂) = s ∧
        (∃ sNeg : ℝ, sNeg < 0 ∧ s.eval sNeg = 0 ∧ (∀ r, r < 0 → s.eval r = 0 → r = sNeg) ∧
          ∃ k₁, hT.eigenvalues k₁ < sNeg) ∧
        (∃ tPlusMax : ℝ, 0 < tPlusMax ∧ t.eval tPlusMax = 0 ∧
          (∀ r, t.eval r = 0 → r ≤ tPlusMax) ∧ ∃ k₂, tPlusMax < hT.eigenvalues k₂) := by
  intro A₁ A₂ A₃ B₁ B₂
  have hA₁ : A₁.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hA₂ : A₂.PosSemidef := Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hA₃ : A₃.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hT := isHermitian_tridiagMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂
  have hμ₁min : minEig hA₁.isHermitian = 1 := by
    simpa using minEig_eq_of_eq_diagonal hA₁.isHermitian rfl (i₀ := 0)
      (fun i ↦ by fin_cases i <;> norm_num)
  have hμ₁max : maxEig hA₁.isHermitian = 10 := by
    simpa using maxEig_eq_of_eq_diagonal hA₁.isHermitian rfl (i₀ := 1)
      (fun i ↦ by fin_cases i <;> norm_num)
  have hμ₂min : minEig hA₂.isHermitian = 0 := by
    simpa using minEig_eq_of_eq_diagonal hA₂.isHermitian rfl (i₀ := 1)
      (fun i ↦ by fin_cases i <;> norm_num)
  have hμ₂max : maxEig hA₂.isHermitian = 5 := by
    simpa using maxEig_eq_of_eq_diagonal hA₂.isHermitian rfl (i₀ := 0)
      (fun i ↦ by fin_cases i <;> norm_num)
  have hμ₃min : minEig hA₃.isHermitian = 1 := by
    simpa using minEig_eq_of_eq_diagonal hA₃.isHermitian rfl (i₀ := 0)
      (fun i ↦ by fin_cases i <;> norm_num)
  have hμ₃max : maxEig hA₃.isHermitian = 10 := by
    simpa using maxEig_eq_of_eq_diagonal hA₃.isHermitian rfl (i₀ := 1)
      (fun i ↦ by fin_cases i <;> norm_num)
  have hσ₁ : maxRowSingularValue B₁ = 1 := maxRowSingularValue_one
  have hσ₂ : maxRowSingularValue B₂ = 1 := maxRowSingularValue_one
  have hs_eq : tridiagPaperCubicS (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
      (maxEig hA₂.isHermitian) (maxEig hA₃.isHermitian) (maxRowSingularValue B₁)
      (maxRowSingularValue B₂) = tridiagUpperCubic (maxEig hA₁.isHermitian)
      (minEig hA₂.isHermitian) (maxEig hA₃.isHermitian) (maxRowSingularValue B₁)
      (maxRowSingularValue B₂) := by
    rw [hμ₂min, tridiagPaperCubicS_def, tridiagUpperCubic_def]; simp
  obtain ⟨s₁, _, _, hs₁_neg, _, _, _, hs₁_e, _, _, hs_roots, _, _⟩ :=
    tridiagUpperCubic_roots_structure (μ₁max := 10) (μ₂min := 0) (μ₃max := 10)
      (σ₁max := 1) (σ₂max := 1) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hs₁_gt : -1 < s₁ := by
    by_contra hle; push Not at hle
    have hev := eval_tridiagUpperCubic_eq 10 0 10 1 1 s₁
    rw [hs₁_e, show (s₁ - 10) * ((s₁ + 0) * (s₁ - 10) - 1 ^ 2) - 1 ^ 2 * (s₁ - 10) =
      (s₁ - 10) * (s₁ ^ 2 - 10 * s₁ - 2) from by ring] at hev; nlinarith
  have hs_uniq : ∀ r, r < 0 → (tridiagUpperCubic 10 0 10 1 1).eval r = 0 → r = s₁ := by
    intro r hr_neg hr_e
    have hmem := (Polynomial.mem_roots (tridiagUpperCubic_monic 10 0 10 1 1).ne_zero).mpr hr_e
    rw [hs_roots, Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hmem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> first | rfl | linarith
  obtain ⟨t₁, t₂, t₃, ht₁_neg, ht₂_pos, ht₂_le, ht₃_gt, _, _, ht₃_e, ht_roots, _, _⟩ :=
    tridiagLowerCubic_roots_structure (μ₁min := 1) (μ₂max := 5) (μ₃min := 1) (σ₁max := 1)
      (σ₂max := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht₃_lt : t₃ < 2 := by
    by_contra hge; push Not at hge
    have hev := eval_tridiagUpperCubic_eq 1 5 1 1 1 t₃
    rw [← tridiagLowerCubic_eq_tridiagUpperCubic, ht₃_e,
      show (t₃ - 1) * ((t₃ + 5) * (t₃ - 1) - 1 ^ 2) - 1 ^ 2 * (t₃ - 1) =
        (t₃ - 1) * (t₃ ^ 2 + 4 * t₃ - 7) from by ring] at hev; nlinarith
  have ht_max : ∀ r, (tridiagLowerCubic 1 5 1 1 1).eval r = 0 → r ≤ t₃ := by
    intro r hr_e; rw [tridiagLowerCubic_eq_tridiagUpperCubic] at hr_e ht_roots
    have hmem := (Polynomial.mem_roots (tridiagUpperCubic_monic 1 5 1 1 1).ne_zero).mpr hr_e
    rw [ht_roots, Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hmem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> linarith [ht₁_neg, ht₂_pos, ht₂_le, ht₃_gt]
  have hsq11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hsq27 : Real.sqrt 27 ^ 2 = 27 := Real.sq_sqrt (by norm_num)
  set lam₁ : ℝ := -2 - Real.sqrt 11
  let v₁ : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ := Matrix.vec3 ![1, 0] ![-3 - Real.sqrt 11, 0] ![1, 0]
  have hA₁v₁ : A₁ *ᵥ ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [A₁, mulVec_diagonal]
  have hA₂v₁ : A₂ *ᵥ ![-3 - Real.sqrt 11, 0] = ![5 * (-3 - Real.sqrt 11), 0] := by
    ext i; fin_cases i <;> simp [A₂, mulVec_diagonal]
  have heig₁ : tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ v₁ = lam₁ • v₁ := by
    rw [show v₁ = Matrix.vec3 ![1, 0] ![-3 - Real.sqrt 11, 0] ![1, 0] from rfl,
      tridiagMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_smul, Matrix.vec3_ext_iff]
    simp only [zero_mulVec, add_zero, zero_add, neg_mulVec, show A₃ = A₁ from rfl, B₁, B₂,
      one_mulVec, transpose_one, hA₁v₁, hA₂v₁]
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i
      · simp [lam₁]; linarith
      · simp
    · ext i; fin_cases i
      · simp [lam₁]; nlinarith [hsq11]
      · simp
    · ext i; fin_cases i
      · simp [lam₁]; linarith
      · simp
  obtain ⟨k₁, hk₁⟩ := exists_eigenvalue_of_mulVec hT
    (fun h0 ↦ by have := congr_fun h0 (Sum.inl (Sum.inl 0)); norm_num [v₁] at this) heig₁
  set lam₂ : ℝ := 5 + Real.sqrt 27
  let v₂ : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ := Matrix.vec3 ![0, 1] ![0, Real.sqrt 27 - 5] ![0, 1]
  have hA₁v₂ : A₁ *ᵥ ![0, 1] = ![0, 10] := by
    ext i; fin_cases i <;> simp [A₁, mulVec_diagonal]
  have hA₂v₂ : A₂ *ᵥ ![0, Real.sqrt 27 - 5] = ![0, 0] := by
    ext i; fin_cases i <;> simp [A₂, mulVec_diagonal]
  have heig₂ : tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ v₂ = lam₂ • v₂ := by
    rw [show v₂ = Matrix.vec3 ![0, 1] ![0, Real.sqrt 27 - 5] ![0, 1] from rfl,
      tridiagMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_smul, Matrix.vec3_ext_iff]
    simp only [zero_mulVec, add_zero, zero_add, neg_mulVec, show A₃ = A₁ from rfl, B₁, B₂,
      one_mulVec, transpose_one, hA₁v₂, hA₂v₂]
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i
      · simp
      · simp [lam₂]; linarith
    · ext i; fin_cases i
      · simp
      · simp [lam₂]; nlinarith [hsq27]
    · ext i; fin_cases i
      · simp
      · simp [lam₂]; linarith
  obtain ⟨k₂, hk₂⟩ := exists_eigenvalue_of_mulVec hT
    (fun h0 ↦ by have := congr_fun h0 (Sum.inl (Sum.inl 1)); norm_num [v₂] at this) heig₂
  have hsqrt11_gt : 3 < Real.sqrt 11 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt27_gt : 5 < Real.sqrt 27 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨hA₁, hA₂, hA₃, hT, isS3Tridiag_of_hasFullRowRank hA₁ hA₂ hA₃.posSemidef
      hasFullRowRank_one hasFullRowRank_one, hasFullRowRank_one, hasFullRowRank_one, hs_eq,
    ⟨s₁, hs₁_neg, by simpa only [hμ₁max, hμ₂min, hμ₃max, hσ₁, hσ₂] using hs₁_e,
      fun r hr hre ↦ hs_uniq r hr (by simpa only [hμ₁max, hμ₂min, hμ₃max, hσ₁, hσ₂] using hre),
      k₁, by rw [hk₁]; dsimp [lam₁]; linarith⟩,
    ⟨t₃, ht₂_pos.trans (lt_of_le_of_lt ht₂_le ht₃_gt),
      by simpa only [hμ₁min, hμ₂max, hμ₃min, hσ₁, hσ₂] using ht₃_e,
      fun r hre ↦ ht_max r (by simpa only [hμ₁min, hμ₂max, hμ₃min, hσ₁, hσ₂] using hre),
      k₂, by rw [hk₂]; dsimp [lam₂]; linarith⟩⟩

/-! ### 2. Non-Degenerate Intended-Domain $\mathcal{S}^3$ Witnesses -/

/-- **Non-degenerate $\mathcal{S}^3$ block-arrow witness**: joint structural, factorization,
inertia, and spectral bounds on `(Fin 3 ⊕ Fin 1) ⊕ Fin 1` with non-scalar $A_1$. -/
theorem intendedDomain_arrow_witness :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 5]
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let B₁ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 0]]
    let B₂ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 1, 1]]
    ∃ (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
      (hM : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian)
      (hRU : (arrowReducedUpper (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
        (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian)
      (hRL : (arrowReducedLower (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
        (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian),
      IsS3Arrow A₁ A₂ A₃ B₁ B₂ ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ ∧
      (arrowSchur₁ A₁ A₂ B₁).PosDef ∧ (arrowSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef ∧
      arrowMatrix A₁ A₂ A₃ B₁ B₂ =
        arrowL A₁ A₂ B₁ B₂ * arrowD A₁ A₂ A₃ B₁ B₂ * (arrowL A₁ A₂ B₁ B₂)ᵀ ∧
      #{k | 0 < hM.eigenvalues k} = 3 ∧ #{k | hM.eigenvalues k < 0} = 2 ∧
      0 < minRowSingularValue (Matrix.fromRows B₁ B₂) ∧
      ∀ k : (Fin 3 ⊕ Fin 1) ⊕ Fin 1, hM.eigenvalues k ∈
        Set.Icc hRL.minEigenvalue
          ((maxEig hA₁.isHermitian - Real.sqrt (maxEig hA₁.isHermitian ^ 2 +
            4 * minRowSingularValue (Matrix.fromRows B₁ B₂) ^ 2)) / 2) ∪
          Set.Icc (minEig hA₁.isHermitian) hRU.maxEigenvalue := by
  intro A₁ A₂ A₃ B₁ B₂
  have hA₁ : A₁.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hA₂ : A₂.PosDef := by
    rw [show A₂ = 1 by ext i j; fin_cases i; fin_cases j; rfl]; exact PosDef.one
  have hA₃ : A₃.PosDef := by
    rw [show A₃ = Matrix.diagonal ![2] by ext i j; fin_cases i; fin_cases j; rfl]
    exact Matrix.PosDef.diagonal (fun i ↦ by fin_cases i; norm_num)
  have hB₁ : B₁.HasFullRowRank := hasFullRowRank_fin_one_of_ne 0 (by norm_num [B₁])
  have hB₂ : B₂.HasFullRowRank := hasFullRowRank_fin_one_of_ne 2 (by norm_num [B₂])
  have hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ :=
    disjoint_range_of_eq_zero fun y₁ y₂ h ↦ by
      ext i; fin_cases i; simpa [B₁, B₂, mulVec, dotProduct] using congr_fun h 0
  have hS3 := isS3Arrow_of_posDef₃_or_disjoint_range hA₁ hA₂.posSemidef hA₃.posSemidef hB₁ hB₂
    (Or.inr hdisj)
  have hS₁ := posDef_arrowSchur₁ hA₁ hA₂.posSemidef hB₁
  have hM := isHermitian_arrowMatrix hA₁.isHermitian hA₂.posSemidef.isHermitian
    hA₃.posSemidef.isHermitian B₁ B₂
  have hRU := isSymm_arrowReducedUpper (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
    (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)
  have hRL := isSymm_arrowReducedLower (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
    (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)
  have hInert := inertia_arrowMatrix B₁ B₂ hA₁.posSemidef hA₂.posSemidef hA₃.posSemidef
    hS3.isUnit_matrix hM
  have hEig := eigenvalues_arrowMatrix_mem_Icc_union hA₁ hA₂.posSemidef hA₃.posSemidef
    hB₁ hB₂ hdisj hM hRU hRL
  refine ⟨hA₁, hA₂.posSemidef, hA₃.posSemidef, hM, hRU, hRL, hS3, hB₁, hB₂, hdisj, hS₁,
    (posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA₁ hA₂.posSemidef hA₃.posSemidef hB₁).mpr
      hS3.isUnit_matrix,
    arrowMatrix_eq_arrowL_mul_arrowD_mul_transpose (A₃ := A₃) (B₂ := B₂)
      hA₁.isHermitian.isSymm hA₂.posSemidef.isHermitian.isSymm hA₁.isUnit hS₁.isUnit,
    by simpa using hInert.2.1, by simpa using hInert.2.2, hEig.1, hEig.2⟩

/-- **Non-degenerate $\mathcal{S}^3$ block-tridiagonal witness**: joint structural, factorization,
inertia, and spectral bounds on `(Fin 3 ⊕ Fin 2) ⊕ Fin 1` with non-scalar $A_1, A_2$. -/
theorem intendedDomain_tridiag_witness :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 5]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let B₁ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 1]]
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    ∃ (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
      (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian)
      (hRTPlus : (tridiagReducedUpper (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
        (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian)
      (hRTMinus : (tridiagReducedLower (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
        (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian),
      IsS3Tridiag A₁ A₂ A₃ B₁ B₂ ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      (tridiagSchur₁ A₁ A₂ B₁).PosDef ∧ (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef ∧
      tridiagMatrix A₁ A₂ A₃ B₁ B₂ =
        tridiagL A₁ A₂ B₁ B₂ * tridiagD A₁ A₂ A₃ B₁ B₂ * (tridiagL A₁ A₂ B₁ B₂)ᵀ ∧
      #{k | 0 < hT.eigenvalues k} = 4 ∧ #{k | hT.eigenvalues k < 0} = 2 ∧
      ∀ k : (Fin 3 ⊕ Fin 2) ⊕ Fin 1, hT.eigenvalues k ∈
        Set.Icc hRTMinus.minEigenvalue
          ((maxEig hA₁.isHermitian - Real.sqrt (maxEig hA₁.isHermitian ^ 2 +
            4 * minRowSingularValue B₁ ^ 2)) / 2) ∪
          Set.Icc (rPlusMin (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
            (maxRowSingularValue B₁) (minRowSingularValue B₂)) hRTPlus.maxEigenvalue := by
  intro A₁ A₂ A₃ B₁ B₂
  have hA₁ : A₁.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hA₂ : A₂.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hA₃ : A₃.PosDef := by
    rw [show A₃ = 1 by ext i j; fin_cases i; fin_cases j; rfl]; exact PosDef.one
  have hB₁ : B₁.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    have h0 := congr_fun hy 0; have h1 := congr_fun hy 1
    simp [B₁, mulVec, dotProduct] at h0 h1; ext i; fin_cases i <;> assumption
  have hB₂ : B₂.HasFullRowRank := hasFullRowRank_fin_one_of_ne 0 (by norm_num [B₂])
  have hS3 := isS3Tridiag_of_hasFullRowRank hA₁ hA₂.posSemidef hA₃.posSemidef hB₁ hB₂
  have hS₁ := posDef_tridiagSchur₁ hA₁ hA₂.posSemidef hB₁
  have hT := isHermitian_tridiagMatrix hA₁.isHermitian hA₂.posSemidef.isHermitian
    hA₃.posSemidef.isHermitian B₁ B₂
  have hRTPlus := isHermitian_tridiagReducedUpper (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
    (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)
  have hRTMinus := isHermitian_tridiagReducedLower (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
    (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)
  have hInert := inertia_tridiagMatrix B₁ B₂ hA₁.posSemidef hA₂.posSemidef hA₃.posSemidef
    hS3.isUnit_matrix hT
  refine ⟨hA₁, hA₂.posSemidef, hA₃.posSemidef, hT, hRTPlus, hRTMinus, hS3, hB₁, hB₂, hS₁,
    (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix hA₁ hA₂.posSemidef hA₃.posSemidef hB₁).mpr
      hS3.isUnit_matrix,
    tridiagMatrix_eq_tridiagL_mul_tridiagD_mul_transpose (A₃ := A₃) (B₂ := B₂)
      hA₁.isHermitian.isSymm hA₂.posSemidef.isHermitian.isSymm hA₁.isUnit hS₁.isUnit,
    by simpa using hInert.2.1, by simpa using hInert.2.2,
    eigenvalues_tridiagMatrix_mem_Icc_union hA₁ hA₂.posSemidef hA₃.posSemidef
      hB₁ hB₂ hT hRTPlus hRTMinus⟩

end Papers.arxiv_2605_14157
