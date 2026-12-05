module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Holtrup, Jeroen Zuiddam, "Concise
   tensors with maximal symmetries", arXiv:2609.17280, https://arxiv.org/abs/2609.17280.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17280.AlgebraicGroup
public import Papers.arxiv_2609_17280.Binding
public import Papers.arxiv_2609_17280.BoundedRank
public import Papers.arxiv_2609_17280.Conventions
public import Papers.arxiv_2609_17280.Examples
public import Papers.arxiv_2609_17280.FiltrationBounds
public import Papers.arxiv_2609_17280.MatMulExample
public import Papers.arxiv_2609_17280.Profiles

/-!
# Main Theorems and Stabilizer-Dimension Formulas

This module assembles the headline results of Holtrup and Zuiddam (*Concise tensors with maximal
symmetries*, `arXiv:2609.17280`), stated directly in terms of the algebraic-group stabilizer
dimensions `stabDim` and `tupleStabDim`:

- **Section 1.1 examples**: `stabDim_unitTensor`, `stabDim_directSumTensor`,
  `stabDim_matMulTensor`, `stabDim_nullAlgebraTensor`, `stabDim_skewTensor`.
- **Section 1.2 (`th:CGLV`)**: `stabDim_le_of_isBinding` and `stabDim_eq_of_isBinding_iff`.
- **Section 1.4 (`th:matrix-tuple`)**: `tupleStabDim_le`.
- **Section 5 (`th:dim-stab-good-basis`)**: `stabDim_le_of_isInGoodBasis`.
- **Section 3 (`th:stab-dim-max-rank`, Footnote 2, `cor:n-squared`)**:
  `stabDim_le_of_maxRank_lt`, `stabDim_le_sq_of_two_lt_maxRank_lt`,
  and `stabDim_le_of_isConcise_maxRank`.
- **Section 1.3 & Section 3 (`th:main`)**: `stabDim_le_of_isConcise` and
  `stabDim_eq_sq_add_one_iff_of_isConcise`.
-/

public section

namespace Papers.arxiv_2609_17280

/-! ### Section 1.1: Stabilizer dimensions of explicit examples -/

section ExampleStabDims

/-- **Example `ex:unit` (`ex:scalar`)**: The diagonal tensor `E_n = ∑_{i=1}^n e_i ⊗ e_i ⊗ e_i`
has stabilizer dimension `2 * n`. -/
theorem stabDim_unitTensor (n : ℕ) : stabDim (unitTensor n) = 2 * n := by
  rw [stabDim_eq_finrank_stabLie, finrank_stabLie_unitTensor]

/-- **Example `ex:unit` (direct-sum additivity)**: For concise cubic tensors `S` and `T`,
`dim G_{S ⊕ T} = dim G_S + dim G_T`. -/
theorem stabDim_directSumTensor {n₁ n₂ : ℕ} {S : CubeTensor n₁} {T : CubeTensor n₂}
    (hS : IsConcise S) (hT : IsConcise T) :
    stabDim (directSumTensor S T) = stabDim S + stabDim T := by
  rw [stabDim_eq_finrank_stabLie, stabDim_eq_finrank_stabLie, stabDim_eq_finrank_stabLie,
    finrank_stabLie_directSumTensor hS hT]

/-- **Example `ex:matmul`**: For `m > 0`, the `m × m` matrix multiplication tensor has stabilizer
dimension `3 * m ^ 2 - 1`. -/
theorem stabDim_matMulTensor (m : ℕ) (hm : 0 < m) :
    stabDim (matMulTensor m) = 3 * m ^ 2 - 1 := by
  rw [stabDim_eq_finrank_stabLie, finrank_stabLie_matMulTensor m hm]

/-- **Example `ex:null-algebra`**: For `n > 0`, the null algebra tensor `N_n` has stabilizer
dimension `n ^ 2 + 1`. -/
theorem stabDim_nullAlgebraTensor {n : ℕ} (hn : 0 < n) :
    stabDim (nullAlgebraTensor n) = n ^ 2 + 1 := by
  rw [stabDim_eq_finrank_stabLie, finrank_stabLie_nullAlgebraTensor hn]

/-- **Example `ex:skew`**: The skew-symmetric tensor `D = e_1 ∧ e_2 ∧ e_3 ∈ ℂ^3 ⊗ ℂ^3 ⊗ ℂ^3` has
stabilizer dimension `10`. -/
theorem stabDim_skewTensor : stabDim skewTensor = 10 := by
  rw [stabDim_eq_finrank_stabLie, finrank_stabLie_skewTensor]

end ExampleStabDims

/-! ### Section 1.2: Binding tensors (`th:CGLV`) -/

section BindingTheorem

/-- **Theorem `th:CGLV` (upper bound)**: Every binding tensor `T ∈ ℂ^n ⊗ ℂ^n ⊗ ℂ^n` (`n > 0`)
satisfies `dim G_T ≤ n ^ 2 + 1`. -/
theorem stabDim_le_of_isBinding {n : ℕ} (hn : 0 < n) {T : CubeTensor n} (hT : IsBinding T) :
    stabDim T ≤ n ^ 2 + 1 := by
  rw [← stabDim_nullAlgebraTensor hn]
  exact stabDim_le_stabDim_nullAlgebra_of_isBinding hT

/-- **Theorem `th:CGLV` (equality characterization)**: For a binding tensor `T` (`n > 0`),
`dim G_T = n ^ 2 + 1` if and only if `T` is isomorphic to a mode permutation of the null algebra
tensor `N_n`. -/
theorem stabDim_eq_of_isBinding_iff {n : ℕ} (hn : 0 < n) {T : CubeTensor n} (hT : IsBinding T) :
    stabDim T = n ^ 2 + 1 ↔
      ∃ σ : Equiv.Perm (Fin 3), AreTensorIso T (permuteTensor σ (nullAlgebraTensor n)) := by
  rw [← stabDim_nullAlgebraTensor hn]
  exact stabDim_eq_stabDim_nullAlgebra_iff_of_isBinding hT

end BindingTheorem

/-! ### Section 1.4 & Section 5: Matrix-tuple and good-basis bounds -/

section MatrixTupleAndGoodBasis

/-- **Theorem `th:matrix-tuple`**: Let `M : Fin d → Matrix (Fin n) (Fin n) ℂ` satisfy
`∑_i col M_i = ∑_i row M_i = ℂ^n`, `q = tupleMaxRank M < n`, and `r_1 = c_1 = q`. Then
`dim G_{M_1, ..., M_d} ≤ ∑_i r_i c_i - r_2 (q - r_2)`. -/
theorem tupleStabDim_le {n d : ℕ}
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hcol : (⨆ i : Fin d, colSpace (M i)) = ⊤)
    (hrow : (⨆ i : Fin d, rowSpace (M i)) = ⊤)
    (hq : tupleMaxRank M < n)
    (h0 : ∀ hd : 0 < d,
      rowProfile M ⟨0, hd⟩ = tupleMaxRank M ∧ colProfile M ⟨0, hd⟩ = tupleMaxRank M) :
    tupleStabDim M ≤
      (∑ i : Fin d, rowProfile M i * colProfile M i) -
        rowProfile M ⟨1, Nat.lt_of_lt_of_le (by decide)
          (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq)⟩ *
          (tupleMaxRank M -
            rowProfile M ⟨1, Nat.lt_of_lt_of_le (by decide)
              (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq)⟩) := by
  rw [tupleStabDim_eq_finrank_tupleStabLie]
  exact finrank_tupleStabLie_le M hcol hrow hq h0

/-- **Theorem `th:dim-stab-good-basis`**: For a concise tensor `T` in a good basis with
`q = maxRank 2 T < n` and support length `d = profileSupportLen T`,
`dim G_T ≤ n * d + ∑_i r_i c_i - (q - 1)`. -/
theorem stabDim_le_of_isInGoodBasis {n : ℕ} {T : CubeTensor n}
    (hT : IsConcise T) (hgood : IsInGoodBasis T) (hq : maxRank 2 T < n) :
    stabDim T ≤
      n * profileSupportLen T +
        (∑ i : Fin n, tensorRowProfile T i * tensorColProfile T i) - (maxRank 2 T - 1) := by
  rw [stabDim_eq_finrank_stabLie]
  exact finrank_stabLie_le_of_isInGoodBasis hT hgood hq

end MatrixTupleAndGoodBasis

/-! ### Section 3 & Section 5: Max-rank stabilizer bound and Corollary `cor:n-squared` -/

section MaxRankBound

private lemma cubeTensor_one_ext {S T : CubeTensor 1}
    (h : tensorCoord S 0 0 0 = tensorCoord T 0 0 0) : S = T := by
  apply tensorCoord_ext
  intro i j k
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  have hk : k = 0 := Subsingleton.elim _ _
  subst hi; subst hj; subst hk
  exact h

private lemma two_le_of_isConcise_of_maxRank_lt {n : ℕ} {T : CubeTensor n}
    (hT : IsConcise T) {m : Fin 3} (hq : maxRank m T < n) : 2 ≤ n := by
  have hn : 0 < n := Nat.zero_lt_of_lt hq
  by_contra hlt
  have hn1 : n = 1 := by omega
  subst hn1
  have hq0 : maxRank m T = 0 := by omega
  have hzero : T = 0 := by
    apply cubeTensor_one_ext
    have hrk : (slice m T 0).rank = 0 := by
      have hle := rank_le_maxRank (slice_mem_sliceSpan m T 0)
      omega
    have hbot : LinearMap.range (slice m T 0).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hrk
    have hsm : (slice m T 0).mulVecLin (Pi.single 0 1) = 0 := by
      have hmem : (slice m T 0).mulVecLin (Pi.single 0 1) ∈ (⊥ : Submodule ℂ (Fin 1 → ℂ)) :=
        hbot ▸ LinearMap.mem_range_self _ _
      exact hmem
    have h00 : slice m T 0 0 0 = 0 := by
      have h := congrFun hsm 0
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h
    fin_cases m
    · simpa [slice_zero_apply] using h00
    · simpa [slice_one_apply] using h00
    · simpa [slice_two_apply] using h00
  have hdim := (isConcise_iff.mp hT).2.2
  rw [hzero, sliceSpan_def] at hdim
  have hbot : Submodule.span ℂ (Set.range (slice 2 (0 : CubeTensor 1))) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨k, rfl⟩
    simp
  rw [hbot, finrank_bot] at hdim
  omega

/-- **Theorem `th:stab-dim-max-rank`**: Let `T ∈ ℂ^n ⊗ ℂ^n ⊗ ℂ^n` be concise and let
`q = maxRank m T < n` for some direction `m : Fin 3`. Then
`dim G_T ≤ n ^ 2 + 1 - (q - 2) * (n - q)`. -/
theorem stabDim_le_of_maxRank_lt {n : ℕ} {T : CubeTensor n}
    (hT : IsConcise T) {m : Fin 3} (hq : maxRank m T < n) :
    stabDim T ≤ n ^ 2 + 1 - (maxRank m T - 2) * (n - maxRank m T) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap m 2
  let T₁ : CubeTensor n := permuteTensor σ T
  have hT₁ : IsConcise T₁ := isConcise_permuteTensor σ hT
  have hq₁ : maxRank 2 T₁ = maxRank m T := by
    rw [maxRank_permuteTensor, show σ.symm 2 = m by simp [σ]]
  obtain ⟨T₂, hIso, _, hgood⟩ := exists_areTensorIso_isInGoodBasis hT₁
  obtain ⟨g, rfl⟩ := areTensorIso_iff.mp hIso
  have hT₂ : IsConcise (tensorAction g T₁) := isConcise_tensorAction g hT₁
  have hq₂ : maxRank 2 (tensorAction g T₁) = maxRank m T := by
    rw [maxRank_tensorAction, hq₁]
  have hq₂_lt : maxRank 2 (tensorAction g T₁) < n := hq₂.symm ▸ hq
  have hn2 : 2 ≤ n := two_le_of_isConcise_of_maxRank_lt hT hq
  have hq_ge2 : 2 ≤ maxRank 2 (tensorAction g T₁) :=
    (two_le_maxRank_of_isConcise hn2 hT₂).2.2
  have hd2 : 2 ≤ profileSupportLen (tensorAction g T₁) :=
    two_le_profileSupportLen_of_goodBasis hT₂ hgood hq₂_lt
  have hdn : profileSupportLen (tensorAction g T₁) ≤ n := profileSupportLen_le _
  have hlast := profileSupportLen_pos_at_last hgood (by omega)
  have hzero : ∀ i : Fin n, profileSupportLen (tensorAction g T₁) ≤ i.1 →
      tensorColProfile (tensorAction g T₁) i = 0 ∧
        tensorRowProfile (tensorAction g T₁) i = 0 := fun i hi ↦
    ⟨tensorColProfile_eq_zero_of_ge_profileSupportLen hgood hi,
      tensorRowProfile_eq_zero_of_ge_profileSupportLen hgood hi⟩
  have haux := profile_numerics_aux hT₂ hgood hq₂_lt (by omega) hdn hlast hzero
  have hgood_bound := stabDim_le_of_isInGoodBasis hT₂ hgood hq₂_lt
  have hcomb := stabDim_bound_of_goodBasis_bound hq_ge2 hq₂_lt haux.1 haux.2 hgood_bound
  have hstab : stabDim (tensorAction g T₁) = stabDim T := by
    rw [stabDim_eq_of_areTensorIso (areTensorIso_iff.mpr ⟨g, rfl⟩), stabDim_permuteTensor]
  rwa [hstab, hq₂] at hcomb

/-- **Corollary `cor:n-squared`**: If `T ∈ ℂ^n ⊗ ℂ^n ⊗ ℂ^n` is concise and `2 < maxRank m T < n`
for some direction `m : Fin 3`, then `dim G_T ≤ n ^ 2`. -/
theorem stabDim_le_sq_of_two_lt_maxRank_lt {n : ℕ} {T : CubeTensor n}
    (hT : IsConcise T) {m : Fin 3} (hq2 : 2 < maxRank m T) (hqn : maxRank m T < n) :
    stabDim T ≤ n ^ 2 := by
  have h := stabDim_le_of_maxRank_lt hT hqn
  have hpos : 1 ≤ (maxRank m T - 2) * (n - maxRank m T) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hq2) (Nat.sub_pos_of_lt hqn)
  omega

end MaxRankBound

/-! ### Section 1.3 & Section 3: Main theorem (`th:main`) and Footnote 2 -/

section MainResult

private lemma unitTensor_one_eq_nullAlgebraTensor_one :
    unitTensor 1 = nullAlgebraTensor 1 := by
  apply cubeTensor_one_ext
  simp [tensorCoord_unitTensor, tensorCoord_nullAlgebraTensor]

private lemma areTensorIso_nullAlgebraTensor_one_of_isConcise {T : CubeTensor 1}
    (hT : IsConcise T) : AreTensorIso T (nullAlgebraTensor 1) := by
  have hc : tensorCoord T 0 0 0 ≠ 0 := by
    intro h0
    have hT0 : T = 0 := cubeTensor_one_ext (by simpa using h0)
    have hdim := (isConcise_iff.mp hT).2.2
    rw [hT0, sliceSpan_def] at hdim
    have hbot : Submodule.span ℂ (Set.range (slice 2 (0 : CubeTensor 1))) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨k, rfl⟩
      simp
    rw [hbot, finrank_bot] at hdim
    omega
  let c : ℂˣ := Units.mk0 (tensorCoord T 0 0 0) hc
  let g : TensorGroup 1 := ![scalarGL c, 1, 1]
  rw [areTensorIso_iff]
  refine ⟨g, ?_⟩
  apply cubeTensor_one_ext
  rw [tensorCoord_tensorAction]
  simp [g, c, tensorCoord_nullAlgebraTensor]

private lemma exists_maxRank_lt_of_not_isBinding {n : ℕ} {T : CubeTensor n}
    (hnb : ¬ IsBinding T) : ∃ m : Fin 3, maxRank m T < n := by
  by_contra hall
  push Not at hall
  apply hnb
  rw [isBinding_iff]
  exact ⟨0, 1, by decide,
    le_antisymm (maxRank_le 0 T) (hall 0), le_antisymm (maxRank_le 1 T) (hall 1)⟩

/-- **Main Theorem (`th:main`, upper bound)**: Every concise tensor `T ∈ ℂ^n ⊗ ℂ^n ⊗ ℂ^n`
(`n > 0`) satisfies `dim G_T ≤ n ^ 2 + 1`. -/
theorem stabDim_le_of_isConcise {n : ℕ} (hn : 0 < n) {T : CubeTensor n} (hT : IsConcise T) :
    stabDim T ≤ n ^ 2 + 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hIso := areTensorIso_nullAlgebraTensor_one_of_isConcise hT
    rw [stabDim_eq_of_areTensorIso hIso, stabDim_nullAlgebraTensor (by decide)]
  · have hn2 : 2 ≤ n := by omega
    by_cases hbind : IsBinding T
    · exact stabDim_le_of_isBinding hn hbind
    · obtain ⟨m, hm⟩ := exists_maxRank_lt_of_not_isBinding hbind
      have hq2 : 2 ≤ maxRank m T := by
        have hall := two_le_maxRank_of_isConcise hn2 hT
        fin_cases m
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2
      have hn3 : 3 ≤ n := by omega
      rcases eq_or_lt_of_le hq2 with hq_eq | hq_gt
      · rcases binding_or_iso_skewTensor_of_maxRank_eq_two hn3 hT hq_eq.symm with
          hbind' | ⟨h3, hIso⟩
        · exact (hbind hbind').elim
        · subst h3
          rw [castCubeTensor_rfl, LinearEquiv.refl_apply] at hIso
          rw [stabDim_eq_of_areTensorIso hIso, stabDim_skewTensor]
          norm_num
      · exact (stabDim_le_sq_of_two_lt_maxRank_lt hT hq_gt hm).trans (Nat.le_succ _)

/-- **Main Theorem (`th:main`, equality characterization)**: For a concise tensor
`T ∈ ℂ^n ⊗ ℂ^n ⊗ ℂ^n` (`n > 0`), `dim G_T = n ^ 2 + 1` if and only if either
(1) `T` is isomorphic to a mode permutation of the null algebra tensor `N_n`, or
(2) `n = 3` and `T` is isomorphic to the skew-symmetric tensor `D = e_1 ∧ e_2 ∧ e_3`. -/
theorem stabDim_eq_sq_add_one_iff_of_isConcise {n : ℕ} (hn : 0 < n) {T : CubeTensor n}
    (hT : IsConcise T) :
    stabDim T = n ^ 2 + 1 ↔
      (∃ σ : Equiv.Perm (Fin 3), AreTensorIso T (permuteTensor σ (nullAlgebraTensor n))) ∨
        (∃ h : n = 3, AreTensorIso (castCubeTensor h T) skewTensor) := by
  constructor
  · intro heq
    by_cases hn1 : n = 1
    · subst hn1
      left
      refine ⟨1, ?_⟩
      rw [permuteTensor_one, LinearEquiv.refl_apply]
      exact areTensorIso_nullAlgebraTensor_one_of_isConcise hT
    · have hn2 : 2 ≤ n := by omega
      by_cases hbind : IsBinding T
      · exact Or.inl ((stabDim_eq_of_isBinding_iff hn hbind).mp heq)
      · obtain ⟨m, hm⟩ := exists_maxRank_lt_of_not_isBinding hbind
        have hq2 : 2 ≤ maxRank m T := by
          have hall := two_le_maxRank_of_isConcise hn2 hT
          fin_cases m
          · exact hall.1
          · exact hall.2.1
          · exact hall.2.2
        have hn3 : 3 ≤ n := by omega
        rcases eq_or_lt_of_le hq2 with hq_eq | hq_gt
        · rcases binding_or_iso_skewTensor_of_maxRank_eq_two hn3 hT hq_eq.symm with
            hbind' | hskew
          · exact (hbind hbind').elim
          · exact Or.inr hskew
        · have hle := stabDim_le_sq_of_two_lt_maxRank_lt hT hq_gt hm
          omega
  · rintro (⟨σ, hIso⟩ | ⟨h3, hIso⟩)
    · rw [stabDim_eq_of_areTensorIso hIso, stabDim_permuteTensor, stabDim_nullAlgebraTensor hn]
    · subst h3
      rw [castCubeTensor_rfl, LinearEquiv.refl_apply] at hIso
      rw [stabDim_eq_of_areTensorIso hIso, stabDim_skewTensor]
      norm_num

/-- **Theorem `th:stab-dim-max-rank` (Footnote 2, unconditional form)**: The max-rank stabilizer
dimension bound `dim G_T ≤ n ^ 2 + 1 - (q - 2) * (n - q)` holds for every concise tensor
`T ∈ ℂ^n ⊗ ℂ^n ⊗ ℂ^n` (`n > 0`) and every direction `m : Fin 3`, without assuming `q < n`. -/
theorem stabDim_le_of_isConcise_maxRank {n : ℕ} (hn : 0 < n) {T : CubeTensor n}
    (hT : IsConcise T) (m : Fin 3) :
    stabDim T ≤ n ^ 2 + 1 - (maxRank m T - 2) * (n - maxRank m T) := by
  rcases lt_or_eq_of_le (maxRank_le m T) with hlt | heq
  · exact stabDim_le_of_maxRank_lt hT hlt
  · rw [heq, Nat.sub_self, mul_zero, Nat.sub_zero]
    exact stabDim_le_of_isConcise hn hT

end MainResult

end Papers.arxiv_2609_17280
