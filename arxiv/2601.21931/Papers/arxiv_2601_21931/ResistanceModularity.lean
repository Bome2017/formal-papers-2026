module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Ignacio Echave-Sustaeta
   Rodríguez, Frank Röttger, "Extremal conditional independence for Hüsler-Reiss distributions
   via modular functions", arXiv:2601.21931, https://arxiv.org/abs/2601.21931. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21931.Defs
public import Papers.arxiv_2601_21931.Preliminaries
public import Papers.arxiv_2601_21931.ResistanceRadius
import PaperLib.LinearAlgebra.Matrix.MMatrix
import PaperLib.LinearAlgebra.Matrix.MMatrixInverse

/-!
# Extremal Conditional Independence via Modularity of $\sigma^2$ (Section 4.2)

This module formalizes Section 4.2 of Devriendt, Echave-Sustaeta Rodríguez, and Röttger,
"Extremal conditional independence for Hüsler–Reiss distributions via modular functions":

1. **Submodularity and modularity characterization of extremal CI (Theorem 4.4)**:
   - Exact Schur-complement submodularity identity (`marginalSigmaSq_submodularity_eq`),
   - Pairwise-to-block extremal CI equivalence (`extremalCondIndep_iff_forall_pair`),
   - Submodularity under $\mathrm{EMTP}_2$ and $\mathbf{p} \ge 0$ (`marginalSigmaSq_submodular`),
   - Extremal CI implies modularity (`marginalSigmaSq_modular_of_extremalCondIndep`),
   - Repaired equivalence $\sigma^2(ABC) + \sigma^2(C) = \sigma^2(AC) + \sigma^2(BC) \iff
     \mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$ under $\mathrm{EMTP}_2$ and
     $\mathbf{p} > 0$ (`marginalSigmaSq_modular_iff_extremalCondIndep`),
   - Case 1 erratum counterexample (`path4Variogram` and
     `theorem_sigmasq_nonneg_curvature_counterexample`) refuting the literal $\mathbf{p} \ge 0$
     hypothesis in Theorem 4.4.
2. **Four-cycle polynomial characterization (Example 4)**:
   - Rational polynomials `fourCycleQ13` and `fourCycleQ24` with strictly positive denominators
     (`fourCycle_sigmaSq_gap_13_eq`, `fourCycle_sigmaSq_gap_24_eq`),
   - Equivalence with extremal CI under $\mathrm{EMTP}_2$ and $\mathbf{p} > 0$
     (`fourCycleQ13_eq_zero_iff_extremalCondIndep`, `fourCycleQ24_eq_zero_iff_extremalCondIndep`),
   - Instantiation on `fourCycleVariogram` (`fourCycleVariogram_sigmaSq_modularity`).
3. **Marginal modularity criterion (Corollary 4.5)**:
   - Repaired characterization restricted to $\mathbf{Y}_{(ABC)}$
     (`extremalCondIndep_iff_marginalSigmaSq_modular_of_marginal`),
   - Case 1 erratum counterexample (`cor_ci_from_sigma_literal_counterexample`) refuting the
     literal $\sigma^2(AB)$ typo on `fourCycleVariogram`.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open Matrix Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2601_21931

/-! ### Private reindexing helpers -/

private def finsetUnivEquiv (ι : Type*) [Fintype ι] : ↥(Finset.univ : Finset ι) ≃ ι where
  toFun := Subtype.val
  invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
  left_inv := fun _ ↦ Subtype.ext rfl
  right_inv := fun _ ↦ rfl

private lemma marginalSigmaSq_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℝ) :
    marginalSigmaSq Γ Finset.univ = resistanceRadius Γ := by
  rw [marginalSigmaSq_def]
  have hsub : marginalVariogram Γ (Finset.univ : Finset ι) =
      Γ.submatrix (finsetUnivEquiv ι) (finsetUnivEquiv ι) := by
    ext i j; simp [finsetUnivEquiv]
  rw [hsub, resistanceRadius_submatrix_equiv]

private lemma posDef_quadForm_nonneg {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℝ} (hM : M.PosDef) (v : κ → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg v

/-! ### 1. Exact Schur-complement submodularity identity and Theorem 4.4 -/

/-- Exact Schur-complement submodularity identity (Equation 5): for any variogram $\Gamma$ and
pairwise disjoint $A, B, C$ with $C$ nonempty, writing
$L = \Theta(A \cup B \cup C)_{A \cup B, A \cup B}$ on $A \oplus B$, $K = L^{-1}$, and
$(\mathbf{p}_A, \mathbf{p}_B)$ for the restrictions of $\mathbf{p}(A \cup B \cup C)$,
$$\sigma^2(AC) + \sigma^2(BC) - \sigma^2(ABC) - \sigma^2(C)
  = \mathbf{p}_B^\top K_{AB}^\top K_{AA}^{-1} K_{AB} \mathbf{p}_B
  + \mathbf{p}_A^\top K_{AB} K_{BB}^{-1} K_{AB}^\top \mathbf{p}_A
  + 2 \mathbf{p}_A^\top K_{AB} \mathbf{p}_B.$$ -/
theorem marginalSigmaSq_submodularity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    let eAB : A ⊕ B → ↥(A ∪ B ∪ C) :=
      Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left C (Finset.mem_union_left B a.2)⟩)
        (fun b ↦ ⟨b.1, Finset.mem_union_left C (Finset.mem_union_right A b.2)⟩)
    let L : Matrix (A ⊕ B) (A ⊕ B) ℝ := (marginalPrecision Γ (A ∪ B ∪ C)).submatrix eAB eAB
    let K : Matrix (A ⊕ B) (A ⊕ B) ℝ := L⁻¹
    let pA : A → ℝ := fun a ↦ marginalCurvature Γ (A ∪ B ∪ C) (eAB (Sum.inl a))
    let pB : B → ℝ := fun b ↦ marginalCurvature Γ (A ∪ B ∪ C) (eAB (Sum.inr b))
    marginalSigmaSq Γ (A ∪ C) + marginalSigmaSq Γ (B ∪ C) -
        marginalSigmaSq Γ (A ∪ B ∪ C) - marginalSigmaSq Γ C =
      pB ⬝ᵥ ((K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂) *ᵥ pB) +
        pA ⬝ᵥ ((K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᵀ) *ᵥ pA) +
        2 * (pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB)) := by
  intro eAB L K pA pB
  let I : Finset ι := A ∪ B ∪ C
  let ΓI := marginalVariogram Γ I
  have hΓI : IsVariogram ΓI := isVariogram_marginalVariogram hΓ I
  have : Nonempty I := (hC.mono Finset.subset_union_right).coe_sort
  -- Injectivity and missed element for `eAB`
  have heAB_inj : Function.Injective eAB := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : I → ι) h))
    · exact absurd (congrArg (Subtype.val : I → ι) h ▸ b₂.2) (Finset.disjoint_left.mp hAB a₁.2)
    · exact absurd (congrArg (Subtype.val : I → ι) h ▸ a₂.2) (Finset.disjoint_right.mp hAB b₁.2)
    · exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : I → ι) h))
  obtain ⟨c₀, hc₀⟩ := hC
  have hmiss : ∃ k : I, k ∉ Set.range eAB := by
    refine ⟨⟨c₀, Finset.mem_union_right _ hc₀⟩, ?_⟩
    rintro ⟨a | b, h⟩
    · exact Finset.disjoint_left.mp hAC a.2 (congrArg (Subtype.val : I → ι) h ▸ hc₀)
    · exact Finset.disjoint_left.mp hBC b.2 (congrArg (Subtype.val : I → ι) h ▸ hc₀)
  -- Positive definiteness and symmetry of `L`, `K`, `K₁₁`, `K₂₂`
  have hL_eq : L = (precisionMatrix ΓI).submatrix eAB eAB := by
    dsimp only [L]; rw [marginalPrecision_def]
  have hL_pd : L.PosDef := by
    rw [hL_eq]; exact posDef_precisionMatrix_submatrix hΓI heAB_inj hmiss
  have hL_det : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_pd.det_pos.ne'
  have hK_pd : K.PosDef := hL_pd.inv
  have hK_symm : K.IsSymm := Matrix.isHermitian_iff_isSymm.mp hK_pd.isHermitian
  have hK21 : K.toBlocks₂₁ = K.toBlocks₁₂ᵀ := by
    ext b a
    exact (congrFun (congrFun hK_symm.eq (Sum.inr b)) (Sum.inl a)).symm
  have hK11_pd : K.toBlocks₁₁.PosDef := hK_pd.submatrix Sum.inl_injective
  have hK22_pd : K.toBlocks₂₂.PosDef := hK_pd.submatrix Sum.inr_injective
  -- Block Schur identities for `L₁₁⁻¹` and `L₂₂⁻¹` from `K * L = 1`
  have hK_eq : K = Matrix.fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks K).symm
  have hmul : Matrix.fromBlocks
      (K.toBlocks₁₁ * L.toBlocks₁₁ + K.toBlocks₁₂ * L.toBlocks₂₁)
      (K.toBlocks₁₁ * L.toBlocks₁₂ + K.toBlocks₁₂ * L.toBlocks₂₂)
      (K.toBlocks₂₁ * L.toBlocks₁₁ + K.toBlocks₂₂ * L.toBlocks₂₁)
      (K.toBlocks₂₁ * L.toBlocks₁₂ + K.toBlocks₂₂ * L.toBlocks₂₂) =
      Matrix.fromBlocks 1 0 0 1 := by
    have hKL : K * L = 1 := Matrix.nonsing_inv_mul L hL_det
    rwa [hK_eq, ← Matrix.fromBlocks_toBlocks L, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one] at hKL
  have h11 : K.toBlocks₁₁ * L.toBlocks₁₁ + K.toBlocks₁₂ * L.toBlocks₂₁ = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ hmul
    rwa [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₁] at h
  have h12 : K.toBlocks₁₁ * L.toBlocks₁₂ + K.toBlocks₁₂ * L.toBlocks₂₂ = 0 := by
    have h := congrArg Matrix.toBlocks₁₂ hmul
    rwa [Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₁₂] at h
  have h21 : K.toBlocks₂₁ * L.toBlocks₁₁ + K.toBlocks₂₂ * L.toBlocks₂₁ = 0 := by
    have h := congrArg Matrix.toBlocks₂₁ hmul
    rwa [Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₁] at h
  have h22 : K.toBlocks₂₁ * L.toBlocks₁₂ + K.toBlocks₂₂ * L.toBlocks₂₂ = 1 := by
    have h := congrArg Matrix.toBlocks₂₂ hmul
    rwa [Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₂₂] at h
  have hL11_inv :
      L.toBlocks₁₁⁻¹ = K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᵀ := by
    have hL21 : L.toBlocks₂₁ = -(K.toBlocks₂₂⁻¹ * K.toBlocks₂₁ * L.toBlocks₁₁) := by
      have h' := congrArg (K.toBlocks₂₂⁻¹ * ·) h21
      rw [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK22_pd.det_pos.ne'),
        Matrix.one_mul] at h'
      exact eq_neg_of_add_eq_zero_right h'
    rw [hL21, Matrix.mul_neg, ← sub_eq_add_neg] at h11
    have hprod : (K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᵀ) *
        L.toBlocks₁₁ = 1 := by
      rw [Matrix.sub_mul, ← hK21]
      simpa [Matrix.mul_assoc] using h11
    exact Matrix.inv_eq_left_inv hprod
  have hL22_inv :
      L.toBlocks₂₂⁻¹ = K.toBlocks₂₂ - K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂ := by
    have hL12 : L.toBlocks₁₂ = -(K.toBlocks₁₁⁻¹ * K.toBlocks₁₂ * L.toBlocks₂₂) := by
      have h' := congrArg (K.toBlocks₁₁⁻¹ * ·) h12
      rw [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK11_pd.det_pos.ne'),
        Matrix.one_mul] at h'
      exact eq_neg_of_add_eq_zero_left h'
    rw [hL12, Matrix.mul_neg, add_comm, ← sub_eq_add_neg] at h22
    have hprod : (K.toBlocks₂₂ - K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂) *
        L.toBlocks₂₂ = 1 := by
      rw [Matrix.sub_mul, ← hK21]
      simpa [Matrix.mul_assoc] using h22
    exact Matrix.inv_eq_left_inv hprod
  -- Kron reduction inside `ΓI` for `AC`, `BC`, and `C`
  let emb : I ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let S_AC : Finset I := Finset.univ.filter (fun x : I ↦ x.1 ∈ A ∪ C)
  let S_BC : Finset I := Finset.univ.filter (fun x : I ↦ x.1 ∈ B ∪ C)
  let S_C : Finset I := Finset.univ.filter (fun x : I ↦ x.1 ∈ C)
  have hmap_AC : S_AC.map emb = A ∪ C := by
    ext x
    simp only [Finset.mem_map, S_AC, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, Finset.mem_union.mpr (by
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl (Finset.mem_union_left B h)
      · exact Or.inr h)⟩, hx, rfl⟩⟩
  have hmap_BC : S_BC.map emb = B ∪ C := by
    ext x
    simp only [Finset.mem_map, S_BC, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, Finset.mem_union.mpr (by
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl (Finset.mem_union_right A h)
      · exact Or.inr h)⟩, hx, rfl⟩⟩
  have hmap_C : S_C.map emb = C := by
    ext x
    simp only [Finset.mem_map, S_C, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, Finset.mem_union_right _ hx⟩, hx, rfl⟩⟩
  have hσ_AC : marginalSigmaSq Γ (A ∪ C) = marginalSigmaSq Γ I - pB ⬝ᵥ (L.toBlocks₂₂⁻¹ *ᵥ pB) := by
    rw [← hmap_AC, ← marginalSigmaSq_marginalVariogram Γ S_AC]
    have hne : S_AC.Nonempty := ⟨⟨c₀, Finset.mem_union_right _ hc₀⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right A hc₀⟩⟩
    rw [marginalSigmaSq_eq_schur hΓI hne, ← marginalSigmaSq_def]
    congr 1
    let eqB : B ≃ ↥(S_ACᶜ) :=
      { toFun := fun b ↦ ⟨eAB (Sum.inr b), by
          simp only [Finset.mem_compl, S_AC, Finset.mem_filter, Finset.mem_univ, true_and, eAB,
            Sum.elim_inr, Finset.mem_union, not_or]
          exact ⟨Finset.disjoint_right.mp hAB b.2, Finset.disjoint_left.mp hBC b.2⟩⟩
        invFun := fun x ↦ ⟨x.1.1, by
          have hxc := Finset.mem_compl.mp x.2
          simp only [S_AC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            not_or] at hxc
          rcases Finset.mem_union.mp x.1.2 with hABx | hCx
          · rcases Finset.mem_union.mp hABx with hAx | hBx
            · exact absurd hAx hxc.1
            · exact hBx
          · exact absurd hCx hxc.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    have hsub : ((precisionMatrix ΓI).submatrix (Subtype.val : ↥(S_ACᶜ) → I) Subtype.val).submatrix
        eqB eqB = L.toBlocks₂₂ := by
      ext b₁ b₂; simp [L, marginalPrecision_def, eqB, ΓI, I, Matrix.toBlocks₂₂]
    have hvec : (fun j : ↥(S_ACᶜ) ↦ resistanceCurvature ΓI j.1) ∘ eqB = pB := by
      ext b; simp [pB, marginalCurvature_def, eqB, ΓI, I]
    rw [← dotProduct_submatrix_inv_submatrix _ eqB _, hsub, hvec]
  have hσ_BC : marginalSigmaSq Γ (B ∪ C) = marginalSigmaSq Γ I - pA ⬝ᵥ (L.toBlocks₁₁⁻¹ *ᵥ pA) := by
    rw [← hmap_BC, ← marginalSigmaSq_marginalVariogram Γ S_BC]
    have hne : S_BC.Nonempty := ⟨⟨c₀, Finset.mem_union_right _ hc₀⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right B hc₀⟩⟩
    rw [marginalSigmaSq_eq_schur hΓI hne, ← marginalSigmaSq_def]
    congr 1
    let eqA : A ≃ ↥(S_BCᶜ) :=
      { toFun := fun a ↦ ⟨eAB (Sum.inl a), by
          simp only [Finset.mem_compl, S_BC, Finset.mem_filter, Finset.mem_univ, true_and, eAB,
            Sum.elim_inl, Finset.mem_union, not_or]
          exact ⟨Finset.disjoint_left.mp hAB a.2, Finset.disjoint_left.mp hAC a.2⟩⟩
        invFun := fun x ↦ ⟨x.1.1, by
          have hxc := Finset.mem_compl.mp x.2
          simp only [S_BC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            not_or] at hxc
          rcases Finset.mem_union.mp x.1.2 with hABx | hCx
          · rcases Finset.mem_union.mp hABx with hAx | hBx
            · exact hAx
            · exact absurd hBx hxc.1
          · exact absurd hCx hxc.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    have hsub : ((precisionMatrix ΓI).submatrix (Subtype.val : ↥(S_BCᶜ) → I) Subtype.val).submatrix
        eqA eqA = L.toBlocks₁₁ := by
      ext a₁ a₂; simp [L, marginalPrecision_def, eqA, ΓI, I, Matrix.toBlocks₁₁]
    have hvec : (fun j : ↥(S_BCᶜ) ↦ resistanceCurvature ΓI j.1) ∘ eqA = pA := by
      ext a; simp [pA, marginalCurvature_def, eqA, ΓI, I]
    rw [← dotProduct_submatrix_inv_submatrix _ eqA _, hsub, hvec]
  have hσ_C : marginalSigmaSq Γ C =
      marginalSigmaSq Γ I -
        (pA ⬝ᵥ (K.toBlocks₁₁ *ᵥ pA) + pB ⬝ᵥ (K.toBlocks₂₂ *ᵥ pB) +
          2 * (pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB))) := by
    rw [← hmap_C, ← marginalSigmaSq_marginalVariogram Γ S_C]
    have hne : S_C.Nonempty := ⟨⟨c₀, Finset.mem_union_right _ hc₀⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩⟩
    rw [marginalSigmaSq_eq_schur hΓI hne, ← marginalSigmaSq_def]
    congr 1
    let eqAB : A ⊕ B ≃ ↥(S_Cᶜ) :=
      { toFun := fun z ↦ ⟨eAB z, by
          simp only [Finset.mem_compl, S_C, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases z with a | b
          · exact Finset.disjoint_left.mp hAC a.2
          · exact Finset.disjoint_left.mp hBC b.2⟩
        invFun := fun x ↦
          if hA : x.1.1 ∈ A then Sum.inl ⟨x.1.1, hA⟩
          else Sum.inr ⟨x.1.1, by
            have hxc : x.1.1 ∉ C := by simpa [Finset.mem_compl, S_C] using x.2
            rcases Finset.mem_union.mp x.1.2 with hABx | hCx
            · rcases Finset.mem_union.mp hABx with hAx | hBx
              · exact absurd hAx hA
              · exact hBx
            · exact absurd hCx hxc⟩
        left_inv := fun z ↦ by
          rcases z with a | b
          · simp [eAB, a.2]
          · simp [eAB, Finset.disjoint_right.mp hAB b.2]
        right_inv := fun x ↦ by
          by_cases hA : x.1.1 ∈ A <;> simp [hA, eAB] }
    have hsub : ((precisionMatrix ΓI).submatrix (Subtype.val : ↥(S_Cᶜ) → I) Subtype.val).submatrix
        eqAB eqAB = L := by
      ext (a₁ | b₁) (a₂ | b₂) <;> simp [L, marginalPrecision_def, eqAB, ΓI, I]
    have hvec : (fun j : ↥(S_Cᶜ) ↦ resistanceCurvature ΓI j.1) ∘ eqAB = Sum.elim pA pB := by
      ext (a | b) <;> simp [pA, pB, marginalCurvature_def, eqAB, ΓI, I]
    rw [← dotProduct_submatrix_inv_submatrix _ eqAB _, hsub, hvec]
    have hcross : pB ⬝ᵥ (K.toBlocks₂₁ *ᵥ pA) = pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB) := by
      rw [hK21, dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
    calc
      Sum.elim pA pB ⬝ᵥ (K *ᵥ Sum.elim pA pB)
          = Sum.elim pA pB ⬝ᵥ
              (Matrix.fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂ *ᵥ
                Sum.elim pA pB) := by
            rw [← hK_eq]
      _ = (pA ⬝ᵥ (K.toBlocks₁₁ *ᵥ pA) + pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB)) +
            (pB ⬝ᵥ (K.toBlocks₂₁ *ᵥ pA) + pB ⬝ᵥ (K.toBlocks₂₂ *ᵥ pB)) := by
            rw [Matrix.fromBlocks_mulVec]
            simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
              mul_add, Finset.sum_add_distrib, Sum.elim_comp_inl, Sum.elim_comp_inr]
      _ = pA ⬝ᵥ (K.toBlocks₁₁ *ᵥ pA) + pB ⬝ᵥ (K.toBlocks₂₂ *ᵥ pB) +
            2 * (pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB)) := by
            rw [hcross]; ring
  rw [hσ_AC, hσ_BC, hσ_C, hL11_inv, hL22_inv]
  simp only [sub_mulVec, dotProduct_sub]
  ring

private lemma condCovMatrix_entry_eq_inv_marginalPrecision {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    let eAB : A ⊕ B → ↥(A ∪ B ∪ C) :=
      Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left C (Finset.mem_union_left B a.2)⟩)
        (fun b ↦ ⟨b.1, Finset.mem_union_left C (Finset.mem_union_right A b.2)⟩)
    let L : Matrix (A ⊕ B) (A ⊕ B) ℝ := (marginalPrecision Γ (A ∪ B ∪ C)).submatrix eAB eAB
    ∀ (a : A) (b : B),
      L⁻¹ (Sum.inl a) (Sum.inr b) =
        condCovMatrix Γ (A ∪ B) C
          ⟨a.1, Finset.mem_union_left B a.2⟩ ⟨b.1, Finset.mem_union_right A b.2⟩ := by
  intro eAB L a b
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  let e : A ⊕ B ≃ ↥(A ∪ B) :=
    { toFun := Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left B a.2⟩)
        (fun b ↦ ⟨b.1, Finset.mem_union_right A b.2⟩)
      invFun := fun x ↦
        if hA : x.1 ∈ A then Sum.inl ⟨x.1, hA⟩
        else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hA⟩
      left_inv := fun z ↦ by
        rcases z with a | b
        · simp [a.2]
        · simp [Finset.disjoint_right.mp hAB b.2]
      right_inv := fun x ↦ by
        by_cases hA : x.1 ∈ A <;> simp [hA] }
  have hL : L = ((condCovMatrix Γ (A ∪ B) C).submatrix e e)⁻¹ := by
    rw [Matrix.inv_submatrix_equiv, inv_condCovMatrix_eq_marginalPrecision_submatrix hΓ hC hABC]
    ext (a₁ | b₁) (a₂ | b₂) <;> rfl
  have hpd : ((condCovMatrix Γ (A ∪ B) C).submatrix e e).PosDef :=
    (posDef_condCovMatrix hΓ hC hABC).submatrix e.injective
  have hLinv : L⁻¹ = (condCovMatrix Γ (A ∪ B) C).submatrix e e := by
    rw [hL]
    exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne')
  rw [hLinv]
  rfl

/-- **Pairwise-to-block extremal CI equivalence** (valid for every Hüsler–Reiss variogram):
$\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$ holds if and only if the $(A, B)$-block of
$K = (\Theta(ABC)_{AB,AB})^{-1}$ vanishes, if and only if $Y_a \perp_e Y_b \mid \mathbf{Y}_C$ for
all $a \in A$ and $b \in B$. -/
theorem extremalCondIndep_iff_forall_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    let eAB : A ⊕ B → ↥(A ∪ B ∪ C) :=
      Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left C (Finset.mem_union_left B a.2)⟩)
        (fun b ↦ ⟨b.1, Finset.mem_union_left C (Finset.mem_union_right A b.2)⟩)
    let K : Matrix (A ⊕ B) (A ⊕ B) ℝ := ((marginalPrecision Γ (A ∪ B ∪ C)).submatrix eAB eAB)⁻¹
    (ExtremalCondIndep Γ A B C ↔ ∀ (a : A) (b : B), K (Sum.inl a) (Sum.inr b) = 0) ∧
      (ExtremalCondIndep Γ A B C ↔ ∀ a ∈ A, ∀ b ∈ B, ExtremalCondIndep Γ {a} {b} C) := by
  intro eAB K
  have hK_eq : ∀ (a : A) (b : B), K (Sum.inl a) (Sum.inr b) =
      condCovMatrix Γ (A ∪ B) C
        ⟨a.1, Finset.mem_union_left B a.2⟩ ⟨b.1, Finset.mem_union_right A b.2⟩ :=
    condCovMatrix_entry_eq_inv_marginalPrecision hΓ hC hAB hAC hBC
  have h1 : ExtremalCondIndep Γ A B C ↔ ∀ (a : A) (b : B), K (Sum.inl a) (Sum.inr b) = 0 := by
    rw [extremalCondIndep_iff_condCovMatrix_offDiag_eq_zero hΓ hC hAB hAC hBC]
    constructor
    · intro h a b
      rw [hK_eq a b]
      exact h a.1 a.2 b.1 b.2
    · intro h a ha b hb
      rw [← hK_eq ⟨a, ha⟩ ⟨b, hb⟩]
      exact h ⟨a, ha⟩ ⟨b, hb⟩
  have h2 : ExtremalCondIndep Γ A B C ↔ ∀ a ∈ A, ∀ b ∈ B, ExtremalCondIndep Γ {a} {b} C := by
    rw [extremalCondIndep_iff_condCovMatrix_offDiag_eq_zero hΓ hC hAB hAC hBC]
    constructor
    · intro h a ha b hb
      have hab : Disjoint ({a} : Finset ι) {b} :=
        Finset.disjoint_singleton.mpr (fun heq ↦ Finset.disjoint_left.mp hAB ha (heq ▸ hb))
      have haC : Disjoint ({a} : Finset ι) C :=
        Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hAC ha)
      have hbC : Disjoint ({b} : Finset ι) C :=
        Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hBC hb)
      rw [extremalCondIndep_iff_condCovMatrix_offDiag_eq_zero hΓ hC hab haC hbC]
      intro a' ha' b' hb'
      obtain rfl := (Finset.mem_singleton.mp ha').symm
      obtain rfl := (Finset.mem_singleton.mp hb').symm
      simpa [condCovMatrix_def, Matrix.sub_apply, Matrix.mul_apply, condBorderBlock_def,
        Matrix.transpose_apply] using h a ha b hb
    · intro h a ha b hb
      have hab : Disjoint ({a} : Finset ι) {b} :=
        Finset.disjoint_singleton.mpr (fun heq ↦ Finset.disjoint_left.mp hAB ha (heq ▸ hb))
      have haC : Disjoint ({a} : Finset ι) C :=
        Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hAC ha)
      have hbC : Disjoint ({b} : Finset ι) C :=
        Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hBC hb)
      have hpair := (extremalCondIndep_iff_condCovMatrix_offDiag_eq_zero hΓ hC hab haC hbC).mp
        (h a ha b hb) a (Finset.mem_singleton_self a) b (Finset.mem_singleton_self b)
      simpa [condCovMatrix_def, Matrix.sub_apply, Matrix.mul_apply, condBorderBlock_def,
        Matrix.transpose_apply] using hpair
  exact ⟨h1, h2⟩

private lemma submodularity_terms_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ)
    (hp : ∀ i : ι, 0 ≤ resistanceCurvature Γ i) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    let eAB : A ⊕ B → ↥(A ∪ B ∪ C) :=
      Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left C (Finset.mem_union_left B a.2)⟩)
        (fun b ↦ ⟨b.1, Finset.mem_union_left C (Finset.mem_union_right A b.2)⟩)
    let K : Matrix (A ⊕ B) (A ⊕ B) ℝ := ((marginalPrecision Γ (A ∪ B ∪ C)).submatrix eAB eAB)⁻¹
    let pA : A → ℝ := fun a ↦ marginalCurvature Γ (A ∪ B ∪ C) (eAB (Sum.inl a))
    let pB : B → ℝ := fun b ↦ marginalCurvature Γ (A ∪ B ∪ C) (eAB (Sum.inr b))
    (∀ a b, 0 ≤ K.toBlocks₁₂ a b) ∧
      0 ≤ pB ⬝ᵥ ((K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂) *ᵥ pB) ∧
      0 ≤ pA ⬝ᵥ ((K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᵀ) *ᵥ pA) ∧
      0 ≤ pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB) := by
  intro eAB K pA pB
  let I : Finset ι := A ∪ B ∪ C
  have hI : I.Nonempty := hC.mono Finset.subset_union_right
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  have hEI : IsEMTP2 (marginalVariogram Γ I) := isEMTP2_marginalVariogram hΓ hE hI
  have : Nonempty I := hI.coe_sort
  have heAB_inj : Function.Injective eAB := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : I → ι) h))
    · exact absurd (congrArg (Subtype.val : I → ι) h ▸ b₂.2) (Finset.disjoint_left.mp hAB a₁.2)
    · exact absurd (congrArg (Subtype.val : I → ι) h ▸ a₂.2) (Finset.disjoint_right.mp hAB b₁.2)
    · exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : I → ι) h))
  obtain ⟨c₀, hc₀⟩ := hC
  have hmiss : ∃ k : I, k ∉ Set.range eAB := by
    refine ⟨⟨c₀, Finset.mem_union_right _ hc₀⟩, ?_⟩
    rintro ⟨a | b, h⟩
    · exact Finset.disjoint_left.mp hAC a.2 (congrArg (Subtype.val : I → ι) h ▸ hc₀)
    · exact Finset.disjoint_left.mp hBC b.2 (congrArg (Subtype.val : I → ι) h ▸ hc₀)
  have hL_eq : (marginalPrecision Γ I).submatrix eAB eAB =
      (precisionMatrix (marginalVariogram Γ I)).submatrix eAB eAB := by
    rw [marginalPrecision_def]
  have hL_pd : ((marginalPrecision Γ I).submatrix eAB eAB).PosDef := by
    rw [hL_eq]; exact posDef_precisionMatrix_submatrix hΓI heAB_inj hmiss
  have hL_Z : ((marginalPrecision Γ I).submatrix eAB eAB).IsZMatrix := by
    rw [hL_eq, Matrix.isZMatrix_iff]
    intro x y hxy
    exact (isEMTP2_iff.mp hEI) (eAB x) (eAB y) (heAB_inj.ne hxy)
  have hL_M : ((marginalPrecision Γ I).submatrix eAB eAB).IsNonsingularMMatrix :=
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hL_Z, Matrix.isPMatrix_of_posDef hL_pd⟩
  have hK12_nn : ∀ a b, 0 ≤ K.toBlocks₁₂ a b := fun a b ↦
    hL_M.inv_apply_nonneg (Sum.inl a) (Sum.inr b)
  have hK_pd : K.PosDef := hL_pd.inv
  have hK11_inv_pd : K.toBlocks₁₁⁻¹.PosDef := (hK_pd.submatrix Sum.inl_injective).inv
  have hK22_inv_pd : K.toBlocks₂₂⁻¹.PosDef := (hK_pd.submatrix Sum.inr_injective).inv
  have hterm1 : 0 ≤ pB ⬝ᵥ ((K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂) *ᵥ pB) := by
    have heq : pB ⬝ᵥ ((K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂) *ᵥ pB) =
        (K.toBlocks₁₂ *ᵥ pB) ⬝ᵥ (K.toBlocks₁₁⁻¹ *ᵥ (K.toBlocks₁₂ *ᵥ pB)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, Matrix.transpose_transpose]
    rw [heq]
    exact posDef_quadForm_nonneg hK11_inv_pd _
  have hterm2 : 0 ≤ pA ⬝ᵥ ((K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᵀ) *ᵥ pA) := by
    have heq : pA ⬝ᵥ ((K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᵀ) *ᵥ pA) =
        (K.toBlocks₁₂ᵀ *ᵥ pA) ⬝ᵥ (K.toBlocks₂₂⁻¹ *ᵥ (K.toBlocks₁₂ᵀ *ᵥ pA)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose]
    rw [heq]
    exact posDef_quadForm_nonneg hK22_inv_pd _
  have hterm3 : 0 ≤ pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg
      (marginalCurvature_nonneg_of_isEMTP2 hΓ hE hp hI _) ?_
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hK12_nn a b)
      (marginalCurvature_nonneg_of_isEMTP2 hΓ hE hp hI _)
  exact ⟨hK12_nn, hterm1, hterm2, hterm3⟩

/-- **Theorem 4.4 (submodularity)**: if $\Gamma$ is $\mathrm{EMTP}_2$ and $\mathbf{p} \ge 0$, then
$\sigma^2(ABC) + \sigma^2(C) \le \sigma^2(AC) + \sigma^2(BC)$ for pairwise disjoint $A, B, C$ with
$C$ nonempty. -/
theorem marginalSigmaSq_submodular {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ)
    (hp : ∀ i : ι, 0 ≤ resistanceCurvature Γ i) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    marginalSigmaSq Γ (A ∪ B ∪ C) + marginalSigmaSq Γ C ≤
      marginalSigmaSq Γ (A ∪ C) + marginalSigmaSq Γ (B ∪ C) := by
  have heq := marginalSigmaSq_submodularity_eq hΓ hC hAB hAC hBC
  obtain ⟨_, h1, h2, h3⟩ := submodularity_terms_nonneg hΓ hE hp hC hAB hAC hBC
  dsimp only at heq h1 h2 h3
  linarith

/-- **Theorem 4.4 (CI implies modularity)**: extremal conditional independence
$\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$ always implies modularity of $\sigma^2$
(even without $\mathrm{EMTP}_2$ or curvature sign assumptions). -/
theorem marginalSigmaSq_modular_of_extremalCondIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hCI : ExtremalCondIndep Γ A B C) :
    marginalSigmaSq Γ (A ∪ B ∪ C) + marginalSigmaSq Γ C =
      marginalSigmaSq Γ (A ∪ C) + marginalSigmaSq Γ (B ∪ C) := by
  have heq := marginalSigmaSq_submodularity_eq hΓ hC hAB hAC hBC
  have hK0 := (extremalCondIndep_iff_forall_pair hΓ hC hAB hAC hBC).1.mp hCI
  dsimp only at heq hK0
  let eAB : A ⊕ B → ↥(A ∪ B ∪ C) :=
    Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left C (Finset.mem_union_left B a.2)⟩)
      (fun b ↦ ⟨b.1, Finset.mem_union_left C (Finset.mem_union_right A b.2)⟩)
  let K : Matrix (A ⊕ B) (A ⊕ B) ℝ := ((marginalPrecision Γ (A ∪ B ∪ C)).submatrix eAB eAB)⁻¹
  have hblock0 : K.toBlocks₁₂ = 0 := by
    ext a b; exact hK0 a b
  change marginalSigmaSq Γ (A ∪ C) + marginalSigmaSq Γ (B ∪ C) -
      marginalSigmaSq Γ (A ∪ B ∪ C) - marginalSigmaSq Γ C = _ at heq
  rw [show (((marginalPrecision Γ (A ∪ B ∪ C)).submatrix eAB eAB)⁻¹).toBlocks₁₂ = 0 from hblock0]
    at heq
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_mulVec, dotProduct_zero,
    mul_zero, add_zero] at heq
  linarith

/-- **Theorem 4.4 (repaired modularity characterization under $\mathrm{EMTP}_2$ and
$\mathbf{p} > 0$)**: when $\Gamma$ is $\mathrm{EMTP}_2$ and $\mathbf{p} > 0$, modularity of
$\sigma^2$ is equivalent to extremal conditional independence
$\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$. -/
theorem marginalSigmaSq_modular_iff_extremalCondIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ)
    (hp : ∀ i : ι, 0 < resistanceCurvature Γ i) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    marginalSigmaSq Γ (A ∪ B ∪ C) + marginalSigmaSq Γ C =
        marginalSigmaSq Γ (A ∪ C) + marginalSigmaSq Γ (B ∪ C) ↔
      ExtremalCondIndep Γ A B C := by
  refine ⟨fun hmod ↦ ?_, marginalSigmaSq_modular_of_extremalCondIndep hΓ hC hAB hAC hBC⟩
  let eAB : A ⊕ B → ↥(A ∪ B ∪ C) :=
    Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left C (Finset.mem_union_left B a.2)⟩)
      (fun b ↦ ⟨b.1, Finset.mem_union_left C (Finset.mem_union_right A b.2)⟩)
  let K : Matrix (A ⊕ B) (A ⊕ B) ℝ := ((marginalPrecision Γ (A ∪ B ∪ C)).submatrix eAB eAB)⁻¹
  let pA : A → ℝ := fun a ↦ marginalCurvature Γ (A ∪ B ∪ C) (eAB (Sum.inl a))
  let pB : B → ℝ := fun b ↦ marginalCurvature Γ (A ∪ B ∪ C) (eAB (Sum.inr b))
  have heq : marginalSigmaSq Γ (A ∪ C) + marginalSigmaSq Γ (B ∪ C) -
      marginalSigmaSq Γ (A ∪ B ∪ C) - marginalSigmaSq Γ C =
      pB ⬝ᵥ ((K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂) *ᵥ pB) +
        pA ⬝ᵥ ((K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᵀ) *ᵥ pA) +
        2 * (pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB)) :=
    marginalSigmaSq_submodularity_eq hΓ hC hAB hAC hBC
  obtain ⟨hK12_nn, h1, h2, h3⟩ :
      (∀ a b, 0 ≤ K.toBlocks₁₂ a b) ∧
      0 ≤ pB ⬝ᵥ ((K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂) *ᵥ pB) ∧
      0 ≤ pA ⬝ᵥ ((K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᵀ) *ᵥ pA) ∧
      0 ≤ pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB) :=
    submodularity_terms_nonneg hΓ hE (fun i ↦ (hp i).le) hC hAB hAC hBC
  have hcross0 : pA ⬝ᵥ (K.toBlocks₁₂ *ᵥ pB) = 0 := by linarith
  have hI : (A ∪ B ∪ C).Nonempty := hC.mono Finset.subset_union_right
  have hpA_pos : ∀ a : A, 0 < pA a := fun a ↦ marginalCurvature_pos_of_isEMTP2 hΓ hE hp hI _
  have hpB_pos : ∀ b : B, 0 < pB b := fun b ↦ marginalCurvature_pos_of_isEMTP2 hΓ hE hp hI _
  have hiff : ExtremalCondIndep Γ A B C ↔ ∀ (a : A) (b : B), K (Sum.inl a) (Sum.inr b) = 0 :=
    (extremalCondIndep_iff_forall_pair hΓ hC hAB hAC hBC).1
  rw [hiff]
  intro a b
  have hrow0 : ∀ a' ∈ (Finset.univ : Finset A),
      pA a' * (∑ b' : B, K.toBlocks₁₂ a' b' * pB b') = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hcross0
    intro a' _
    exact mul_nonneg (hpA_pos a').le (Finset.sum_nonneg fun b' _ ↦
      mul_nonneg (hK12_nn a' b') (hpB_pos b').le)
  have hsum_b0 : ∑ b' : B, K.toBlocks₁₂ a b' * pB b' = 0 :=
    (mul_eq_zero.mp (hrow0 a (Finset.mem_univ a))).resolve_left (hpA_pos a).ne'
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
    mul_nonneg (hK12_nn a b') (hpB_pos b').le).mp hsum_b0 b (Finset.mem_univ b)
  exact (mul_eq_zero.mp hterm0).resolve_right (hpB_pos b).ne'

/-! #### Case 1 erratum counterexample to literal $\mathbf{p} \ge 0$ in Theorem 4.4 -/

/-- Effective-resistance variogram of the $4$-vertex path graph $0 - 1 - 2 - 3$ with
$\Gamma_{ij} = 2|i - j|$. It is $\mathrm{EMTP}_2$ with resistance curvature
$\mathbf{p} = (1/2, 0, 0, 1/2) \ge 0$ (zeros on the interior vertices $1, 2$). -/
def path4Variogram : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 4, 6;
     2, 0, 2, 4;
     4, 2, 0, 2;
     6, 4, 2, 0]

theorem path4Variogram_def :
    path4Variogram =
      !![0, 2, 4, 6;
         2, 0, 2, 4;
         4, 2, 0, 2;
         6, 4, 2, 0] := by rfl

/-- `path4Variogram` is a valid variogram in $\mathcal{D}^4$. -/
theorem isVariogram_path4Variogram : IsVariogram path4Variogram := by
  rw [isVariogram_def]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [path4Variogram]
  · intro i; fin_cases i <;> simp [path4Variogram]
  · intro x hx horth
    have hsum : x 0 + x 1 + x 2 + x 3 = 0 := by
      simpa [onesVec_dotProduct, Fin.sum_univ_four] using horth
    have hx3 : x 3 = -(x 0 + x 1 + x 2) := by linarith
    have hquad : x ⬝ᵥ (path4Variogram *ᵥ x) =
        -4 * (x 0 ^ 2 + (x 0 + x 1) ^ 2 + (x 0 + x 1 + x 2) ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_four, path4Variogram, hx3]
      ring
    have hpos : 0 < x 0 ^ 2 + (x 0 + x 1) ^ 2 + (x 0 + x 1 + x 2) ^ 2 := by
      by_contra hle; push Not at hle
      have s0 := sq_nonneg (x 0)
      have s1 := sq_nonneg (x 0 + x 1)
      have s2 := sq_nonneg (x 0 + x 1 + x 2)
      have h0 : x 0 = 0 := by nlinarith
      have h1 : x 1 = 0 := by nlinarith
      have h2 : x 2 = 0 := by nlinarith
      have h3 : x 3 = 0 := by linarith
      apply hx; ext i; fin_cases i <;> assumption
    rw [hquad]; linarith

private theorem inv_cayleyMenger_path4Variogram :
    (cayleyMenger path4Variogram)⁻¹ =
      Matrix.blockBorder
        !![(1 / 2 : ℝ), -(1 / 2), 0, 0;
           -(1 / 2), 1, -(1 / 2), 0;
           0, -(1 / 2), 1, -(1 / 2);
           0, 0, -(1 / 2), 1 / 2]
        ![(1 / 2 : ℝ), 0, 0, 1 / 2]
        (3 / 2 : ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext (i | ⟨⟩) (j | ⟨⟩)
  · fin_cases i <;> fin_cases j <;>
      simp [path4Variogram, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four] <;>
      norm_num
  · fin_cases i <;>
      simp [path4Variogram, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four] <;>
      norm_num
  · fin_cases j <;>
      simp [path4Variogram, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four] <;>
      norm_num
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
    norm_num

/-- `path4Variogram` is $\mathrm{EMTP}_2$. -/
theorem isEMTP2_path4Variogram : IsEMTP2 path4Variogram := by
  rw [isEMTP2_iff]
  intro i j hij
  rw [precisionMatrix_apply, inv_cayleyMenger_path4Variogram]
  fin_cases i <;> fin_cases j <;> simp_all

/-- `path4Variogram` has nonnegative resistance curvature $\mathbf{p} = (1/2, 0, 0, 1/2)$. -/
theorem resistanceCurvature_path4Variogram_nonneg (i : Fin 4) :
    0 ≤ resistanceCurvature path4Variogram i := by
  rw [resistanceCurvature_apply, inv_cayleyMenger_path4Variogram]
  fin_cases i <;> simp

/-- **Case 1 erratum counterexample to literal $\mathbf{p} \ge 0$ in Theorem 4.4**:
for `path4Variogram` (which is $\mathrm{EMTP}_2$ with $\mathbf{p} \ge 0$) and the nonempty
pairwise disjoint sets $A = \{1\}$, $B = \{2\}$, $C = \{0, 3\}$, $\sigma^2$ is modular
($\sigma^2(ABC) + \sigma^2(C) = \sigma^2(AC) + \sigma^2(BC)$) yet
$\neg (Y_1 \perp_e Y_2 \mid \mathbf{Y}_{03})$ because $\Theta_{12} = -1/2 \ne 0$. -/
theorem theorem_sigmasq_nonneg_curvature_counterexample :
    let A : Finset (Fin 4) := {1}
    let B : Finset (Fin 4) := {2}
    let C : Finset (Fin 4) := {0, 3}
    IsVariogram path4Variogram ∧
      IsEMTP2 path4Variogram ∧
      (∀ i : Fin 4, 0 ≤ resistanceCurvature path4Variogram i) ∧
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      marginalSigmaSq path4Variogram (A ∪ B ∪ C) + marginalSigmaSq path4Variogram C =
        marginalSigmaSq path4Variogram (A ∪ C) + marginalSigmaSq path4Variogram (B ∪ C) ∧
      ¬ ExtremalCondIndep path4Variogram A B C := by
  intro A B C
  have hABC : A ∪ B ∪ C = Finset.univ := by decide
  have hrad : resistanceRadius path4Variogram = 3 / 2 := by
    rw [resistanceRadius_def, inv_cayleyMenger_path4Variogram]; simp
  have hσ_univ : marginalSigmaSq path4Variogram (A ∪ B ∪ C) = 3 / 2 := by
    rw [hABC, marginalSigmaSq_univ, hrad]
  have hσ_C : marginalSigmaSq path4Variogram C = 3 / 2 := by
    rw [marginalSigmaSq_pair isVariogram_path4Variogram (by decide : (0 : Fin 4) ≠ 3)]
    norm_num [path4Variogram]
  have hσ_AC : marginalSigmaSq path4Variogram (A ∪ C) = 3 / 2 := by
    rw [marginalSigmaSq_eq_schur isVariogram_path4Variogram (by decide : (A ∪ C).Nonempty)]
    have hp0 : ∀ j : ↥((A ∪ C)ᶜ), resistanceCurvature path4Variogram j.1 = 0 := by
      intro ⟨j, hj⟩
      have hj2 : j = 2 := by fin_cases j <;> simp_all [A, C]
      subst hj2
      rw [resistanceCurvature_apply, inv_cayleyMenger_path4Variogram]; simp
    have hvec0 : (fun j : ↥((A ∪ C)ᶜ) ↦ resistanceCurvature path4Variogram j.1) = 0 := funext hp0
    rw [hrad, hvec0, zero_dotProduct, sub_zero]
  have hσ_BC : marginalSigmaSq path4Variogram (B ∪ C) = 3 / 2 := by
    rw [marginalSigmaSq_eq_schur isVariogram_path4Variogram (by decide : (B ∪ C).Nonempty)]
    have hp0 : ∀ j : ↥((B ∪ C)ᶜ), resistanceCurvature path4Variogram j.1 = 0 := by
      intro ⟨j, hj⟩
      have hj1 : j = 1 := by fin_cases j <;> simp_all [B, C]
      subst hj1
      rw [resistanceCurvature_apply, inv_cayleyMenger_path4Variogram]; simp
    have hvec0 : (fun j : ↥((B ∪ C)ᶜ) ↦ resistanceCurvature path4Variogram j.1) = 0 := funext hp0
    rw [hrad, hvec0, zero_dotProduct, sub_zero]
  have hnotCI : ¬ ExtremalCondIndep path4Variogram A B C := by
    rw [extremalCondIndep_iff_marginalPrecision_offDiag_eq_zero isVariogram_path4Variogram
      (by decide : C.Nonempty) (by decide) (by decide) (by decide)]
    intro h
    have h12 := h 1 (by simp [A]) 2 (by simp [B])
    have heq : marginalPrecision path4Variogram (A ∪ B ∪ C)
        ⟨1, Finset.mem_union_left C (Finset.mem_union_left B (by simp [A]))⟩
        ⟨2, Finset.mem_union_left C (Finset.mem_union_right A (by simp [B]))⟩ =
        precisionMatrix path4Variogram 1 2 := by
      let e : ↥(A ∪ B ∪ C) ≃ Fin 4 :=
        { toFun := Subtype.val
          invFun := fun i ↦ ⟨i, hABC ▸ Finset.mem_univ i⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
      have hsub : marginalVariogram path4Variogram (A ∪ B ∪ C) =
          path4Variogram.submatrix e e := by ext i j; simp [e]
      rw [marginalPrecision_def, hsub, precisionMatrix_submatrix_equiv]; rfl
    rw [heq, precisionMatrix_apply, inv_cayleyMenger_path4Variogram] at h12
    norm_num at h12
  refine ⟨isVariogram_path4Variogram, isEMTP2_path4Variogram,
    resistanceCurvature_path4Variogram_nonneg, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, hnotCI⟩
  rw [hσ_univ, hσ_C, hσ_AC, hσ_BC]

/-! ### 2. Four-cycle polynomial equations (Example 4) -/

/-- Four-cycle rational polynomial $q_{13\mid 24}(\Theta, \mathbf{p})$ (0-indexed coordinates
$0, 2 \mid 1, 3$). -/
def fourCycleQ13 (Θ : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) : ℝ :=
  Θ 0 2 / (Θ 0 0 * Θ 2 2 * (Θ 0 0 * Θ 2 2 - Θ 0 2 ^ 2)) *
    (p 0 ^ 2 * Θ 0 2 * Θ 2 2 - 2 * p 0 * p 2 * Θ 0 0 * Θ 2 2 + p 2 ^ 2 * Θ 0 0 * Θ 0 2)

theorem fourCycleQ13_def (Θ : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) :
    fourCycleQ13 Θ p =
      Θ 0 2 / (Θ 0 0 * Θ 2 2 * (Θ 0 0 * Θ 2 2 - Θ 0 2 ^ 2)) *
        (p 0 ^ 2 * Θ 0 2 * Θ 2 2 - 2 * p 0 * p 2 * Θ 0 0 * Θ 2 2 + p 2 ^ 2 * Θ 0 0 * Θ 0 2) := by
  rfl

/-- Four-cycle rational polynomial $q_{24\mid 13}(\Theta, \mathbf{p})$ (0-indexed coordinates
$1, 3 \mid 0, 2$). -/
def fourCycleQ24 (Θ : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) : ℝ :=
  Θ 1 3 / (Θ 1 1 * Θ 3 3 * (Θ 1 1 * Θ 3 3 - Θ 1 3 ^ 2)) *
    (p 1 ^ 2 * Θ 1 3 * Θ 3 3 - 2 * p 1 * p 3 * Θ 1 1 * Θ 3 3 + p 3 ^ 2 * Θ 1 1 * Θ 1 3)

theorem fourCycleQ24_def (Θ : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) :
    fourCycleQ24 Θ p =
      Θ 1 3 / (Θ 1 1 * Θ 3 3 * (Θ 1 1 * Θ 3 3 - Θ 1 3 ^ 2)) *
        (p 1 ^ 2 * Θ 1 3 * Θ 3 3 - 2 * p 1 * p 3 * Θ 1 1 * Θ 3 3 + p 3 ^ 2 * Θ 1 1 * Θ 1 3) := by
  rfl

private lemma fin4_two_compl_gap {Γ : Matrix (Fin 4) (Fin 4) ℝ} (hΓ : IsVariogram Γ)
    {a b : Fin 4} (hab : a ≠ b) :
    let Θ := precisionMatrix Γ
    let p := resistanceCurvature Γ
    let I_a : Finset (Fin 4) := ({a} : Finset (Fin 4))ᶜ
    let I_b : Finset (Fin 4) := ({b} : Finset (Fin 4))ᶜ
    let I_ab : Finset (Fin 4) := ({a, b} : Finset (Fin 4))ᶜ
    0 < Θ a a * Θ b b * (Θ a a * Θ b b - Θ a b ^ 2) ∧
      marginalSigmaSq Γ I_b + marginalSigmaSq Γ I_a -
          marginalSigmaSq Γ Finset.univ - marginalSigmaSq Γ I_ab =
        Θ a b / (Θ a a * Θ b b * (Θ a a * Θ b b - Θ a b ^ 2)) *
          (p a ^ 2 * Θ a b * Θ b b - 2 * p a * p b * Θ a a * Θ b b +
            p b ^ 2 * Θ a a * Θ a b) := by
  intro Θ p I_a I_b I_ab
  have hsymm : Θ.IsSymm := isSymm_precisionMatrix hΓ.isSymm
  have hba : Θ b a = Θ a b := hsymm.apply a b
  have hI_ab_ne : I_ab.Nonempty := by
    have hcard : I_ab.card = 2 := by
      have hc : I_ab.card = Fintype.card (Fin 4) - ({a, b} : Finset (Fin 4)).card :=
        Finset.card_compl _
      rw [hc, Finset.card_pair hab]
      simp
    exact Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := hI_ab_ne
  have hc₀_ne : c₀ ≠ a ∧ c₀ ≠ b := by
    simpa [I_ab, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using hc₀
  let f2 : Fin 2 → Fin 4 := ![a, b]
  have hf2_inj : Function.Injective f2 := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [f2, hab.symm]
  have hpd2 : (Θ.submatrix f2 f2).PosDef :=
    posDef_precisionMatrix_submatrix hΓ hf2_inj ⟨c₀, by
      rintro ⟨i, hi⟩; fin_cases i <;> simp [f2] at hi
      · exact hc₀_ne.1 hi.symm
      · exact hc₀_ne.2 hi.symm⟩
  have hdet2_pos : 0 < Θ a a * Θ b b - Θ a b ^ 2 := by
    have hdet := hpd2.det_pos
    rw [Matrix.det_fin_two] at hdet
    simpa [f2, hba, sq] using hdet
  have haa_pos : 0 < Θ a a := by
    have h := hpd2.diag_pos (i := (0 : Fin 2)); simpa [f2] using h
  have hbb_pos : 0 < Θ b b := by
    have h := hpd2.diag_pos (i := (1 : Fin 2)); simpa [f2] using h
  have hdenom_pos : 0 < Θ a a * Θ b b * (Θ a a * Θ b b - Θ a b ^ 2) := by positivity
  have hσ_single : ∀ x : Fin 4, 0 < Θ x x →
      marginalSigmaSq Γ ({x} : Finset (Fin 4))ᶜ = resistanceRadius Γ - p x ^ 2 / Θ x x := by
    intro x hxx
    have hne : (({x} : Finset (Fin 4))ᶜ).Nonempty := by
      have : (({x} : Finset (Fin 4))ᶜ).card = 3 := by simp [Finset.card_compl]
      exact Finset.card_pos.mp (by omega)
    rw [marginalSigmaSq_eq_schur hΓ hne]
    congr 1
    let e1 : Unit ≃ ↥((({x} : Finset (Fin 4))ᶜ)ᶜ) :=
      { toFun := fun _ ↦ ⟨x, by simp⟩
        invFun := fun _ ↦ ()
        left_inv := fun ⟨⟩ ↦ rfl
        right_inv := fun ⟨y, hy⟩ ↦ by
          simp only [compl_compl, Finset.mem_singleton] at hy; subst hy; rfl }
    rw [← dotProduct_submatrix_inv_submatrix _ e1 _]
    have hsub : ((Θ.submatrix (Subtype.val : ↥((({x} : Finset (Fin 4))ᶜ)ᶜ) → Fin 4)
        Subtype.val).submatrix e1 e1) = Matrix.of fun (_ _ : Unit) ↦ Θ x x := by
      ext ⟨⟩ ⟨⟩; rfl
    have hinv : (Matrix.of fun (_ _ : Unit) ↦ Θ x x)⁻¹ =
        Matrix.of fun (_ _ : Unit) ↦ (Θ x x)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_cancel₀ hxx.ne']
    rw [hsub, hinv]
    simp [dotProduct, mulVec, e1, div_eq_mul_inv, sq, p, resistanceCurvature_apply]
    ring
  have hσ_ab : marginalSigmaSq Γ I_ab =
      resistanceRadius Γ -
        (p a ^ 2 * Θ b b - 2 * p a * p b * Θ a b + p b ^ 2 * Θ a a) /
          (Θ a a * Θ b b - Θ a b ^ 2) := by
    rw [marginalSigmaSq_eq_schur hΓ ⟨c₀, hc₀⟩]
    congr 1
    let e2 : Fin 2 ≃ ↥(I_abᶜ) :=
      { toFun := fun i ↦ ⟨f2 i, by fin_cases i <;> simp [I_ab, f2]⟩
        invFun := fun ⟨y, _⟩ ↦ if y = a then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [f2, hab.symm]
        right_inv := fun ⟨y, hy⟩ ↦ by
          simp only [I_ab, compl_compl, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · simp [f2]
          · simp [f2, hab.symm] }
    rw [← dotProduct_submatrix_inv_submatrix _ e2 _]
    have hsub : ((Θ.submatrix (Subtype.val : ↥(I_abᶜ) → Fin 4) Subtype.val).submatrix e2 e2) =
        Θ.submatrix f2 f2 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    let D := Θ a a * Θ b b - Θ a b ^ 2
    have hD_ne : D ≠ 0 := hdet2_pos.ne'
    have hinv2 : (Θ.submatrix f2 f2)⁻¹ =
        D⁻¹ • !![Θ b b, -Θ a b; -Θ a b, Θ a a] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.submatrix_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, f2, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero, hba]
      · dsimp only [D]; field_simp [hD_ne]; ring
      · ring
      · ring
      · dsimp only [D]; field_simp [hD_ne]; ring
    rw [hsub, hinv2]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Function.comp_apply, e2, Equiv.coe_fn_mk,
      f2, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, D]
    field_simp [hD_ne]
    ring
  refine ⟨hdenom_pos, ?_⟩
  rw [hσ_single b hbb_pos, hσ_single a haa_pos, marginalSigmaSq_univ, hσ_ab]
  set D := Θ a a * Θ b b - Θ a b ^ 2
  have haa_ne : Θ a a ≠ 0 := haa_pos.ne'
  have hbb_ne : Θ b b ≠ 0 := hbb_pos.ne'
  have hD_ne : D ≠ 0 := hdet2_pos.ne'
  have hD_def : D = Θ a a * Θ b b - Θ a b ^ 2 := rfl
  field_simp [haa_ne, hbb_ne, hD_ne]
  rw [hD_def]
  ring

/-- **Example 4 (first modularity equation)**: for any $4 \times 4$ variogram $\Gamma$,
$\sigma^2(013) + \sigma^2(123) - \sigma^2(0123) - \sigma^2(13) = q_{13\mid 24}(\Theta, \mathbf{p})$
with strictly positive denominator. -/
theorem fourCycle_sigmaSq_gap_13_eq {Γ : Matrix (Fin 4) (Fin 4) ℝ} (hΓ : IsVariogram Γ) :
    0 < precisionMatrix Γ 0 0 * precisionMatrix Γ 2 2 *
        (precisionMatrix Γ 0 0 * precisionMatrix Γ 2 2 - precisionMatrix Γ 0 2 ^ 2) ∧
      marginalSigmaSq Γ {0, 1, 3} + marginalSigmaSq Γ {1, 2, 3} -
          marginalSigmaSq Γ {0, 1, 2, 3} - marginalSigmaSq Γ {1, 3} =
        fourCycleQ13 (precisionMatrix Γ) (resistanceCurvature Γ) := by
  have h := fin4_two_compl_gap hΓ (by decide : (0 : Fin 4) ≠ 2)
  have h1 : (({2} : Finset (Fin 4))ᶜ) = {0, 1, 3} := by decide
  have h2 : (({0} : Finset (Fin 4))ᶜ) = {1, 2, 3} := by decide
  have h3 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have h4 : (({0, 2} : Finset (Fin 4))ᶜ) = {1, 3} := by decide
  simpa only [h1, h2, h3, h4, fourCycleQ13_def] using h

/-- **Example 4 (second modularity equation)**: for any $4 \times 4$ variogram $\Gamma$,
$\sigma^2(012) + \sigma^2(023) - \sigma^2(0123) - \sigma^2(02) = q_{24\mid 13}(\Theta, \mathbf{p})$
with strictly positive denominator. -/
theorem fourCycle_sigmaSq_gap_24_eq {Γ : Matrix (Fin 4) (Fin 4) ℝ} (hΓ : IsVariogram Γ) :
    0 < precisionMatrix Γ 1 1 * precisionMatrix Γ 3 3 *
        (precisionMatrix Γ 1 1 * precisionMatrix Γ 3 3 - precisionMatrix Γ 1 3 ^ 2) ∧
      marginalSigmaSq Γ {0, 1, 2} + marginalSigmaSq Γ {0, 2, 3} -
          marginalSigmaSq Γ {0, 1, 2, 3} - marginalSigmaSq Γ {0, 2} =
        fourCycleQ24 (precisionMatrix Γ) (resistanceCurvature Γ) := by
  have h := fin4_two_compl_gap hΓ (by decide : (1 : Fin 4) ≠ 3)
  have h1 : (({3} : Finset (Fin 4))ᶜ) = {0, 1, 2} := by decide
  have h2 : (({1} : Finset (Fin 4))ᶜ) = {0, 2, 3} := by decide
  have h3 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have h4 : (({1, 3} : Finset (Fin 4))ᶜ) = {0, 2} := by decide
  simpa only [h1, h2, h3, h4, fourCycleQ24_def] using h

/-- **Example 4**: under $\mathrm{EMTP}_2$ and $\mathbf{p} > 0$,
$q_{13\mid 24}(\Theta, \mathbf{p}) = 0 \iff Y_0 \perp_e Y_2 \mid \mathbf{Y}_{13}$. -/
theorem fourCycleQ13_eq_zero_iff_extremalCondIndep {Γ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ) (hp : ∀ i : Fin 4, 0 < resistanceCurvature Γ i) :
    fourCycleQ13 (precisionMatrix Γ) (resistanceCurvature Γ) = 0 ↔
      ExtremalCondIndep Γ {0} {2} {1, 3} := by
  rw [← (fourCycle_sigmaSq_gap_13_eq hΓ).2]
  have hmod := marginalSigmaSq_modular_iff_extremalCondIndep hΓ hE hp
    (A := {0}) (B := {2}) (C := {1, 3}) (by decide) (by decide) (by decide) (by decide)
  have h1 : ({0} : Finset (Fin 4)) ∪ {2} ∪ {1, 3} = {0, 1, 2, 3} := by decide
  have h2 : ({0} : Finset (Fin 4)) ∪ {1, 3} = {0, 1, 3} := by decide
  have h3 : ({2} : Finset (Fin 4)) ∪ {1, 3} = {1, 2, 3} := by decide
  rw [h1, h2, h3] at hmod
  rw [← hmod]
  constructor <;> intro h <;> linarith

/-- **Example 4**: under $\mathrm{EMTP}_2$ and $\mathbf{p} > 0$,
$q_{24\mid 13}(\Theta, \mathbf{p}) = 0 \iff Y_1 \perp_e Y_3 \mid \mathbf{Y}_{02}$. -/
theorem fourCycleQ24_eq_zero_iff_extremalCondIndep {Γ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ) (hp : ∀ i : Fin 4, 0 < resistanceCurvature Γ i) :
    fourCycleQ24 (precisionMatrix Γ) (resistanceCurvature Γ) = 0 ↔
      ExtremalCondIndep Γ {1} {3} {0, 2} := by
  rw [← (fourCycle_sigmaSq_gap_24_eq hΓ).2]
  have hmod := marginalSigmaSq_modular_iff_extremalCondIndep hΓ hE hp
    (A := {1}) (B := {3}) (C := {0, 2}) (by decide) (by decide) (by decide) (by decide)
  have h1 : ({1} : Finset (Fin 4)) ∪ {3} ∪ {0, 2} = {0, 1, 2, 3} := by decide
  have h2 : ({1} : Finset (Fin 4)) ∪ {0, 2} = {0, 1, 2} := by decide
  have h3 : ({3} : Finset (Fin 4)) ∪ {0, 2} = {0, 2, 3} := by decide
  rw [h1, h2, h3] at hmod
  rw [← hmod]
  constructor <;> intro h <;> linarith

/-- Instantiation of Example 4 on `fourCycleVariogram`: both $q_{13\mid 24}$ and $q_{24\mid 13}$
vanish, and both four-cycle extremal conditional independences and modularity equations hold. -/
theorem fourCycleVariogram_sigmaSq_modularity :
    fourCycleQ13 (precisionMatrix fourCycleVariogram) (resistanceCurvature fourCycleVariogram) = 0 ∧
      fourCycleQ24 (precisionMatrix fourCycleVariogram)
        (resistanceCurvature fourCycleVariogram) = 0 ∧
      ExtremalCondIndep fourCycleVariogram {0} {2} {1, 3} ∧
      ExtremalCondIndep fourCycleVariogram {1} {3} {0, 2} := by
  have hq13 : fourCycleQ13 (precisionMatrix fourCycleVariogram)
      (resistanceCurvature fourCycleVariogram) = 0 := by
    rw [fourCycleQ13_def, precisionMatrix_fourCycleVariogram]
    norm_num
  have hq24 : fourCycleQ24 (precisionMatrix fourCycleVariogram)
      (resistanceCurvature fourCycleVariogram) = 0 := by
    rw [fourCycleQ24_def, precisionMatrix_fourCycleVariogram]
    norm_num
  have hci13 := (fourCycleQ13_eq_zero_iff_extremalCondIndep isVariogram_fourCycleVariogram
    isEMTP2_fourCycleVariogram resistanceCurvature_fourCycleVariogram_pos).mp hq13
  have hci24 := (fourCycleQ24_eq_zero_iff_extremalCondIndep isVariogram_fourCycleVariogram
    isEMTP2_fourCycleVariogram resistanceCurvature_fourCycleVariogram_pos).mp hq24
  exact ⟨hq13, hq24, hci13, hci24⟩

/-! ### 3. Marginal modularity criterion (Corollary 4.5) -/

/-- **Corollary 4.5 (repaired)**: if the marginal $\mathbf{Y}_{(ABC)}$ is $\mathrm{EMTP}_2$ with
$\mathbf{p}(ABC) > 0$, then
$\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C \iff
\sigma^2(ABC) + \sigma^2(C) = \sigma^2(AC) + \sigma^2(BC)$.
(Repairs the $\sigma^2(AB)$ typo in the source statement to $\sigma^2(AC)$.) -/
theorem extremalCondIndep_iff_marginalSigmaSq_modular_of_marginal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hE : IsEMTP2 (marginalVariogram Γ (A ∪ B ∪ C)))
    (hp : ∀ i : ↥(A ∪ B ∪ C), 0 < marginalCurvature Γ (A ∪ B ∪ C) i) :
    ExtremalCondIndep Γ A B C ↔
      marginalSigmaSq Γ (A ∪ B ∪ C) + marginalSigmaSq Γ C =
        marginalSigmaSq Γ (A ∪ C) + marginalSigmaSq Γ (B ∪ C) := by
  let I : Finset ι := A ∪ B ∪ C
  let emb : I ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let A' : Finset I := Finset.univ.filter (fun x : I ↦ x.1 ∈ A)
  let B' : Finset I := Finset.univ.filter (fun x : I ↦ x.1 ∈ B)
  let C' : Finset I := Finset.univ.filter (fun x : I ↦ x.1 ∈ C)
  have hmapA : A'.map emb = A := by
    ext x; simp only [Finset.mem_map, A', Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy,
      fun hx ↦ ⟨⟨x, Finset.mem_union_left C (Finset.mem_union_left B hx)⟩, hx, rfl⟩⟩
  have hmapB : B'.map emb = B := by
    ext x; simp only [Finset.mem_map, B', Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy,
      fun hx ↦ ⟨⟨x, Finset.mem_union_left C (Finset.mem_union_right A hx)⟩, hx, rfl⟩⟩
  have hmapC : C'.map emb = C := by
    ext x; simp only [Finset.mem_map, C', Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy,
      fun hx ↦ ⟨⟨x, Finset.mem_union_right _ hx⟩, hx, rfl⟩⟩
  have hC' : C'.Nonempty := by
    obtain ⟨c, hc⟩ := hC
    exact ⟨⟨c, Finset.mem_union_right _ hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have hAB' : Disjoint A' B' := Finset.disjoint_left.mpr fun x hxA hxB ↦
    Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
  have hAC' : Disjoint A' C' := Finset.disjoint_left.mpr fun x hxA hxC ↦
    Finset.disjoint_left.mp hAC (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxC).2
  have hBC' : Disjoint B' C' := Finset.disjoint_left.mpr fun x hxB hxC ↦
    Finset.disjoint_left.mp hBC (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxC).2
  have hp' : ∀ i : I, 0 < resistanceCurvature (marginalVariogram Γ I) i := fun i ↦ by
    simpa only [marginalCurvature_def] using hp i
  have hmod := marginalSigmaSq_modular_iff_extremalCondIndep
    (isVariogram_marginalVariogram hΓ I) hE hp' hC' hAB' hAC' hBC'
  have hci := extremalCondIndep_iff_marginal Γ A' B' C'
  rw [hmapA, hmapB, hmapC] at hci
  rw [← hci, ← hmod]
  have h1 : marginalSigmaSq (marginalVariogram Γ I) (A' ∪ B' ∪ C') =
      marginalSigmaSq Γ (A ∪ B ∪ C) := by
    rw [marginalSigmaSq_marginalVariogram, Finset.map_union, Finset.map_union, hmapA, hmapB, hmapC]
  have h2 : marginalSigmaSq (marginalVariogram Γ I) C' = marginalSigmaSq Γ C := by
    rw [marginalSigmaSq_marginalVariogram, hmapC]
  have h3 : marginalSigmaSq (marginalVariogram Γ I) (A' ∪ C') = marginalSigmaSq Γ (A ∪ C) := by
    rw [marginalSigmaSq_marginalVariogram, Finset.map_union, hmapA, hmapC]
  have h4 : marginalSigmaSq (marginalVariogram Γ I) (B' ∪ C') = marginalSigmaSq Γ (B ∪ C) := by
    rw [marginalSigmaSq_marginalVariogram, Finset.map_union, hmapB, hmapC]
  rw [h1, h2, h3, h4]

/-- **Case 1 erratum counterexample to the literal $\sigma^2(AB)$ typo in Corollary 4.5**:
on `fourCycleVariogram` with $A = \{0\}$, $B = \{2\}$, $C = \{1, 3\}$, the marginal on $ABC$ is
$\mathrm{EMTP}_2$ with $\mathbf{p}(ABC) > 0$ and $Y_0 \perp_e Y_2 \mid \mathbf{Y}_{13}$ holds, yet
$\sigma^2(ABC) + \sigma^2(C) = 9/16 \ne 17/32 = \sigma^2(AB) + \sigma^2(BC)$. -/
theorem cor_ci_from_sigma_literal_counterexample :
    let A : Finset (Fin 4) := {0}
    let B : Finset (Fin 4) := {2}
    let C : Finset (Fin 4) := {1, 3}
    IsVariogram fourCycleVariogram ∧
      IsEMTP2 (marginalVariogram fourCycleVariogram (A ∪ B ∪ C)) ∧
      (∀ i : ↥(A ∪ B ∪ C), 0 < marginalCurvature fourCycleVariogram (A ∪ B ∪ C) i) ∧
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      ExtremalCondIndep fourCycleVariogram A B C ∧
      marginalSigmaSq fourCycleVariogram (A ∪ B ∪ C) + marginalSigmaSq fourCycleVariogram C ≠
        marginalSigmaSq fourCycleVariogram (A ∪ B) +
          marginalSigmaSq fourCycleVariogram (B ∪ C) := by
  intro A B C
  have hABC : A ∪ B ∪ C = Finset.univ := by decide
  have hE : IsEMTP2 (marginalVariogram fourCycleVariogram (A ∪ B ∪ C)) :=
    isEMTP2_marginalVariogram isVariogram_fourCycleVariogram isEMTP2_fourCycleVariogram
      (by decide)
  have hp : ∀ i : ↥(A ∪ B ∪ C), 0 < marginalCurvature fourCycleVariogram (A ∪ B ∪ C) i :=
    marginalCurvature_pos_of_isEMTP2 isVariogram_fourCycleVariogram isEMTP2_fourCycleVariogram
      resistanceCurvature_fourCycleVariogram_pos (by decide)
  have hσ_ABC : marginalSigmaSq fourCycleVariogram (A ∪ B ∪ C) = 5 / 16 := by
    rw [hABC, marginalSigmaSq_univ, resistanceRadius_fourCycleVariogram]
  have hσ_C : marginalSigmaSq fourCycleVariogram C = 1 / 4 := by
    rw [marginalSigmaSq_pair isVariogram_fourCycleVariogram (by decide : (1 : Fin 4) ≠ 3),
      fourCycleVariogram_def]
    norm_num
  have hσ_AB : marginalSigmaSq fourCycleVariogram (A ∪ B) = 1 / 4 := by
    have hpair : A ∪ B = {0, 2} := by decide
    rw [hpair, marginalSigmaSq_pair isVariogram_fourCycleVariogram (by decide : (0 : Fin 4) ≠ 2),
      fourCycleVariogram_def]
    norm_num
  have hσ_BC : marginalSigmaSq fourCycleVariogram (B ∪ C) = 9 / 32 := by
    rw [marginalSigmaSq_eq_schur isVariogram_fourCycleVariogram (by decide : (B ∪ C).Nonempty),
      resistanceRadius_fourCycleVariogram]
    let e0 : Unit ≃ ↥((B ∪ C)ᶜ) :=
      { toFun := fun _ ↦ ⟨0, by decide⟩
        invFun := fun _ ↦ ()
        left_inv := fun ⟨⟩ ↦ rfl
        right_inv := fun ⟨y, hy⟩ ↦ by
          have hy0 : y = 0 := by fin_cases y <;> simp_all [B, C]
          subst hy0; rfl }
    rw [← dotProduct_submatrix_inv_submatrix _ e0 _]
    have hsub : (((precisionMatrix fourCycleVariogram).submatrix
        (Subtype.val : ↥((B ∪ C)ᶜ) → Fin 4) Subtype.val).submatrix e0 e0) =
        Matrix.of fun (_ _ : Unit) ↦ (2 : ℝ) := by
      ext ⟨⟩ ⟨⟩
      simp [e0, precisionMatrix_fourCycleVariogram]
    have hinv : (Matrix.of fun (_ _ : Unit) ↦ (2 : ℝ))⁻¹ =
        Matrix.of fun (_ _ : Unit) ↦ (1 / 2 : ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]
    rw [hsub, hinv]
    simp only [dotProduct, mulVec, Fintype.sum_unique, Function.comp_apply, e0, Equiv.coe_fn_mk,
      resistanceCurvature_fourCycleVariogram, Matrix.of_apply]
    norm_num
  refine ⟨isVariogram_fourCycleVariogram, hE, hp, by decide, by decide, by decide,
    by decide, by decide, by decide, fourCycleVariogram_sigmaSq_modularity.2.2.1, ?_⟩
  rw [hσ_ABC, hσ_C, hσ_AB, hσ_BC]
  norm_num

end Papers.arxiv_2601_21931

end
