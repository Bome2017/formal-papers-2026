module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Ordered POVMs and Residual
   Collapse", arXiv:2605.17592, https://arxiv.org/abs/2605.17592. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17592.MinimalDilation

/-!
# Residual Tail Updates, Block Compressions, and Off-Diagonal Defects

Formalization of Section 2.3 (`thm:2-4`, Example 2.5, `thm:2-6`, `cor:2-7`) of James Tian,
*Ordered POVMs and Residual Collapse* (`arXiv:2605.17592`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Unitary equivalence of `A^{res}_n = S_n A_n |_{H_n}` to `C_n = E_n P_n |_{M_n}`, defect
   operator `C_n - C_n^2 = E_n P_n (1 - E_n) P_n |_{M_n}`, idempotence characterization via
   reducing decompositions `M_n = (M_n ∩ P_n K) ⊕ (M_n ∩ Q_{n+1} K)`, and the finite-dimensional
   quotient rank formula `\dim(M_{n+1} / (M_n ∩ Q_{n+1} K)) = \mathrm{rank}(A^{res}_n -
   (A^{res}_n)^2)` (`thm:2-4`).
2. Explicit one-dimensional line example on `ℂ^2` (`EuclideanSpace ℂ (Fin 2)`) where neither
   coordinate compression is idempotent and `M_0 ∩ P_1 K = {0}` while `P_1 M_0 = P_1 K`
   (Example 2.5).
3. Block projections `P_{[n,m]} = ∑_{j ∈ Icc n m} P_j`, block compressions
   `C_{[n,m]} = E_n P_{[n,m]} |_{M_n}`, off-diagonal defect decomposition
   `C_{[n,m]} - C_{[n,m]}^2 = ∑_j E_n P_j (1 - E_n) P_j |_{M_n} + \mathcal{I}_{[n,m]}`
   (`thm:2-6`), and the block splitting corollary (`cor:2-7`).

## Main declarations

* `Papers.arxiv_2605_17592.residualContractionCompression`,
  `Papers.arxiv_2605_17592.dilationStageCompression`,
  `Papers.arxiv_2605_17592.residualTailIsometryEquiv`,
  `Papers.arxiv_2605_17592.residualContractionCompression_unitary_equiv`,
  `Papers.arxiv_2605_17592.residualUpdate_defect`,
  `Papers.arxiv_2605_17592.isIdempotentElem_residualContractionCompression_iff`,
  `Papers.arxiv_2605_17592.dilationResidualSubspace_succ_eq_inf_of_isIdempotentElem`,
  `Papers.arxiv_2605_17592.finrank_residualUpdate_quotient_eq_rank_defect`: single-step tail
  updates and finite-dimensional defect rank (`thm:2-4`).
* `Papers.arxiv_2605_17592.example2_5_line_in_c2`: explicit `ℂ^2` line example (Example 2.5).
* `Papers.arxiv_2605_17592.dilationBlockProj`,
  `Papers.arxiv_2605_17592.dilationBlockCompression`,
  `Papers.arxiv_2605_17592.blockCompression_defect`,
  `Papers.arxiv_2605_17592.isIdempotentElem_blockCompression_iff`,
  `Papers.arxiv_2605_17592.dilationResidualSubspace_succ_eq_inf_of_isIdempotentElem_block`,
  `Papers.arxiv_2605_17592.finrank_blockUpdate_quotient_eq_rank_defect`,
  `Papers.arxiv_2605_17592.dilationOffDiagonalBlock`,
  `Papers.arxiv_2605_17592.blockCompression_defect_eq_sum_add_offDiagonal`,
  `Papers.arxiv_2605_17592.blockCompression_defect_of_offDiagonal_eq_zero`,
  `Papers.arxiv_2605_17592.finrank_blockUpdate_quotient_of_offDiagonal_eq_zero`: block
  compressions and splitting corollary (`thm:2-6`, `cor:2-7`).

## Source correspondence

Cites `povm.tex` (`arXiv:2605.17592`):
* `thm:2-4`: `residualContractionCompression_unitary_equiv`, `residualUpdate_defect`,
  `isIdempotentElem_residualContractionCompression_iff`,
  `dilationResidualSubspace_succ_eq_inf_of_isIdempotentElem`,
  `finrank_residualUpdate_quotient_eq_rank_defect`.
* Example 2.5: `example2_5_line_in_c2`.
* `thm:2-6`: `blockCompression_defect`, `isIdempotentElem_blockCompression_iff`,
  `dilationResidualSubspace_succ_eq_inf_of_isIdempotentElem_block`,
  `finrank_blockUpdate_quotient_eq_rank_defect`, `blockCompression_defect_eq_sum_add_offDiagonal`.
* `cor:2-7`: `blockCompression_defect_of_offDiagonal_eq_zero`,
  `finrank_blockUpdate_quotient_of_offDiagonal_eq_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2605_17592

section Helpers

private lemma finset_sum_comp {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (s : Finset ι) (f : ι → (F →L[ℂ] G)) (g : E →L[ℂ] F) :
    (∑ i ∈ s, f i) ∘L g = ∑ i ∈ s, (f i ∘L g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ContinuousLinearMap.add_comp, ih]

private lemma comp_finset_sum {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (s : Finset ι) (f : F →L[ℂ] G) (g : ι → (E →L[ℂ] F)) :
    f ∘L (∑ i ∈ s, g i) = ∑ i ∈ s, (f ∘L g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih]

private lemma denseRange_comap_topologicalClosure_subtypeL_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : Submodule ℂ E) :
    DenseRange (Submodule.comap S.topologicalClosure.subtype S).subtypeL := by
  rw [denseRange_iff_closure_range]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨⟨y, Submodule.le_topologicalClosure _ hy⟩,
    ⟨⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, hy⟩, rfl⟩, hxy⟩

private theorem isClosed_range_of_isStarProjection_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    IsClosed (P.range : Set E) := by
  have hrange : P.range = LinearMap.ker ((1 : E →L[ℂ] E) - P).toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
      sub_apply, one_apply_eq_self, sub_eq_zero]
    refine ⟨?_, fun hy ↦ ⟨y, hy.symm⟩⟩
    rintro ⟨x, rfl⟩
    have hidem : P (P x) = P x :=
      congrArg (fun f : E →L[ℂ] E ↦ f x) hP.isIdempotentElem
    exact hidem.symm
  rw [hrange]
  exact isClosed_singleton.preimage ((1 : E →L[ℂ] E) - P).continuous

end Helpers

section TailUpdatesAndBlocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The residual compression `A^{res}_n = S_n A_n |_{H_n}` (0-indexed). -/
@[expose] def residualContractionCompression (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    ↥(residualRangeSubspace A n) →L[ℂ] ↥(residualRangeSubspace A n) :=
  ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (A n)

theorem residualContractionCompression_def (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    residualContractionCompression A n =
      ContinuousLinearMap.compressionSubmodule (residualRangeSubspace A n) (A n) := rfl

@[simp]
theorem residualContractionCompression_apply (A : ℕ → (H →L[ℂ] H)) (n : ℕ)
    (x : ↥(residualRangeSubspace A n)) :
    residualContractionCompression A n x =
      (residualRangeSubspace A n).orthogonalProjectionOnto (A n x) := rfl

/-- Compression `C_n = E_n P_n |_{M_n}` of `P_n` to `M_n = \overline{Q_n V H}`. -/
@[expose] def dilationStageCompression (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    ↥(dilationResidualSubspace A hA hlim n) →L[ℂ] ↥(dilationResidualSubspace A hA hlim n) :=
  ContinuousLinearMap.compressionSubmodule (dilationResidualSubspace A hA hlim n)
    (dilationCoordProj A n)

theorem dilationStageCompression_def (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    dilationStageCompression A hA hlim n =
      ContinuousLinearMap.compressionSubmodule (dilationResidualSubspace A hA hlim n)
        (dilationCoordProj A n) := rfl

@[simp]
theorem dilationStageCompression_apply (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) (x : ↥(dilationResidualSubspace A hA hlim n)) :
    dilationStageCompression A hA hlim n x =
      (dilationResidualSubspace A hA hlim n).orthogonalProjectionOnto (dilationCoordProj A n x) :=
  rfl

/-- Unitary equivalence `W_n : H_n ≃ₗᵢ[ℂ] M_n` obtained by restricting `U_n` to its range `M_n`. -/
def residualTailIsometryEquiv {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    ↥(residualRangeSubspace A n) ≃ₗᵢ[ℂ] ↥(dilationResidualSubspace A hA hlim n) :=
  let e := LinearEquiv.ofBijective
    ((residualTailIsometry hA hlim n).toLinearMap.codRestrict
      (dilationResidualSubspace A hA hlim n) fun x ↦ by
        rw [← range_residualTailIsometry hA hlim n]; exact ⟨x, rfl⟩)
    ⟨fun _ _ hxy ↦ (residualTailIsometry hA hlim n).injective (congrArg Subtype.val hxy),
     fun ⟨_, hy⟩ ↦ by
      rw [← range_residualTailIsometry hA hlim n] at hy
      obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩⟩
  LinearIsometryEquiv.ofBounds e
    (fun x ↦ (residualTailIsometry hA hlim n).norm_map x |>.le)
    (fun y ↦ by
      have hy : (y : dilationSpace A) ∈
          (residualTailIsometry hA hlim n).toContinuousLinearMap.range := by
        rw [range_residualTailIsometry hA hlim n]; exact y.2
      obtain ⟨x, hx⟩ := hy
      have hsym : e.symm y = x := (residualTailIsometry hA hlim n).injective
        ((congrArg Subtype.val (e.apply_symm_apply y)).trans hx.symm)
      rw [hsym, ← (residualTailIsometry hA hlim n).norm_map]
      exact le_of_eq (congrArg norm hx))

/-- Unitary equivalence of `A^{res}_n` and `C_n = E_n P_n |_{M_n}` (`thm:2-4`). -/
theorem residualContractionCompression_unitary_equiv {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    let W := (residualTailIsometryEquiv hA hlim n).toContinuousLinearEquiv
    W.toContinuousLinearMap ∘L residualContractionCompression A n ∘L W.symm.toContinuousLinearMap =
      dilationStageCompression A hA hlim n := by
  intro W
  ext y : 1; apply ext_inner_right ℂ; intro z
  obtain ⟨x₁, rfl⟩ := W.surjective y
  obtain ⟨x₂, rfl⟩ := W.surjective z
  calc
    ⟪(W.toContinuousLinearMap ∘L residualContractionCompression A n ∘L
        W.symm.toContinuousLinearMap) (W x₁), W x₂⟫_ℂ =
        ⟪W (residualContractionCompression A n x₁), W x₂⟫_ℂ := by
      change ⟪W (residualContractionCompression A n (W.symm (W x₁))), W x₂⟫_ℂ = _
      rw [W.symm_apply_apply]
    _ = ⟪residualContractionCompression A n x₁, x₂⟫_ℂ :=
      (residualTailIsometryEquiv hA hlim n).inner_map_map _ _
    _ = ⟪((residualTailIsometry hA hlim n).toContinuousLinearMap.adjoint ∘L
          dilationCoordProj A n ∘L
          (residualTailIsometry hA hlim n).toContinuousLinearMap) x₁, x₂⟫_ℂ := by
      rw [residualContractionCompression_def,
        compressionSubmodule_eq_residualTailIsometry hA hlim n]
    _ = ⟪dilationCoordProj A n (W x₁ : dilationSpace A), (W x₂ : dilationSpace A)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left
        (residualTailIsometry hA hlim n).toContinuousLinearMap x₂ _
    _ = ⟪dilationStageCompression A hA hlim n (W x₁), W x₂⟫_ℂ := by
      rw [dilationStageCompression_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- Defect formula `C_n - C_n^2 = E_n P_n (1 - E_n) P_n |_{M_n}` (`thm:2-4`). -/
theorem residualUpdate_defect {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    dilationStageCompression A hA hlim n - dilationStageCompression A hA hlim n ^ 2 =
      (dilationResidualSubspace A hA hlim n).orthogonalProjectionOnto ∘L
        dilationCoordProj A n ∘L
        (1 - (dilationResidualSubspace A hA hlim n).starProjection) ∘L
        dilationCoordProj A n ∘L
        (dilationResidualSubspace A hA hlim n).subtypeL :=
  ContinuousLinearMap.compressionSubmodule_sub_sq
    (dilationResidualSubspace A hA hlim n) (isStarProjection_dilationCoordProj A n)

private theorem isIdempotentElem_compression_tail_iff
    {A : ℕ → (H →L[ℂ] H)}
    {M : Submodule ℂ (dilationSpace A)} [M.HasOrthogonalProjection]
    {Q_prev P Q : dilationSpace A →L[ℂ] dilationSpace A}
    (hM_le : M ≤ Q_prev.range) (hQ_prev : IsStarProjection Q_prev)
    (hP : IsStarProjection P)
    (hsplit : Q_prev = P + Q) (hPQ : P * Q = 0) :
    IsIdempotentElem (ContinuousLinearMap.compressionSubmodule M P) ↔
      M = (M ⊓ P.range) ⊔ (M ⊓ Q.range) := by
  rw [ContinuousLinearMap.isIdempotentElem_compressionSubmodule_iff M hP]
  refine ⟨fun hinv ↦ le_antisymm (fun x hx ↦ ?_) (sup_le inf_le_left inf_le_left),
    fun hsup x hx ↦ ?_⟩
  · have hx_decomp : x = P x + Q x := by
      obtain ⟨w, rfl⟩ := hM_le hx
      have hQw : Q_prev (Q_prev w) = Q_prev w :=
        congrArg (fun f : dilationSpace A →L[ℂ] dilationSpace A ↦ f w) hQ_prev.isIdempotentElem
      calc
        Q_prev w = Q_prev (Q_prev w) := hQw.symm
        _ = (P + Q) (Q_prev w) := by rw [hsplit]
        _ = P (Q_prev w) + Q (Q_prev w) := rfl
    have hQx_M : Q x ∈ M := by
      rw [show Q x = x - P x from eq_sub_of_add_eq' hx_decomp.symm]
      exact M.sub_mem hx (hinv x hx)
    rw [hx_decomp]
    exact Submodule.add_mem_sup ⟨hinv x hx, ⟨x, rfl⟩⟩ ⟨hQx_M, ⟨x, rfl⟩⟩
  · rw [hsup, Submodule.mem_sup] at hx
    rcases hx with ⟨u, ⟨huM, huP⟩, v, ⟨hvM, hvQ⟩, rfl⟩
    obtain ⟨w₁, rfl⟩ := huP
    obtain ⟨w₂, rfl⟩ := hvQ
    have hPw₁ : P (P w₁) = P w₁ :=
      congrArg (fun f : dilationSpace A →L[ℂ] dilationSpace A ↦ f w₁) hP.isIdempotentElem
    have hPw₂ : P (Q w₂) = 0 := by
      change (P * Q) w₂ = 0; rw [hPQ, zero_apply]
    rw [map_add]
    change P (P w₁) + P (Q w₂) ∈ M
    rw [hPw₁, hPw₂, add_zero]
    exact huM

private theorem next_tail_subspace_eq_inf_of_isIdempotentElem
    {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    {n m : ℕ} (hnm : n ≤ m) {P : dilationSpace A →L[ℂ] dilationSpace A}
    (hP : IsStarProjection P) (hsplit : dilationStepTailProj A n = P + dilationTailProj A m)
    (hidem : IsIdempotentElem
      (ContinuousLinearMap.compressionSubmodule (dilationResidualSubspace A hA hlim n) P)) :
    dilationResidualSubspace A hA hlim (m + 1) =
      dilationResidualSubspace A hA hlim n ⊓ (dilationTailProj A m).range := by
  let M_n := dilationResidualSubspace A hA hlim n
  let Q_m := dilationTailProj A m
  have hQ_comp : Q_m * dilationStepTailProj A n = Q_m := by
    change dilationTailProj A m * dilationStepTailProj A n = dilationTailProj A m
    rw [← dilationStepTailProj_succ]
    exact dilationStepTailProj_comp_of_ge A (Nat.le_succ_of_le hnm)
  refine le_antisymm ?_ ?_
  · have hinv := (ContinuousLinearMap.isIdempotentElem_compressionSubmodule_iff M_n hP).mp hidem
    refine Submodule.topologicalClosure_minimal
      (s := (dilationStepTailProj A (m + 1) ∘L
        (dilationIsometry hA hlim).toContinuousLinearMap).range) ?_
      ((isClosed_dilationResidualSubspace A hA hlim n).inter
        (isClosed_range_of_isStarProjection_local (isStarProjection_dilationTailProj A m)))
    rintro _ ⟨h, rfl⟩
    have h1 : (dilationStepTailProj A (m + 1) ∘L
        (dilationIsometry hA hlim).toContinuousLinearMap).toLinearMap h =
        Q_m (dilationStepTailProj A n (dilationIsometry hA hlim h)) := by
      change dilationStepTailProj A (m + 1) (dilationIsometry hA hlim h) = _
      rw [dilationStepTailProj_succ]
      change Q_m (dilationIsometry hA hlim h) = (Q_m * dilationStepTailProj A n) _; rw [hQ_comp]
    rw [h1]
    set y := dilationStepTailProj A n (dilationIsometry hA hlim h)
    have hyM : y ∈ M_n := Submodule.le_topologicalClosure _ ⟨h, rfl⟩
    have hy_prev : dilationStepTailProj A n y = y := by
      obtain ⟨w, hw⟩ := dilationResidualSubspace_le_range_dilationStepTailProj A hA hlim n hyM
      rw [← hw]
      exact congrArg (fun f : dilationSpace A →L[ℂ] dilationSpace A ↦ f w)
        (isStarProjection_dilationStepTailProj A n).isIdempotentElem
    have hQy : Q_m y = y - P y :=
      eq_sub_of_add_eq' (by calc P y + Q_m y = (P + Q_m) y := rfl
        _ = dilationStepTailProj A n y := by rw [← hsplit]
        _ = y := hy_prev)
    exact ⟨by rw [hQy]; exact M_n.sub_mem hyM (hinv y hyM), ⟨y, rfl⟩⟩
  · intro z ⟨hzM, hzQ⟩
    have hsub := denseRange_comap_topologicalClosure_subtypeL_local
      (dilationStepTailProj A n ∘L (dilationIsometry hA hlim).toContinuousLinearMap).range
    have h_in_next : ∀ w : ↥M_n, Q_m (w : dilationSpace A) ∈
        dilationResidualSubspace A hA hlim (m + 1) := fun w ↦
      hsub.induction_on w
        ((isClosed_dilationResidualSubspace A hA hlim (m + 1)).preimage
          (Q_m.continuous.comp continuous_subtype_val))
        fun a ↦ by
          obtain ⟨h, hh⟩ := a.2
          have hh' : (dilationStepTailProj A n ∘L
              (dilationIsometry hA hlim).toContinuousLinearMap) h = (a : dilationSpace A) := hh
          change Q_m (a : dilationSpace A) ∈ dilationResidualSubspace A hA hlim (m + 1)
          rw [← hh']
          have h1 : Q_m ((dilationStepTailProj A n ∘L
              (dilationIsometry hA hlim).toContinuousLinearMap) h) =
              (dilationStepTailProj A (m + 1) ∘L
                (dilationIsometry hA hlim).toContinuousLinearMap) h := by
            change Q_m (dilationStepTailProj A n (dilationIsometry hA hlim h)) =
              dilationStepTailProj A (m + 1) (dilationIsometry hA hlim h)
            rw [dilationStepTailProj_succ]
            change (Q_m * dilationStepTailProj A n) _ = Q_m _; rw [hQ_comp]
          rw [h1]
          exact Submodule.le_topologicalClosure _ ⟨h, rfl⟩
    have hz_eq := h_in_next ⟨z, hzM⟩
    change Q_m z ∈ dilationResidualSubspace A hA hlim (m + 1) at hz_eq
    obtain ⟨u, hu⟩ := hzQ
    rw [← hu] at hz_eq ⊢
    change Q_m (Q_m u) ∈ dilationResidualSubspace A hA hlim (m + 1) at hz_eq
    change Q_m u ∈ dilationResidualSubspace A hA hlim (m + 1)
    have hQu : Q_m (Q_m u) = Q_m u :=
      congrArg (fun f : dilationSpace A →L[ℂ] dilationSpace A ↦ f u)
        (isStarProjection_dilationTailProj A m).isIdempotentElem
    rwa [hQu] at hz_eq

private theorem dilationCoordProj_comp_dilationTailProj_self (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    dilationCoordProj A n * dilationTailProj A n = 0 := by
  ext w : 1
  refine Subtype.ext (funext fun m ↦ ?_)
  change dilationCoordEval A (dilationCoordProj A n (dilationTailProj A n w)) m = 0
  rw [dilationCoordProj_apply_coord, dilationTailProj_apply_coord,
    ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), Pi.single_zero, Pi.zero_apply]

private theorem isIdempotentElem_conj_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (W : E ≃L[ℂ] F) (T : E →L[ℂ] E) :
    IsIdempotentElem (W.toContinuousLinearMap ∘L T ∘L W.symm.toContinuousLinearMap) ↔
      IsIdempotentElem T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x : 1
    have hx := congrArg (fun f : F →L[ℂ] F ↦ W.symm (f (W x))) h.eq
    simpa using hx
  · ext y : 1
    have hy := congrArg (fun f : E →L[ℂ] E ↦ W (f (W.symm y))) h.eq
    simpa using hy

/-- Single-step idempotence and direct-sum splitting equivalence (`thm:2-4`). -/
theorem isIdempotentElem_residualContractionCompression_iff {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    IsIdempotentElem (residualContractionCompression A n) ↔
      dilationResidualSubspace A hA hlim n =
        (dilationResidualSubspace A hA hlim n ⊓ (dilationCoordProj A n).range) ⊔
          (dilationResidualSubspace A hA hlim n ⊓ (dilationTailProj A n).range) := by
  have hconj := residualContractionCompression_unitary_equiv hA hlim n
  dsimp only at hconj
  rw [← isIdempotentElem_conj_iff (residualTailIsometryEquiv hA hlim n).toContinuousLinearEquiv,
    hconj, dilationStageCompression_def]
  exact isIdempotentElem_compression_tail_iff
    (dilationResidualSubspace_le_range_dilationStepTailProj A hA hlim n)
    (isStarProjection_dilationStepTailProj A n)
    (isStarProjection_dilationCoordProj A n)
    (by rw [dilationStepTailProj_eq_add_succ A n, dilationStepTailProj_succ])
    (dilationCoordProj_comp_dilationTailProj_self A n)

/-- In the idempotent case of `thm:2-4`, `M_{n+1} = M_n ⊓ Q_{n+1} K`. -/
theorem dilationResidualSubspace_succ_eq_inf_of_isIdempotentElem {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) (hidem : IsIdempotentElem (residualContractionCompression A n)) :
    dilationResidualSubspace A hA hlim (n + 1) =
      dilationResidualSubspace A hA hlim n ⊓ (dilationTailProj A n).range := by
  have hconj := residualContractionCompression_unitary_equiv hA hlim n
  dsimp only at hconj
  have hidemC : IsIdempotentElem
      (ContinuousLinearMap.compressionSubmodule (dilationResidualSubspace A hA hlim n)
        (dilationCoordProj A n)) := by
    rw [← dilationStageCompression_def, ← hconj,
      isIdempotentElem_conj_iff (residualTailIsometryEquiv hA hlim n).toContinuousLinearEquiv]
    exact hidem
  exact next_tail_subspace_eq_inf_of_isIdempotentElem hA hlim le_rfl
    (isStarProjection_dilationCoordProj A n)
    (by rw [dilationStepTailProj_eq_add_succ A n, dilationStepTailProj_succ])
    hidemC

private theorem finrank_block_quotient_eq_rank_compression_defect
    [FiniteDimensional ℂ H]
    {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    {n m : ℕ} (hnm : n ≤ m) {P : dilationSpace A →L[ℂ] dilationSpace A}
    (hP : IsStarProjection P) (hsplit : dilationStepTailProj A n = P + dilationTailProj A m)
    (hPQ : P * dilationTailProj A m = 0) :
    let M_n := dilationResidualSubspace A hA hlim n
    let M_next := dilationResidualSubspace A hA hlim (m + 1)
    let C := ContinuousLinearMap.compressionSubmodule M_n P
    Module.finrank ℂ
        (↥M_next ⧸ Submodule.comap M_next.subtype (M_n ⊓ (dilationTailProj A m).range)) =
      Module.finrank ℂ (LinearMap.range (C - C ^ 2).toLinearMap) := by
  intro M_n M_next C
  let Q_m := dilationTailProj A m
  have hMn_range : M_n = (dilationStepTailProj A n ∘L
      (dilationIsometry hA hlim).toContinuousLinearMap).range :=
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have hMnext_range : M_next = (dilationStepTailProj A (m + 1) ∘L
      (dilationIsometry hA hlim).toContinuousLinearMap).range :=
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have hfin_Mn : FiniteDimensional ℂ ↥M_n := by
    rw [hMn_range]; exact LinearMap.finiteDimensional_range _
  have hfin_Mnext : FiniteDimensional ℂ ↥M_next := by
    rw [hMnext_range]; exact LinearMap.finiteDimensional_range _
  have hQ_comp : Q_m * dilationStepTailProj A n = Q_m := by
    change dilationTailProj A m * dilationStepTailProj A n = dilationTailProj A m
    rw [← dilationStepTailProj_succ]
    exact dilationStepTailProj_comp_of_ge A (Nat.le_succ_of_le hnm)
  have hMnext_eq_map : M_next = Submodule.map Q_m.toLinearMap M_n := by
    rw [hMnext_range, hMn_range]
    ext y; simp only [ContinuousLinearMap.coe_coe, Submodule.mem_map]
    refine ⟨fun ⟨h, hh⟩ ↦ ⟨_, ⟨h, rfl⟩, ?_⟩, fun ⟨_, ⟨h, rfl⟩, hy⟩ ↦ ⟨h, ?_⟩⟩
    · have hh' : dilationStepTailProj A (m + 1) (dilationIsometry hA hlim h) = y := hh
      rw [dilationStepTailProj_succ] at hh'
      change (Q_m * dilationStepTailProj A n) (dilationIsometry hA hlim h) = y
      rw [hQ_comp]; exact hh'
    · rw [← hy]
      change dilationStepTailProj A (m + 1) (dilationIsometry hA hlim h) =
        Q_m (dilationStepTailProj A n (dilationIsometry hA hlim h))
      rw [dilationStepTailProj_succ]
      change Q_m (dilationIsometry hA hlim h) = (Q_m * dilationStepTailProj A n) _; rw [hQ_comp]
  let f : ↥M_n →ₗ[ℂ] dilationSpace A := Q_m.toLinearMap.comp M_n.subtype
  have hf_ker : LinearMap.ker f = Submodule.comap M_n.subtype (M_n ⊓ P.range) := by
    ext ⟨x, hxM⟩
    simp only [LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_comap, Submodule.mem_inf, hxM, true_and]
    have hx_decomp : x = P x + Q_m x := by
      obtain ⟨w, hw⟩ := dilationResidualSubspace_le_range_dilationStepTailProj A hA hlim n hxM
      have hQx_self : dilationStepTailProj A n x = x := by
        rw [← hw]
        exact congrArg (fun f : dilationSpace A →L[ℂ] dilationSpace A ↦ f w)
          (isStarProjection_dilationStepTailProj A n).isIdempotentElem
      calc
        x = dilationStepTailProj A n x := hQx_self.symm
        _ = (P + Q_m) x := by rw [hsplit]
        _ = P x + Q_m x := rfl
    refine ⟨fun hQx ↦ ⟨x, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hQx0 : Q_m x = 0 := hQx
      calc
        P x = P x + Q_m x := by rw [hQx0, add_zero]
        _ = x := hx_decomp.symm
    · have hQP : Q_m * P = 0 := by
        have hs := congrArg ContinuousLinearMap.adjoint hPQ
        have hPsa : P.adjoint = P :=
          (ContinuousLinearMap.star_eq_adjoint P).symm.trans hP.isSelfAdjoint
        have hQsa : Q_m.adjoint = Q_m :=
          (ContinuousLinearMap.star_eq_adjoint Q_m).symm.trans
            (isStarProjection_dilationTailProj A m).isSelfAdjoint
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hPsa, hQsa,
          map_zero] at hs
        exact hs
      change Q_m x = 0
      rw [← hu]; change (Q_m * P) u = 0; rw [hQP, zero_apply]
  have hrk_f : Module.finrank ℂ ↥M_next + Module.finrank ℂ ↥(M_n ⊓ P.range) =
      Module.finrank ℂ ↥M_n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [show LinearMap.range f = M_next by
      rw [hMnext_eq_map]; ext y; simp [f, Submodule.mem_map], hf_ker,
      (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h1
    linarith
  have hinf_le_Mnext : M_n ⊓ Q_m.range ≤ M_next := by
    rw [hMnext_eq_map]
    rintro z ⟨hzM, u, rfl⟩
    refine ⟨Q_m u, hzM, ?_⟩
    exact congrArg (fun f : dilationSpace A →L[ℂ] dilationSpace A ↦ f u)
      (isStarProjection_dilationTailProj A m).isIdempotentElem
  have hquot : Module.finrank ℂ
      (↥M_next ⧸ Submodule.comap M_next.subtype (M_n ⊓ Q_m.range)) +
      Module.finrank ℂ ↥(M_n ⊓ Q_m.range) = Module.finrank ℂ ↥M_next := by
    have h1 := Submodule.finrank_quotient_add_finrank
      (Submodule.comap M_next.subtype (M_n ⊓ Q_m.range))
    rw [(Submodule.comapSubtypeEquivOfLe hinf_le_Mnext).finrank_eq] at h1
    linarith
  have hker_C : C.ker = Submodule.comap M_n.subtype (M_n ⊓ Q_m.range) := by
    rw [ContinuousLinearMap.ker_compressionSubmodule M_n hP]
    ext ⟨x, hxM⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, Submodule.mem_inf, hxM, true_and]
    have hx_decomp : x = P x + Q_m x := by
      obtain ⟨w, hw⟩ := dilationResidualSubspace_le_range_dilationStepTailProj A hA hlim n hxM
      have hQx_self : dilationStepTailProj A n x = x := by
        rw [← hw]
        exact congrArg (fun f : dilationSpace A →L[ℂ] dilationSpace A ↦ f w)
          (isStarProjection_dilationStepTailProj A n).isIdempotentElem
      calc
        x = dilationStepTailProj A n x := hQx_self.symm
        _ = (P + Q_m) x := by rw [hsplit]
        _ = P x + Q_m x := rfl
    refine ⟨fun hPx ↦ ⟨x, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hPx0 : P x = 0 := hPx
      calc
        Q_m x = P x + Q_m x := by rw [hPx0, zero_add]
        _ = x := hx_decomp.symm
    · change P x = 0
      rw [← hu]; change (P * Q_m) u = 0; rw [hPQ, zero_apply]
  have hker_1C : (1 - C).ker = Submodule.comap M_n.subtype (M_n ⊓ P.range) := by
    rw [ContinuousLinearMap.ker_one_sub_compressionSubmodule M_n hP]
    ext ⟨x, hxM⟩; simp
  have hker_defect : (C - C ^ 2).ker = C.ker ⊔ (1 - C).ker := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_sup]
    refine ⟨fun hx ↦ ⟨(1 - C) x, ?_, C x, ?_, by simp⟩, fun ⟨u, hu, v, hv, hux⟩ ↦ ?_⟩
    · change C (x - C x) = 0; rw [map_sub]; exact hx
    · change (1 - C) (C x) = 0; simp only [sub_apply,
        one_apply_eq_self]; exact hx
    · have hu0 : C u = 0 := hu
      have hv0 : v - C v = 0 := hv
      rw [← hux]; change C (u + v) - C (C (u + v)) = 0
      rw [map_add, hu0, zero_add, ← map_sub, hv0, map_zero]
  have hdisj : Disjoint C.ker (1 - C).ker := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have h1 : C x = 0 := hx1
    have h2 : x - C x = 0 := hx2
    rwa [h1, sub_zero] at h2
  have hker_defect_finrank : Module.finrank ℂ ↥(C - C ^ 2).ker =
      Module.finrank ℂ ↥(M_n ⊓ Q_m.range) + Module.finrank ℂ ↥(M_n ⊓ P.range) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq C.ker (1 - C).ker
    rw [hdisj.eq_bot, finrank_bot, add_zero, ← hker_defect, hker_C, hker_1C,
      (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq,
      (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at hsup
    linarith
  have hrk_defect := LinearMap.finrank_range_add_finrank_ker (C - C ^ 2).toLinearMap
  rw [hker_defect_finrank] at hrk_defect
  dsimp only [Q_m] at hquot hrk_defect
  omega

/-- Finite-dimensional quotient rank formula (`thm:2-4`):
`\dim(M_{n+1} / (M_n ∩ Q_{n+1} K)) = \mathrm{rank}(A^{res}_n - (A^{res}_n)^2)`. -/
theorem finrank_residualUpdate_quotient_eq_rank_defect [FiniteDimensional ℂ H]
    {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n : ℕ) :
    let M_n := dilationResidualSubspace A hA hlim n
    let M_next := dilationResidualSubspace A hA hlim (n + 1)
    Module.finrank ℂ
        (↥M_next ⧸ Submodule.comap M_next.subtype (M_n ⊓ (dilationTailProj A n).range)) =
      Module.finrank ℂ
        (LinearMap.range
          (residualContractionCompression A n -
            residualContractionCompression A n ^ 2).toLinearMap) := by
  intro M_n M_next
  have h1 := finrank_block_quotient_eq_rank_compression_defect hA hlim le_rfl
    (isStarProjection_dilationCoordProj A n)
    (by rw [dilationStepTailProj_eq_add_succ A n, dilationStepTailProj_succ])
    (dilationCoordProj_comp_dilationTailProj_self A n)
  dsimp only at h1
  rw [h1, ← dilationStageCompression_def]
  have hconj := residualContractionCompression_unitary_equiv hA hlim n
  dsimp only at hconj
  set W := (residualTailIsometryEquiv hA hlim n).toContinuousLinearEquiv
  have hconj_defect :
      W.toContinuousLinearMap ∘L
        (residualContractionCompression A n - residualContractionCompression A n ^ 2) ∘L
        W.symm.toContinuousLinearMap =
      dilationStageCompression A hA hlim n - dilationStageCompression A hA hlim n ^ 2 := by
    rw [← hconj]
    ext y : 1
    simp [sq]
  let phi : LinearMap.range
      (dilationStageCompression A hA hlim n -
        dilationStageCompression A hA hlim n ^ 2).toLinearMap →ₗ[ℂ]
      LinearMap.range
        (residualContractionCompression A n -
          residualContractionCompression A n ^ 2).toLinearMap :=
    { toFun := fun y ↦ ⟨W.symm y.1, by
        rcases y.2 with ⟨z, hz⟩
        refine ⟨W.symm z, ?_⟩
        have hz' := congrArg (fun v : ↥(dilationResidualSubspace A hA hlim n) ↦ W.symm v) hz
        have h1 : (residualContractionCompression A n - residualContractionCompression A n ^ 2)
            (W.symm z) = W.symm ((dilationStageCompression A hA hlim n -
              dilationStageCompression A hA hlim n ^ 2) z) := by
          rw [← hconj_defect]; simp
        exact h1.trans hz'⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add W.symm _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul W.symm c _) }
  have hrange_equiv :
      LinearMap.range
          (dilationStageCompression A hA hlim n -
            dilationStageCompression A hA hlim n ^ 2).toLinearMap ≃ₗ[ℂ]
        LinearMap.range
          (residualContractionCompression A n -
            residualContractionCompression A n ^ 2).toLinearMap :=
    LinearEquiv.ofBijective phi
      ⟨fun _ _ hab ↦ Subtype.ext (W.symm.injective (congrArg Subtype.val hab)),
       fun ⟨u, x, hx⟩ ↦ ⟨⟨W u, ⟨W x, by
          rw [← hconj_defect]
          change W ((residualContractionCompression A n -
            residualContractionCompression A n ^ 2) (W.symm (W x))) = W u
          rw [W.symm_apply_apply]
          exact congrArg W hx⟩⟩,
        Subtype.ext (W.symm_apply_apply u)⟩⟩
  exact hrange_equiv.finrank_eq

/-- **Example 2.5**: On `ℂ^2` (`EuclideanSpace ℂ (Fin 2)`), for a line `M_0 = ℂ ∙ ξ` with
`ξ = α e_0 + β e_1` (`α ≠ 0`, `β ≠ 0`), the compressions of the coordinate projections `P_0, P_1`
to `M_0` are `(‖α‖^2 / ‖ξ‖^2) • 1` and `(‖β‖^2 / ‖ξ‖^2) • 1`, neither is idempotent,
`M_0 ⊓ P_1.range = ⊥`, and `Submodule.map P_1 M_0 = P_1.range`. -/
theorem example2_5_line_in_c2 (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Submodule.span ℂ {e₀}).starProjection
    let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Submodule.span ℂ {e₁}).starProjection
    let ξ : EuclideanSpace ℂ (Fin 2) := α • e₀ + β • e₁
    let M₀ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {ξ}
    ContinuousLinearMap.compressionSubmodule M₀ P₀ =
        ((‖α‖ ^ 2 / ‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : ↥M₀ →L[ℂ] ↥M₀) ∧
      ContinuousLinearMap.compressionSubmodule M₀ P₁ =
        ((‖β‖ ^ 2 / ‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : ↥M₀ →L[ℂ] ↥M₀) ∧
      ¬ IsIdempotentElem (ContinuousLinearMap.compressionSubmodule M₀ P₀) ∧
      ¬ IsIdempotentElem (ContinuousLinearMap.compressionSubmodule M₀ P₁) ∧
      M₀ ⊓ P₁.range = ⊥ ∧
      Submodule.map P₁.toLinearMap M₀ = P₁.range := by
  intro e₀ e₁ P₀ P₁ ξ M₀
  have hξ0 : ξ.ofLp 0 = α := by simp [ξ, e₀, e₁]
  have hξ1 : ξ.ofLp 1 = β := by simp [ξ, e₀, e₁]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦
    hα (by have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0; rwa [hξ0] at this)
  have hnorm_sq : ‖ξ‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hξ0, hξ1]
  have hnorm_pos : 0 < ‖ξ‖ ^ 2 := by
    have : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
    have : 0 ≤ ‖β‖ ^ 2 := sq_nonneg _; linarith
  have hP₀_apply : ∀ v : EuclideanSpace ℂ (Fin 2), P₀ v = (v.ofLp 0) • e₀ := fun v ↦
    Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀))
      (Submodule.mem_orthogonal _ _ |>.mpr fun u hu ↦ by
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two, e₀])
  have hP₁_apply : ∀ v : EuclideanSpace ℂ (Fin 2), P₁ v = (v.ofLp 1) • e₁ := fun v ↦
    Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₁))
      (Submodule.mem_orthogonal _ _ |>.mpr fun u hu ↦ by
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two, e₁])
  have hM₀_proj : ∀ v : EuclideanSpace ℂ (Fin 2),
      M₀.starProjection v = (⟪ξ, v⟫_ℂ / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • ξ := fun v ↦
    Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ))
      (Submodule.mem_orthogonal _ _ |>.mpr fun u hu ↦ by
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        have hinner_self : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
        rw [inner_smul_left, inner_sub_right, inner_smul_right, hinner_self,
          div_mul_cancel₀ _ (by exact_mod_cast hnorm_pos.ne'), sub_self, mul_zero])
  have hC₀ : ContinuousLinearMap.compressionSubmodule M₀ P₀ =
      ((‖α‖ ^ 2 / ‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : ↥M₀ →L[ℂ] ↥M₀) := by
    ext x : 1; refine Subtype.ext ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hP₀x : P₀ (x : EuclideanSpace ℂ (Fin 2)) = (c * α) • e₀ := by
      rw [← hc, hP₀_apply, PiLp.smul_apply, hξ0, smul_eq_mul]
    have hinner : ⟪ξ, P₀ (x : EuclideanSpace ℂ (Fin 2))⟫_ℂ = c * ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [hP₀x, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, PiLp.smul_apply, e₀,
        PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
        hξ0, hξ1, zero_mul, add_zero, RCLike.star_def]
      rw [mul_assoc, mul_comm α, RCLike.conj_mul, Complex.ofReal_pow]; rfl
    change M₀.starProjection (P₀ (x : EuclideanSpace ℂ (Fin 2))) =
      ((‖α‖ ^ 2 / ‖ξ‖ ^ 2 : ℝ) : ℂ) • (x : EuclideanSpace ℂ (Fin 2))
    rw [hM₀_proj, hinner, ← hc, Complex.ofReal_div, smul_smul]; congr 1; ring
  have hC₁ : ContinuousLinearMap.compressionSubmodule M₀ P₁ =
      ((‖β‖ ^ 2 / ‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : ↥M₀ →L[ℂ] ↥M₀) := by
    ext x : 1; refine Subtype.ext ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hP₁x : P₁ (x : EuclideanSpace ℂ (Fin 2)) = (c * β) • e₁ := by
      rw [← hc, hP₁_apply, PiLp.smul_apply, hξ1, smul_eq_mul]
    have hinner : ⟪ξ, P₁ (x : EuclideanSpace ℂ (Fin 2))⟫_ℂ = c * ((‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [hP₁x, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, PiLp.smul_apply, e₁,
        PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, smul_eq_mul, mul_one, mul_zero,
        hξ0, hξ1, zero_mul, zero_add, RCLike.star_def]
      rw [mul_assoc, mul_comm β, RCLike.conj_mul, Complex.ofReal_pow]; rfl
    change M₀.starProjection (P₁ (x : EuclideanSpace ℂ (Fin 2))) =
      ((‖β‖ ^ 2 / ‖ξ‖ ^ 2 : ℝ) : ℂ) • (x : EuclideanSpace ℂ (Fin 2))
    rw [hM₀_proj, hinner, ← hc, Complex.ofReal_div, smul_smul]; congr 1; ring
  have hnot_idem : ∀ r : ℝ, 0 < r → r < 1 →
      ¬ IsIdempotentElem (((r : ℂ)) • (1 : ↥M₀ →L[ℂ] ↥M₀)) := by
    intro r hr0 hr1 hidem
    let x₀ : ↥M₀ := ⟨ξ, Submodule.mem_span_singleton_self ξ⟩
    have h1 := congrArg
      (fun f : ↥M₀ →L[ℂ] ↥M₀ ↦ (f x₀ : EuclideanSpace ℂ (Fin 2))) hidem.eq
    change (r : ℂ) • ((r : ℂ) • ξ) = (r : ℂ) • ξ at h1
    rw [smul_smul] at h1
    have hreal : r * r = r := Complex.ofReal_inj.mp
      (by exact_mod_cast smul_left_injective ℂ hξ_ne h1)
    nlinarith
  have hα_pos : 0 < ‖α‖ ^ 2 / ‖ξ‖ ^ 2 :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hα)) hnorm_pos
  have hβ_pos : 0 < ‖β‖ ^ 2 / ‖ξ‖ ^ 2 :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hβ)) hnorm_pos
  have hsum_one : ‖α‖ ^ 2 / ‖ξ‖ ^ 2 + ‖β‖ ^ 2 / ‖ξ‖ ^ 2 = 1 := by
    rw [← add_div, ← hnorm_sq, div_self hnorm_pos.ne']
  have hinf_bot : M₀ ⊓ P₁.range = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y ⟨hyM, hyP⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyM
    obtain ⟨v, hv⟩ := hyP
    have h0 : (c • ξ).ofLp 0 = 0 := by
      have hv' : P₁ v = c • ξ := hv
      rw [← hv', hP₁_apply]; simp [e₁]
    simp only [PiLp.smul_apply, hξ0, smul_eq_mul, mul_eq_zero] at h0
    rcases h0 with rfl | hα0
    · simp
    · exact (hα hα0).elim
  have hmap_eq : Submodule.map P₁.toLinearMap M₀ = P₁.range := by
    refine le_antisymm (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩) ?_
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_map]
    refine ⟨((v.ofLp 1) * β⁻¹) • ξ,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ), ?_⟩
    change P₁ (((v.ofLp 1) * β⁻¹) • ξ) = P₁ v
    rw [hP₁_apply, hP₁_apply, PiLp.smul_apply, hξ1, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hβ, mul_one]
  exact ⟨hC₀, hC₁,
    by rw [hC₀]; exact hnot_idem _ hα_pos (by linarith),
    by rw [hC₁]; exact hnot_idem _ hβ_pos (by linarith),
    hinf_bot, hmap_eq⟩

/-- Block projection `P_{[n,m]} = ∑_{j ∈ Icc n m} P_j` on `dilationSpace A`. -/
def dilationBlockProj (A : ℕ → (H →L[ℂ] H)) (n m : ℕ) :
    dilationSpace A →L[ℂ] dilationSpace A :=
  ∑ j ∈ Finset.Icc n m, dilationCoordProj A j

theorem dilationBlockProj_def (A : ℕ → (H →L[ℂ] H)) (n m : ℕ) :
    dilationBlockProj A n m = ∑ j ∈ Finset.Icc n m, dilationCoordProj A j := by
  simp [dilationBlockProj]

theorem isStarProjection_dilationBlockProj (A : ℕ → (H →L[ℂ] H)) (n m : ℕ) :
    IsStarProjection (dilationBlockProj A n m) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, dilationBlockProj_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum,
      Finset.sum_eq_single i (fun j _ hji ↦ dilationCoordProj_comp_of_ne A hji.symm)
        (fun hi' ↦ (hi' hi).elim)]
    exact (isStarProjection_dilationCoordProj A i).isIdempotentElem
  · change star (∑ j ∈ Finset.Icc n m, dilationCoordProj A j) =
      ∑ j ∈ Finset.Icc n m, dilationCoordProj A j
    rw [star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (isStarProjection_dilationCoordProj A j).isSelfAdjoint

theorem dilationStepTailProj_eq_dilationBlockProj_add_dilationTailProj
    (A : ℕ → (H →L[ℂ] H)) {n m : ℕ} (hnm : n ≤ m) :
    dilationStepTailProj A n = dilationBlockProj A n m + dilationTailProj A m := by
  ext w : 1
  refine Subtype.ext (funext fun k ↦ ?_)
  have hsum_coord : ∀ s : Finset ℕ,
      dilationCoordEval A (∑ j ∈ s, dilationCoordProj A j w) k =
        ∑ j ∈ s, dilationCoordEval A (dilationCoordProj A j w) k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dilationCoordEval_add, ih]
  change dilationCoordEval A (dilationStepTailProj A n w) k =
    dilationCoordEval A (dilationBlockProj A n m w) k +
      dilationCoordEval A (dilationTailProj A m w) k
  rw [dilationBlockProj_def, sum_apply, hsum_coord (Finset.Icc n m)]
  simp only [dilationStepTailProj_apply_coord, dilationCoordProj_apply_coord,
    dilationTailProj_apply_coord]
  by_cases hkn : k < n
  · have hsum0 : ∑ j ∈ Finset.Icc n m,
        Pi.single (M := fun i : ℕ ↦ ↥(dilationSummand A i)) j
          (dilationCoordEval A w j) k = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        Pi.single_eq_of_ne (by rw [Finset.mem_Icc] at hj; omega) _
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hkn).elim), hsum0,
      ite_eq_left_iff.mpr (fun h ↦ by omega), add_zero]
  · push Not at hkn
    by_cases hkm : k ≤ m
    · have hkmem : k ∈ Finset.Icc n m := Finset.mem_Icc.mpr ⟨hkn, hkm⟩
      have hsumk : ∑ j ∈ Finset.Icc n m,
          Pi.single (M := fun i : ℕ ↦ ↥(dilationSummand A i)) j
            (dilationCoordEval A w j) k = dilationCoordEval A w k := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk.symm _)
          (fun hk' ↦ (hk' hkmem).elim), Pi.single_eq_same]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hsumk,
        ite_eq_left_iff.mpr (fun h ↦ (h hkm).elim), add_zero]
    · push Not at hkm
      have hsum0 : ∑ j ∈ Finset.Icc n m,
          Pi.single (M := fun i : ℕ ↦ ↥(dilationSummand A i)) j
            (dilationCoordEval A w j) k = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          Pi.single_eq_of_ne (by rw [Finset.mem_Icc] at hj; omega) _
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hsum0,
        ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add]

private theorem dilationBlockProj_comp_dilationTailProj_eq_zero
    (A : ℕ → (H →L[ℂ] H)) (n m : ℕ) :
    dilationBlockProj A n m * dilationTailProj A m = 0 := by
  rw [dilationBlockProj_def, Finset.sum_mul]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  ext w : 1
  refine Subtype.ext (funext fun k ↦ ?_)
  change dilationCoordEval A (dilationCoordProj A j (dilationTailProj A m w)) k = 0
  rw [dilationCoordProj_apply_coord, dilationTailProj_apply_coord,
    ite_eq_left_iff.mpr (fun h ↦ (h hjm).elim), Pi.single_zero, Pi.zero_apply]

/-- Block compression `C_{[n,m]} = E_n P_{[n,m]} |_{M_n}`. -/
@[expose] def dilationBlockCompression (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n m : ℕ) :
    ↥(dilationResidualSubspace A hA hlim n) →L[ℂ] ↥(dilationResidualSubspace A hA hlim n) :=
  ContinuousLinearMap.compressionSubmodule (dilationResidualSubspace A hA hlim n)
    (dilationBlockProj A n m)

theorem dilationBlockCompression_def (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n m : ℕ) :
    dilationBlockCompression A hA hlim n m =
      ContinuousLinearMap.compressionSubmodule (dilationResidualSubspace A hA hlim n)
        (dilationBlockProj A n m) := rfl

@[simp]
theorem dilationBlockCompression_apply (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n m : ℕ) (x : ↥(dilationResidualSubspace A hA hlim n)) :
    dilationBlockCompression A hA hlim n m x =
      (dilationResidualSubspace A hA hlim n).orthogonalProjectionOnto
        (dilationBlockProj A n m x) := rfl

/-- Block compression defect formula (`thm:2-6`):
`C_{[n,m]} - C_{[n,m]}^2 = E_n P_{[n,m]} (1 - E_n) P_{[n,m]} |_{M_n}`. -/
theorem blockCompression_defect {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n m : ℕ) :
    dilationBlockCompression A hA hlim n m - dilationBlockCompression A hA hlim n m ^ 2 =
      (dilationResidualSubspace A hA hlim n).orthogonalProjectionOnto ∘L
        dilationBlockProj A n m ∘L
        (1 - (dilationResidualSubspace A hA hlim n).starProjection) ∘L
        dilationBlockProj A n m ∘L
        (dilationResidualSubspace A hA hlim n).subtypeL :=
  ContinuousLinearMap.compressionSubmodule_sub_sq
    (dilationResidualSubspace A hA hlim n) (isStarProjection_dilationBlockProj A n m)

/-- Block idempotence and direct-sum splitting equivalence (`thm:2-6`). -/
theorem isIdempotentElem_blockCompression_iff {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    {n m : ℕ} (hnm : n ≤ m) :
    IsIdempotentElem (dilationBlockCompression A hA hlim n m) ↔
      dilationResidualSubspace A hA hlim n =
        (dilationResidualSubspace A hA hlim n ⊓ (dilationBlockProj A n m).range) ⊔
          (dilationResidualSubspace A hA hlim n ⊓ (dilationTailProj A m).range) :=
  isIdempotentElem_compression_tail_iff
    (dilationResidualSubspace_le_range_dilationStepTailProj A hA hlim n)
    (isStarProjection_dilationStepTailProj A n)
    (isStarProjection_dilationBlockProj A n m)
    (dilationStepTailProj_eq_dilationBlockProj_add_dilationTailProj A hnm)
    (dilationBlockProj_comp_dilationTailProj_eq_zero A n m)

/-- In the idempotent case of `thm:2-6`, `M_{m+1} = M_n ⊓ Q_{m+1} K`. -/
theorem dilationResidualSubspace_succ_eq_inf_of_isIdempotentElem_block {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    {n m : ℕ} (hnm : n ≤ m)
    (hidem : IsIdempotentElem (dilationBlockCompression A hA hlim n m)) :
    dilationResidualSubspace A hA hlim (m + 1) =
      dilationResidualSubspace A hA hlim n ⊓ (dilationTailProj A m).range :=
  next_tail_subspace_eq_inf_of_isIdempotentElem hA hlim hnm
    (isStarProjection_dilationBlockProj A n m)
    (dilationStepTailProj_eq_dilationBlockProj_add_dilationTailProj A hnm)
    hidem

/-- Finite-dimensional block quotient rank formula (`thm:2-6`):
`\dim(M_{m+1} / (M_n ∩ Q_{m+1} K)) = \mathrm{rank}(C_{[n,m]} - C_{[n,m]}^2)`. -/
theorem finrank_blockUpdate_quotient_eq_rank_defect [FiniteDimensional ℂ H]
    {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    {n m : ℕ} (hnm : n ≤ m) :
    let M_n := dilationResidualSubspace A hA hlim n
    let M_next := dilationResidualSubspace A hA hlim (m + 1)
    let C := dilationBlockCompression A hA hlim n m
    Module.finrank ℂ
        (↥M_next ⧸ Submodule.comap M_next.subtype (M_n ⊓ (dilationTailProj A m).range)) =
      Module.finrank ℂ (LinearMap.range (C - C ^ 2).toLinearMap) :=
  finrank_block_quotient_eq_rank_compression_defect hA hlim hnm
    (isStarProjection_dilationBlockProj A n m)
    (dilationStepTailProj_eq_dilationBlockProj_add_dilationTailProj A hnm)
    (dilationBlockProj_comp_dilationTailProj_eq_zero A n m)

/-- The off-diagonal block defect operator
`\mathcal{I}_{[n,m]} = \sum_{i \ne j \in [n,m]} E_n P_i (1 - E_n) P_j |_{M_n}`. -/
def dilationOffDiagonalBlock (A : ℕ → (H →L[ℂ] H))
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n m : ℕ) :
    ↥(dilationResidualSubspace A hA hlim n) →L[ℂ] ↥(dilationResidualSubspace A hA hlim n) :=
  ∑ p ∈ (Finset.Icc n m ×ˢ Finset.Icc n m).filter (fun p : ℕ × ℕ ↦ p.1 ≠ p.2),
    (dilationResidualSubspace A hA hlim n).orthogonalProjectionOnto ∘L
      dilationCoordProj A p.1 ∘L
      (1 - (dilationResidualSubspace A hA hlim n).starProjection) ∘L
      dilationCoordProj A p.2 ∘L
      (dilationResidualSubspace A hA hlim n).subtypeL

/-- Decomposition of `C_{[n,m]} - C_{[n,m]}^2` into single-coordinate defects plus the
off-diagonal coupling block `\mathcal{I}_{[n,m]}` (`povm.tex`, Section 2.3). -/
theorem blockCompression_defect_eq_sum_add_offDiagonal {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n m : ℕ) :
    let M_n := dilationResidualSubspace A hA hlim n
    dilationBlockCompression A hA hlim n m - dilationBlockCompression A hA hlim n m ^ 2 =
      (∑ j ∈ Finset.Icc n m,
        (M_n.orthogonalProjectionOnto ∘L dilationCoordProj A j ∘L (1 - M_n.starProjection) ∘L
          dilationCoordProj A j ∘L M_n.subtypeL)) +
        dilationOffDiagonalBlock A hA hlim n m := by
  intro M_n
  rw [blockCompression_defect hA hlim n m, dilationBlockProj_def]
  let term : ℕ × ℕ → ↥M_n →L[ℂ] ↥M_n := fun p ↦
    M_n.orthogonalProjectionOnto ∘L dilationCoordProj A p.1 ∘L (1 - M_n.starProjection) ∘L
      dilationCoordProj A p.2 ∘L M_n.subtypeL
  have hexpand :
      M_n.orthogonalProjectionOnto ∘L (∑ i ∈ Finset.Icc n m, dilationCoordProj A i) ∘L
        (1 - M_n.starProjection) ∘L (∑ j ∈ Finset.Icc n m, dilationCoordProj A j) ∘L
        M_n.subtypeL =
      ∑ p ∈ Finset.Icc n m ×ˢ Finset.Icc n m, term p := by
    rw [Finset.sum_product, finset_sum_comp, comp_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finset_sum_comp, comp_finset_sum, comp_finset_sum, comp_finset_sum]
  rw [hexpand, ← Finset.sum_filter_add_sum_filter_not
    (Finset.Icc n m ×ˢ Finset.Icc n m) (fun p : ℕ × ℕ ↦ p.1 = p.2)]
  congr 1
  symm
  refine Finset.sum_bij (s := Finset.Icc n m) (fun j _ ↦ (j, j))
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hj⟩, rfl⟩)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
    (fun p hp ↦ ?_)
    (fun _ _ ↦ rfl)
  obtain ⟨hp_mem, hp_eq⟩ := Finset.mem_filter.mp hp
  exact ⟨p.1, (Finset.mem_product.mp hp_mem).1, Prod.ext rfl hp_eq⟩

/-- **Corollary 2.7 (`cor:2-7`, Part 1)**: When all off-diagonal terms
`E_n P_i (1 - E_n) P_j |_{M_n}` (`i ≠ j`) vanish,
`C_{[n,m]} - C_{[n,m]}^2 = ∑_{j=n}^m (C_j - C_j^2)`. -/
theorem blockCompression_defect_of_offDiagonal_eq_zero {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    (n m : ℕ)
    (hoff : ∀ i ∈ Finset.Icc n m, ∀ j ∈ Finset.Icc n m, i ≠ j →
      (dilationResidualSubspace A hA hlim n).orthogonalProjectionOnto ∘L
        dilationCoordProj A i ∘L
        (1 - (dilationResidualSubspace A hA hlim n).starProjection) ∘L
        dilationCoordProj A j ∘L
        (dilationResidualSubspace A hA hlim n).subtypeL = 0) :
    let M_n := dilationResidualSubspace A hA hlim n
    dilationBlockCompression A hA hlim n m - dilationBlockCompression A hA hlim n m ^ 2 =
      ∑ j ∈ Finset.Icc n m,
        (ContinuousLinearMap.compressionSubmodule M_n (dilationCoordProj A j) -
          ContinuousLinearMap.compressionSubmodule M_n (dilationCoordProj A j) ^ 2) := by
  intro M_n
  rw [blockCompression_defect_eq_sum_add_offDiagonal hA hlim n m]
  have hoff_sum : dilationOffDiagonalBlock A hA hlim n m = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      obtain ⟨hp_mem, hp_ne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_mem
      exact hoff p.1 hi p.2 hj hp_ne
  rw [hoff_sum, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦
    (ContinuousLinearMap.compressionSubmodule_sub_sq M_n
      (isStarProjection_dilationCoordProj A j)).symm

/-- **Corollary 2.7 (`cor:2-7`, Part 2)**: Under the vanishing of off-diagonal terms in finite
dimensions, `\dim(M_{m+1} / (M_n ∩ Q_{m+1} K)) = \mathrm{rank}(∑_{j=n}^m (C_j - C_j^2))`. -/
theorem finrank_blockUpdate_quotient_of_offDiagonal_eq_zero [FiniteDimensional ℂ H]
    {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0))
    {n m : ℕ} (hnm : n ≤ m)
    (hoff : ∀ i ∈ Finset.Icc n m, ∀ j ∈ Finset.Icc n m, i ≠ j →
      (dilationResidualSubspace A hA hlim n).orthogonalProjectionOnto ∘L
        dilationCoordProj A i ∘L
        (1 - (dilationResidualSubspace A hA hlim n).starProjection) ∘L
        dilationCoordProj A j ∘L
        (dilationResidualSubspace A hA hlim n).subtypeL = 0) :
    let M_n := dilationResidualSubspace A hA hlim n
    let M_next := dilationResidualSubspace A hA hlim (m + 1)
    Module.finrank ℂ
        (↥M_next ⧸ Submodule.comap M_next.subtype (M_n ⊓ (dilationTailProj A m).range)) =
      Module.finrank ℂ
        (LinearMap.range (∑ j ∈ Finset.Icc n m,
          (ContinuousLinearMap.compressionSubmodule M_n (dilationCoordProj A j) -
            ContinuousLinearMap.compressionSubmodule M_n
              (dilationCoordProj A j) ^ 2)).toLinearMap) := by
  intro M_n M_next
  rw [finrank_blockUpdate_quotient_eq_rank_defect hA hlim hnm,
    blockCompression_defect_of_offDiagonal_eq_zero hA hlim n m hoff]

end TailUpdatesAndBlocks

end Papers.arxiv_2605_17592
