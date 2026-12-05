module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26932.LocalRingReduction

/-!
# Unsymmetric Local Ring Cokernel Reduction

This module formalizes the unsymmetric compact Noetherian local ring cokernel reduction of
Appendix B.1 (Proposition B.2 and Corollary B.3) of Nikita Lvov and Alexander Van Werde,
*On the satisfaction frequency of spectral characterization conditions* (`arXiv:2603.26932v1`),
under standard Lean axioms.

## Main declarations

* `rectMatrixMeasure_residue_rank_inter_coker_eq`, `cond_rectMatrixMeasure_coker_eq_idealHaar`,
  `rectMatrixVecMeasure_residue_rank_inter_coker_eq`,
  `cond_rectMatrixVecMeasure_coker_eq_idealHaar`: unsymmetric cokernel and `(M, ζ)` vector-cokernel
  reductions over a compact Noetherian local ring `𝒪`.
* `localPieceRectIdealCombine`, `map_val_localPieceRectIdealCombine`,
  `map_prod_rectMatrixMeasure_localPieceRectIdealCombine`,
  `map_prod_rectMatrixMeasure_localPieceLinearComb`,
  `rectMatrixMeasure_localPieceHaar_residue_rank_inter_coker_eq`,
  `cond_rectMatrixMeasure_localPieceHaar_coker_eq`,
  `cond_rectMatrixMeasure_localPieceHaar_coker_eq_sum`,
  `rectMatrixVecMeasure_localPieceHaar_residue_rank_inter_coker_eq`,
  `cond_rectMatrixVecMeasure_localPieceHaar_coker_eq`,
  `cond_rectMatrixVecMeasure_localPieceHaar_coker_eq_sum`: `R_{p, β}` generator law and reductions.

## Source correspondence

* Appendix B.1 (`prop: ReductionWithoutSym`, `eq:OldVan`):
  `rectMatrixMeasure_residue_rank_inter_coker_eq`, `cond_rectMatrixMeasure_coker_eq_idealHaar`,
  `rectMatrixVecMeasure_residue_rank_inter_coker_eq`,
  `cond_rectMatrixVecMeasure_coker_eq_idealHaar`.
* Appendix B.1 (`cor: ReductionBoundedWithoutSym`):
  `map_prod_rectMatrixMeasure_localPieceRectIdealCombine`,
  `map_prod_rectMatrixMeasure_localPieceLinearComb`,
  `cond_rectMatrixMeasure_localPieceHaar_coker_eq`,
  `cond_rectMatrixMeasure_localPieceHaar_coker_eq_sum`,
  `cond_rectMatrixVecMeasure_localPieceHaar_coker_eq`,
  `cond_rectMatrixVecMeasure_localPieceHaar_coker_eq_sum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

universe u

/-! ### Unsymmetric block assembly and general local ring reduction (`prop: ReductionWithoutSym`) -/

private lemma isOpen_square_residue_pred {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪]
    (hopen : IsOpen ((IsLocalRing.maximalIdeal 𝒪 : Ideal 𝒪) : Set 𝒪)) {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField 𝒪) → Prop) :
    IsOpen { M : Matrix (Fin n) (Fin n) 𝒪 | P ((IsLocalRing.residue 𝒪).mapMatrix M) } := by
  convert isOpen_matrix_residue_pred hopen P using 1
  ext M; simp [RingHom.mapMatrix_apply]

private def rectBlockAssemble {A : Type u} {n k : ℕ} (hk : k ≤ n)
    (q : ((Matrix (Fin (n - k)) (Fin (n - k)) A × Matrix (Fin (n - k)) (Fin k) A) ×
      Matrix (Fin k) (Fin (n - k)) A) × Matrix (Fin k) (Fin k) A) :
    Matrix (Fin n) (Fin n) A :=
  (Matrix.fromBlocks q.1.1.1 q.1.1.2 q.1.2 q.2).submatrix
    (splitBlockEquiv hk) (splitBlockEquiv hk)

private lemma continuous_rectBlockAssemble {A : Type u} [TopologicalSpace A] {n k : ℕ}
    (hk : k ≤ n) : Continuous (rectBlockAssemble (A := A) hk) := by
  let e := splitBlockEquiv hk
  refine continuous_matrix fun i j ↦ ?_
  dsimp only [rectBlockAssemble, submatrix_apply]
  rcases e i with i₁ | i₂ <;> rcases e j with j₁ | j₂
  · exact ((continuous_fst.comp continuous_fst).comp continuous_fst).matrix_elem i₁ j₁
  · exact ((continuous_snd.comp continuous_fst).comp continuous_fst).matrix_elem i₁ j₂
  · exact (continuous_snd.comp continuous_fst).matrix_elem i₂ j₁
  · exact continuous_snd.matrix_elem i₂ j₂

private lemma continuous_idealMatConj {𝒪 : Type u} [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] (𝔞 : Ideal 𝒪) {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝒪) (V : Matrix (Fin m) (Fin m) 𝒪) :
    Continuous (idealMatConj 𝔞 U V) := by
  refine continuous_matrix fun i j ↦ Continuous.subtype_mk ?_ _
  have hv : Continuous (fun X : Matrix (Fin n) (Fin m) ↥𝔞 ↦ X.map (Subtype.val : ↥𝔞 → 𝒪)) :=
    continuous_id.matrix_map continuous_subtype_val
  exact ((continuous_const.matrix_mul hv).matrix_mul continuous_const).matrix_elem i j

private lemma map_idealMatConj_rectBlockAssemble {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] (𝔞 : Ideal 𝒪) {n k : ℕ} (hk : k ≤ n)
    (G₁ G₂ : Matrix.GeneralLinearGroup (Fin n) 𝒪) :
    Measurable (idealMatConj 𝔞 (G₁⁻¹).1 (G₂⁻¹).1 ∘ rectBlockAssemble (A := ↥𝔞) hk) ∧
      ((((rectMatrixMeasure (idealHaar 𝔞) (n - k) (n - k)).prod
          (rectMatrixMeasure (idealHaar 𝔞) (n - k) k)).prod
          (rectMatrixMeasure (idealHaar 𝔞) k (n - k))).prod
          (rectMatrixMeasure (idealHaar 𝔞) k k)).map
        (idealMatConj 𝔞 (G₁⁻¹).1 (G₂⁻¹).1 ∘ rectBlockAssemble hk) =
        rectMatrixMeasure (idealHaar 𝔞) n n := by
  let e := splitBlockEquiv hk
  let μ₁₁ := rectMatrixMeasure (idealHaar 𝔞) (n - k) (n - k)
  let μ₁₂ := rectMatrixMeasure (idealHaar 𝔞) (n - k) k
  let μ₂₁ := rectMatrixMeasure (idealHaar 𝔞) k (n - k)
  let μ₂₂ := rectMatrixMeasure (idealHaar 𝔞) k k
  let _ := isAddLeftInvariant_prod μ₁₁ μ₁₂
  let _ := isAddLeftInvariant_prod (μ₁₁.prod μ₁₂) μ₂₁
  let _ := isAddLeftInvariant_prod ((μ₁₁.prod μ₁₂).prod μ₂₁) μ₂₂
  let φ : (((Matrix (Fin (n - k)) (Fin (n - k)) ↥𝔞 × Matrix (Fin (n - k)) (Fin k) ↥𝔞) ×
      Matrix (Fin k) (Fin (n - k)) ↥𝔞) × Matrix (Fin k) (Fin k) ↥𝔞) →+ Matrix (Fin n) (Fin n) ↥𝔞 :=
    { toFun := rectBlockAssemble hk
      map_zero' := Matrix.ext fun i j ↦ by
        simp only [rectBlockAssemble, Matrix.zero_apply, submatrix_apply]
        rcases splitBlockEquiv hk i with _ | _ <;> rcases splitBlockEquiv hk j with _ | _ <;> rfl
      map_add' := fun x y ↦ Matrix.ext fun i j ↦ by
        simp only [rectBlockAssemble, Matrix.add_apply, submatrix_apply]
        rcases splitBlockEquiv hk i with _ | _ <;> rcases splitBlockEquiv hk j with _ | _ <;> rfl }
  have hmap : (((μ₁₁.prod μ₁₂).prod μ₂₁).prod μ₂₂).map (rectBlockAssemble hk) =
      rectMatrixMeasure (idealHaar 𝔞) n n := by
    refine map_addMonoidHom_eq_of_surjective _ _ φ (continuous_rectBlockAssemble hk) fun D ↦ ?_
    let B := D.submatrix e.symm e.symm
    refine ⟨(((B.toBlocks₁₁, B.toBlocks₁₂), B.toBlocks₂₁), B.toBlocks₂₂), Matrix.ext fun i j ↦ ?_⟩
    change (Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂) (e i) (e j) =
      D i j
    rw [B.fromBlocks_toBlocks]; simp [B]
  have h1 := (continuous_idealMatConj 𝔞 (G₁⁻¹).1 (G₂⁻¹).1).measurable
  have h2 := (continuous_rectBlockAssemble (A := ↥𝔞) hk).measurable
  exact ⟨h1.comp h2, by
    rw [← Measure.map_map h1 h2, hmap, map_idealMatConj_rectMatrixMeasure 𝔞 G₁⁻¹ G₂⁻¹]⟩

private lemma rectBlock_conj_cancel {𝒪 : Type u} [CommRing 𝒪] (𝔞 : Ideal 𝒪) {n k : ℕ}
    (hk : k ≤ n) (G₁ G₂ : Matrix.GeneralLinearGroup (Fin n) 𝒪)
    (D₁₁ : Matrix (Fin (n - k)) (Fin (n - k)) ↥𝔞) (D₁₂ : Matrix (Fin (n - k)) (Fin k) ↥𝔞)
    (D₂₁ : Matrix (Fin k) (Fin (n - k)) ↥𝔞) (D₂₂ : Matrix (Fin k) (Fin k) ↥𝔞) :
    G₁.1 * (idealMatConj 𝔞 (G₁⁻¹).1 (G₂⁻¹).1
        (rectBlockAssemble hk (((D₁₁, D₁₂), D₂₁), D₂₂))).map Subtype.val * G₂.1 =
      (Matrix.fromBlocks (D₁₁.map Subtype.val) (D₁₂.map Subtype.val)
        (D₂₁.map Subtype.val) (D₂₂.map Subtype.val)).submatrix
          (splitBlockEquiv hk) (splitBlockEquiv hk) := by
  let M_blk : Matrix (Fin n) (Fin n) 𝒪 :=
    (rectBlockAssemble hk (((D₁₁, D₁₂), D₂₁), D₂₂)).map Subtype.val
  have h1 : G₁.1 * (G₁⁻¹).1 = 1 := by
    change ((G₁ * G₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) = 1; simp
  have h2 : (G₂⁻¹).1 * G₂.1 = 1 := by
    change ((G₂⁻¹ * G₂ : Matrix.GeneralLinearGroup (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) = 1; simp
  have hcancel : G₁.1 * ((G₁⁻¹).1 * M_blk * (G₂⁻¹).1) * G₂.1 = M_blk := by
    calc G₁.1 * ((G₁⁻¹).1 * M_blk * (G₂⁻¹).1) * G₂.1
        = (G₁.1 * (G₁⁻¹).1) * M_blk * ((G₂⁻¹).1 * G₂.1) := by simp [Matrix.mul_assoc]
      _ = M_blk := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  refine hcancel.trans (Matrix.ext fun i j ↦ ?_)
  simp only [M_blk, Matrix.map_apply, rectBlockAssemble, submatrix_apply]
  rcases splitBlockEquiv hk i with _ | _ <;> rcases splitBlockEquiv hk j with _ | _ <;> rfl

section GeneralLocalRing

variable {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪] [IsLocalRing 𝒪] [TopologicalSpace 𝒪]
  [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
  [MeasurableSpace 𝒪] [BorelSpace 𝒪]

local notation "𝔪_𝒪" => IsLocalRing.maximalIdeal 𝒪
local notation "π_𝒪" => IsLocalRing.residue 𝒪

/-- Unconditional product form of unsymmetric local ring cokernel reduction
(`prop: ReductionWithoutSym`). -/
theorem rectMatrixMeasure_residue_rank_inter_coker_eq (hopen : IsOpen ((𝔪_𝒪 : Ideal 𝒪) : Set 𝒪))
    {n k : ℕ} (hk : k ≤ n) {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) 𝒪 → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (B : Matrix (Fin m₂) (Fin m₂) 𝒪),
      Nonempty (matrixCoker A ≃ₗ[𝒪] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : Matrix (Fin n) (Fin n) 𝒪 | E M }) :
    rectMatrixMeasure (ringHaar 𝒪) n n
        ({ M : Matrix (Fin n) (Fin n) 𝒪 | ((π_𝒪).mapMatrix M).rank = n - k } ∩ { M | E M }) =
      rectMatrixMeasure (ringHaar 𝒪) n n
          { M : Matrix (Fin n) (Fin n) 𝒪 | ((π_𝒪).mapMatrix M).rank = n - k } *
        rectMatrixMeasure (idealHaar 𝔪_𝒪) k k
          { K : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 | E (K.map Subtype.val) } := by
  let Rnk : Set (Matrix (Fin n) (Fin n) 𝒪) := { M | ((π_𝒪).mapMatrix M).rank = n - k }
  have hR_meas : MeasurableSet Rnk :=
    (isOpen_square_residue_pred hopen (fun A ↦ A.rank = n - k)).measurableSet
  have hmap_sub : Measurable (fun X : Matrix (Fin n) (Fin n) ↥𝔪_𝒪 ↦
      X.map (Subtype.val : ↥𝔪_𝒪 → 𝒪)) :=
    (continuous_id.matrix_map continuous_subtype_val).measurable
  let perturb : Matrix (Fin n) (Fin n) 𝒪 × Matrix (Fin n) (Fin n) ↥𝔪_𝒪 →
      Matrix (Fin n) (Fin n) 𝒪 := fun q ↦ q.1 + q.2.map Subtype.val
  have hpert_meas : Measurable perturb := measurable_fst.add (hmap_sub.comp measurable_snd)
  have hpert_map := map_prod_add_of_isAddLeftInvariant
    (rectMatrixMeasure (ringHaar 𝒪) n n) (rectMatrixMeasure (idealHaar 𝔪_𝒪) n n) hmap_sub
  have hR_inv : ∀ M Δ, perturb (M, Δ) ∈ Rnk ↔ M ∈ Rnk := fun M Δ ↦
    Iff.of_eq (congr_arg (fun X ↦ X.rank = n - k) (mapMatrix_residue_add_ideal M Δ))
  refine measure_inter_eq_mul_of_perturb (rectMatrixMeasure (ringHaar 𝒪) n n)
    (rectMatrixMeasure (idealHaar 𝔪_𝒪) n n) hpert_meas hpert_map hR_meas hSn hR_inv fun M hM ↦ ?_
  obtain ⟨G₁, G₂, Q, K₀, hK₀_mem, hGMG⟩ :=
    (rank_residue_mapMatrix_eq_iff_exists_mul_units hk M).mp hM
  obtain ⟨hψ_meas, hψ_map⟩ := map_idealMatConj_rectBlockAssemble 𝔪_𝒪 hk G₁ G₂
  let ψ := idealMatConj 𝔪_𝒪 (G₁⁻¹).1 (G₂⁻¹).1 ∘ rectBlockAssemble (A := ↥𝔪_𝒪) hk
  have hTM : MeasurableSet { Δ : Matrix (Fin n) (Fin n) ↥𝔪_𝒪 | perturb (M, Δ) ∈ { N | E N } } :=
    hSn.preimage ((measurable_const_add M).comp hmap_sub)
  refine measure_fiber_eq_of_block_map _ (rectMatrixMeasure (idealHaar 𝔪_𝒪) k k)
    (rectMatrixMeasure (idealHaar 𝔪_𝒪) n n) hψ_meas hψ_map hTM fun ⟨⟨D₁₁, D₁₂⟩, D₂₁⟩ ↦ ?_
  obtain ⟨_, _, _, S_p, _, _, hpert_block⟩ :=
    schur_perturb_blocks hk G₁ G₂ Q hK₀_mem hGMG D₁₁ D₁₂ D₂₁
  have hset : { D₂₂ : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 | ψ (((D₁₁, D₁₂), D₂₁), D₂₂) ∈
      { Δ : Matrix (Fin n) (Fin n) ↥𝔪_𝒪 | perturb (M, Δ) ∈ { N | E N } } } =
      (S_p + ·) ⁻¹' { K : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 | E (K.map Subtype.val) } := by
    ext D₂₂
    have hdiag := hpert_block D₂₂ (ψ (((D₁₁, D₁₂), D₂₁), D₂₂))
      (rectBlock_conj_cancel 𝔪_𝒪 hk G₁ G₂ D₁₁ D₁₂ D₂₁ D₂₂)
    rw [add_comm D₂₂ S_p] at hdiag
    exact hE_inv _ _ ⟨matrixCokerEquivOfBlockDiag hdiag⟩
  exact (congr_arg _ hset).trans (measure_preimage_add _ _ _)

/-- Conditional unsymmetric local ring cokernel reduction (`prop: ReductionWithoutSym`). -/
theorem cond_rectMatrixMeasure_coker_eq_idealHaar (hopen : IsOpen ((𝔪_𝒪 : Ideal 𝒪) : Set 𝒪))
    {n k : ℕ} (hk : k ≤ n) {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) 𝒪 → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (B : Matrix (Fin m₂) (Fin m₂) 𝒪),
      Nonempty (matrixCoker A ≃ₗ[𝒪] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : Matrix (Fin n) (Fin n) 𝒪 | E M }) :
    (rectMatrixMeasure (ringHaar 𝒪) n n)[{ M : Matrix (Fin n) (Fin n) 𝒪 | E M } |
        { M : Matrix (Fin n) (Fin n) 𝒪 | ((π_𝒪).mapMatrix M).rank = n - k }] =
      rectMatrixMeasure (idealHaar 𝔪_𝒪) k k
        { K : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 | E (K.map Subtype.val) } := by
  have hR_meas : MeasurableSet
      { M : Matrix (Fin n) (Fin n) 𝒪 | ((π_𝒪).mapMatrix M).rank = n - k } :=
    (isOpen_square_residue_pred hopen (fun A ↦ A.rank = n - k)).measurableSet
  rw [ProbabilityTheory.cond_apply hR_meas,
    rectMatrixMeasure_residue_rank_inter_coker_eq hopen hk hE_inv hSn, ← mul_assoc,
    ENNReal.inv_mul_cancel (rectMatrixMeasure_residue_rank_ne_zero hopen hk) (measure_ne_top _ _),
    one_mul]

/-- Unconditional product form of the joint `(M, ζ)` unsymmetric vector-cokernel reduction. -/
theorem rectMatrixVecMeasure_residue_rank_inter_coker_eq (hopen : IsOpen ((𝔪_𝒪 : Ideal 𝒪) : Set 𝒪))
    {n k : ℕ} (hk : k ≤ n) {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) 𝒪 → (Fin m → 𝒪) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (z₁ : Fin m₁ → 𝒪)
      (B : Matrix (Fin m₂) (Fin m₂) 𝒪) (z₂ : Fin m₂ → 𝒪),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[𝒪] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { p : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) | E p.1 p.2 })
    (hSk : MeasurableSet { q : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin k → 𝒪) |
      E (q.1.map Subtype.val) q.2 }) :
    ((rectMatrixMeasure (ringHaar 𝒪) n n).prod (vecMeasure (ringHaar 𝒪) n))
        ({ p : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1).rank = n - k } ∩
          { p | E p.1 p.2 }) =
      rectMatrixMeasure (ringHaar 𝒪) n n
          { M : Matrix (Fin n) (Fin n) 𝒪 | ((π_𝒪).mapMatrix M).rank = n - k } *
        ((rectMatrixMeasure (idealHaar 𝔪_𝒪) k k).prod (vecMeasure (ringHaar 𝒪) k))
          { q : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin k → 𝒪) | E (q.1.map Subtype.val) q.2 } := by
  let e := splitBlockEquiv hk
  let μX := (rectMatrixMeasure (ringHaar 𝒪) n n).prod (vecMeasure (ringHaar 𝒪) n)
  let μD := (rectMatrixMeasure (idealHaar 𝔪_𝒪) n n).prod (vecMeasure (ringHaar 𝒪) n)
  let _ := isAddLeftInvariant_prod (rectMatrixMeasure (ringHaar 𝒪) n n) (vecMeasure (ringHaar 𝒪) n)
  let Rvec : Set (Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪)) :=
    { p | ((π_𝒪).mapMatrix p.1).rank = n - k }
  have hR_meas : MeasurableSet Rvec :=
    (isOpen_square_residue_pred hopen (fun A ↦ A.rank = n - k)).measurableSet.preimage
      measurable_fst
  have hmap_sub : Measurable (fun X : Matrix (Fin n) (Fin n) ↥𝔪_𝒪 ↦
      X.map (Subtype.val : ↥𝔪_𝒪 → 𝒪)) :=
    (continuous_id.matrix_map continuous_subtype_val).measurable
  have hf_meas : Measurable (fun d : Matrix (Fin n) (Fin n) ↥𝔪_𝒪 × (Fin n → 𝒪) ↦
      (d.1.map (Subtype.val : ↥𝔪_𝒪 → 𝒪), d.2)) :=
    (hmap_sub.comp measurable_fst).prodMk measurable_snd
  let perturb : (Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪)) ×
      (Matrix (Fin n) (Fin n) ↥𝔪_𝒪 × (Fin n → 𝒪)) → Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) :=
    fun q ↦ q.1 + (q.2.1.map Subtype.val, q.2.2)
  have hpert_meas : Measurable perturb := measurable_fst.add (hf_meas.comp measurable_snd)
  have hpert_map := map_prod_add_of_isAddLeftInvariant μX μD hf_meas
  have hR_inv : ∀ x d, perturb (x, d) ∈ Rvec ↔ x ∈ Rvec := fun ⟨M, _⟩ ⟨Δ, _⟩ ↦
    Iff.of_eq (congr_arg (fun X ↦ X.rank = n - k) (mapMatrix_residue_add_ideal M Δ))
  have hR_prod : μX Rvec =
      rectMatrixMeasure (ringHaar 𝒪) n n { M | ((π_𝒪).mapMatrix M).rank = n - k } := by
    rw [show Rvec = { M : Matrix (Fin n) (Fin n) 𝒪 | ((π_𝒪).mapMatrix M).rank = n - k } ×ˢ
        Set.univ by ext ⟨_, _⟩; simp [Rvec], Measure.prod_prod, measure_univ, mul_one]
  rw [← hR_prod]
  refine measure_inter_eq_mul_of_perturb μX μD hpert_meas hpert_map hR_meas hSn hR_inv ?_
  intro ⟨M, ζ⟩ hM
  obtain ⟨G₁, G₂, Q, K₀, hK₀_mem, hGMG⟩ :=
    (rank_residue_mapMatrix_eq_iff_exists_mul_units hk M).mp hM
  let μP := ((rectMatrixMeasure (idealHaar 𝔪_𝒪) (n - k) (n - k)).prod
    (rectMatrixMeasure (idealHaar 𝔪_𝒪) (n - k) k)).prod
    (rectMatrixMeasure (idealHaar 𝔪_𝒪) k (n - k))
  let μK := (rectMatrixMeasure (idealHaar 𝔪_𝒪) k k).prod (vecMeasure (ringHaar 𝒪) n)
  obtain ⟨hψ₁_meas, hψ₁_map⟩ := map_idealMatConj_rectBlockAssemble 𝔪_𝒪 hk G₁ G₂
  let ψ₁ := idealMatConj 𝔪_𝒪 (G₁⁻¹).1 (G₂⁻¹).1 ∘ rectBlockAssemble (A := ↥𝔪_𝒪) hk
  let ψ : (((Matrix (Fin (n - k)) (Fin (n - k)) ↥𝔪_𝒪 × Matrix (Fin (n - k)) (Fin k) ↥𝔪_𝒪) ×
      Matrix (Fin k) (Fin (n - k)) ↥𝔪_𝒪) × (Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin n → 𝒪))) →
      Matrix (Fin n) (Fin n) ↥𝔪_𝒪 × (Fin n → 𝒪) :=
    fun q ↦ (ψ₁ (q.1, q.2.1), q.2.2 - ζ)
  have hsub_meas : Measurable (· - ζ : (Fin n → 𝒪) → (Fin n → 𝒪)) :=
    (continuous_id.sub continuous_const).measurable
  have hψ_meas : Measurable ψ :=
    (hψ₁_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hsub_meas.comp (measurable_snd.comp measurable_snd))
  have hψ_map : (μP.prod μK).map ψ = μD := by
    symm; refine Measure.prod_eq fun S T hS hT ↦ ?_
    rw [Measure.map_apply hψ_meas (hS.prod hT),
      Measure.prod_apply ((hS.prod hT).preimage hψ_meas)]
    have hsec : ∀ p, μK (Prod.mk p ⁻¹' (ψ ⁻¹' (S ×ˢ T))) =
        rectMatrixMeasure (idealHaar 𝔪_𝒪) k k (Prod.mk p ⁻¹' (ψ₁ ⁻¹' S)) *
          vecMeasure (ringHaar 𝒪) n T := fun p ↦ by
      rw [show Prod.mk p ⁻¹' (ψ ⁻¹' (S ×ˢ T)) =
          (Prod.mk p ⁻¹' (ψ₁ ⁻¹' S)) ×ˢ ((· - ζ) ⁻¹' T) by ext ⟨_, _⟩; simp [ψ],
        Measure.prod_prod, ← Measure.map_apply hsub_meas hT,
        map_sub_const_vecMeasure (ringHaar 𝒪) ζ]
    simp_rw [hsec]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left (hS.preimage hψ₁_meas)),
      ← Measure.prod_apply (hS.preimage hψ₁_meas), ← Measure.map_apply hψ₁_meas hS, hψ₁_map]
  have hTM : MeasurableSet { d : Matrix (Fin n) (Fin n) ↥𝔪_𝒪 × (Fin n → 𝒪) |
      perturb ((M, ζ), d) ∈ { p | E p.1 p.2 } } := hSn.preimage (measurable_const.add hf_meas)
  refine measure_fiber_eq_of_block_map μP μK μD hψ_meas hψ_map hTM fun ⟨⟨D₁₁, D₁₂⟩, D₂₁⟩ ↦ ?_
  obtain ⟨U_p, _, _, S_p, _, _, hpert_block⟩ :=
    schur_perturb_blocks hk G₁ G₂ Q hK₀_mem hGMG D₁₁ D₁₂ D₂₁
  let g_p : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin n → 𝒪) →
      Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin k → 𝒪) :=
    Prod.map (· + S_p) (fun (ξ : Fin n → 𝒪) (j : Fin k) ↦ (U_p.1 *ᵥ ξ) (e.symm (Sum.inr j)))
  have hg1_meas : Measurable (· + S_p : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 →
      Matrix (Fin k) (Fin k) ↥𝔪_𝒪) := measurable_add_const S_p
  have hg2_meas : Measurable (fun (ξ : Fin n → 𝒪) (j : Fin k) ↦
      (U_p.1 *ᵥ ξ) (e.symm (Sum.inr j))) :=
    ((continuous_pi fun j ↦ continuous_apply (e.symm (Sum.inr j))).comp
      (continuous_mulVec_const U_p.1)).measurable
  have hgp_map : μK.map g_p =
      (rectMatrixMeasure (idealHaar 𝔪_𝒪) k k).prod (vecMeasure (ringHaar 𝒪) k) :=
    (MeasurePreserving.prod ⟨hg1_meas, map_add_const_rectMatrixMeasure (idealHaar 𝔪_𝒪) S_p⟩
      ⟨hg2_meas, map_mulVec_projRight_vecMeasure U_p e⟩).map_eq
  have hset : { r : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin n → 𝒪) | ψ (((D₁₁, D₁₂), D₂₁), r) ∈
      { d | perturb ((M, ζ), d) ∈ { p | E p.1 p.2 } } } =
      g_p ⁻¹' { q : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin k → 𝒪) |
        E (q.1.map Subtype.val) q.2 } := by
    ext ⟨D₂₂, ξ⟩
    have hdiag := hpert_block D₂₂ (ψ₁ (((D₁₁, D₁₂), D₂₁), D₂₂))
      (rectBlock_conj_cancel 𝔪_𝒪 hk G₁ G₂ D₁₁ D₁₂ D₂₁ D₂₂)
    change E (M + (ψ₁ (((D₁₁, D₁₂), D₂₁), D₂₂)).map Subtype.val) (ζ + (ξ - ζ)) ↔
      E ((D₂₂ + S_p).map Subtype.val) (fun j ↦ (U_p.1 *ᵥ ξ) (e.symm (Sum.inr j)))
    exact (Iff.of_eq (congr_arg (E _) (add_sub_cancel ζ ξ))).trans
      (hE_inv _ _ _ _ ⟨matrixVecCokerEquivOfBlockDiag hdiag ξ⟩)
  exact (congr_arg μK hset).trans
    ((Measure.map_apply (hg1_meas.prodMap hg2_meas) hSk).symm.trans
      (congr_arg (· { q : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin k → 𝒪) |
        E (q.1.map Subtype.val) q.2 }) hgp_map))

/-- Conditional probability form of the joint `(M, ζ)` unsymmetric vector-cokernel reduction. -/
theorem cond_rectMatrixVecMeasure_coker_eq_idealHaar (hopen : IsOpen ((𝔪_𝒪 : Ideal 𝒪) : Set 𝒪))
    {n k : ℕ} (hk : k ≤ n) {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) 𝒪 → (Fin m → 𝒪) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (z₁ : Fin m₁ → 𝒪)
      (B : Matrix (Fin m₂) (Fin m₂) 𝒪) (z₂ : Fin m₂ → 𝒪),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[𝒪] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { p : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) | E p.1 p.2 })
    (hSk : MeasurableSet { q : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin k → 𝒪) |
      E (q.1.map Subtype.val) q.2 }) :
    ((rectMatrixMeasure (ringHaar 𝒪) n n).prod (vecMeasure (ringHaar 𝒪) n))[
        { p : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) | E p.1 p.2 } |
        { p : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1).rank = n - k }] =
      ((rectMatrixMeasure (idealHaar 𝔪_𝒪) k k).prod (vecMeasure (ringHaar 𝒪) k))
        { q : Matrix (Fin k) (Fin k) ↥𝔪_𝒪 × (Fin k → 𝒪) | E (q.1.map Subtype.val) q.2 } := by
  have hR_meas : MeasurableSet
      { p : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1).rank = n - k } :=
    (isOpen_square_residue_pred hopen (fun A ↦ A.rank = n - k)).measurableSet.preimage
      measurable_fst
  have hR_prod : ((rectMatrixMeasure (ringHaar 𝒪) n n).prod (vecMeasure (ringHaar 𝒪) n))
      { p : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1).rank = n - k } =
      rectMatrixMeasure (ringHaar 𝒪) n n
        { M : Matrix (Fin n) (Fin n) 𝒪 | ((π_𝒪).mapMatrix M).rank = n - k } := by
    rw [show { p : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1).rank = n - k } =
        { M : Matrix (Fin n) (Fin n) 𝒪 | ((π_𝒪).mapMatrix M).rank = n - k } ×ˢ Set.univ by
          ext ⟨_, _⟩; simp, Measure.prod_prod, measure_univ, mul_one]
  rw [ProbabilityTheory.cond_apply hR_meas, hR_prod,
    rectMatrixVecMeasure_residue_rank_inter_coker_eq hopen hk hE_inv hSn hSk, ← mul_assoc,
    ENNReal.inv_mul_cancel (rectMatrixMeasure_residue_rank_ne_zero hopen hk) (measure_ne_top _ _),
    one_mul]

end GeneralLocalRing

/-! ### Specialization to `LocalPieceRingBorel` (`R_{p, β}`, `cor: ReductionBoundedWithoutSym`) -/

section LocalPieceReduction

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

local notation "R_pβ" => LocalPieceRingBorel p β hβ hirr
local notation "𝔪_pβ" => IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr)
local notation "π_pβ" => IsLocalRing.residue (LocalPieceRingBorel p β hβ hirr)
local notation "μ_pβ" => localPieceHaar p β hβ hirr

/-- Square `k × k` matrix in `Matrix (Fin k) (Fin k) ↥(maximalIdeal R_{p, β})` via `p H₁ + β H₂`. -/
noncomputable def localPieceRectIdealCombine {k : ℕ} (H₁ H₂ : Matrix (Fin k) (Fin k) R_pβ) :
    Matrix (Fin k) (Fin k) ↥𝔪_pβ :=
  Matrix.of fun i j ↦
    ⟨p • H₁ i j + algebraMap (Polynomial ℤ) R_pβ β * H₂ i j,
      mem_maximalIdeal_localPieceRingBorel_of_linearComb p β hβ hirr (H₁ i j) (H₂ i j)⟩

@[simp] theorem map_val_localPieceRectIdealCombine {k : ℕ} (H₁ H₂ : Matrix (Fin k) (Fin k) R_pβ) :
    (localPieceRectIdealCombine p β hβ hirr H₁ H₂).map Subtype.val =
      p • H₁ + algebraMap (Polynomial ℤ) R_pβ β • H₂ :=
  Matrix.ext fun i j ↦ by
    change p • H₁ i j + algebraMap (Polynomial ℤ) R_pβ β * H₂ i j =
      (p • H₁ + algebraMap (Polynomial ℤ) R_pβ β • H₂) i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private theorem continuous_localPieceRectIdealCombine (k : ℕ) :
    Continuous (fun H : Matrix (Fin k) (Fin k) R_pβ × Matrix (Fin k) (Fin k) R_pβ ↦
      localPieceRectIdealCombine p β hβ hirr H.1 H.2) := by
  refine continuous_matrix fun i j ↦ Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun H : Matrix (Fin k) (Fin k) R_pβ × Matrix (Fin k) (Fin k) R_pβ ↦
      (p : R_pβ) * H.1 i j) := continuous_const.mul (continuous_fst.matrix_elem i j)
  have h2 : Continuous (fun H : Matrix (Fin k) (Fin k) R_pβ × Matrix (Fin k) (Fin k) R_pβ ↦
      algebraMap (Polynomial ℤ) R_pβ β * H.2 i j) :=
    continuous_const.mul (continuous_snd.matrix_elem i j)
  convert Continuous.add h1 h2 using 1; ext H; simp [nsmul_eq_mul]

/-- Generator law for `Haar(𝔪^{k × k})` over `R_{p, β}` (`cor: ReductionBoundedWithoutSym`). -/
theorem map_prod_rectMatrixMeasure_localPieceRectIdealCombine (k : ℕ) :
    ((rectMatrixMeasure μ_pβ k k).prod (rectMatrixMeasure μ_pβ k k)).map
      (fun H ↦ localPieceRectIdealCombine p β hβ hirr H.1 H.2) =
      rectMatrixMeasure (idealHaar 𝔪_pβ) k k := by
  let μ := rectMatrixMeasure μ_pβ k k
  let _ := isAddLeftInvariant_prod μ μ
  let φ : (Matrix (Fin k) (Fin k) R_pβ × Matrix (Fin k) (Fin k) R_pβ) →+
      Matrix (Fin k) (Fin k) ↥𝔪_pβ :=
    { toFun := fun H ↦ localPieceRectIdealCombine p β hβ hirr H.1 H.2
      map_zero' := Matrix.ext fun i j ↦ Subtype.ext <| by simp [localPieceRectIdealCombine]
      map_add' := fun x y ↦ Matrix.ext fun i j ↦ Subtype.ext <| by
        simp only [localPieceRectIdealCombine, Matrix.add_apply, Prod.fst_add, Prod.snd_add,
          Matrix.of_apply, AddMemClass.mk_add_mk, nsmul_eq_mul]
        ring }
  refine map_addMonoidHom_eq_of_surjective (μ.prod μ) _ φ
    (continuous_localPieceRectIdealCombine p β hβ hirr k) fun K ↦ ?_
  have hmem : ∀ i j : Fin k, ∃ c : R_pβ × R_pβ,
      p • c.1 + algebraMap (Polynomial ℤ) R_pβ β * c.2 = (K i j).1 := fun i j ↦ by
    have hx : (K i j).1 ∈ Ideal.span {(p : R_pβ), algebraMap (Polynomial ℤ) R_pβ β} :=
      maximalIdeal_localPieceRingBorel p β hβ hirr ▸ (K i j).2
    obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.mp hx
    refine ⟨(c₁, c₂), ?_⟩
    change p • c₁ + algebraMap (Polynomial ℤ) R_pβ β * c₂ = (K i j).1
    rw [nsmul_eq_mul, ← hc]; ring
  let H₁ : Matrix (Fin k) (Fin k) R_pβ := fun i j ↦ (Classical.choose (hmem i j)).1
  let H₂ : Matrix (Fin k) (Fin k) R_pβ := fun i j ↦ (Classical.choose (hmem i j)).2
  refine ⟨(H₁, H₂), Matrix.ext fun i j ↦ Subtype.ext ?_⟩
  exact Classical.choose_spec (hmem i j)

private theorem measurable_rectMatrix_val (k : ℕ) :
    Measurable (fun K : Matrix (Fin k) (Fin k) ↥𝔪_pβ ↦ K.map (Subtype.val : ↥𝔪_pβ → R_pβ)) :=
  (continuous_id.matrix_map continuous_subtype_val).measurable

private theorem measurable_localPieceRectLinearComb (k : ℕ) :
    Measurable (fun H : Matrix (Fin k) (Fin k) R_pβ × Matrix (Fin k) (Fin k) R_pβ ↦
      p • H.1 + algebraMap (Polynomial ℤ) R_pβ β • H.2) := by
  convert ((continuous_id.matrix_map (continuous_subtype_val : Continuous (Subtype.val : ↥𝔪_pβ →
    R_pβ))).comp (continuous_localPieceRectIdealCombine p β hβ hirr k)).measurable using 1
  exact funext fun H ↦ (map_val_localPieceRectIdealCombine p β hβ hirr H.1 H.2).symm

/-- Ambient-ring form of the unsymmetric generator law over `R_{p, β}`
(`cor: ReductionBoundedWithoutSym`). -/
theorem map_prod_rectMatrixMeasure_localPieceLinearComb (k : ℕ) :
    ((rectMatrixMeasure μ_pβ k k).prod (rectMatrixMeasure μ_pβ k k)).map
      (fun H ↦ p • H.1 + algebraMap (Polynomial ℤ) R_pβ β • H.2) =
      (rectMatrixMeasure (idealHaar 𝔪_pβ) k k).map (fun K ↦ K.map Subtype.val) := by
  rw [← map_prod_rectMatrixMeasure_localPieceRectIdealCombine p β hβ hirr k,
    Measure.map_map (measurable_rectMatrix_val p β hβ hirr k)
      (continuous_localPieceRectIdealCombine p β hβ hirr k).measurable]
  exact congr_arg (Measure.map · _)
    (funext fun H ↦ (map_val_localPieceRectIdealCombine p β hβ hirr H.1 H.2).symm)

/-- Unconditional product form of the unsymmetric `R_{p, β}` cokernel reduction (`k ≤ n`). -/
theorem rectMatrixMeasure_localPieceHaar_residue_rank_inter_coker_eq {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (B : Matrix (Fin m₂) (Fin m₂) R_pβ),
      Nonempty (matrixCoker A ≃ₗ[R_pβ] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : Matrix (Fin n) (Fin n) R_pβ | E M }) :
    rectMatrixMeasure μ_pβ n n
        ({ M : Matrix (Fin n) (Fin n) R_pβ | ((π_pβ).mapMatrix M).rank = n - k } ∩ { M | E M }) =
      rectMatrixMeasure μ_pβ n n
          { M : Matrix (Fin n) (Fin n) R_pβ | ((π_pβ).mapMatrix M).rank = n - k } *
        rectMatrixMeasure (idealHaar 𝔪_pβ) k k
          { K : Matrix (Fin k) (Fin k) ↥𝔪_pβ | E (K.map Subtype.val) } :=
  rectMatrixMeasure_residue_rank_inter_coker_eq
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk hE_inv hSn

/-- Unsymmetric `R_{p, β}` cokernel reduction conditioned on residue rank `n - k` (`k ≤ n`). -/
theorem cond_rectMatrixMeasure_localPieceHaar_coker_eq {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (B : Matrix (Fin m₂) (Fin m₂) R_pβ),
      Nonempty (matrixCoker A ≃ₗ[R_pβ] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : Matrix (Fin n) (Fin n) R_pβ | E M }) :
    (rectMatrixMeasure μ_pβ n n)[{ M : Matrix (Fin n) (Fin n) R_pβ | E M } |
        { M : Matrix (Fin n) (Fin n) R_pβ | ((π_pβ).mapMatrix M).rank = n - k }] =
      rectMatrixMeasure (idealHaar 𝔪_pβ) k k
        { K : Matrix (Fin k) (Fin k) ↥𝔪_pβ | E (K.map Subtype.val) } :=
  cond_rectMatrixMeasure_coker_eq_idealHaar
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk hE_inv hSn

/-- Explicit `(p, β)`-generator form of the unsymmetric `R_{p, β}` cokernel reduction (`k ≤ n`). -/
theorem cond_rectMatrixMeasure_localPieceHaar_coker_eq_sum {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (B : Matrix (Fin m₂) (Fin m₂) R_pβ),
      Nonempty (matrixCoker A ≃ₗ[R_pβ] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : Matrix (Fin n) (Fin n) R_pβ | E M })
    (hSk : MeasurableSet { M : Matrix (Fin k) (Fin k) R_pβ | E M }) :
    (rectMatrixMeasure μ_pβ n n)[{ M : Matrix (Fin n) (Fin n) R_pβ | E M } |
        { M : Matrix (Fin n) (Fin n) R_pβ | ((π_pβ).mapMatrix M).rank = n - k }] =
      ((rectMatrixMeasure μ_pβ k k).prod (rectMatrixMeasure μ_pβ k k))
        { H | E (p • H.1 + algebraMap (Polynomial ℤ) R_pβ β • H.2) } :=
  (cond_rectMatrixMeasure_localPieceHaar_coker_eq p β hβ hirr hk hE_inv hSn).trans <|
    (((Measure.map_apply (measurable_rectMatrix_val p β hβ hirr k) hSk).symm.trans
      (congr_arg (· { M : Matrix (Fin k) (Fin k) R_pβ | E M })
        (map_prod_rectMatrixMeasure_localPieceLinearComb p β hβ hirr k).symm)).trans
      (Measure.map_apply (measurable_localPieceRectLinearComb p β hβ hirr k) hSk))

/-- Unconditional product form of the `(M, ζ)` unsymmetric vector-cokernel reduction (`k ≤ n`). -/
theorem rectMatrixVecMeasure_localPieceHaar_residue_rank_inter_coker_eq {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → (Fin m → R_pβ) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (z₁ : Fin m₁ → R_pβ)
      (B : Matrix (Fin m₂) (Fin m₂) R_pβ) (z₂ : Fin m₂ → R_pβ),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[R_pβ] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { q : Matrix (Fin n) (Fin n) R_pβ × (Fin n → R_pβ) | E q.1 q.2 })
    (hSk : MeasurableSet
      { q : Matrix (Fin k) (Fin k) ↥𝔪_pβ × (Fin k → R_pβ) | E (q.1.map Subtype.val) q.2 }) :
    ((rectMatrixMeasure μ_pβ n n).prod (vecMeasure μ_pβ n))
        ({ q : Matrix (Fin n) (Fin n) R_pβ × (Fin n → R_pβ) |
            ((π_pβ).mapMatrix q.1).rank = n - k } ∩
          { q | E q.1 q.2 }) =
      rectMatrixMeasure μ_pβ n n
          { M : Matrix (Fin n) (Fin n) R_pβ | ((π_pβ).mapMatrix M).rank = n - k } *
        ((rectMatrixMeasure (idealHaar 𝔪_pβ) k k).prod (vecMeasure μ_pβ k))
          { q : Matrix (Fin k) (Fin k) ↥𝔪_pβ × (Fin k → R_pβ) | E (q.1.map Subtype.val) q.2 } :=
  rectMatrixVecMeasure_residue_rank_inter_coker_eq
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk hE_inv hSn hSk

/-- Conditional form of the joint `(M, ζ)` unsymmetric vector-cokernel reduction over `R_{p, β}`. -/
theorem cond_rectMatrixVecMeasure_localPieceHaar_coker_eq {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → (Fin m → R_pβ) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (z₁ : Fin m₁ → R_pβ)
      (B : Matrix (Fin m₂) (Fin m₂) R_pβ) (z₂ : Fin m₂ → R_pβ),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[R_pβ] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { q : Matrix (Fin n) (Fin n) R_pβ × (Fin n → R_pβ) | E q.1 q.2 })
    (hSk : MeasurableSet
      { q : Matrix (Fin k) (Fin k) ↥𝔪_pβ × (Fin k → R_pβ) | E (q.1.map Subtype.val) q.2 }) :
    ((rectMatrixMeasure μ_pβ n n).prod (vecMeasure μ_pβ n))[
        { q : Matrix (Fin n) (Fin n) R_pβ × (Fin n → R_pβ) | E q.1 q.2 } |
        { q : Matrix (Fin n) (Fin n) R_pβ × (Fin n → R_pβ) |
          ((π_pβ).mapMatrix q.1).rank = n - k }] =
      ((rectMatrixMeasure (idealHaar 𝔪_pβ) k k).prod (vecMeasure μ_pβ k))
        { q : Matrix (Fin k) (Fin k) ↥𝔪_pβ × (Fin k → R_pβ) | E (q.1.map Subtype.val) q.2 } :=
  cond_rectMatrixVecMeasure_coker_eq_idealHaar
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk hE_inv hSn hSk

/-- Explicit `(p, β)`-generator form of the `(M, ζ)` unsymmetric vector-cokernel reduction. -/
theorem cond_rectMatrixVecMeasure_localPieceHaar_coker_eq_sum {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → (Fin m → R_pβ) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (z₁ : Fin m₁ → R_pβ)
      (B : Matrix (Fin m₂) (Fin m₂) R_pβ) (z₂ : Fin m₂ → R_pβ),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[R_pβ] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { q : Matrix (Fin n) (Fin n) R_pβ × (Fin n → R_pβ) | E q.1 q.2 })
    (hSk : MeasurableSet { q : Matrix (Fin k) (Fin k) R_pβ × (Fin k → R_pβ) | E q.1 q.2 }) :
    ((rectMatrixMeasure μ_pβ n n).prod (vecMeasure μ_pβ n))[
        { q : Matrix (Fin n) (Fin n) R_pβ × (Fin n → R_pβ) | E q.1 q.2 } |
        { q : Matrix (Fin n) (Fin n) R_pβ × (Fin n → R_pβ) |
          ((π_pβ).mapMatrix q.1).rank = n - k }] =
      (((rectMatrixMeasure μ_pβ k k).prod (rectMatrixMeasure μ_pβ k k)).prod (vecMeasure μ_pβ k))
        { q | E (p • q.1.1 + algebraMap (Polynomial ℤ) R_pβ β • q.1.2) q.2 } := by
  have hval := measurable_rectMatrix_val p β hβ hirr k
  have hcomb := measurable_localPieceRectLinearComb p β hβ hirr k
  have hprod_map := ((MeasurePreserving.prod
      ⟨hcomb, map_prod_rectMatrixMeasure_localPieceLinearComb p β hβ hirr k⟩
      (MeasurePreserving.id (vecMeasure μ_pβ k))).map_eq).trans
    (MeasurePreserving.prod
      (μb := (rectMatrixMeasure (idealHaar 𝔪_pβ) k k).map (fun K ↦ K.map Subtype.val))
      ⟨hval, rfl⟩ (MeasurePreserving.id (vecMeasure μ_pβ k))).map_eq.symm
  exact (cond_rectMatrixVecMeasure_localPieceHaar_coker_eq p β hβ hirr hk hE_inv hSn
    (hSk.preimage (hval.prodMap measurable_id))).trans <|
    (((Measure.map_apply (hval.prodMap measurable_id) hSk).symm.trans
      (congr_arg (· { q : Matrix (Fin k) (Fin k) R_pβ × (Fin k → R_pβ) | E q.1 q.2 })
        hprod_map.symm)).trans
      (Measure.map_apply (hcomb.prodMap measurable_id) hSk))

end LocalPieceReduction

end Papers.arxiv_2603_26932

end
