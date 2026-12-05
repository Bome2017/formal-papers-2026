module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Hung Le, "Breaking ACDGV MinRank
   Gabidulin encryption schemes over matrix codes", arXiv:2608.03328 (v2),
   https://arxiv.org/abs/2608.03328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03328.HybridModeling

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Recovering the Equivalent Secret Keys by Code Extension

Formalizes Section 4 (`article_asiacrypt.tex:955-1145`) of *Breaking ACDGV MinRank Gabidulin
encryption schemes over matrix codes* (`arXiv:2608.03328v2`):

* Section 4.1 (`article_asiacrypt.tex:971-1031`): `rowCompCode`, `punctureMap`, `punctureEquiv`,
  `prop_canonical_lift_puncture`, `reconstructedCode` (`ℰ`), `reconstructedGenMatrix` (`B`),
  `B V₀ = M_k(g')`, `dim_E ℰ = k`, and `alg:basis_recover_moore` (`reconstructPuncturedGabidulin`).
* Section 4.2 (`article_asiacrypt.tex:1032-1145`): `exists_unique_lift_generator_matrix`,
  `frobPowVec_dotProduct_algebraMap`, `extensionKernel` (`ℒ`), `evalAlpha`,
  `code_extension_theorem`, and `egmc_true_extension_vectors` / `exists_codeExtension_witness`.

## Source correspondence

* `article_asiacrypt.tex:971-1031`: Section 4.1 (`sec:reconstruct_gabidulin`,
  `alg:basis_recover_moore`).
* `article_asiacrypt.tex:1032-1145`: Section 4.2 (`sec:extension`, `eq:puncture_isomorphism`,
  `eq:lifted_moore_rows`, `eq:extended_V_and_g`, `alg:extend_support`).
-/

public section

namespace Papers.arxiv_2608_03328

open scoped Matrix Finset

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha _ => simp [Finset.sum_insert ha]

private lemma blockEmbed_sum_fintype {F : Type*} [CommRing F] {m ℓ₁ n ℓ₂ K : ℕ} (c : Fin K → F)
    (A : Fin K → Matrix (Fin m) (Fin n) F) (R : Fin K → Matrix (Fin m) (Fin ℓ₂) F)
    (R' : Fin K → Matrix (Fin ℓ₁) (Fin n) F) (R'' : Fin K → Matrix (Fin ℓ₁) (Fin ℓ₂) F) :
    blockEmbed (∑ i, c i • A i) (∑ i, c i • R i) (∑ i, c i • R' i) (∑ i, c i • R'' i) =
      ∑ i, c i • blockEmbed (A i) (R i) (R' i) (R'' i) := by
  ext r s; rw [Matrix.sum_apply]
  refine Fin.addCases (fun _ ↦ Fin.addCases (fun _ ↦ by simp [Matrix.sum_apply, smul_eq_mul])
      (fun _ ↦ by simp [Matrix.sum_apply, smul_eq_mul]) s)
    (fun _ ↦ Fin.addCases (fun _ ↦ by simp [Matrix.sum_apply, smul_eq_mul])
      (fun _ ↦ by simp [Matrix.sum_apply, smul_eq_mul]) s) r

section PuncturedReconstruction

section PunctureIsomorphism

variable {F : Type*} [Field F]

/-- Row-compressed matrix code `𝒟 = U₀ 𝒞 = compressedCode C U₀ 1` (`article_asiacrypt.tex`, §4.1).
-/
noncomputable def rowCompCode {m₀ m₁ n₀ : ℕ}
    (C : Submodule F (Matrix (Fin m₀) (Fin n₀) F)) (U₀ : Matrix (Fin m₁) (Fin m₀) F) :
    Submodule F (Matrix (Fin m₁) (Fin n₀) F) :=
  compressedCode C U₀ (1 : Matrix (Fin n₀) (Fin n₀) F)

theorem rowCompCode_def {m₀ m₁ n₀ : ℕ}
    (C : Submodule F (Matrix (Fin m₀) (Fin n₀) F)) (U₀ : Matrix (Fin m₁) (Fin m₀) F) :
    rowCompCode C U₀ = compressedCode C U₀ (1 : Matrix (Fin n₀) (Fin n₀) F) := by rfl

@[simp]
theorem mem_rowCompCode_iff {m₀ m₁ n₀ : ℕ} {C : Submodule F (Matrix (Fin m₀) (Fin n₀) F)}
    {U₀ : Matrix (Fin m₁) (Fin m₀) F} {Y : Matrix (Fin m₁) (Fin n₀) F} :
    Y ∈ rowCompCode C U₀ ↔ ∃ X ∈ C, U₀ * X = Y := by simp [rowCompCode_def, Matrix.mul_one]

theorem finrank_rowCompCode_le {m₀ m₁ n₀ : ℕ}
    (C : Submodule F (Matrix (Fin m₀) (Fin n₀) F)) (U₀ : Matrix (Fin m₁) (Fin m₀) F) :
    Module.finrank F (rowCompCode C U₀) ≤ Module.finrank F C := by
  rw [rowCompCode_def, compressedCode_def]
  exact Submodule.finrank_map_le (compressMap U₀ (1 : Matrix (Fin n₀) (Fin n₀) F)) C

/-- `F`-linear puncture map `π_{V₀} : 𝒟 →ₗ[F] ℬ₀` sending `X ↦ X * V₀` (`article_asiacrypt.tex`,
§4.1). -/
noncomputable def punctureMap {m₀ m₁ n₀ n₁ : ℕ}
    (C : Submodule F (Matrix (Fin m₀) (Fin n₀) F))
    (U₀ : Matrix (Fin m₁) (Fin m₀) F) (V₀ : Matrix (Fin n₀) (Fin n₁) F) :
    rowCompCode C U₀ →ₗ[F] compressedCode C U₀ V₀ where
  toFun X := ⟨X.1 * V₀, by
    rcases mem_rowCompCode_iff.mp X.2 with ⟨M, hM, hXM⟩
    exact mem_compressedCode_iff.mpr ⟨M, hM, hXM ▸ rfl⟩⟩
  map_add' _ _ := by ext i j; simp [Matrix.add_mul]
  map_smul' _ _ := by ext i j; simp [Matrix.smul_mul]

@[simp]
theorem punctureMap_apply {m₀ m₁ n₀ n₁ : ℕ} (C : Submodule F (Matrix (Fin m₀) (Fin n₀) F))
    (U₀ : Matrix (Fin m₁) (Fin m₀) F) (V₀ : Matrix (Fin n₀) (Fin n₁) F) (X : rowCompCode C U₀) :
    ((punctureMap C U₀ V₀ X : compressedCode C U₀ V₀) : Matrix (Fin m₁) (Fin n₁) F) =
      X.1 * V₀ := by rfl

theorem surjective_punctureMap {m₀ m₁ n₀ n₁ : ℕ} (C : Submodule F (Matrix (Fin m₀) (Fin n₀) F))
    (U₀ : Matrix (Fin m₁) (Fin m₀) F) (V₀ : Matrix (Fin n₀) (Fin n₁) F) :
    Function.Surjective (punctureMap C U₀ V₀) := by
  rintro ⟨Y, hY⟩; rcases mem_compressedCode_iff.mp hY with ⟨M, hM, rfl⟩
  exact ⟨⟨U₀ * M, mem_rowCompCode_iff.mpr ⟨M, hM, rfl⟩⟩, Subtype.ext (punctureMap_apply ..)⟩

section PunctureEquivSetup

variable {m₀ m N n₁ k : ℕ} (C : Submodule F (Matrix (Fin m₀) (Fin N) F))
  (U₀ : Matrix (Fin m) (Fin m₀) F) (V₀ : Matrix (Fin N) (Fin n₁) F)
  (hB₀ : Module.finrank F (compressedCode C U₀ V₀) = m * k)
  (hD : Module.finrank F (rowCompCode C U₀) ≤ m * k)

include hB₀ hD

/-- Bijectivity of `punctureMap C U₀ V₀` when `dim_F ℬ₀ = m * k` and `dim_F 𝒟 ≤ m * k`
(`article_asiacrypt.tex`, §4.1). -/
theorem bijective_punctureMap : Function.Bijective (punctureMap C U₀ V₀) := by
  have hsurj := surjective_punctureMap C U₀ V₀
  have hrn := LinearMap.finrank_range_add_finrank_ker (punctureMap C U₀ V₀)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hB₀] at hrn
  exact ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)), hsurj⟩

/-- `F`-linear isomorphism `𝒟 ≃ₗ[F] ℬ₀` induced by `punctureMap C U₀ V₀` (`article_asiacrypt.tex`,
§4.1). -/
noncomputable def punctureEquiv : rowCompCode C U₀ ≃ₗ[F] compressedCode C U₀ V₀ :=
  LinearEquiv.ofBijective (punctureMap C U₀ V₀) (bijective_punctureMap C U₀ V₀ hB₀ hD)

@[simp]
theorem punctureEquiv_apply (X : rowCompCode C U₀) :
    ((punctureEquiv C U₀ V₀ hB₀ hD X : compressedCode C U₀ V₀) : Matrix (Fin m) (Fin n₁) F) =
      X.1 * V₀ := by rfl

theorem punctureEquiv_symm_mul (Y : compressedCode C U₀ V₀) :
    ((punctureEquiv C U₀ V₀ hB₀ hD).symm Y : Matrix (Fin m) (Fin N) F) * V₀ = Y.1 := by
  simpa only [punctureEquiv_apply] using
    congrArg Subtype.val ((punctureEquiv C U₀ V₀ hB₀ hD).apply_symm_apply Y)

theorem finrank_rowCompCode_eq : Module.finrank F (rowCompCode C U₀) = m * k := by
  rw [(punctureEquiv C U₀ V₀ hB₀ hD).finrank_eq, hB₀]

end PunctureEquivSetup

end PunctureIsomorphism

section BasisMatrixExpansion

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (E) in
/-- `E`-linear column puncturing `x ↦ (⟨x, V.col j⟩)_j` for `V ∈ F^{N × r}`
(`article_asiacrypt.tex`, §4.2). -/
noncomputable def punctureVecMap {N r : ℕ} (V : Matrix (Fin N) (Fin r) F) :
    (Fin N → E) →ₗ[E] (Fin r → E) where
  toFun x j := x ⬝ᵥ (algebraMap F E ∘ V.col j)
  map_add' x y := by ext j; exact add_dotProduct x y _
  map_smul' c x := by ext j; exact smul_dotProduct c x _

@[simp]
theorem punctureVecMap_apply {N r : ℕ} (V : Matrix (Fin N) (Fin r) F) (x : Fin N → E) (j : Fin r) :
    punctureVecMap E V x j = x ⬝ᵥ (algebraMap F E ∘ V.col j) := by rfl

theorem punctureVecMap_eq_vecMul {N r : ℕ} (V : Matrix (Fin N) (Fin r) F) (x : Fin N → E) :
    punctureVecMap E V x = x ᵥ* V.map (algebraMap F E) := by
  ext j; rw [punctureVecMap_apply, Matrix.vecMul, dotProduct, dotProduct]; rfl

theorem compressedEvalTuple_eq_punctureVecMap {n r : ℕ} (x : Fin n → E)
    (V : Matrix (Fin n) (Fin r) F) : compressedEvalTuple x V = punctureVecMap E V x := by
  ext j; rw [compressedEvalTuple_def, punctureVecMap_apply, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Function.comp_apply, Matrix.col_apply, mul_comm]

theorem basisCoordMatrix_mul_eq_punctureVecMap {m N r : ℕ} (γ : Module.Basis (Fin m) F E)
    (x : Fin N → E) (V : Matrix (Fin N) (Fin r) F) :
    RankMetric.basisCoordMatrix γ x * V = RankMetric.basisCoordMatrix γ (punctureVecMap E V x) := by
  ext i j; rw [Matrix.mul_apply, RankMetric.basisCoordMatrix_apply, punctureVecMap_apply,
    dotProduct, map_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [RankMetric.basisCoordMatrix_apply, Function.comp_apply, Matrix.col_apply, mul_comm (x s),
    ← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem vecMul_colExpand_map {m N r : ℕ} (γ : Module.Basis (Fin m) F E)
    (M : Matrix (Fin m) (Fin N) F) (V : Matrix (Fin N) (Fin r) F) :
    colExpand γ M ᵥ* V.map (algebraMap F E) = colExpand γ (M * V) := by
  ext j; rw [Matrix.vecMul, dotProduct, colExpand_apply]
  simp_rw [Matrix.map_apply, colExpand_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_mul_assoc, mul_comm (γ t), ← Algebra.smul_def, smul_smul]

private lemma span_row_punctureVecMap {k N r : ℕ} (G : Matrix (Fin k) (Fin N) E)
    (V₀ : Matrix (Fin N) (Fin r) F) :
    (Submodule.span E (Set.range G.row)).map (punctureVecMap E V₀) =
      Submodule.span E (Set.range (G * V₀.map (algebraMap F E)).row) := by
  rw [Submodule.map_span]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun i ↦ ?_
  rw [show (G * V₀.map (algebraMap F E)).row i = punctureVecMap E V₀ (G.row i) from by
    rw [punctureVecMap_eq_vecMul]; ext j; rfl]

private lemma algebraMap_comp_add {N : ℕ} (u v : Fin N → F) :
    algebraMap F E ∘ (u + v) = algebraMap F E ∘ u + algebraMap F E ∘ v :=
  funext fun _ ↦ map_add _ _ _

private lemma algebraMap_comp_smul {N : ℕ} (c : F) (v : Fin N → F) :
    algebraMap F E ∘ (c • v) = algebraMap F E c • (algebraMap F E ∘ v) :=
  funext fun _ ↦ by simp [Algebra.smul_def]

end BasisMatrixExpansion

section CanonicalLiftAndReconstruction

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

private lemma frobPowVec_eq_gabidulinEvalMap_single {n k : ℕ} (g : Fin n → E) (i : Fin k) :
    frobPowVec F i.1 g = RankMetric.gabidulinEvalMap F g k (Pi.single i (1 : E)) := by
  ext j; rw [frobPowVec_apply, RankMetric.gabidulinEvalMap_apply, RankMetric.qPolyEval_apply,
    Finset.sum_eq_single i]
  · simp
  · intro t _ hti; simp [Pi.single_eq_of_ne hti]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma frobPowVec_mem_gabidulinCode {n k : ℕ} (g : Fin n → E) (i : Fin k) :
    frobPowVec F i.1 g ∈ RankMetric.gabidulinCode F g k := by
  rw [frobPowVec_eq_gabidulinEvalMap_single]; exact ⟨Pi.single i (1 : E), rfl⟩

private lemma gabidulinEvalMap_eq_sum_frobPowVec {n k : ℕ} (g : Fin n → E) (f : Fin k → E) :
    RankMetric.gabidulinEvalMap F g k f = ∑ i : Fin k, f i • frobPowVec F i.1 g := by
  have hf : f = ∑ i : Fin k, f i • Pi.single i (1 : E) := by
    ext t; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, ← frobPowVec_eq_gabidulinEvalMap_single]

private lemma span_row_mooreMatrix {k r : ℕ} (g' : Fin r → E) :
    Submodule.span E (Set.range (FiniteField.mooreMatrix F E k g').row) =
      RankMetric.gabidulinCode F g' k := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [show (FiniteField.mooreMatrix F E k g').row i = frobPowVec F i.1 g' from
      funext fun j ↦ by simp [frobPowVec_apply]]
    exact frobPowVec_mem_gabidulinCode g' i
  · rintro _ ⟨f, rfl⟩; rw [gabidulinEvalMap_eq_sum_frobPowVec]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, by ext j; simp [frobPowVec_apply]⟩)

section FixedLiftSetup

variable {m₀ m N k : ℕ} (C : Submodule F (Matrix (Fin m₀) (Fin N) F))
  (U₀ : Matrix (Fin m) (Fin m₀) F) (V₀ : Matrix (Fin N) (Fin (k + 1)) F)
  (γ : Module.Basis (Fin m) F E) {g' : Fin (k + 1) → E} (hg' : LinearIndependent F g')
  (hB₀ : compressedCode C U₀ V₀ = RankMetric.matrixGabidulinCode γ g' k)
  (hD : Module.finrank F (rowCompCode C U₀) ≤ m * k)

include C U₀ V₀ γ hg' hB₀ hD

/-- **Proposition `prop:canonical_lift_puncture`** (`article_asiacrypt.tex`, §4.1):
when `ℬ₀ = U₀ 𝒞 V₀ = Ψ_γ(𝒢_k(g'))` with `g'` `F`-linearly independent and `dim_F 𝒟 ≤ m * k`,
each `(g')^{[q^i]}` (`0 ≤ i < k`) lifts uniquely to `F_i ∈ 𝒟` with
`F_i V₀ = Ψ_γ((g')^{[q^i]})`. -/
theorem prop_canonical_lift_puncture (i : Fin k) :
    ∃! F_i : Matrix (Fin m) (Fin N) F,
      F_i ∈ rowCompCode C U₀ ∧ F_i * V₀ = RankMetric.basisCoordMatrix γ (frobPowVec F i.1 g') := by
  have hB₀_dim : Module.finrank F (compressedCode C U₀ V₀) = m * k := by
    rw [hB₀, RankMetric.finrank_matrixGabidulinCode γ hg' (by simp), Fintype.card_fin]
  have hmem : RankMetric.basisCoordMatrix γ (frobPowVec F i.1 g') ∈ compressedCode C U₀ V₀ :=
    hB₀ ▸ RankMetric.mem_matrixGabidulinCode_iff.mpr ⟨_, frobPowVec_mem_gabidulinCode g' i, rfl⟩
  let e := punctureEquiv C U₀ V₀ hB₀_dim hD
  refine ⟨(e.symm ⟨_, hmem⟩).1, ⟨(e.symm ⟨_, hmem⟩).2,
    punctureEquiv_symm_mul C U₀ V₀ hB₀_dim hD ⟨_, hmem⟩⟩, fun X ⟨hXD, hXV⟩ ↦ ?_⟩
  simpa [e] using congrArg (fun z ↦ (e.symm z).1) (Subtype.ext hXV : e ⟨X, hXD⟩ = ⟨_, hmem⟩)

/-- Canonical lift `F_i ∈ rowCompCode C U₀` (`article_asiacrypt.tex`, §4.1). -/
noncomputable def canonicalLiftMatrix (i : Fin k) : Matrix (Fin m) (Fin N) F :=
  (prop_canonical_lift_puncture C U₀ V₀ γ hg' hB₀ hD i).choose

theorem canonicalLiftMatrix_mem (i : Fin k) :
    canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i ∈ rowCompCode C U₀ :=
  (prop_canonical_lift_puncture C U₀ V₀ γ hg' hB₀ hD i).choose_spec.1.1

theorem canonicalLiftMatrix_mul (i : Fin k) :
    canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i * V₀ =
      RankMetric.basisCoordMatrix γ (frobPowVec F i.1 g') :=
  (prop_canonical_lift_puncture C U₀ V₀ γ hg' hB₀ hD i).choose_spec.1.2

theorem canonicalLiftMatrix_eq {i : Fin k} {X : Matrix (Fin m) (Fin N) F}
    (hXD : X ∈ rowCompCode C U₀)
    (hXV : X * V₀ = RankMetric.basisCoordMatrix γ (frobPowVec F i.1 g')) :
    X = canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i :=
  (prop_canonical_lift_puncture C U₀ V₀ γ hg' hB₀ hD i).choose_spec.2 X ⟨hXD, hXV⟩

/-- Lifted `E`-linear code `ℰ = Span_E {colExpand γ F_i | i < k}` (`article_asiacrypt.tex`, §4.1).
-/
noncomputable def reconstructedCode : Submodule E (Fin N → E) :=
  Submodule.span E
    (Set.range fun i : Fin k ↦ colExpand γ (canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i))

theorem reconstructedCode_def :
    reconstructedCode C U₀ V₀ γ hg' hB₀ hD = Submodule.span E (Set.range
      fun i : Fin k ↦ colExpand γ (canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i)) := by rfl

/-- Lifted generator matrix `B = [b_0; ...; b_{k-1}] ∈ E^{k × N}` (`article_asiacrypt.tex`, §4.1).
-/
noncomputable def reconstructedGenMatrix : Matrix (Fin k) (Fin N) E :=
  Matrix.of fun i : Fin k ↦ colExpand γ (canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i)

theorem reconstructedGenMatrix_def :
    reconstructedGenMatrix C U₀ V₀ γ hg' hB₀ hD = Matrix.of
      fun i : Fin k ↦ colExpand γ (canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i) := by rfl

@[simp]
theorem reconstructedGenMatrix_row (i : Fin k) :
    (reconstructedGenMatrix C U₀ V₀ γ hg' hB₀ hD).row i =
      colExpand γ (canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i) := by
  rw [reconstructedGenMatrix_def]; rfl

/-- **Proposition** (`article_asiacrypt.tex`, §4.1, part 1): `B * V₀ = M_k(g')`. -/
theorem reconstructedGenMatrix_mul_map :
    reconstructedGenMatrix C U₀ V₀ γ hg' hB₀ hD * V₀.map (algebraMap F E) =
      FiniteField.mooreMatrix F E k g' := by
  ext i j
  have hrow : (reconstructedGenMatrix C U₀ V₀ γ hg' hB₀ hD * V₀.map (algebraMap F E)) i =
      colExpand γ (canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i) ᵥ* V₀.map (algebraMap F E) := by
    rw [reconstructedGenMatrix_def]; rfl
  rw [congrFun hrow j, vecMul_colExpand_map, canonicalLiftMatrix_mul, colExpand_basisCoordMatrix,
    frobPowVec_apply, FiniteField.mooreMatrix_apply]

theorem linearIndependent_row_reconstructedGenMatrix :
    LinearIndependent E (reconstructedGenMatrix C U₀ V₀ γ hg' hB₀ hD).row := by
  have hM_li := FiniteField.linearIndependent_row_mooreMatrix (Nat.le_succ k) hg'
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc0 : c ᵥ* reconstructedGenMatrix C U₀ V₀ γ hg' hB₀ hD = 0 := by
    ext s; simpa only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.row_apply] using congrFun hc s
  have hmul : c ᵥ* FiniteField.mooreMatrix F E k g' = 0 := by
    rw [← reconstructedGenMatrix_mul_map C U₀ V₀ γ hg' hB₀ hD, ← Matrix.vecMul_vecMul, hc0,
      Matrix.zero_vecMul]
  refine Fintype.linearIndependent_iff.mp hM_li c (funext fun j ↦ ?_)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
    Matrix.vecMul, dotProduct] using congrFun hmul j

private lemma reconstructedCode_eq_span_row :
    reconstructedCode C U₀ V₀ γ hg' hB₀ hD =
      Submodule.span E (Set.range (reconstructedGenMatrix C U₀ V₀ γ hg' hB₀ hD).row) := by
  rw [reconstructedCode_def, show (fun i : Fin k ↦
      colExpand γ (canonicalLiftMatrix C U₀ V₀ γ hg' hB₀ hD i)) =
      (reconstructedGenMatrix C U₀ V₀ γ hg' hB₀ hD).row from
    funext fun i ↦ (reconstructedGenMatrix_row C U₀ V₀ γ hg' hB₀ hD i).symm]

/-- **Proposition** (`article_asiacrypt.tex`, §4.1, part 2): `dim_E ℰ = k`. -/
theorem finrank_reconstructedCode :
    Module.finrank E (reconstructedCode C U₀ V₀ γ hg' hB₀ hD) = k := by
  rw [reconstructedCode_eq_span_row,
    finrank_span_eq_card (linearIndependent_row_reconstructedGenMatrix C U₀ V₀ γ hg' hB₀ hD),
    Fintype.card_fin]

theorem reconstructedCode_map_punctureVecMap :
    (reconstructedCode C U₀ V₀ γ hg' hB₀ hD).map (punctureVecMap E V₀) =
      RankMetric.gabidulinCode F g' k := by
  rw [reconstructedCode_eq_span_row, span_row_punctureVecMap, reconstructedGenMatrix_mul_map,
    span_row_mooreMatrix]

end FixedLiftSetup

private lemma gabidulinEvalMap_compressedEvalTuple {n r k : ℕ} (f : Fin k → E) (g : Fin n → E)
    (R : Matrix (Fin n) (Fin r) F) :
    RankMetric.gabidulinEvalMap F (compressedEvalTuple g R) k f =
      compressedEvalTuple (RankMetric.gabidulinEvalMap F g k f) R := by
  ext j; rw [RankMetric.gabidulinEvalMap_apply, compressedEvalTuple_def, map_sum,
    compressedEvalTuple_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def, RankMetric.gabidulinEvalMap_apply]

/-- Absorbing left-right equivalence into a basis `γ` and evaluation vector `g'`
(`article_asiacrypt.tex`, §4.1). -/
theorem exists_gabidulin_of_isMatrixCodeEquiv {m n' k : ℕ}
    {B₀ : Submodule F (Matrix (Fin m) (Fin n') F)} (γ₀ : Module.Basis (Fin m) F E)
    {g₀ : Fin n' → E} (hg₀ : LinearIndependent F g₀)
    (heq : IsMatrixCodeEquiv B₀ (RankMetric.matrixGabidulinCode γ₀ g₀ k)) :
    ∃ (γ : Module.Basis (Fin m) F E) (g' : Fin n' → E),
      LinearIndependent F g' ∧ B₀ = RankMetric.matrixGabidulinCode γ g' k := by
  obtain ⟨L, R, hLR⟩ := (isMatrixCodeEquiv_def _ _).mp (isMatrixCodeEquiv_symm heq); subst hLR
  let φ : E ≃ₗ[F] E :=
    { toFun := fun x ↦ γ₀.equivFun.symm (L⁻¹.val *ᵥ γ₀.equivFun x)
      invFun := fun y ↦ γ₀.equivFun.symm (L.val *ᵥ γ₀.equivFun y)
      left_inv := fun x ↦ by
        dsimp only; rw [γ₀.equivFun.apply_symm_apply, Matrix.mulVec_mulVec, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, Matrix.one_mulVec, γ₀.equivFun.symm_apply_apply]
      right_inv := fun y ↦ by
        dsimp only; rw [γ₀.equivFun.apply_symm_apply, Matrix.mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, Matrix.one_mulVec, γ₀.equivFun.symm_apply_apply]
      map_add' := fun x y ↦ by simp only [map_add, Matrix.mulVec_add]
      map_smul' := fun c x ↦ by simp only [map_smul, Matrix.mulVec_smul, RingHom.id_apply] }
  let γ : Module.Basis (Fin m) F E := γ₀.map φ
  have hLR_act : ∀ y : Fin n' → E, L.val * RankMetric.basisCoordMatrix γ₀ y * R.val =
      RankMetric.basisCoordMatrix γ (compressedEvalTuple y R.val) := fun y ↦ by
    rw [Matrix.mul_assoc, basisCoordMatrix_mul_eq_punctureVecMap,
      ← compressedEvalTuple_eq_punctureVecMap]
    ext r j; rw [Matrix.mul_apply, RankMetric.basisCoordMatrix_apply]
    simp_rw [RankMetric.basisCoordMatrix_apply]
    have hrepr : ∀ t : Fin m, γ.repr (compressedEvalTuple y R.val j) t =
        (L.val *ᵥ γ₀.equivFun (compressedEvalTuple y R.val j)) t := fun t ↦ by
      change (γ₀.map φ).repr (compressedEvalTuple y R.val j) t = _
      rw [Module.Basis.map_repr]; exact congrFun (γ₀.equivFun.apply_symm_apply _) t
    rw [hrepr r, Matrix.mulVec, dotProduct]; rfl
  refine ⟨γ, compressedEvalTuple g₀ R.val,
    linearIndependent_compressedEvalTuple hg₀ (by simpa using Matrix.rank_unit R), ?_⟩
  ext Y
  simp only [Submodule.mem_map, mulLeftRightMap_apply, RankMetric.mem_matrixGabidulinCode_iff]
  constructor
  · rintro ⟨_, ⟨x, ⟨f, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨f, gabidulinEvalMap_compressedEvalTuple f g₀ R.val⟩, (hLR_act _).symm⟩
  · rintro ⟨y, ⟨f, rfl⟩, rfl⟩
    exact ⟨RankMetric.basisCoordMatrix γ₀ _, ⟨_, ⟨f, rfl⟩, rfl⟩,
      by rw [gabidulinEvalMap_compressedEvalTuple, hLR_act]⟩

/-- **Algorithm 1 (`algo:reconstructing`, `article_asiacrypt.tex`, `alg:basis_recover_moore`)**:
from `(U₀, C, V₀)` with `U₀ C V₀` equivalent to a `[k+1, k]` Gabidulin matrix code and
`dim_F (U₀ C) ≤ m * k`, reconstruct `(γ, g', B)` with `B V₀ = M_k(g')`. -/
noncomputable def reconstructPuncturedGabidulin {m₀ m N k : ℕ}
    (C : Submodule F (Matrix (Fin m₀) (Fin N) F))
    (U₀ : Matrix (Fin m) (Fin m₀) F) (V₀ : Matrix (Fin N) (Fin (k + 1)) F)
    (hEquiv : ∃ (γ₀ : Module.Basis (Fin m) F E) (g₀ : Fin (k + 1) → E),
      LinearIndependent F g₀ ∧
        IsMatrixCodeEquiv (compressedCode C U₀ V₀) (RankMetric.matrixGabidulinCode γ₀ g₀ k))
    (hD : Module.finrank F (rowCompCode C U₀) ≤ m * k) :
    Module.Basis (Fin m) F E × (Fin (k + 1) → E) × Matrix (Fin k) (Fin N) E :=
  let h1 := exists_gabidulin_of_isMatrixCodeEquiv hEquiv.choose hEquiv.choose_spec.choose_spec.1
    hEquiv.choose_spec.choose_spec.2
  (h1.choose, h1.choose_spec.choose, reconstructedGenMatrix C U₀ V₀ h1.choose
    h1.choose_spec.choose_spec.1 h1.choose_spec.choose_spec.2 hD)

/-- Correctness specification of `reconstructPuncturedGabidulin` (`article_asiacrypt.tex`,
`alg:basis_recover_moore`). -/
theorem reconstructPuncturedGabidulin_spec {m₀ m N k : ℕ}
    (C : Submodule F (Matrix (Fin m₀) (Fin N) F))
    (U₀ : Matrix (Fin m) (Fin m₀) F) (V₀ : Matrix (Fin N) (Fin (k + 1)) F)
    (hEquiv : ∃ (γ₀ : Module.Basis (Fin m) F E) (g₀ : Fin (k + 1) → E),
      LinearIndependent F g₀ ∧
        IsMatrixCodeEquiv (compressedCode C U₀ V₀) (RankMetric.matrixGabidulinCode γ₀ g₀ k))
    (hD : Module.finrank F (rowCompCode C U₀) ≤ m * k) :
    let res := reconstructPuncturedGabidulin (E := E) C U₀ V₀ hEquiv hD
    let γ := res.1; let g' := res.2.1; let B := res.2.2
    LinearIndependent F g' ∧ compressedCode C U₀ V₀ = RankMetric.matrixGabidulinCode γ g' k ∧
      B * V₀.map (algebraMap F E) = FiniteField.mooreMatrix F E k g' ∧
      Module.finrank E (Submodule.span E (Set.range B.row)) = k := by
  dsimp only [reconstructPuncturedGabidulin]
  set h1 := exists_gabidulin_of_isMatrixCodeEquiv hEquiv.choose hEquiv.choose_spec.choose_spec.1
    hEquiv.choose_spec.choose_spec.2
  refine ⟨h1.choose_spec.choose_spec.1, h1.choose_spec.choose_spec.2,
    reconstructedGenMatrix_mul_map C U₀ V₀ _ _ h1.choose_spec.choose_spec.2 hD, ?_⟩
  have hfin := finrank_reconstructedCode C U₀ V₀ h1.choose h1.choose_spec.choose_spec.1
    h1.choose_spec.choose_spec.2 hD
  rwa [reconstructedCode_eq_span_row] at hfin

end CanonicalLiftAndReconstruction

end PuncturedReconstruction

section CodeExtension

section LiftAndFrobeniusDot

/-- **Lifting generator matrix** (`article_asiacrypt.tex`, `eq:lifted_moore_rows`): for any
generator matrix
`G_ℰ ∈ E^{k × N}` of `ℰ` satisfying `ℰ V₀ = 𝒢_k(g')`, there exists a unique `A ∈ GL_k(E)` such
that `A G_ℰ V₀ = M_k(g')`. -/
theorem exists_unique_lift_generator_matrix {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {k N : ℕ} (V₀ : Matrix (Fin N) (Fin (k + 1)) F) {g' : Fin (k + 1) → E}
    (hg' : LinearIndependent F g') (G_ℰ : Matrix (Fin k) (Fin N) E)
    {ℰ : Submodule E (Fin N → E)} (hspan : Submodule.span E (Set.range G_ℰ.row) = ℰ)
    (hℰV₀ : ℰ.map (punctureVecMap E V₀) = RankMetric.gabidulinCode F g' k) :
    ∃! A : GL (Fin k) E,
      A.val * (G_ℰ * V₀.map (algebraMap F E)) = FiniteField.mooreMatrix F E k g' := by
  let H := G_ℰ * V₀.map (algebraMap F E)
  let M := FiniteField.mooreMatrix F E k g'
  have hH_span : Submodule.span E (Set.range H.row) = Submodule.span E (Set.range M.row) := by
    rw [← span_row_punctureVecMap, hspan, hℰV₀, span_row_mooreMatrix]
  have hM_li := FiniteField.linearIndependent_row_mooreMatrix (Nat.le_succ k) hg'
  have hrow_mul : ∀ (X : Matrix (Fin k) (Fin k) E) (Y : Matrix (Fin k) (Fin (k + 1)) E)
      (i : Fin k), (X * Y).row i = ∑ t : Fin k, X i t • Y.row t := fun X Y i ↦ by
    ext j; simp [Matrix.mul_apply, Finset.sum_apply]
  have hcancel : ∀ X : Matrix (Fin k) (Fin k) E, X * M = M → X = 1 := fun X hXM ↦ by
    ext i t; refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hM_li
      (fun s ↦ X i s - (1 : Matrix (Fin k) (Fin k) E) i s) ?_ t)
    have h1 : ∑ s : Fin k, (X i s - (1 : Matrix (Fin k) (Fin k) E) i s) • M.row s =
        (X * M).row i - ((1 : Matrix (Fin k) (Fin k) E) * M).row i := by
      simp only [sub_smul, Finset.sum_sub_distrib, hrow_mul]
    rw [h1, hXM, Matrix.one_mul, sub_self]
  have hM_mem : ∀ i : Fin k, ∃ a : Fin k → E, ∑ t : Fin k, a t • H.row t = M.row i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun E).mp (hH_span ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hH_mem : ∀ i : Fin k, ∃ c : Fin k → E, ∑ t : Fin k, c t • M.row t = H.row i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun E).mp (hH_span.symm ▸ Submodule.subset_span ⟨i, rfl⟩)
  let A_mat : Matrix (Fin k) (Fin k) E := Matrix.of fun i t ↦ (hM_mem i).choose t
  let C_mat : Matrix (Fin k) (Fin k) E := Matrix.of fun i t ↦ (hH_mem i).choose t
  have hAH : A_mat * H = M := by
    ext i j
    simpa [A_mat, Matrix.mul_apply, Finset.sum_apply] using congrFun (hM_mem i).choose_spec j
  have hCM : C_mat * M = H := by
    ext i j
    simpa [C_mat, Matrix.mul_apply, Finset.sum_apply] using congrFun (hH_mem i).choose_spec j
  have hAC : A_mat * C_mat = 1 := hcancel _ (by rw [Matrix.mul_assoc, hCM, hAH])
  have hCA : C_mat * A_mat = 1 := by
    have hdet : IsUnit A_mat.det := Matrix.isUnit_det_of_right_inverse hAC
    have hinv : C_mat = A_mat⁻¹ := by
      rw [← Matrix.one_mul C_mat, ← Matrix.nonsing_inv_mul _ hdet, Matrix.mul_assoc, hAC,
        Matrix.mul_one]
    rw [hinv, Matrix.nonsing_inv_mul _ hdet]
  let A : GL (Fin k) E := ⟨A_mat, C_mat, hAC, hCA⟩
  refine ⟨A, hAH, fun A' hA' ↦ Units.ext ?_⟩
  have hAinvM : A⁻¹.val * M = H := by
    rw [← hAH]; change A⁻¹.val * (A.val * H) = H
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hprod : A'.val * A⁻¹.val = 1 := hcancel _ (by rw [Matrix.mul_assoc, hAinvM, hA'])
  rw [← Matrix.mul_one A'.val,
    show (1 : Matrix (Fin k) (Fin k) E) = A⁻¹.val * A.val from by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one],
    ← Matrix.mul_assoc, hprod, Matrix.one_mul]

/-- Multiplication by `A ∈ GL_k(E)` on the left preserves the row space of `G_ℰ`
(`article_asiacrypt.tex`, `eq:V_moore_rows`). -/
theorem span_row_gl_mul {E : Type*} [Field E] {k N : ℕ} (A : GL (Fin k) E)
    (G : Matrix (Fin k) (Fin N) E) :
    Submodule.span E (Set.range (A.val * G).row) = Submodule.span E (Set.range G.row) := by
  have hsub : ∀ (X : Matrix (Fin k) (Fin k) E) (Y : Matrix (Fin k) (Fin N) E),
      Submodule.span E (Set.range (X * Y).row) ≤ Submodule.span E (Set.range Y.row) := fun X Y ↦ by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [show (X * Y).row i = ∑ t : Fin k, X i t • Y.row t from by
      ext j; simp [Matrix.mul_apply, Finset.sum_apply]]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  apply le_antisymm (hsub A.val G)
  have hG : G = A⁻¹.val * (A.val * G) := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  nth_rw 1 [hG]; exact hsub A⁻¹.val (A.val * G)

/-- **Frobenius-dot identity** (`article_asiacrypt.tex`, §4.2): for `b ∈ E^N` and `v ∈ F^N`,
`(b ⬝ᵥ v) ^ (q ^ i) = b^{[q^i]} ⬝ᵥ v`. -/
theorem frobPowVec_dotProduct_algebraMap {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {N : ℕ} (i : ℕ) (b : Fin N → E) (v : Fin N → F) :
    (b ⬝ᵥ (algebraMap F E ∘ v)) ^ (Fintype.card F ^ i) =
      frobPowVec F i b ⬝ᵥ (algebraMap F E ∘ v) := by
  rw [← Nat.card_eq_fintype_card, ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E i,
    dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Function.comp_apply, AlgHom.commutes,
    TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card, frobPowVec_apply]

end LiftAndFrobeniusDot

section EvalAlphaDefs

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Evaluation map `α(v) = b_0 ⬝ᵥ v` as an `F`-linear map `(Fin N → F) →ₗ[F] E`
(`article_asiacrypt.tex`, §4.2). -/
noncomputable def evalAlpha {k N : ℕ} (hk : 0 < k) (B : Matrix (Fin k) (Fin N) E) :
    (Fin N → F) →ₗ[F] E where
  toFun v := B ⟨0, hk⟩ ⬝ᵥ (algebraMap F E ∘ v)
  map_add' u v := by rw [algebraMap_comp_add, dotProduct_add]
  map_smul' c v := by
    rw [algebraMap_comp_smul, dotProduct_smul, smul_eq_mul, ← Algebra.smul_def, RingHom.id_apply]

@[simp]
theorem evalAlpha_apply {k N : ℕ} (hk : 0 < k) (B : Matrix (Fin k) (Fin N) E) (v : Fin N → F) :
    evalAlpha hk B v = B ⟨0, hk⟩ ⬝ᵥ (algebraMap F E ∘ v) := by rfl

/-- If `v : Fin n → F^N` has `F`-linearly independent `evalAlpha hk B ∘ v`, then the column matrix
`V = [v_0 | ... | v_{n-1}]` has full rank `n`. -/
theorem rank_colMatrix_of_linearIndependent_evalAlpha {k N n : ℕ} (hk : 0 < k)
    (B : Matrix (Fin k) (Fin N) E) {v : Fin n → (Fin N → F)}
    (hg : LinearIndependent F (fun j ↦ evalAlpha hk B (v j))) :
    (Matrix.of fun s j ↦ v j s).rank = n := by
  let V : Matrix (Fin N) (Fin n) F := Matrix.of fun s j ↦ v j s
  have hVt : LinearIndependent F Vᵀ.row := (show Vᵀ.row = v from rfl) ▸ hg.of_comp (evalAlpha hk B)
  change V.rank = n
  rw [← Matrix.rank_transpose, hVt.rank_matrix, Fintype.card_fin]

end EvalAlphaDefs

section ExtensionKernelAndTheorem

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

variable (F) in
/-- The extension kernel subspace `ℒ = {v ∈ F^N : (b_i - b_0^{[q^i]}) ⬝ᵥ v = 0, ∀ i < k}`
(`article_asiacrypt.tex`, §4.2). -/
noncomputable def extensionKernel {k N : ℕ} (hk : 0 < k) (B : Matrix (Fin k) (Fin N) E) :
    Submodule F (Fin N → F) where
  carrier := {v : Fin N → F |
    ∀ i : Fin k, (B i - frobPowVec F i.1 (B ⟨0, hk⟩)) ⬝ᵥ (algebraMap F E ∘ v) = 0}
  zero_mem' i := by
    rw [show algebraMap F E ∘ (0 : Fin N → F) = 0 from funext fun _ ↦ map_zero _, dotProduct_zero]
  add_mem' {u v} hu hv i := by rw [algebraMap_comp_add, dotProduct_add, hu i, hv i, add_zero]
  smul_mem' c {v} hv i := by rw [algebraMap_comp_smul, dotProduct_smul, hv i, smul_zero]

@[simp]
theorem mem_extensionKernel_iff {k N : ℕ} (hk : 0 < k) (B : Matrix (Fin k) (Fin N) E)
    {v : Fin N → F} :
    v ∈ extensionKernel F hk B ↔
      ∀ i : Fin k, (B i - frobPowVec F i.1 (B ⟨0, hk⟩)) ⬝ᵥ (algebraMap F E ∘ v) = 0 := by rfl

/-- Equivalence `v ∈ ℒ ↔ ∀ i < k, b_i ⬝ᵥ v = (b_0 ⬝ᵥ v)^{q^i}` (`article_asiacrypt.tex`, §4.2). -/
theorem mem_extensionKernel_iff_pow {k N : ℕ} (hk : 0 < k) (B : Matrix (Fin k) (Fin N) E)
    {v : Fin N → F} :
    v ∈ extensionKernel F hk B ↔
      ∀ i : Fin k, B i ⬝ᵥ (algebraMap F E ∘ v) =
        (evalAlpha hk B v) ^ (Fintype.card F ^ i.1) := by
  rw [mem_extensionKernel_iff]; refine forall_congr' fun i ↦ ?_
  rw [sub_dotProduct, sub_eq_zero, evalAlpha_apply, frobPowVec_dotProduct_algebraMap]

/-- **Code extension theorem (vector level)** (`article_asiacrypt.tex`, `eq:extended_V_and_g`):
given `v_0, ..., v_{n-1} ∈ ℒ` and `V = [v_0 | ... | v_{n-1}]`, `ℰ V = 𝒢_k(g)` where
`g_j = α(v_j)`. -/
theorem map_span_eq_gabidulinCode_of_extensionKernel {k N n : ℕ} (hk : 0 < k)
    (B : Matrix (Fin k) (Fin N) E) {ℰ : Submodule E (Fin N → E)}
    (hℰ : Submodule.span E (Set.range B.row) = ℰ)
    {v : Fin n → (Fin N → F)} (hv : ∀ j, v j ∈ extensionKernel F hk B) :
    let V : Matrix (Fin N) (Fin n) F := Matrix.of fun s j ↦ v j s
    let g : Fin n → E := fun j ↦ evalAlpha hk B (v j)
    ℰ.map (punctureVecMap E V) = RankMetric.gabidulinCode F g k := by
  intro V g; rw [← hℰ, Submodule.map_span]
  have himg : punctureVecMap E V '' Set.range B.row =
      Set.range (fun i : Fin k ↦ frobPowVec F i.1 g) := by
    ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine exists_congr fun i ↦ ?_
    have heq : punctureVecMap E V (B.row i) = frobPowVec F i.1 g := by
      ext j
      exact ((mem_extensionKernel_iff_pow hk B).mp (hv j) i).trans
        (frobPowVec_apply F i.1 g j).symm
    exact ⟨fun h ↦ heq ▸ h, fun h ↦ heq.symm ▸ h⟩
  rw [himg]; apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact frobPowVec_mem_gabidulinCode g i
  · rintro _ ⟨f, rfl⟩; rw [gabidulinEvalMap_eq_sum_frobPowVec]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Code extension theorem** (`article_asiacrypt.tex`, `eq:extended_V_and_g`): if `v_0, ...,
v_{n-1} ∈ ℒ` have
`F`-linearly independent `g = (α(v_j))_j`, then `V = [v_0 | ... | v_{n-1}]` has rank `n`,
`ℰ V = 𝒢_k(g)`, and whenever `𝒟 = Ψ_γ(ℰ)` we recover `U₀ 𝒞 V = Ψ_γ(𝒢_k(g))`. -/
theorem code_extension_theorem {m₀ m N k n : ℕ} (hk : 0 < k)
    (C : Submodule F (Matrix (Fin m₀) (Fin N) F)) (U₀ : Matrix (Fin m) (Fin m₀) F)
    (γ : Module.Basis (Fin m) F E) (B : Matrix (Fin k) (Fin N) E) {ℰ : Submodule E (Fin N → E)}
    (hℰ : Submodule.span E (Set.range B.row) = ℰ)
    (hrow : rowCompCode C U₀ =
      (ℰ.restrictScalars F).map (RankMetric.basisCoordMatrixLinearEquiv γ).toLinearMap)
    {v : Fin n → (Fin N → F)} (hv : ∀ j, v j ∈ extensionKernel F hk B)
    (hg : LinearIndependent F (fun j ↦ evalAlpha hk B (v j))) :
    let V : Matrix (Fin N) (Fin n) F := Matrix.of fun s j ↦ v j s
    let g : Fin n → E := fun j ↦ evalAlpha hk B (v j)
    V.rank = n ∧ ℰ.map (punctureVecMap E V) = RankMetric.gabidulinCode F g k ∧
      compressedCode C U₀ V = RankMetric.matrixGabidulinCode γ g k := by
  intro V g; have hmap := map_span_eq_gabidulinCode_of_extensionKernel hk B hℰ hv
  refine ⟨rank_colMatrix_of_linearIndependent_evalAlpha hk B hg, hmap, ?_⟩
  ext Y; rw [mem_compressedCode_iff, RankMetric.mem_matrixGabidulinCode_iff]; constructor
  · rintro ⟨M, hM, rfl⟩
    rcases (hrow ▸ mem_rowCompCode_iff.mpr ⟨M, hM, rfl⟩ : _ ∈ Submodule.map _ _) with
      ⟨x, hx, hxM⟩
    change RankMetric.basisCoordMatrix γ x = U₀ * M at hxM
    exact ⟨punctureVecMap E V x, hmap ▸ ⟨x, hx, rfl⟩,
      by rw [← hxM, basisCoordMatrix_mul_eq_punctureVecMap]⟩
  · rintro ⟨y, hy, rfl⟩; rcases (hmap ▸ hy : _ ∈ Submodule.map _ _) with ⟨x, hx, rfl⟩
    have hx' : x ∈ ℰ.restrictScalars F := hx
    rcases mem_rowCompCode_iff.mp (hrow ▸ Submodule.mem_map.mpr ⟨x, hx', rfl⟩) with ⟨M, hM, hUM⟩
    rw [LinearEquiv.coe_coe, RankMetric.basisCoordMatrixLinearEquiv_apply] at hUM
    exact ⟨M, hM, by rw [hUM, basisCoordMatrix_mul_eq_punctureVecMap]⟩

theorem finrank_rowCompCode_egmc_le {k m n ℓ₁ ℓ₂ : ℕ}
    (sk : EGMCSecret F E k m n ℓ₁ ℓ₂) (U₀ : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    Module.finrank F (rowCompCode sk.code U₀) ≤ m * k := by
  rw [mul_comm]; exact (finrank_rowCompCode_le sk.code U₀).trans sk.finrank_code.le

/-- **Non-vacuity and existence of the full length-`n` extension for `EGMCSecret`**
(`article_asiacrypt.tex`, `eq:extended_V_and_g`): for `U₀ = [I_m | 0] P⁻¹` and `V₀ = Q⁻¹ [V''; 0]`
with `V''.rank = k + 1`
and `0 < k`, the true extension vectors `v_j = Q⁻¹ e_j` (`j < n`) lie in `extensionKernel F B`,
satisfy `evalAlpha B (v_j) = sk.g j` (`F`-linearly independent), witness `dim_F ℒ ≥ n`, and
recover `U₀ C V = Ψ_{sk.γ}(𝒢_k(sk.g))`. -/
theorem egmc_true_extension_vectors {k m n ℓ₁ ℓ₂ : ℕ}
    (sk : EGMCSecret F E k m n ℓ₁ ℓ₂)
    {V'' : Matrix (Fin n) (Fin (k + 1)) F} (hV'' : V''.rank = k + 1) (hk : 0 < k) :
    let U₀ := rowTrunc m ℓ₁ F * sk.P⁻¹.val
    let V₀ := sk.Q⁻¹.val * colExtend n ℓ₂ V''
    let B := reconstructedGenMatrix sk.code U₀ V₀ sk.γ
      (linearIndependent_compressedEvalTuple sk.hg hV'')
      (compressedCode_egmc_eq sk V'') (finrank_rowCompCode_egmc_le sk U₀)
    let v : Fin n → (Fin (n + ℓ₂) → F) := fun j ↦ sk.Q⁻¹.val.col (Fin.castAdd ℓ₂ j)
    (∀ j : Fin n, v j ∈ extensionKernel F hk B) ∧
      (∀ j : Fin n, evalAlpha hk B (v j) = sk.g j) ∧
      LinearIndependent F (fun j : Fin n ↦ evalAlpha hk B (v j)) ∧
      n ≤ Module.finrank F (extensionKernel F hk B) ∧
      compressedCode sk.code U₀ (Matrix.of fun s j ↦ v j s) =
        RankMetric.matrixGabidulinCode sk.γ sk.g k := by
  classical
  intro U₀ V₀ B v
  have : FiniteDimensional F E := Module.Finite.of_basis sk.γ
  have hg' := linearIndependent_compressedEvalTuple sk.hg hV''
  have hB₀ := compressedCode_egmc_eq sk V''
  have hD := finrank_rowCompCode_egmc_le sk U₀
  have hV_eq : (Matrix.of fun s j ↦ v j s) =
      sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F) := by
    ext s j; rw [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_add]
    simp [v, colExtend_natAdd, colExtend_castAdd, Matrix.one_apply]
  have hcomp_elem : ∀ (A : Matrix (Fin m) (Fin n) F) (R : Matrix (Fin m) (Fin ℓ₂) F)
      (R' : Matrix (Fin ℓ₁) (Fin n) F) (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F) {r : ℕ}
      (W : Matrix (Fin n) (Fin r) F),
      U₀ * (sk.P.val * blockEmbed A R R' R'' * sk.Q.val) * (sk.Q⁻¹.val * colExtend n ℓ₂ W) =
        A * W := fun A R R' R'' r W ↦ by
    have hassoc : U₀ * (sk.P.val * blockEmbed A R R' R'' * sk.Q.val) *
          (sk.Q⁻¹.val * colExtend n ℓ₂ W) =
        (rowTrunc m ℓ₁ F * (sk.P⁻¹.val * sk.P.val)) * blockEmbed A R R' R'' *
          (sk.Q.val * sk.Q⁻¹.val) * colExtend n ℓ₂ W := by dsimp [U₀]; simp only [Matrix.mul_assoc]
    rw [hassoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.mul_one]
    exact rowTrunc_mul_blockEmbed_mul_colExtend A R R' R'' W
  have hFi_mul_true : ∀ i : Fin k,
      canonicalLiftMatrix sk.code U₀ V₀ sk.γ hg' hB₀ hD i *
          (sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)) =
        RankMetric.basisCoordMatrix sk.γ (frobPowVec F i.1 sk.g) := fun i ↦ by
    rcases mem_rowCompCode_iff.mp (canonicalLiftMatrix_mem sk.code U₀ V₀ sk.γ hg' hB₀ hD i) with
      ⟨M, hM, hUM⟩
    obtain ⟨A, R, R', R'', hA, rfl⟩ := sk.mem_code_exists_block hM
    rcases RankMetric.mem_matrixGabidulinCode_iff.mp hA with ⟨x, ⟨f, rfl⟩, rfl⟩
    have hV₀_eq : canonicalLiftMatrix sk.code U₀ V₀ sk.γ hg' hB₀ hD i * V₀ =
        RankMetric.basisCoordMatrix sk.γ (RankMetric.gabidulinEvalMap F sk.g k f) * V'' :=
      hUM ▸ hcomp_elem _ R R' R'' V''
    rw [canonicalLiftMatrix_mul, basisCoordMatrix_mul_eq_punctureVecMap,
      ← compressedEvalTuple_eq_punctureVecMap, ← gabidulinEvalMap_compressedEvalTuple f sk.g V'',
      frobPowVec_eq_gabidulinEvalMap_single] at hV₀_eq
    have hf_eq : f = Pi.single i (1 : E) := RankMetric.gabidulinEvalMap_injective hg' (by simp)
      ((RankMetric.basisCoordMatrixLinearEquiv sk.γ).injective
        (by simpa [RankMetric.basisCoordMatrixLinearEquiv_apply] using hV₀_eq.symm))
    rw [← hUM, hcomp_elem _ R R' R'' 1, Matrix.mul_one, hf_eq,
      ← frobPowVec_eq_gabidulinEvalMap_single]
  have hB_dot : ∀ (i : Fin k) (j : Fin n),
      B i ⬝ᵥ (algebraMap F E ∘ v j) = sk.g j ^ (Fintype.card F ^ i.1) := fun i j ↦ by
    have hBi : B i = colExpand sk.γ (canonicalLiftMatrix sk.code U₀ V₀ sk.γ hg' hB₀ hD i) :=
      reconstructedGenMatrix_row sk.code U₀ V₀ sk.γ hg' hB₀ hD i
    have hVcol : (sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)).col j = v j :=
      funext fun s ↦ by rw [Matrix.col_apply, ← hV_eq, Matrix.of_apply]
    rw [hBi, ← hVcol, ← punctureVecMap_apply, punctureVecMap_eq_vecMul, vecMul_colExpand_map,
      hFi_mul_true i, colExpand_basisCoordMatrix, frobPowVec_apply]
  have heval_eq : ∀ j : Fin n, evalAlpha hk B (v j) = sk.g j := fun j ↦ by
    rw [evalAlpha_apply, hB_dot ⟨0, hk⟩ j]; simp
  have hmem_ker : ∀ j : Fin n, v j ∈ extensionKernel F hk B := fun j ↦
    (mem_extensionKernel_iff_pow hk B).mpr fun i ↦ (hB_dot i j).trans (by rw [heval_eq j])
  have hli_eval : LinearIndependent F (fun j : Fin n ↦ evalAlpha hk B (v j)) := by
    simpa only [heval_eq] using sk.hg
  have hdim : n ≤ Module.finrank F (extensionKernel F hk B) := by
    have hw : LinearIndependent F (fun j ↦ (⟨v j, hmem_ker j⟩ : extensionKernel F hk B)) :=
      (hli_eval.of_comp (evalAlpha hk B)).of_comp (extensionKernel F hk B).subtype
    simpa [Fintype.card_fin] using hw.fintype_card_le_finrank
  refine ⟨hmem_ker, heval_eq, hli_eval, hdim, ?_⟩
  rw [hV_eq]; ext Y; rw [mem_compressedCode_iff]; constructor
  · rintro ⟨M, hM, rfl⟩; obtain ⟨A, R, R', R'', hA, rfl⟩ := sk.mem_code_exists_block hM
    rw [hcomp_elem A R R' R'' 1, Matrix.mul_one]; exact hA
  · intro hY
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (sk.hB_span ▸ hY : Y ∈ Submodule.span F (Set.range sk.B))
    refine ⟨∑ i : Fin (k * m), c i • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i, ?_, ?_⟩
    · rw [EGMCSecret.code_def, rrcCode_def]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · have hY_eq : Y = ∑ i : Fin (k * m), c i • sk.B i :=
        hc ▸ Finsupp.sum_fintype c (fun i a ↦ a • sk.B i) (fun _ ↦ zero_smul _ _)
      have hMeq : ∑ i : Fin (k * m), c i • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i =
          sk.P.val * blockEmbed Y (∑ i, c i • sk.R i) (∑ i, c i • sk.R' i)
            (∑ i, c i • sk.R'' i) * sk.Q.val := by
        rw [hY_eq, blockEmbed_sum_fintype, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [rrcTransform_apply, Matrix.mul_smul, Matrix.smul_mul]
      rw [hMeq, hcomp_elem Y _ _ _ 1, Matrix.mul_one]

/-- Non-vacuity witness for Section 4 over `F = ZMod 2`, `E = GaloisField 2 3`,
`k = 2`, `m = n = 3`, `ℓ₁ = ℓ₂ = 1`. -/
theorem exists_codeExtension_witness :
    ∃ sk : EGMCSecret (ZMod 2) (GaloisField 2 3) 2 3 3 1 1,
      let U₀ := rowTrunc 3 1 (ZMod 2) * sk.P⁻¹.val
      let V₀ := sk.Q⁻¹.val * colExtend 3 1 (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))
      let B := reconstructedGenMatrix sk.code U₀ V₀ sk.γ
        (linearIndependent_compressedEvalTuple sk.hg (by simp))
        (compressedCode_egmc_eq sk (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)))
        (finrank_rowCompCode_egmc_le sk U₀)
      3 ≤ Module.finrank (ZMod 2) (extensionKernel (ZMod 2) (by omega : 0 < 2) B) := by
  have hm := GaloisField.finrank (p := 2) (n := 3) (by decide)
  obtain ⟨s⟩ := nonempty_egmcSample (F := ZMod 2) (E := GaloisField 2 3)
    (k := 2) (ℓ₁ := 1) (ℓ₂ := 1) hm le_rfl
  exact ⟨s.toSecret hm (by omega),
    (egmc_true_extension_vectors (s.toSecret hm (by omega)) (by simp) (by omega : 0 < 2)).2.2.2.1⟩

end ExtensionKernelAndTheorem

end CodeExtension

end Papers.arxiv_2608_03328
