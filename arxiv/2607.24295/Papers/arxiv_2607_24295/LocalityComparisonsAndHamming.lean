module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Garnier, Julien Lavauzelle, Jade
   Nardi, Ilaria Zappatore, "New perspectives for code locality in the rank metric",
   arXiv:2607.24295 (v1), https://arxiv.org/abs/2607.24295. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.LocallyRepairableCode.BlockLocality
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2607_24295.RankLocality
import Mathlib.Tactic.FinCases

/-!
# Left-Right Equivalence Invariance, Kadhe Locality Comparisons, and Hamming-to-Rank LRCs

Invariance of rank locality under left-right code equivalence, construction and sharp `1`-locality
criteria for the block-matrix family `{(M | A M)}`, explicit separation examples between
coordinate-free rank locality and basis-dependent column locality of Kadhe et al., and the diagonal
embedding mapping Hamming locally repairable codes to `1`-rank locally recoverable codes, proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24295».AreLeftRightEquivalent.isRankLRC`,
  `Papers.«arxiv-2607.24295».AreLeftRightEquivalent.isRankLRC_iff`:
  left-right equivalent rank-metric codes share the same rank locality.
* `Papers.«arxiv-2607.24295».matrixCodeCALinear`, `Papers.«arxiv-2607.24295».matrixCodeCA`,
  `Papers.«arxiv-2607.24295».finrank_matrixCodeCA`,
  `Papers.«arxiv-2607.24295».isMatrixRankLRC_matrixCodeCA_of_card_one`,
  `Papers.«arxiv-2607.24295».isMatrixRankLRC_matrixCodeCA_of_sq_mem_span`:
  the block-matrix code `C_A = {(M | A M)}` and its `1`-rank local recoverability.
* `Papers.«arxiv-2607.24295».kadheExCodeC`, `Papers.«arxiv-2607.24295».kadheExCodeC'`,
  `Papers.«arxiv-2607.24295».isKadheColumnLRC_kadheExCodeC`,
  `Papers.«arxiv-2607.24295».not_isKadheColumnLRC_kadheExCodeC'`,
  `Papers.«arxiv-2607.24295».isKadheColumnLRC_kadheExCodeC'`,
  `Papers.«arxiv-2607.24295».areLeftRightEquivalent_kadheExCodeC_kadheExCodeC'`,
  `Papers.«arxiv-2607.24295».isMatrixRankLRC_kadheExCodeC`,
  `Papers.«arxiv-2607.24295».isMatrixRankLRC_kadheExCodeC'`:
  left-right equivalent `2 × 4` matrix codes separating Kadhe column locality (`1` vs `2`) while
  both having coordinate-free rank locality `1`.
* `Papers.«arxiv-2607.24295».kadheExCodeD`, `Papers.«arxiv-2607.24295».finrank_kadheExCodeD`,
  `Papers.«arxiv-2607.24295».isKadheColumnLRC_kadheExCodeD`,
  `Papers.«arxiv-2607.24295».not_hasMatrixRankLocality_kadheExCodeD`,
  `Papers.«arxiv-2607.24295».not_isMatrixRankLRC_kadheExCodeD`,
  `Papers.«arxiv-2607.24295».hasMatrixRankLocality_kadheExCodeD_1010`,
  `Papers.«arxiv-2607.24295».hasMatrixRankLocality_kadheExCodeD_0110`:
  binary `2 × 4` code of Kadhe locality `1` that is not `1`-rank locally recoverable and exhibits
  asymmetric rank-`1` helper recovery.
* `Papers.«arxiv-2607.24295».diagEnd_injective`, `Papers.«arxiv-2607.24295».finrank_diagRankCode`,
  `Papers.«arxiv-2607.24295».rankWeight_diagEnd_eq_hammingWeight`,
  `Papers.«arxiv-2607.24295».minRankDist_diagRankCode`,
  `Papers.«arxiv-2607.24295».exists_finrank_one_isHelperSpace_diagRankCode`,
  `Papers.«arxiv-2607.24295».lem_locality_Hamming_to_rank`,
  `Papers.«arxiv-2607.24295».hasLocality_iff_isKadheColumnLRC_diagRankCode`:
  dimension, minimum distance, `1`-rank locality, and Kadhe locality of `Diag(C_H)`.

## Source correspondence

* `arXiv:2607.24295v1`, `paper.tex` Subsections 4.3--4.4 (`\label{eq:ex_code}`,
  `\label{lem:localite-et-equivalence}`, `\label{ex:famille-localite-1}`,
  `\label{lem:locality_Hamming_to_rank}`).
-/

public section

namespace Papers.arxiv_2607_24295

open Module Matrix TauCeti

/-! ### Left-right equivalence invariance of rank locality -/

section LeftRightEquivalence
variable {F U V U' V' : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup U'] [Module F U'] [AddCommGroup V'] [Module F V']

/-- Left-right equivalence transfers `IsRankLRC` forward from `C` to `C'`. -/
theorem AreLeftRightEquivalent.isRankLRC [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} {C' : RankMetricCode F U' V'}
    (h : AreLeftRightEquivalent C C') {r : ℕ} (hC : IsRankLRC C r) : IsRankLRC C' r := by
  rw [areLeftRightEquivalent_def] at h; rcases h with ⟨α, β, rfl⟩
  have : FiniteDimensional F U' := Module.Finite.equiv α.symm
  have : FiniteDimensional F V' := Module.Finite.equiv β
  rw [isRankLRC_iff]; intro u' hu'
  have hu : α u' ≠ 0 := fun h0 ↦ hu' (α.injective (h0.trans (map_zero α).symm))
  obtain ⟨s, ψ, hu_span, hψ⟩ := hasRankLocality_iff_exists_end.mp (isRankLRC_iff.mp hC (α u') hu)
  rw [hasRankLocality_iff_exists_end]
  refine ⟨fun i ↦ α.symm (s i), fun i ↦ β.toLinearMap ∘ₗ ψ i ∘ₗ β.symm.toLinearMap, ?_, ?_⟩
  · intro hmem; have hmap := Submodule.mem_map_of_mem (f := α.toLinearMap) hmem
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have hcomp : (⇑α.toLinearMap ∘ fun i ↦ α.symm (s i)) = s := by
      ext i; exact α.apply_symm_apply (s i)
    rw [hcomp] at hmap; exact hu_span hmap
  · rintro _ ⟨f, hfC, rfl⟩
    change β (f (α u')) = ∑ i : Fin r, β (ψ i (β.symm (β (f (α (α.symm (s i)))))))
    rw [hψ f hfC, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [α.apply_symm_apply, β.symm_apply_apply]

/-- Left-right equivalent rank-metric codes have the exact same rank locality parameters. -/
theorem AreLeftRightEquivalent.isRankLRC_iff [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} {C' : RankMetricCode F U' V'}
    (h : AreLeftRightEquivalent C C') (r : ℕ) : IsRankLRC C r ↔ IsRankLRC C' r := by
  refine ⟨h.isRankLRC, fun hC' ↦ ?_⟩
  have h' := h; rw [areLeftRightEquivalent_def] at h'; rcases h' with ⟨α, β, _⟩
  have : FiniteDimensional F U' := Module.Finite.equiv α.symm
  have : FiniteDimensional F V' := Module.Finite.equiv β
  exact h.symm.isRankLRC hC'
end LeftRightEquivalence

/-! ### Block-matrix family `C_A = {(M | A M)}` -/

section MatrixCodeCA

/-- Encoding linear map `M ↦ (M | A * M)` for the block-matrix code `matrixCodeCA A`. -/
def matrixCodeCALinear {F μ ν : Type*} [Field F] [Fintype μ] (A : Matrix μ μ F) :
    Matrix μ ν F →ₗ[F] Matrix μ (ν ⊕ ν) F where
  toFun M := matrixAppendCols M (A * M)
  map_add' M₁ M₂ := by ext i j; rcases j with j | j <;> simp [Matrix.mul_add]
  map_smul' c M := by ext i j; rcases j with j | j <;> simp [Matrix.mul_smul]

@[simp]
theorem matrixCodeCALinear_apply {F μ ν : Type*} [Field F] [Fintype μ] (A : Matrix μ μ F)
    (M : Matrix μ ν F) : matrixCodeCALinear A M = matrixAppendCols M (A * M) := by rfl

/-- Injectivity of `M ↦ (M | A * M)`. -/
theorem matrixCodeCALinear_injective {F μ ν : Type*} [Field F] [Fintype μ] (A : Matrix μ μ F) :
    Function.Injective (matrixCodeCALinear (ν := ν) A) := fun M₁ M₂ h ↦ by
  ext i j; simpa [matrixCodeCALinear] using congr_fun (congr_fun h i) (Sum.inl j)

/-- Block-matrix rank-metric code `C_A = {(M | A * M) | M ∈ F^{μ×ν}} ⊆ F^{μ×(ν⊕ν)}`. -/
def matrixCodeCA {F μ ν : Type*} [Field F] [Fintype μ] (A : Matrix μ μ F) :
    Submodule F (Matrix μ (ν ⊕ ν) F) := LinearMap.range (matrixCodeCALinear (ν := ν) A)

@[simp]
theorem mem_matrixCodeCA_iff {F μ ν : Type*} [Field F] [Fintype μ] {A : Matrix μ μ F}
    {N : Matrix μ (ν ⊕ ν) F} :
    N ∈ matrixCodeCA A ↔ ∃ M : Matrix μ ν F, matrixAppendCols M (A * M) = N := by rfl

/-- The `F`-dimension of `matrixCodeCA A` equals `|μ| * |ν|`. -/
theorem finrank_matrixCodeCA {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (A : Matrix μ μ F) :
    Module.finrank F (matrixCodeCA (ν := ν) A) = Fintype.card μ * Fintype.card ν := by
  rw [matrixCodeCA, LinearMap.finrank_range_of_inj (matrixCodeCALinear_injective A),
    Module.finrank_matrix, Module.finrank_self, mul_one]

private theorem matrixCodeCA_recover_u2_eq_zero {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    [DecidableEq μ] {A : Matrix μ μ F} (hA : IsUnit A) {u : ν ⊕ ν → F} (hu : u ≠ 0)
    (hu₂ : u ∘ Sum.inr = 0) : HasMatrixRankLocality (matrixCodeCA A) 1 u := by
  rw [hasMatrixRankLocality_iff_exists_mulVec_sum]
  let u₁ : ν → F := u ∘ Sum.inl
  have hu₁ : u₁ ≠ 0 := fun h0 ↦ hu (by
    ext j; rcases j with j | j <;> [exact congr_fun h0 j; exact congr_fun hu₂ j])
  let A_inv : Matrix μ μ F := ↑hA.unit⁻¹
  have hA_inv : A_inv * A = 1 := Units.inv_mul hA.unit
  refine ⟨fun _ ↦ A_inv, fun _ ↦ Sum.elim 0 u₁, ?_, fun N hN ↦ ?_⟩
  · rw [Set.range_const, Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
    exact hu₁ (by ext j; simpa [u₁] using (congr_fun ha (Sum.inl j)).symm)
  · rcases mem_matrixCodeCA_iff.mp hN with ⟨M, rfl⟩
    rw [Fin.sum_univ_one, matrixAppendCols_mulVec, matrixAppendCols_mulVec]
    change M *ᵥ u₁ + (A * M) *ᵥ (u ∘ Sum.inr) = A_inv *ᵥ (M *ᵥ 0 + (A * M) *ᵥ u₁)
    rw [hu₂, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, zero_add, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hA_inv, Matrix.one_mul]

private theorem matrixCodeCA_recover_collinear {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν]
    (A : Matrix μ μ F) {u : ν ⊕ ν → F} (hu₂ : u ∘ Sum.inr ≠ 0)
    {c : F} (hc : u ∘ Sum.inl = c • (u ∘ Sum.inr)) :
    HasMatrixRankLocality (matrixCodeCA A) 1 u := by
  classical
  rw [hasMatrixRankLocality_iff_exists_mulVec_sum]
  let u₂ : ν → F := u ∘ Sum.inr
  refine ⟨fun _ ↦ c • (1 : Matrix μ μ F) + A, fun _ ↦ Sum.elim u₂ 0, ?_, fun N hN ↦ ?_⟩
  · rw [Set.range_const, Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
    exact hu₂ (by ext j; simpa [u₂] using (congr_fun ha (Sum.inr j)).symm)
  · rcases mem_matrixCodeCA_iff.mp hN with ⟨M, rfl⟩
    rw [Fin.sum_univ_one, matrixAppendCols_mulVec, matrixAppendCols_mulVec]
    change M *ᵥ (u ∘ Sum.inl) + (A * M) *ᵥ u₂ =
      (c • (1 : Matrix μ μ F) + A) *ᵥ (M *ᵥ u₂ + (A * M) *ᵥ 0)
    rw [hc, Matrix.mulVec_zero, add_zero, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- When `|ν| ≤ 1` and `A ∈ GL_μ(F)`, `matrixCodeCA A` is `1`-rank locally recoverable. -/
theorem isMatrixRankLRC_matrixCodeCA_of_card_one {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] [DecidableEq μ] (hν : Fintype.card ν ≤ 1) {A : Matrix μ μ F} (hA : IsUnit A) :
    IsMatrixRankLRC (matrixCodeCA (ν := ν) A) 1 := by
  rw [isMatrixRankLRC_def]; intro u hu
  by_cases hu₂ : u ∘ Sum.inr = 0
  · exact matrixCodeCA_recover_u2_eq_zero hA hu hu₂
  · have : Subsingleton ν := Fintype.card_le_one_iff_subsingleton.mp hν
    have hex : ∃ j₀ : ν, (u ∘ Sum.inr) j₀ ≠ 0 := by
      by_contra! hall; exact hu₂ (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    refine matrixCodeCA_recover_collinear A hu₂ (c := (u ∘ Sum.inl) j₀ * ((u ∘ Sum.inr) j₀)⁻¹) ?_
    ext j; rw [Subsingleton.elim j j₀, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hj₀,
      mul_one]

/-- When `A ∈ GL_μ(F)` satisfies `A^2 ∈ span_F {I, A}` (including all `|μ| ≤ 2` and involutive or
quadratic matrices `A^2 = α I`), `matrixCodeCA A` is `1`-rank locally recoverable for all `ν`. -/
theorem isMatrixRankLRC_matrixCodeCA_of_sq_mem_span {F μ ν : Type*} [Field F] [Fintype μ]
    [Fintype ν] [DecidableEq μ] {A : Matrix μ μ F} (hA : IsUnit A)
    (hsq : ∃ α β : F, A * A = α • (1 : Matrix μ μ F) + β • A) :
    IsMatrixRankLRC (matrixCodeCA (ν := ν) A) 1 := by
  obtain ⟨α, β, hAA⟩ := hsq
  let A_inv : Matrix μ μ F := ↑hA.unit⁻¹
  have hA_inv : A_inv * A = 1 := Units.inv_mul hA.unit
  rw [isMatrixRankLRC_def]; intro u hu
  let u₁ : ν → F := u ∘ Sum.inl; let u₂ : ν → F := u ∘ Sum.inr
  by_cases hu₂ : u₂ = 0
  · exact matrixCodeCA_recover_u2_eq_zero hA hu hu₂
  by_cases hcol : ∃ c : F, u₁ = c • u₂
  · rcases hcol with ⟨c, hc⟩; exact matrixCodeCA_recover_collinear A hu₂ hc
  rw [hasMatrixRankLocality_iff_exists_mulVec_sum]
  by_cases hα : α = 0
  · have hA_scalar : A = β • (1 : Matrix μ μ F) := by
      calc A = (A_inv * A) * A := by rw [hA_inv, Matrix.one_mul]
        _ = A_inv * (A * A) := Matrix.mul_assoc _ _ _
        _ = A_inv * (β • A) := by rw [hAA, hα, zero_smul, zero_add]
        _ = β • (1 : Matrix μ μ F) := by rw [Matrix.mul_smul, hA_inv]
    refine ⟨fun _ ↦ 1, fun _ ↦ Sum.elim (u₁ + β • u₂) 0, ?_, fun N hN ↦ ?_⟩
    · rw [Set.range_const, Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
      exact hu₂ (by ext j; simpa [u₂] using (congr_fun ha (Sum.inr j)).symm)
    · rcases mem_matrixCodeCA_iff.mp hN with ⟨M, rfl⟩
      rw [Fin.sum_univ_one, Matrix.one_mulVec, matrixAppendCols_mulVec, matrixAppendCols_mulVec]
      change M *ᵥ u₁ + (A * M) *ᵥ u₂ = M *ᵥ (u₁ + β • u₂) + (A * M) *ᵥ 0
      rw [hA_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.mulVec_zero, add_zero,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.smul_mulVec]
  · refine ⟨fun _ ↦ A_inv, fun _ ↦ Sum.elim (α • u₂) (u₁ + β • u₂), ?_, fun N hN ↦ ?_⟩
    · rw [Set.range_const, Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
      refine hcol ⟨a * α, ?_⟩
      ext j; simpa [u₁, u₂, mul_assoc] using (congr_fun ha (Sum.inl j)).symm
    · rcases mem_matrixCodeCA_iff.mp hN with ⟨M, rfl⟩
      rw [Fin.sum_univ_one, matrixAppendCols_mulVec, matrixAppendCols_mulVec]
      have hmul : M *ᵥ (α • u₂) + (A * M) *ᵥ (u₁ + β • u₂) = A *ᵥ (M *ᵥ u₁ + (A * M) *ᵥ u₂) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAA, Matrix.add_mul,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec]
        abel
      change M *ᵥ u₁ + (A * M) *ᵥ u₂ = A_inv *ᵥ (M *ᵥ (α • u₂) + (A * M) *ᵥ (u₁ + β • u₂))
      rw [hmul, Matrix.mulVec_mulVec, hA_inv, Matrix.one_mulVec]

end MatrixCodeCA

/-! ### Comparison examples with column locality of Kadhe et al. -/

section KadheComparisons

private def kadheCLinear (F : Type*) [Field F] : (F × F) →ₗ[F] Matrix (Fin 2) (Fin 4) F where
  toFun p := !![p.1, 0, p.2, 0; 0, p.1, 0, p.2]
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c p := by ext i j; fin_cases i <;> fin_cases j <;> simp

private def kadheC'Linear (F : Type*) [Field F] : (F × F) →ₗ[F] Matrix (Fin 2) (Fin 4) F where
  toFun p := !![p.1, 0, p.1 + p.2, 0; 0, p.1, 0, p.2]
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_assoc, add_left_comm]
  map_smul' c p := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]

/-- The `2 × 4` matrix code `C = { !![a, 0, b, 0; 0, a, 0, b] | a, b ∈ F }`. -/
def kadheExCodeC (F : Type*) [Field F] : Submodule F (Matrix (Fin 2) (Fin 4) F) :=
  LinearMap.range (kadheCLinear F)

@[simp]
theorem mem_kadheExCodeC_iff {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 4) F} :
    M ∈ kadheExCodeC F ↔ ∃ a b : F, !![a, 0, b, 0; 0, a, 0, b] = M := by
  simp [kadheExCodeC, kadheCLinear, Prod.exists]

/-- The equivalent `2 × 4` matrix code `C' = { !![a, 0, a + b, 0; 0, a, 0, b] | a, b ∈ F }`. -/
def kadheExCodeC' (F : Type*) [Field F] : Submodule F (Matrix (Fin 2) (Fin 4) F) :=
  LinearMap.range (kadheC'Linear F)

@[simp]
theorem mem_kadheExCodeC'_iff {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 4) F} :
    M ∈ kadheExCodeC' F ↔ ∃ a b : F, !![a, 0, a + b, 0; 0, a, 0, b] = M := by
  simp [kadheExCodeC', kadheC'Linear, Prod.exists]

/-- `kadheExCodeC F` has Kadhe column locality `1`. -/
theorem isKadheColumnLRC_kadheExCodeC (F : Type*) [Field F] :
    IsKadheColumnLRC (kadheExCodeC F) 1 := by
  rw [isKadheColumnLRC_def]; intro j; fin_cases j
  · refine ⟨{1}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeC_iff.mp hM with ⟨a, b, rfl⟩
    have ha : a = 0 := by simpa using congr_fun (hcol 1 (by simp)) 1
    ext i; fin_cases i <;> simp [ha]
  · refine ⟨{0}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeC_iff.mp hM with ⟨a, b, rfl⟩
    have ha : a = 0 := by simpa using congr_fun (hcol 0 (by simp)) 0
    ext i; fin_cases i <;> simp [ha]
  · refine ⟨{3}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeC_iff.mp hM with ⟨a, b, rfl⟩
    have hb : b = 0 := by simpa using congr_fun (hcol 3 (by simp)) 1
    ext i; fin_cases i <;> simp [hb]
  · refine ⟨{2}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeC_iff.mp hM with ⟨a, b, rfl⟩
    have hb : b = 0 := by simpa using congr_fun (hcol 2 (by simp)) 0
    ext i; fin_cases i <;> simp [hb]

/-- `kadheExCodeC' F` does not have Kadhe column locality `1` (its third column `[a + b, 0]` cannot
be recovered from a single other column). -/
theorem not_isKadheColumnLRC_kadheExCodeC' (F : Type*) [Field F] :
    ¬ IsKadheColumnLRC (kadheExCodeC' F) 1 := by
  rw [isKadheColumnLRC_def]; rintro h
  obtain ⟨I, h2I, hcard, hrec⟩ := h (2 : Fin 4)
  by_cases h3 : (3 : Fin 4) ∈ I
  · have hIeq : I = {(3 : Fin 4)} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨h3, fun k hk ↦ Finset.card_le_one.mp hcard k hk (3 : Fin 4) h3⟩
    let M₁ : Matrix (Fin 2) (Fin 4) F := !![(1 : F), 0, 1 + 0, 0; 0, 1, 0, 0]
    have hM : M₁ ∈ kadheExCodeC' F := mem_kadheExCodeC'_iff.mpr ⟨1, 0, rfl⟩
    have h0 := hrec M₁ hM fun k hk ↦ by
      rw [hIeq, Finset.mem_singleton] at hk; subst hk; ext i; fin_cases i <;> simp [M₁]
    have h00 := congr_fun h0 (0 : Fin 2); simp [M₁] at h00
  · let M₂ : Matrix (Fin 2) (Fin 4) F := !![(0 : F), 0, 0 + 1, 0; 0, 0, 0, 1]
    have hM : M₂ ∈ kadheExCodeC' F := mem_kadheExCodeC'_iff.mpr ⟨0, 1, rfl⟩
    have h0 := hrec M₂ hM fun k hk ↦ by
      have hk2 : k ≠ (2 : Fin 4) := fun h' ↦ h2I (h' ▸ hk)
      have hk3 : k ≠ (3 : Fin 4) := fun h' ↦ h3 (h' ▸ hk)
      fin_cases k <;> [skip; skip; exact (hk2 rfl).elim; exact (hk3 rfl).elim] <;>
        (ext i; fin_cases i <;> simp [M₂])
    have h00 := congr_fun h0 (0 : Fin 2); simp [M₂] at h00

/-- `kadheExCodeC' F` has Kadhe column locality `2`. -/
theorem isKadheColumnLRC_kadheExCodeC' (F : Type*) [Field F] :
    IsKadheColumnLRC (kadheExCodeC' F) 2 := by
  rw [isKadheColumnLRC_def]; intro j; fin_cases j
  · refine ⟨{1}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeC'_iff.mp hM with ⟨a, b, rfl⟩
    have ha : a = 0 := by simpa using congr_fun (hcol 1 (by simp)) 1
    ext i; fin_cases i <;> simp [ha]
  · refine ⟨{0}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeC'_iff.mp hM with ⟨a, b, rfl⟩
    have ha : a = 0 := by simpa using congr_fun (hcol 0 (by simp)) 0
    ext i; fin_cases i <;> simp [ha]
  · refine ⟨{0, 3}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeC'_iff.mp hM with ⟨a, b, rfl⟩
    have ha : a = 0 := by simpa using congr_fun (hcol 0 (by simp)) 0
    have hb : b = 0 := by simpa using congr_fun (hcol 3 (by simp)) 1
    ext i; fin_cases i <;> simp [ha, hb]
  · refine ⟨{0, 2}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeC'_iff.mp hM with ⟨a, b, rfl⟩
    have ha : a = 0 := by simpa using congr_fun (hcol 0 (by simp)) 0
    have hab : a + b = 0 := by simpa using congr_fun (hcol 2 (by simp)) 0
    have hb : b = 0 := by rw [ha, zero_add] at hab; exact hab
    ext i; fin_cases i <;> simp [hb]

/-- The homomorphism codes associated to `kadheExCodeC F` and `kadheExCodeC' F` are left-right
equivalent via the column operation `Q = !![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]`. -/
theorem areLeftRightEquivalent_kadheExCodeC_kadheExCodeC' (F : Type*) [Field F] :
    AreLeftRightEquivalent ((kadheExCodeC F).map Matrix.toLin'.toLinearMap)
      ((kadheExCodeC' F).map Matrix.toLin'.toLinearMap) := by
  let Q : Matrix (Fin 4) (Fin 4) F := !![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  let Qinv : Matrix (Fin 4) (Fin 4) F := !![1, 0, -1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hQQ : Q * Qinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_four]
  have hQinvQ : Qinv * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_four]
  let α : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' Q) (Matrix.toLin' Qinv)
      (by rw [← Matrix.toLin'_mul, hQQ, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hQinvQ, Matrix.toLin'_one])
  rw [areLeftRightEquivalent_def]
  refine ⟨α, LinearEquiv.refl F (Fin 2 → F), ?_⟩
  ext f; simp only [Submodule.mem_map, mem_kadheExCodeC_iff, mem_kadheExCodeC'_iff]
  have hmul : ∀ a b : F,
      (!![a, 0, b, 0; 0, a, 0, b] : Matrix (Fin 2) (Fin 4) F) * Q =
        !![a, 0, a + b, 0; 0, a, 0, b] := fun a b ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hact : ∀ M : Matrix (Fin 2) (Fin 4) F,
      (LinearEquiv.arrowCongr α.symm (LinearEquiv.refl F (Fin 2 → F))) (Matrix.toLin' M) =
        Matrix.toLin' (M * Q) := fun M ↦ by
    ext x i; simp [LinearEquiv.arrowCongr, α]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, b, rfl⟩, rfl⟩, rfl⟩
    exact ⟨!![a, 0, a + b, 0; 0, a, 0, b], ⟨a, b, rfl⟩, by rw [← hmul a b]; exact (hact _).symm⟩
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨Matrix.toLin' !![a, 0, b, 0; 0, a, 0, b], ⟨_, ⟨a, b, rfl⟩, rfl⟩, by
      rw [← hmul a b]; exact hact _⟩

/-- `kadheExCodeC F` is `1`-rank locally recoverable. -/
theorem isMatrixRankLRC_kadheExCodeC (F : Type*) [Field F] :
    IsMatrixRankLRC (kadheExCodeC F) 1 := by
  classical
  rw [isMatrixRankLRC_def]; intro u hu; rw [hasMatrixRankLocality_iff_exists_mulVec_sum]
  let v : Fin 4 → F := ![u 1, u 0, u 3, u 2]
  by_cases hspan : u ∈ Submodule.span F ({v} : Set (Fin 4 → F))
  · rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 ↦ hu (by rw [← hc, h0, zero_smul])
    have hu1 : u 1 = c * u 0 := by simpa [v] using (congr_fun hc 1).symm
    have hu3 : u 3 = c * u 2 := by simpa [v] using (congr_fun hc 3).symm
    let w : Fin 4 → F := ![u 0, 0, u 2, 0]
    refine ⟨fun _ ↦ !![1, 0; c, 0], fun _ ↦ w, ?_, fun M hM ↦ ?_⟩
    · rw [Set.range_const, Submodule.mem_span_singleton]; rintro ⟨d, hd⟩
      have h1 : u 1 = 0 := by simpa [w] using (congr_fun hd 1).symm
      have h3 : u 3 = 0 := by simpa [w] using (congr_fun hd 3).symm
      have h0 : u 0 = 0 := (mul_eq_zero.mp (hu1.symm.trans h1)).resolve_left hc0
      have h2 : u 2 = 0 := (mul_eq_zero.mp (hu3.symm.trans h3)).resolve_left hc0
      exact hu (by ext j; fin_cases j <;> simp [h0, h1, h2, h3])
    · rcases mem_kadheExCodeC_iff.mp hM with ⟨a, b, rfl⟩
      rw [Fin.sum_univ_one]; ext i; fin_cases i
      · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hu1, hu3]
      · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hu1, hu3]; ring
  · refine ⟨fun _ ↦ !![0, 1; 1, 0], fun _ ↦ v, ?_, fun M hM ↦ ?_⟩
    · rwa [Set.range_const]
    · rcases mem_kadheExCodeC_iff.mp hM with ⟨a, b, rfl⟩
      rw [Fin.sum_univ_one]; ext i; fin_cases i <;>
        simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `kadheExCodeC' F` is also `1`-rank locally recoverable (deduced from `kadheExCodeC F` and
left-right equivalence invariance). -/
theorem isMatrixRankLRC_kadheExCodeC' (F : Type*) [Field F] :
    IsMatrixRankLRC (kadheExCodeC' F) 1 := by
  let bU := Pi.basisFun F (Fin 4); let bV := Pi.basisFun F (Fin 2)
  let CH := (kadheExCodeC F).map Matrix.toLin'.toLinearMap
  let CH' := (kadheExCodeC' F).map Matrix.toLin'.toLinearMap
  have hmapC : CH.map (LinearMap.toMatrix bU bV).toLinearMap = kadheExCodeC F := by
    change ((kadheExCodeC F).map Matrix.toLin'.toLinearMap).map
      LinearMap.toMatrix'.toLinearMap = kadheExCodeC F
    ext M; simp
  have hmapC' : CH'.map (LinearMap.toMatrix bU bV).toLinearMap = kadheExCodeC' F := by
    change ((kadheExCodeC' F).map Matrix.toLin'.toLinearMap).map
      LinearMap.toMatrix'.toLinearMap = kadheExCodeC' F
    ext M; simp
  have hC : IsRankLRC CH 1 :=
    (isRankLRC_iff_isMatrixRankLRC bU bV CH 1).mpr (hmapC ▸ isMatrixRankLRC_kadheExCodeC F)
  have hC' : IsRankLRC CH' 1 :=
    ((areLeftRightEquivalent_kadheExCodeC_kadheExCodeC' F).isRankLRC_iff 1).mp hC
  exact hmapC' ▸ (isRankLRC_iff_isMatrixRankLRC bU bV CH' 1).mp hC'

private def kadheDMat (p : Fin 3 → ZMod 2) : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  !![p 0, p 2, p 1, p 2; p 2, p 1, p 2, p 0 + p 2]

private def kadheDLinear : (Fin 3 → ZMod 2) →ₗ[ZMod 2] Matrix (Fin 2) (Fin 4) (ZMod 2) where
  toFun := kadheDMat
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kadheDMat, add_assoc, add_left_comm]
  map_smul' c p := by ext i j; fin_cases i <;> fin_cases j <;> simp [kadheDMat, mul_add]

/-- The `3`-dimensional binary `2 × 4` matrix code
`D = { !![a, c, b, c; c, b, c, a + c] | a, b, c ∈ 𝔽_2 }`. -/
def kadheExCodeD : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 4) (ZMod 2)) :=
  LinearMap.range kadheDLinear

@[simp]
theorem mem_kadheExCodeD_iff {M : Matrix (Fin 2) (Fin 4) (ZMod 2)} :
    M ∈ kadheExCodeD ↔ ∃ a b c : ZMod 2, !![a, c, b, c; c, b, c, a + c] = M := by
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨p 0, p 1, p 2, rfl⟩
  · rintro ⟨a, b, c, rfl⟩; exact ⟨![a, b, c], rfl⟩

/-- `kadheExCodeD` has `𝔽_2`-dimension `3`. -/
theorem finrank_kadheExCodeD : Module.finrank (ZMod 2) kadheExCodeD = 3 := by
  have hinj : Function.Injective kadheDLinear := fun p q h ↦ by
    have h0 : p 0 = q 0 := congr_fun (congr_fun h 0) 0
    have h1 : p 1 = q 1 := congr_fun (congr_fun h 0) 2
    have h2 : p 2 = q 2 := congr_fun (congr_fun h 0) 1
    ext k; fin_cases k <;> assumption
  rw [kadheExCodeD, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- `kadheExCodeD` has Kadhe column locality `1` (columns `0 ↔ 3` and `1 ↔ 2` determine each
other). -/
theorem isKadheColumnLRC_kadheExCodeD : IsKadheColumnLRC kadheExCodeD 1 := by
  rw [isKadheColumnLRC_def]; intro j; fin_cases j
  · refine ⟨{3}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeD_iff.mp hM with ⟨a, b, c, rfl⟩
    have hc : c = 0 := by simpa using congr_fun (hcol 3 (by simp)) 0
    have hac : a + c = 0 := by simpa using congr_fun (hcol 3 (by simp)) 1
    have ha : a = 0 := by rw [hc, add_zero] at hac; exact hac
    ext i; fin_cases i <;> simp [ha, hc]
  · refine ⟨{2}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeD_iff.mp hM with ⟨a, b, c, rfl⟩
    have hb : b = 0 := by simpa using congr_fun (hcol 2 (by simp)) 0
    have hc : c = 0 := by simpa using congr_fun (hcol 2 (by simp)) 1
    ext i; fin_cases i <;> simp [hb, hc]
  · refine ⟨{1}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeD_iff.mp hM with ⟨a, b, c, rfl⟩
    have hc : c = 0 := by simpa using congr_fun (hcol 1 (by simp)) 0
    have hb : b = 0 := by simpa using congr_fun (hcol 1 (by simp)) 1
    ext i; fin_cases i <;> simp [hb, hc]
  · refine ⟨{0}, by decide, by decide, fun M hM hcol ↦ ?_⟩
    rcases mem_kadheExCodeD_iff.mp hM with ⟨a, b, c, rfl⟩
    have ha : a = 0 := by simpa using congr_fun (hcol 0 (by simp)) 0
    have hc : c = 0 := by simpa using congr_fun (hcol 0 (by simp)) 1
    ext i; fin_cases i <;> simp [ha, hc]

private theorem kadheD_no_single_query_for_1100 :
    ∀ v : Fin 4 → ZMod 2, v ≠ ![1, 1, 0, 0] →
      ∃ p : Fin 3 → ZMod 2, kadheDMat p *ᵥ v = 0 ∧ kadheDMat p *ᵥ ![1, 1, 0, 0] ≠ 0 := by decide

/-- The vector `![1, 1, 0, 0] ∈ 𝔽_2^4` does not have matrix rank locality `1` in `kadheExCodeD`. -/
theorem not_hasMatrixRankLocality_kadheExCodeD :
    ¬ HasMatrixRankLocality kadheExCodeD 1 ![1, 1, 0, 0] := by
  rw [hasMatrixRankLocality_iff_exists_mulVec_sum]; rintro ⟨P, s, hu_span, hrec⟩
  have hsv : s 0 ≠ ![1, 1, 0, 0] := fun heq ↦ hu_span (heq ▸ Submodule.subset_span ⟨0, rfl⟩)
  obtain ⟨p, hp0, hp_ne⟩ := kadheD_no_single_query_for_1100 (s 0) hsv
  have heval := hrec (kadheDMat p) ⟨p, rfl⟩
  rw [Fin.sum_univ_one, hp0, Matrix.mulVec_zero] at heval; exact hp_ne heval

/-- `kadheExCodeD` is not `1`-rank locally recoverable. -/
theorem not_isMatrixRankLRC_kadheExCodeD : ¬ IsMatrixRankLRC kadheExCodeD 1 := fun h ↦
  not_hasMatrixRankLocality_kadheExCodeD
    (by rw [isMatrixRankLRC_def] at h; exact h ![1, 1, 0, 0] (by decide))

/-- Asymmetry of helper spaces in `kadheExCodeD`: `![1, 0, 1, 0]` has matrix rank locality `1`
with single helper vector `![1, 1, 0, 0]` (even though `![1, 1, 0, 0]` itself lacks locality `1`).
-/
theorem hasMatrixRankLocality_kadheExCodeD_1010 :
    HasMatrixRankLocality kadheExCodeD 1 ![1, 0, 1, 0] := by
  rw [hasMatrixRankLocality_iff_exists_mulVec_sum]
  refine ⟨fun _ ↦ !![1, 1; 0, 0], fun _ ↦ ![1, 1, 0, 0], ?_, fun M hM ↦ ?_⟩
  · rw [Set.range_const, Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
    fin_cases a <;> revert ha <;> decide
  · rcases mem_kadheExCodeD_iff.mp hM with ⟨a, b, c, rfl⟩
    rw [Fin.sum_univ_one]; ext i; fin_cases i
    · have hL : (!![a, c, b, c; c, b, c, a + c] *ᵥ ![1, 0, 1, 0]) 0 = a + b := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hR : (!![1, 1; 0, 0] *ᵥ (!![a, c, b, c; c, b, c, a + c] *ᵥ ![1, 1, 0, 0])) 0 =
          (a + c) + (c + b) := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      change (!![a, c, b, c; c, b, c, a + c] *ᵥ ![1, 0, 1, 0]) 0 =
        (!![1, 1; 0, 0] *ᵥ (!![a, c, b, c; c, b, c, a + c] *ᵥ ![1, 1, 0, 0])) 0
      rw [hL, hR]; have h2 : c + c = 0 := CharTwo.add_self_eq_zero c
      calc a + b = a + b + (c + c) := by rw [h2, add_zero]
        _ = a + c + (c + b) := by ring
    · have hL : (!![a, c, b, c; c, b, c, a + c] *ᵥ ![1, 0, 1, 0]) 1 = c + c := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hR : (!![1, 1; 0, 0] *ᵥ (!![a, c, b, c; c, b, c, a + c] *ᵥ ![1, 1, 0, 0])) 1 = 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      change (!![a, c, b, c; c, b, c, a + c] *ᵥ ![1, 0, 1, 0]) 1 =
        (!![1, 1; 0, 0] *ᵥ (!![a, c, b, c; c, b, c, a + c] *ᵥ ![1, 1, 0, 0])) 1
      rw [hL, hR]; exact CharTwo.add_self_eq_zero c

/-- Asymmetry of helper spaces in `kadheExCodeD`: `![0, 1, 1, 0]` also has matrix rank locality `1`
with single helper vector `![1, 1, 0, 0]`. -/
theorem hasMatrixRankLocality_kadheExCodeD_0110 :
    HasMatrixRankLocality kadheExCodeD 1 ![0, 1, 1, 0] := by
  rw [hasMatrixRankLocality_iff_exists_mulVec_sum]
  refine ⟨fun _ ↦ !![0, 1; 0, 1], fun _ ↦ ![1, 1, 0, 0], ?_, fun M hM ↦ ?_⟩
  · rw [Set.range_const, Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
    fin_cases a <;> revert ha <;> decide
  · rcases mem_kadheExCodeD_iff.mp hM with ⟨a, b, c, rfl⟩
    rw [Fin.sum_univ_one]; ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_comm]
end KadheComparisons

/-! ### Subsection 4.4: Diagonal construction from Hamming LRCs to `1`-rank LRCs -/

section HammingToRank
private theorem exists_coord_recovery_of_hasLocality {F ι : Type*} [Field F] {CH : LinearCode F ι}
    {r : ℕ} (hloc : HasLocality (CH : Set (ι → F)) r) (i : ι) :
    ∃ R : Finset ι, i ∉ R ∧ R.card ≤ r ∧ ∃ α : ι → F, ∀ c ∈ CH, c i = ∑ j ∈ R, α j * c j := by
  classical
  obtain ⟨R, hiR, hcard, hzero⟩ := (LinearCode.hasLocality_iff_forall_eq_zero CH r).mp hloc i
  let evR : CH →ₗ[F] (R → F) := LinearMap.pi fun k : R ↦ (LinearMap.proj k.1).comp CH.subtype
  let evI : CH →ₗ[F] F := (LinearMap.proj i).comp CH.subtype
  have hker : LinearMap.ker evR ≤ LinearMap.ker evI := fun ⟨c, hc⟩ hcR ↦
    hzero c hc fun j hj ↦ congr_fun (LinearMap.mem_ker.mp hcR) ⟨j, hj⟩
  let qI := (LinearMap.ker evR).liftQ evI hker
  let rI := qI ∘ₗ evR.quotKerEquivRange.symm.toLinearMap
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range evR)
  let φ : (R → F) →ₗ[F] F := rI ∘ₗ Submodule.projectionOnto (LinearMap.range evR) K hK
  have hφ : ∀ x : CH, φ (evR x) = x.1 i := fun x ↦ by
    change rI (Submodule.projectionOnto (LinearMap.range evR) K hK (evR x)) = evI x
    rw [Submodule.projectionOnto_apply_left hK ⟨evR x, LinearMap.mem_range_self evR x⟩]
    have hsymm : evR.quotKerEquivRange.symm ⟨evR x, LinearMap.mem_range_self evR x⟩ =
        Submodule.Quotient.mk x := evR.quotKerEquivRange.injective (by simp)
    change qI (evR.quotKerEquivRange.symm ⟨evR x, LinearMap.mem_range_self evR x⟩) = evI x
    rw [hsymm, Submodule.liftQ_apply]
  refine ⟨R, hiR, hcard, fun j ↦ if hj : j ∈ R then φ (Pi.single ⟨j, hj⟩ 1) else 0, fun c hc ↦ ?_⟩
  have hexp : evR ⟨c, hc⟩ = ∑ k : R, (c k.1) • Pi.single k (1 : F) := by
    ext ⟨j, hj⟩; simp [evR, Pi.single_apply]
  have hci : c i = φ (evR ⟨c, hc⟩) := (hφ ⟨c, hc⟩).symm
  rw [hci, hexp, map_sum, ← Finset.sum_attach R]
  refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_; simp [hj, mul_comm]

private theorem basisSum_repr_apply {F U ι : Type*} [Field F] [AddCommGroup U] [Module F U]
    [DecidableEq ι] (bU : Module.Basis ι F U) (S : Finset ι) (k : ι) :
    bU.repr (∑ j ∈ S, bU j) k = if k ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, map_add, Finsupp.add_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ih]
    by_cases hka : k = a
    · subst hka; simp [ha]
    · simp [hka, Ne.symm hka]

variable {F U ι : Type*} [Field F] [AddCommGroup U] [Module F U] [Fintype ι]

/-- The diagonal embedding `diagEnd bU : (ι → F) →ₗ[F] (U →ₗ[F] U)` is injective. -/
theorem diagEnd_injective (bU : Module.Basis ι F U) : Function.Injective (diagEnd bU) := by
  intro c₁ c₂ h; ext i; have hi := LinearMap.congr_fun h (bU i)
  rw [diagEnd_apply_basis, diagEnd_apply_basis] at hi; exact smul_left_injective F (bU.ne_zero i) hi

/-- The `F`-dimension of `diagRankCode bU CH` equals the `F`-dimension of `CH`. -/
theorem finrank_diagRankCode (bU : Module.Basis ι F U) (CH : LinearCode F ι) :
    Module.finrank F (diagRankCode bU CH) = Module.finrank F CH := by
  rw [diagRankCode_def]
  exact (CH.equivMapOfInjective (diagEnd bU) (diagEnd_injective bU)).symm.finrank_eq

/-- For every `c : ι → F`, the rank weight of `diagEnd bU c` equals the Hamming weight
`hammingNorm c`. -/
theorem rankWeight_diagEnd_eq_hammingWeight [DecidableEq F] (bU : Module.Basis ι F U)
    (c : ι → F) : rankWeight (diagEnd bU c) = hammingNorm c := by
  let S : Finset ι := Finset.univ.filter fun i ↦ c i ≠ 0; let v : S → U := fun j ↦ bU j.1
  have hrng : LinearMap.range (diagEnd bU c) = Submodule.span F (Set.range v) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨u, rfl⟩; rw [diagEnd_apply]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hci : c i = 0
      · simp [hci]
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩, rfl⟩)
    · rintro _ ⟨⟨i, hi⟩, rfl⟩; have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
      refine ⟨(c i)⁻¹ • bU i, ?_⟩
      rw [map_smul, diagEnd_apply_basis, smul_smul, inv_mul_cancel₀ hci, one_smul]
  have hv_li : LinearIndependent F v := bU.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [rankWeight_def, hrng, finrank_span_eq_card hv_li, Fintype.card_coe]; rfl

/-- The minimum rank distance of `diagRankCode bU CH` equals the minimum Hamming distance of `CH`.
-/
theorem minRankDist_diagRankCode [DecidableEq F] (bU : Module.Basis ι F U)
    (CH : LinearCode F ι) :
    minRankDist (diagRankCode bU CH) = (CH : Set (ι → F)).hammingMinDist := by
  have hH : (CH : Set (ι → F)).hammingMinDist =
      sInf {d : ℕ | ∃ c ∈ CH, c ≠ 0 ∧ hammingNorm c = d} :=
    Set.hammingMinDist_eq_sInf_hammingNorm (E := CH.toAddSubgroup)
  rw [minRankDist_def, hH]; congr 1; ext d; simp only [Set.mem_ofPred, mem_diagRankCode_iff]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hf0, hdw⟩
    refine ⟨c, hc, fun hc0 ↦ hf0 (hc0 ▸ map_zero (diagEnd bU)), ?_⟩
    rwa [← rankWeight_diagEnd_eq_hammingWeight bU c]
  · rintro ⟨c, hc, hc0, hdc⟩
    refine ⟨diagEnd bU c, ⟨c, hc, rfl⟩, fun hf0 ↦ hc0 ((diagEnd_injective bU)
      (hf0.trans (map_zero (diagEnd bU)).symm)), ?_⟩
    rwa [rankWeight_diagEnd_eq_hammingWeight bU c]

private theorem diagRankCode_single_end_recovery [DecidableEq ι] (bU : Module.Basis ι F U)
    {CH : LinearCode F ι} {r : ℕ} (hloc : HasLocality (CH : Set (ι → F)) r) {u : U} (hu : u ≠ 0) :
    ∃ i : ι, bU.repr u i ≠ 0 ∧
      u ∉ Submodule.span F ({∑ j ∈ Finset.univ.erase i, bU j} : Set U) ∧
      ∃ ψ : Module.End F U, ∀ f ∈ diagRankCode bU CH,
        f u = ψ (f (∑ j ∈ Finset.univ.erase i, bU j)) := by
  classical
  have hrepr : bU.repr u ≠ 0 := fun h0 ↦ hu (bU.repr.injective (h0.trans (map_zero _).symm))
  have hex : ∃ i : ι, bU.repr u i ≠ 0 := by by_contra! hall; exact hrepr (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex; obtain ⟨R, hiR, _, α, hα⟩ := exists_coord_recovery_of_hasLocality hloc i
  let lam : ι → F := fun j ↦ bU.repr u j; let w : U := ∑ j ∈ Finset.univ.erase i, bU j
  have hwi : bU.repr w i = 0 := by
    dsimp only [w]; rw [basisSum_repr_apply, ite_eq_right_iff]
    exact fun h ↦ (Finset.notMem_erase i Finset.univ h).elim
  have hu_not_span : u ∉ Submodule.span F ({w} : Set U) := by
    rw [Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
    have h0 := congr_arg (fun x ↦ bU.repr x i) ha
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hwi, mul_zero] at h0
    exact hi h0.symm
  let ψ : Module.End F U := bU.constr F fun j ↦
    if j = i then 0 else lam j • bU j + (if j ∈ R then (lam i * α j) • bU i else 0)
  refine ⟨i, hi, hu_not_span, ψ, fun f hf ↦ ?_⟩
  rcases mem_diagRankCode_iff.mp hf with ⟨c, hc, rfl⟩
  have hw_eval : diagEnd bU c w = ∑ j ∈ Finset.univ.erase i, c j • bU j := by
    simp only [w, map_sum, diagEnd_apply_basis]
  rw [hw_eval, map_sum]
  have hterm : ∀ j ∈ Finset.univ.erase i, ψ (c j • bU j) =
      (c j * lam j) • bU j + (if j ∈ R then (lam i * (α j * c j)) • bU i else 0) := fun j hj ↦ by
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    rw [map_smul, bU.constr_basis, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, smul_add, smul_smul]
    split_ifs with hjR
    · rw [smul_smul]; congr 2; ring
    · rw [smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hR_sub : R ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun hji ↦ hiR (hji ▸ hj), Finset.mem_univ j⟩
  have hsumR : (∑ j ∈ Finset.univ.erase i, if j ∈ R then (lam i * (α j * c j)) • bU i else 0) =
      (c i * lam i) • bU i := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hR_sub, ← Finset.sum_smul,
      ← Finset.mul_sum, ← hα c hc, mul_comm]
  rw [hsumR, add_comm, diagEnd_apply]
  exact (Finset.add_sum_erase Finset.univ (fun k ↦ (c k * lam k) • bU k) (Finset.mem_univ i)).symm

/-- When `2 ≤ |ι|` and `CH` has Hamming locality `r`, every nonzero `u ∈ U` admits a
`1`-dimensional helper space `span_F {∑_{j ≠ i} bU j}` in `diagRankCode bU CH`. -/
theorem exists_finrank_one_isHelperSpace_diagRankCode (bU : Module.Basis ι F U)
    (hcard : 2 ≤ Fintype.card ι) {CH : LinearCode F ι} {r : ℕ}
    (hloc : HasLocality (CH : Set (ι → F)) r) {u : U} (hu : u ≠ 0) :
    ∃ S : Submodule F U, Module.finrank F S = 1 ∧ IsHelperSpace (diagRankCode bU CH) u S := by
  classical
  have : FiniteDimensional F U := Module.Finite.of_basis bU
  obtain ⟨i, _, hu_span, ψ, hψ⟩ := diagRankCode_single_end_recovery bU hloc hu
  let w : U := ∑ j ∈ Finset.univ.erase i, bU j
  have hw0 : w ≠ 0 := by
    have hpos : 0 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
    intro hw
    have h1 : bU.repr w j₀ = 1 := by
      dsimp only [w]; rw [basisSum_repr_apply, ite_eq_left_iff.mpr fun h ↦ (h hj₀).elim]
    rw [hw, map_zero, Finsupp.zero_apply] at h1; exact one_ne_zero h1.symm
  refine ⟨Submodule.span F {w}, finrank_span_singleton hw0,
    (isHelperSpace_iff_exists_fin_end hu_span).mpr
      ⟨1, fun _ ↦ ⟨w, Submodule.mem_span_singleton_self w⟩, fun _ ↦ ψ, fun f hf ↦ ?_⟩⟩
  rw [Fin.sum_univ_one]; exact hψ f hf

/-- If a Hamming linear code `CH : LinearCode F ι` is locally repairable with locality `r`, then
its diagonal rank-metric code `diagRankCode bU CH` is `1`-rank locally recoverable. -/
theorem lem_locality_Hamming_to_rank (bU : Module.Basis ι F U) {CH : LinearCode F ι} {r : ℕ}
    (hloc : HasLocality (CH : Set (ι → F)) r) :
    IsRankLRC (diagRankCode bU CH) 1 := by
  classical
  have : FiniteDimensional F U := Module.Finite.of_basis bU
  rw [isRankLRC_iff]; intro u hu
  obtain ⟨i, _, hu_span, ψ, hψ⟩ := diagRankCode_single_end_recovery bU hloc hu
  rw [hasRankLocality_iff_exists_end]
  refine ⟨fun _ ↦ ∑ j ∈ Finset.univ.erase i, bU j, fun _ ↦ ψ, ?_, fun f hf ↦ ?_⟩
  · rwa [Set.range_const]
  · rw [Fin.sum_univ_one]; exact hψ f hf

/-- In contrast with coordinate-free rank locality (which always collapses to `1` on `Diag(C_H)`),
the matrix representation of `diagRankCode bU CH` in basis `bU` has Kadhe column locality `r` if
and only if `CH` has Hamming locality `r`. -/
theorem hasLocality_iff_isKadheColumnLRC_diagRankCode [DecidableEq ι] (bU : Module.Basis ι F U)
    (CH : LinearCode F ι) (r : ℕ) :
    HasLocality (CH : Set (ι → F)) r ↔
      IsKadheColumnLRC ((diagRankCode bU CH).map (LinearMap.toMatrix bU bU).toLinearMap) r := by
  have hdiag : ∀ (c : ι → F) (i k : ι),
      LinearMap.toMatrix bU bU (diagEnd bU c) i k = if k = i then c k else 0 := fun c i k ↦ by
    rw [LinearMap.toMatrix_apply, diagEnd_apply_basis, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  rw [LinearCode.hasLocality_iff_forall_eq_zero, isKadheColumnLRC_def]
  refine forall_congr' fun j ↦ exists_congr fun I ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h M hM hcol ↦ ?_, fun h c hc hzero ↦ ?_⟩
  · rcases Submodule.mem_map.mp hM with ⟨f, hf, rfl⟩
    rcases mem_diagRankCode_iff.mp hf with ⟨c, hc, rfl⟩
    have hcj : c j = 0 := h c hc fun k hk ↦ by
      simpa [hdiag c k k] using congr_fun (hcol k hk) k
    ext i; simp [hdiag c i j, hcj]
  · have hM : LinearMap.toMatrix bU bU (diagEnd bU c) ∈
        (diagRankCode bU CH).map (LinearMap.toMatrix bU bU).toLinearMap :=
      Submodule.mem_map_of_mem (mem_diagRankCode_iff.mpr ⟨c, hc, rfl⟩)
    have hcol0 := h _ hM fun k hk ↦ by ext i; simp [hdiag c i k, hzero k hk]
    simpa [hdiag c j j] using congr_fun hcol0 j

end HammingToRank
end Papers.arxiv_2607_24295
