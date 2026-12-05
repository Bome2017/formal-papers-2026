module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Chen, Sebastian Wilcox,
   "Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes", arXiv:2607.18692v1,
   https://arxiv.org/abs/2607.18692v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2607_18692.Complexes

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Geometry-Induced Diagonal Hodge Stars and Soft Witness Support

Formalization of Sections 3 (Definitions 3.5–3.9, Remark 3.10), 4 (Proposition 4.1, Remark 4.2),
and 5 (Remark 5.1) of Chen and Wilcox (*Geometry-Induced Hodge Stars on Rips and Dowker--Rips
Complexes*, `arXiv:2607.18692`), constructing geometry-induced positive simplicial weights on
`AbstractSimplicialComplex` and analyzing soft witness decay rates.

## Main declarations

- **Identity & birth-scale stars**: `identityStar`, `ripsBirthValue`,
  `mem_closedVietorisRips_iff_ripsBirthValue_le`, `birthStar`, `birthAddStar`, `birthInvStar`,
  `birthExpStar`.
- **Euclidean simplex volume & volume stars**: `pointCayleyMengerMatrix`, `pointGramMatrix`,
  `pointCayleyMengerMatrix_det_eq_gram`, `simplexVolume`, `simplexVolume_two_heron`,
  `cayleyMenger_sq_eq_factorial_mul_simplexVolume_sq`, `simplexVolume_three_eq_cayleyMenger`,
  `simplexVolume_eq_affineSimplex_volume`, `simplexVolume_pos_iff`,
  `simplexVolume_eq_zero_iff_not_affineIndependent`, `volumeStar`, `invVolumeStar`.
- **Witness-supported stars**: `measureWitnessStar`, `measureWitnessVolumeStar`, `witnessCount`,
  `countingWitnessStar`, `countingWitnessVolumeStar`, `relWitnessStar`.
- **Soft witness support, asymptotics & caveat**: `witnessSqDistSum`, `softWitnessSupport`,
  `minWitnessSqDist`, `softWitnessStar`, `selfSoftWitnessStar`,
  `tendsto_neg_mul_log_softWitnessSupport`, `minWitnessSqDist_le_of_mem_metricDowker`,
  `PreDowker.minWitnessSqDist_le_of_mem_metricDowker`,
  `sq_lt_minWitnessSqDist_of_mem_metricDowkerRips_notMem_metricDowker`,
  `PreDowker.sq_lt_minWitnessSqDist_of_mem_metricDowkerRips_notMem_metricDowker`,
  `exists_fixed_bandwidth_softWitnessSupport_reversal`.

## Source correspondence

- `paper_hodge_star.tex`, Section 3 (Definitions 3.5–3.9, Remark 3.10), Section 4
  (Proposition 4.1, Remark 4.2), and Section 5 (Remark 5.1).
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2607_18692

open AbstractSimplicialComplex

/-! ### 1. Identity Hodge star -/

section IdentityStar

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- Identity diagonal Hodge star assigning unit weight `1` to every simplex in every degree. -/
def identityStar : ∀ n, K.RealizationCell n → ℝ := K.unitSimplicialWeight

@[simp, grind =]
theorem identityStar_apply (n : ℕ) (c : K.RealizationCell n) : identityStar K n c = 1 :=
  K.unitSimplicialWeight_apply n c

/-- The identity Hodge star is a strictly positive simplicial weight system. -/
theorem isPositiveSimplicialWeight_identityStar :
    K.IsPositiveSimplicialWeight (identityStar K) :=
  K.isPositiveSimplicialWeight_unitSimplicialWeight

end IdentityStar

/-! ### 2. Birth-scale Hodge star -/

section BirthScaleStar

variable {ι Z : Type*} [PseudoMetricSpace Z]

/-- Birth value `max_{u, v ∈ σ} dist (x u) (x v)` for nonempty `σ`, and `0` for `∅`. -/
def ripsBirthValue (x : ι → Z) (σ : Finset ι) : ℝ :=
  if h : σ.Nonempty then (σ ×ˢ σ).sup' (h.product h) (fun p ↦ dist (x p.1) (x p.2)) else 0

theorem ripsBirthValue_def (x : ι → Z) (σ : Finset ι) : ripsBirthValue x σ =
    if h : σ.Nonempty then (σ ×ˢ σ).sup' (h.product h) (fun p ↦ dist (x p.1) (x p.2)) else 0 :=
  rfl

@[simp]
theorem ripsBirthValue_empty (x : ι → Z) : ripsBirthValue x ∅ = 0 := by simp [ripsBirthValue_def]

theorem ripsBirthValue_of_nonempty (x : ι → Z) {σ : Finset ι} (h : σ.Nonempty) :
    ripsBirthValue x σ = (σ ×ˢ σ).sup' (h.product h) (fun p ↦ dist (x p.1) (x p.2)) := by
  simp [ripsBirthValue_def, h]

/-- The birth value `ripsBirthValue x σ` is always nonnegative. -/
theorem ripsBirthValue_nonneg (x : ι → Z) (σ : Finset ι) : 0 ≤ ripsBirthValue x σ := by
  by_cases h : σ.Nonempty
  · obtain ⟨v, hv⟩ := h; rw [ripsBirthValue_of_nonempty x ⟨v, hv⟩]
    have hp : (v, v) ∈ σ ×ˢ σ := Finset.mem_product.mpr ⟨hv, hv⟩
    exact (dist_self (x v)).symm.le.trans (Finset.le_sup' (fun p : ι × ι ↦ dist (x p.1) (x p.2)) hp)
  · simp [ripsBirthValue_def, h]

@[simp]
theorem ripsBirthValue_singleton (x : ι → Z) (v : ι) : ripsBirthValue x {v} = 0 := by
  rw [ripsBirthValue_of_nonempty x (Finset.singleton_nonempty v)]
  refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) ?_
  · simp only [Finset.mem_product, Finset.mem_singleton] at hp; rw [hp.1, hp.2, dist_self]
  · have hp : (v, v) ∈ ({v} : Finset ι) ×ˢ {v} := by simp
    exact (dist_self (x v)).symm.le.trans
      (Finset.le_sup' (fun p : ι × ι ↦ dist (x p.1) (x p.2)) hp)

@[simp]
theorem ripsBirthValue_pair [DecidableEq ι] (x : ι → Z) (u v : ι) :
    ripsBirthValue x {u, v} = dist (x u) (x v) := by
  rw [ripsBirthValue_of_nonempty x (Finset.insert_nonempty u {v})]
  refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) ?_
  · simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2, dist_comm, dist_nonneg]
  · have hp : (u, v) ∈ ({u, v} : Finset ι) ×ˢ {u, v} := by simp
    exact Finset.le_sup' (fun p : ι × ι ↦ dist (x p.1) (x p.2)) hp

/-- Birth values are monotone with respect to inclusion of nonempty simplices. -/
theorem ripsBirthValue_mono (x : ι → Z) {τ σ : Finset ι} (hτ : τ.Nonempty) (hτσ : τ ⊆ σ) :
    ripsBirthValue x τ ≤ ripsBirthValue x σ := by
  rw [ripsBirthValue_of_nonempty x hτ, ripsBirthValue_of_nonempty x (hτ.mono hτσ)]
  exact Finset.sup'_le (hτ.product hτ) _ fun _ hp ↦ Finset.le_sup'
    (fun p : ι × ι ↦ dist (x p.1) (x p.2)) (Finset.product_subset_product hτσ hτσ hp)

/-- Membership in `closedVietorisRips x ε` (for `ε ≥ 0`) iff nonempty and `ripsBirthValue ≤ ε`. -/
theorem mem_closedVietorisRips_iff_ripsBirthValue_le (x : ι → Z) {ε : ℝ} (hε : 0 ≤ ε)
    {σ : Finset ι} : σ ∈ closedVietorisRips x ε ↔ σ.Nonempty ∧ ripsBirthValue x σ ≤ ε := by
  rw [mem_closedVietorisRips_iff hε]; refine and_congr_right fun hσ ↦ ?_
  rw [ripsBirthValue_of_nonempty x hσ, Finset.sup'_le_iff]; simp only [Finset.mem_product]
  exact ⟨fun h p hp ↦ h p.1 hp.1 p.2 hp.2, fun h u hu v hv ↦ h (u, v) ⟨hu, hv⟩⟩

variable (K : AbstractSimplicialComplex ι)

/-- Birth-scale diagonal Hodge star `w_k(σ) = φ (ripsBirthValue x σ.1.1)`. -/
def birthStar (x : ι → Z) (φ : ℝ → ℝ) : ∀ k, K.RealizationCell k → ℝ :=
  fun _ σ ↦ φ (ripsBirthValue x σ.1.1)

@[simp, grind =]
theorem birthStar_apply (x : ι → Z) (φ : ℝ → ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    birthStar K x φ k σ = φ (ripsBirthValue x σ.1.1) := rfl

/-- Any function `φ` positive on `[0, ∞)` induces a strictly positive birth-scale Hodge star. -/
theorem isPositiveSimplicialWeight_birthStar (x : ι → Z) {φ : ℝ → ℝ}
    (hφ : ∀ b : ℝ, 0 ≤ b → 0 < φ b) : K.IsPositiveSimplicialWeight (birthStar K x φ) :=
  fun _ σ ↦ hφ _ (ripsBirthValue_nonneg x σ.1.1)

/-- Additive birth-scale Hodge star `w_k(σ) = b(σ) + η`. -/
def birthAddStar (x : ι → Z) (η : ℝ) : ∀ k, K.RealizationCell k → ℝ :=
  birthStar K x (fun b ↦ b + η)

@[simp, grind =]
theorem birthAddStar_apply (x : ι → Z) (η : ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    birthAddStar K x η k σ = ripsBirthValue x σ.1.1 + η := rfl

/-- For `η > 0`, `birthAddStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_birthAddStar (x : ι → Z) {η : ℝ} (hη : 0 < η) :
    K.IsPositiveSimplicialWeight (birthAddStar K x η) :=
  isPositiveSimplicialWeight_birthStar K x fun _ hb ↦ add_pos_of_nonneg_of_pos hb hη

/-- Inverse birth-scale Hodge star `w_k(σ) = (b(σ) + η)⁻¹`. -/
def birthInvStar (x : ι → Z) (η : ℝ) : ∀ k, K.RealizationCell k → ℝ :=
  birthStar K x (fun b ↦ (b + η)⁻¹)

@[simp, grind =]
theorem birthInvStar_apply (x : ι → Z) (η : ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    birthInvStar K x η k σ = (ripsBirthValue x σ.1.1 + η)⁻¹ := rfl

/-- For `η > 0`, `birthInvStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_birthInvStar (x : ι → Z) {η : ℝ} (hη : 0 < η) :
    K.IsPositiveSimplicialWeight (birthInvStar K x η) :=
  isPositiveSimplicialWeight_birthStar K x fun _ hb ↦ inv_pos.mpr (add_pos_of_nonneg_of_pos hb hη)

/-- Gaussian birth-scale Hodge star `w_k(σ) = exp (-(b(σ)^2 / t))`. -/
def birthExpStar (x : ι → Z) (t : ℝ) : ∀ k, K.RealizationCell k → ℝ :=
  birthStar K x (fun b ↦ Real.exp (-(b ^ 2 / t)))

@[simp, grind =]
theorem birthExpStar_apply (x : ι → Z) (t : ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    birthExpStar K x t k σ = Real.exp (-(ripsBirthValue x σ.1.1 ^ 2 / t)) := rfl

/-- `birthExpStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_birthExpStar (x : ι → Z) (t : ℝ) :
    K.IsPositiveSimplicialWeight (birthExpStar K x t) :=
  isPositiveSimplicialWeight_birthStar K x fun _ _ ↦ Real.exp_pos _

end BirthScaleStar

/-! ### 3. Euclidean simplex volume and volume Hodge stars -/

section SimplexVolumeAndStars

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Bordered `(k + 2) × (k + 2)` Cayley--Menger matrix of an arbitrary point tuple
`pts : Fin (k + 1) → P`, including degenerate tuples. -/
def pointCayleyMengerMatrix {k : ℕ} (pts : Fin (k + 1) → P) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases 0 (fun _ ↦ 1) j)
    (fun i' ↦ Fin.lastCases 1 (fun j' ↦ dist (pts i') (pts j') ^ 2) j) i

@[simp, grind =]
theorem pointCayleyMengerMatrix_castSucc_castSucc {k : ℕ} (pts : Fin (k + 1) → P)
    (i j : Fin (k + 1)) : pointCayleyMengerMatrix pts i.castSucc j.castSucc =
      dist (pts i) (pts j) ^ 2 := by simp [pointCayleyMengerMatrix]

@[simp, grind =]
theorem pointCayleyMengerMatrix_castSucc_last {k : ℕ} (pts : Fin (k + 1) → P) (i : Fin (k + 1)) :
    pointCayleyMengerMatrix pts i.castSucc (Fin.last (k + 1)) = 1 := by
  simp [pointCayleyMengerMatrix]

@[simp, grind =]
theorem pointCayleyMengerMatrix_last_castSucc {k : ℕ} (pts : Fin (k + 1) → P) (j : Fin (k + 1)) :
    pointCayleyMengerMatrix pts (Fin.last (k + 1)) j.castSucc = 1 := by
  simp [pointCayleyMengerMatrix]

@[simp, grind =]
theorem pointCayleyMengerMatrix_last_last {k : ℕ} (pts : Fin (k + 1) → P) :
    pointCayleyMengerMatrix pts (Fin.last (k + 1)) (Fin.last (k + 1)) = 0 := by
  simp [pointCayleyMengerMatrix]

/-- The point Cayley--Menger matrix is symmetric. -/
theorem isSymm_pointCayleyMengerMatrix {k : ℕ} (pts : Fin (k + 1) → P) :
    (pointCayleyMengerMatrix pts).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;>
    refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [dist_comm]

/-- Gram matrix of the edge vectors `pts i.succ -ᵥ pts 0` for any `pts : Fin (k + 1) → P`. -/
def pointGramMatrix {k : ℕ} (pts : Fin (k + 1) → P) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.gram ℝ (fun i : Fin k ↦ pts i.succ -ᵥ pts 0)

theorem pointGramMatrix_def {k : ℕ} (pts : Fin (k + 1) → P) :
    pointGramMatrix pts = Matrix.gram ℝ (fun i : Fin k ↦ pts i.succ -ᵥ pts 0) := rfl

@[simp, grind =]
theorem pointGramMatrix_apply {k : ℕ} (pts : Fin (k + 1) → P) (i j : Fin k) :
    pointGramMatrix pts i j = ⟪pts i.succ -ᵥ pts 0, pts j.succ -ᵥ pts 0⟫ := rfl

/-- The edge-vector Gram matrix `pointGramMatrix pts` is positive semidefinite. -/
theorem posSemidef_pointGramMatrix {k : ℕ} (pts : Fin (k + 1) → P) :
    (pointGramMatrix pts).PosSemidef := Matrix.posSemidef_gram ℝ _

private lemma pointGramMatrix_det_nonneg {k : ℕ} (pts : Fin (k + 1) → P) :
    0 ≤ (pointGramMatrix pts).det := by
  by_cases h : LinearIndependent ℝ (fun i : Fin k ↦ pts i.succ -ᵥ pts 0)
  · exact (Matrix.posDef_gram_iff_linearIndependent.mpr h).det_pos.le
  · rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)] at h
    simpa [pointGramMatrix_def] using (not_ne_iff.mp h).ge

private def splitBoundaryEquiv (k : ℕ) : Fin 2 ⊕ Fin k ≃ Fin (k + 2) where
  toFun
    | Sum.inl 0 => Fin.castSucc 0
    | Sum.inl 1 => Fin.last (k + 1)
    | Sum.inr i => i.succ.castSucc
  invFun := Fin.lastCases (Sum.inl 1) (Fin.cases (Sum.inl 0) Sum.inr)
  left_inv
    | Sum.inl 0 => by dsimp only; rw [Fin.lastCases_castSucc, Fin.cases_zero]
    | Sum.inl 1 => by simp
    | Sum.inr i => by dsimp only; rw [Fin.lastCases_castSucc, Fin.cases_succ]
  right_inv x := by
    refine Fin.lastCases (by simp) (Fin.cases ?_ (fun _ ↦ ?_)) x
    · dsimp only; rw [Fin.lastCases_castSucc, Fin.cases_zero]
    · dsimp only; rw [Fin.lastCases_castSucc, Fin.cases_succ]

/-- For any tuple `pts : Fin (k + 1) → P` (degenerate or nondegenerate), the Cayley--Menger
determinant equals `(-1)^(k + 1) * 2^k` times the edge-vector Gram determinant. -/
theorem pointCayleyMengerMatrix_det_eq_gram {k : ℕ} (pts : Fin (k + 1) → P) :
    (pointCayleyMengerMatrix pts).det = (-1 : ℝ) ^ (k + 1) * 2 ^ k * (pointGramMatrix pts).det := by
  let v : Fin k → V := fun i ↦ pts i.succ -ᵥ pts 0
  let r : Fin k → ℝ := fun i ↦ ‖v i‖ ^ 2
  let B : Matrix (Fin k) (Fin 2) ℝ := Matrix.of fun i a ↦ if a = 0 then -1 else -r i
  let L : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) ℝ := Matrix.fromBlocks 1 0 B 1
  let C₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 0 else 1
  let C₁₂ : Matrix (Fin 2) (Fin k) ℝ := Matrix.of fun a j ↦ if a = 0 then r j else 1
  let C₂₁ : Matrix (Fin k) (Fin 2) ℝ := C₁₂ᵀ
  let C₂₂ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ r i + r j - 2 * ⟪v i, v j⟫
  let C := (pointCayleyMengerMatrix pts).submatrix (splitBoundaryEquiv k) (splitBoundaryEquiv k)
  let z : Fin (k + 1) := 0
  have hC_eq : C = Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂ := by
    ext x y; rcases x with a | i <;> rcases y with b | j
    · fin_cases a <;> fin_cases b
      · change pointCayleyMengerMatrix pts z.castSucc z.castSucc = 0; simp
      · change pointCayleyMengerMatrix pts z.castSucc (Fin.last (k + 1)) = 1; simp
      · change pointCayleyMengerMatrix pts (Fin.last (k + 1)) z.castSucc = 1; simp
      · change pointCayleyMengerMatrix pts (Fin.last (k + 1)) (Fin.last (k + 1)) = 0; simp
    · fin_cases a
      · change pointCayleyMengerMatrix pts z.castSucc j.succ.castSucc = r j
        rw [pointCayleyMengerMatrix_castSucc_castSucc, dist_comm, dist_eq_norm_vsub V]
      · change pointCayleyMengerMatrix pts (Fin.last (k + 1)) j.succ.castSucc = 1
        rw [pointCayleyMengerMatrix_last_castSucc]
    · fin_cases b
      · change pointCayleyMengerMatrix pts i.succ.castSucc z.castSucc = r i
        rw [pointCayleyMengerMatrix_castSucc_castSucc, dist_eq_norm_vsub V]
      · change pointCayleyMengerMatrix pts i.succ.castSucc (Fin.last (k + 1)) = 1
        rw [pointCayleyMengerMatrix_castSucc_last]
    · change pointCayleyMengerMatrix pts i.succ.castSucc j.succ.castSucc =
          r i + r j - 2 * ⟪v i, v j⟫
      rw [pointCayleyMengerMatrix_castSucc_castSucc, dist_eq_norm_vsub V,
        show pts i.succ -ᵥ pts j.succ = v i - v j by simp [v], norm_sub_sq_real]
      dsimp [r]; ring
  have hM_eq : L * C * Lᵀ = Matrix.fromBlocks C₁₁ 0 0 ((-2 : ℝ) • pointGramMatrix pts) := by
    rw [hC_eq, show Lᵀ = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) Bᵀ 0
      (1 : Matrix (Fin k) (Fin k) ℝ) by simp [L, Matrix.fromBlocks_transpose],
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    have h₁₂ : C₁₁ * Bᵀ + C₁₂ = 0 := by
      ext a j; fin_cases a <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, C₁₁, C₁₂, B, Function.swap]
    have h₂₁ : B * C₁₁ + C₂₁ = 0 := by
      ext i b; fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, C₁₁, C₂₁, C₁₂, B, Function.swap]
    have h₂₂ : B * C₁₂ + C₂₂ = (-2 : ℝ) • pointGramMatrix pts := by
      ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, pointGramMatrix_apply, B, C₁₂, C₂₂, v]; norm_num; ring
    rw [h₁₂, h₂₁, Matrix.zero_mul, zero_add, h₂₂]
  have hM_det : (L * C * Lᵀ).det = (pointCayleyMengerMatrix pts).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, show L.det = 1 by simp [L],
      one_mul, mul_one]
    exact Matrix.det_submatrix_equiv_self (splitBoundaryEquiv k) (pointCayleyMengerMatrix pts)
  rw [← hM_det, hM_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_smul,
    Fintype.card_fin]
  simp only [C₁₁, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, one_mul,
    zero_sub]
  rw [← mul_assoc, show (-1 : ℝ) * (-2 : ℝ) ^ k = (-1 : ℝ) ^ (k + 1) * 2 ^ k by
    rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow, pow_succ']; ring]

section RealizationSimplexVolume

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Euclidean `k`-dimensional volume `|σ|_k` of a realization cell `σ` under `x : ι → P`,
defined via the edge-vector Gram determinant so it vanishes identically on degenerate cells. -/
def simplexVolume (x : ι → P) {k : ℕ} (σ : K.RealizationCell k) : ℝ :=
  Real.sqrt (pointGramMatrix (x ∘ σ.vertexEmbedding)).det / (k.factorial : ℝ)

theorem simplexVolume_def (x : ι → P) {k : ℕ} (σ : K.RealizationCell k) :
    simplexVolume K x σ =
      Real.sqrt (pointGramMatrix (x ∘ σ.vertexEmbedding)).det / (k.factorial : ℝ) := rfl

/-- The Euclidean simplex volume is always nonnegative. -/
theorem simplexVolume_nonneg (x : ι → P) {k : ℕ} (σ : K.RealizationCell k) :
    0 ≤ simplexVolume K x σ := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

@[simp]
theorem simplexVolume_zero (x : ι → P) (σ : K.RealizationCell 0) : simplexVolume K x σ = 1 := by
  simp [simplexVolume_def, pointGramMatrix_def, Matrix.det_isEmpty]

@[simp]
theorem simplexVolume_one (x : ι → P) (σ : K.RealizationCell 1) :
    simplexVolume K x σ = dist (x (σ.vertexEmbedding 0)) (x (σ.vertexEmbedding 1)) := by
  rw [simplexVolume_def, pointGramMatrix_def, Matrix.det_unique]
  simp only [Matrix.gram_apply, Fin.default_eq_zero, Fin.succ_zero_eq_one, Function.comp_apply,
    real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, Real.sqrt_sq dist_nonneg, Nat.factorial_one,
    Nat.cast_one, div_one, dist_comm]

/-- Heron's formula for the Euclidean area of any `2`-simplex (triangle), including degenerate
triangles. -/
theorem simplexVolume_two_heron (x : ι → P) (σ : K.RealizationCell 2) :
    let a := dist (x (σ.vertexEmbedding 0)) (x (σ.vertexEmbedding 1))
    let b := dist (x (σ.vertexEmbedding 1)) (x (σ.vertexEmbedding 2))
    let c := dist (x (σ.vertexEmbedding 0)) (x (σ.vertexEmbedding 2))
    let s := (a + b + c) / 2
    simplexVolume K x σ = Real.sqrt (s * (s - a) * (s - b) * (s - c)) := by
  intro a b c s; let e := σ.vertexEmbedding; let g := pointGramMatrix (x ∘ e)
  have h00 : g 0 0 = a ^ 2 := by simp only [g, pointGramMatrix_apply, Function.comp_apply,
    Fin.succ_zero_eq_one, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, a]; rw [dist_comm]
  have h11 : g 1 1 = c ^ 2 := by simp only [g, pointGramMatrix_apply, Function.comp_apply,
    Fin.succ_one_eq_two, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, c]; rw [dist_comm]
  have h01 : g 0 1 = (a ^ 2 + c ^ 2 - b ^ 2) / 2 := by
    have hb : b ^ 2 = a ^ 2 + c ^ 2 - 2 * g 0 1 := by
      dsimp only [a, b, c, g]
      rw [dist_eq_norm_vsub V (x (e 1)), show x (e 1) -ᵥ x (e 2) =
          (x (e 1) -ᵥ x (e 0)) - (x (e 2) -ᵥ x (e 0)) by simp, norm_sub_sq_real,
        ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, dist_comm (x _), dist_comm (x (e 2))]
      simp only [pointGramMatrix_apply, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]; ring
    linarith
  have h10 : g 1 0 = g 0 1 := real_inner_comm _ _
  rw [simplexVolume_def]; change Real.sqrt g.det / ((2 : ℕ).factorial : ℝ) = _
  rw [Matrix.det_fin_two, h00, h11, h10, h01, ← sq]
  have hid : a ^ 2 * c ^ 2 - ((a ^ 2 + c ^ 2 - b ^ 2) / 2) ^ 2 =
      2 ^ 2 * (s * (s - a) * (s - b) * (s - c)) := by dsimp [s]; ring
  rw [hid, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; norm_num [Nat.factorial]

/-- General Cayley--Menger volume identity: the point Cayley--Menger determinant equals
`(-1)^(k + 1) * 2^k * (k! * |σ|_k)^2`. -/
theorem cayleyMenger_sq_eq_factorial_mul_simplexVolume_sq (x : ι → P) {k : ℕ}
    (σ : K.RealizationCell k) :
    (pointCayleyMengerMatrix (x ∘ σ.vertexEmbedding)).det =
      (-1 : ℝ) ^ (k + 1) * 2 ^ k * ((k.factorial : ℝ) * simplexVolume K x σ) ^ 2 := by
  rw [pointCayleyMengerMatrix_det_eq_gram, simplexVolume_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    Real.sq_sqrt (pointGramMatrix_det_nonneg _)]

/-- Three-dimensional Cayley--Menger tetrahedral volume formula for `3`-simplices. -/
theorem simplexVolume_three_eq_cayleyMenger (x : ι → P) (σ : K.RealizationCell 3) :
    simplexVolume K x σ =
      Real.sqrt ((pointCayleyMengerMatrix (x ∘ σ.vertexEmbedding)).det / 288) := by
  have hcm := cayleyMenger_sq_eq_factorial_mul_simplexVolume_sq K x σ
  norm_num [Nat.factorial] at hcm
  rw [show (pointCayleyMengerMatrix (x ∘ σ.vertexEmbedding)).det / 288 = simplexVolume K x σ ^ 2
    by linarith, Real.sqrt_sq (simplexVolume_nonneg K x σ)]

/-- For affinely independent vertices, `simplexVolume` coincides with `Affine.Simplex.volume`. -/
theorem simplexVolume_eq_affineSimplex_volume (x : ι → P) {k : ℕ} (σ : K.RealizationCell k)
    (h : AffineIndependent ℝ (x ∘ σ.vertexEmbedding)) :
    simplexVolume K x σ = (⟨x ∘ σ.vertexEmbedding, h⟩ : Affine.Simplex ℝ P k).volume := by
  let s : Affine.Simplex ℝ P k := ⟨x ∘ σ.vertexEmbedding, h⟩
  rw [simplexVolume_def, show (pointGramMatrix (x ∘ σ.vertexEmbedding)).det =
      ((k.factorial : ℝ) * s.volume) ^ 2 from Affine.Simplex.det_gram_eq_factorial_mul_volume_sq s,
    Real.sqrt_sq (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) s.volume_pos).le,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

private def finSuccEquivNeZero (k : ℕ) : Fin k ≃ {j : Fin (k + 1) // j ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun j := j.1.pred j.2
  left_inv i := Fin.pred_succ i
  right_inv j := Subtype.ext (Fin.succ_pred j.1 j.2)

/-- `simplexVolume` is strictly positive iff the vertices of `σ` are affinely independent. -/
theorem simplexVolume_pos_iff (x : ι → P) {k : ℕ} (σ : K.RealizationCell k) :
    0 < simplexVolume K x σ ↔ AffineIndependent ℝ (x ∘ σ.vertexEmbedding) := by
  rw [simplexVolume_def, div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos k)),
    Real.sqrt_pos, lt_iff_le_and_ne, and_iff_right (pointGramMatrix_det_nonneg _), ne_comm,
    pointGramMatrix_def, Matrix.det_gram_ne_zero_iff_linearIndependent,
    affineIndependent_iff_linearIndependent_vsub ℝ (x ∘ σ.vertexEmbedding) 0]
  exact linearIndependent_equiv' (finSuccEquivNeZero k) rfl

/-- `simplexVolume` vanishes iff the vertices of `σ` fail to be affinely independent. -/
theorem simplexVolume_eq_zero_iff_not_affineIndependent (x : ι → P) {k : ℕ}
    (σ : K.RealizationCell k) :
    simplexVolume K x σ = 0 ↔ ¬ AffineIndependent ℝ (x ∘ σ.vertexEmbedding) := by
  rw [← not_iff_not, not_not, ← simplexVolume_pos_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (simplexVolume_nonneg K x σ) (Ne.symm h), fun h ↦ h.ne'⟩

/-- Direct simplex-volume Hodge star `w_k(σ) = |σ|_k + η`. -/
def volumeStar (x : ι → P) (η : ℝ) : ∀ k, K.RealizationCell k → ℝ :=
  fun _ σ ↦ simplexVolume K x σ + η

@[simp, grind =]
theorem volumeStar_apply (x : ι → P) (η : ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    volumeStar K x η k σ = simplexVolume K x σ + η := rfl

/-- For `η > 0`, `volumeStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_volumeStar (x : ι → P) {η : ℝ} (hη : 0 < η) :
    K.IsPositiveSimplicialWeight (volumeStar K x η) :=
  fun _ σ ↦ add_pos_of_nonneg_of_pos (simplexVolume_nonneg K x σ) hη

/-- Regularization lower bound `η ≤ volumeStar K x η k σ`. -/
theorem le_volumeStar (x : ι → P) (η : ℝ) {k : ℕ} (σ : K.RealizationCell k) :
    η ≤ volumeStar K x η k σ := by
  simpa only [volumeStar_apply, le_add_iff_nonneg_left] using simplexVolume_nonneg K x σ

/-- Inverse simplex-volume Hodge star `w_k(σ) = (|σ|_k + η)⁻¹`. -/
def invVolumeStar (x : ι → P) (η : ℝ) : ∀ k, K.RealizationCell k → ℝ :=
  fun _ σ ↦ (simplexVolume K x σ + η)⁻¹

@[simp, grind =]
theorem invVolumeStar_apply (x : ι → P) (η : ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    invVolumeStar K x η k σ = (simplexVolume K x σ + η)⁻¹ := rfl

/-- For `η > 0`, `invVolumeStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_invVolumeStar (x : ι → P) {η : ℝ} (hη : 0 < η) :
    K.IsPositiveSimplicialWeight (invVolumeStar K x η) :=
  fun _ σ ↦ inv_pos.mpr (add_pos_of_nonneg_of_pos (simplexVolume_nonneg K x σ) hη)

/-- Regularization upper bound `0 < invVolumeStar K x η k σ ≤ η⁻¹` for `η > 0`. -/
theorem invVolumeStar_pos_and_le_inv (x : ι → P) {η : ℝ} (hη : 0 < η) {k : ℕ}
    (σ : K.RealizationCell k) : 0 < invVolumeStar K x η k σ ∧ invVolumeStar K x η k σ ≤ η⁻¹ :=
  ⟨isPositiveSimplicialWeight_invVolumeStar K x hη k σ, inv_anti₀ hη (le_volumeStar K x η σ)⟩

end RealizationSimplexVolume

end SimplexVolumeAndStars

/-! ### 4. Witness-supported Hodge stars -/

section WitnessSupportedStars

open MeasureTheory
open PreDowker (witnessSet witnessSet_anti witnessSet_mono_rel)

section MeasureWitness

variable {ι Y : Type*} [MeasurableSpace Y] (K : AbstractSimplicialComplex ι)

/-- Witness-supported Hodge star `((μ (witnessSet R σ.1.1)).toReal + η) / (denom k σ + δ)`. -/
def measureWitnessStar (μ : Measure Y) (R : ι → Y → Prop) (denom : ∀ k, K.RealizationCell k → ℝ)
    (η δ : ℝ) : ∀ k, K.RealizationCell k → ℝ :=
  fun k σ ↦ ((μ (witnessSet R σ.1.1)).toReal + η) / (denom k σ + δ)

@[simp, grind =]
theorem measureWitnessStar_apply (μ : Measure Y) (R : ι → Y → Prop)
    (denom : ∀ k, K.RealizationCell k → ℝ) (η δ : ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    measureWitnessStar K μ R denom η δ k σ =
      ((μ (witnessSet R σ.1.1)).toReal + η) / (denom k σ + δ) := rfl

/-- For `η, δ > 0` and nonnegative `denom`, `measureWitnessStar` is strictly positive. -/
theorem isPositiveSimplicialWeight_measureWitnessStar (μ : Measure Y) (R : ι → Y → Prop)
    (denom : ∀ k, K.RealizationCell k → ℝ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hdenom : ∀ k σ, 0 ≤ denom k σ) :
    K.IsPositiveSimplicialWeight (measureWitnessStar K μ R denom η δ) := fun k σ ↦
  div_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hη)
    (add_pos_of_nonneg_of_pos (hdenom k σ) hδ)

/-- For a finite witness measure `μ`, `measureWitnessStar` is monotone in `R`. -/
theorem measureWitnessStar_mono_rel (μ : Measure Y) [IsFiniteMeasure μ] {R S : ι → Y → Prop}
    (hRS : ∀ i j, R i j → S i j) (denom : ∀ k, K.RealizationCell k → ℝ) {η δ : ℝ} (hδ : 0 < δ)
    (hdenom : ∀ k σ, 0 ≤ denom k σ) (k : ℕ) (σ : K.RealizationCell k) :
    measureWitnessStar K μ R denom η δ k σ ≤ measureWitnessStar K μ S denom η δ k σ :=
  div_le_div_of_nonneg_right (add_le_add_left (ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono (witnessSet_mono_rel hRS σ.1.1))) η)
    (add_pos_of_nonneg_of_pos (hdenom k σ) hδ).le

/-- Upper bound for `measureWitnessStar` against total witness measure when `μ` is finite. -/
theorem measureWitnessStar_le_univ (μ : Measure Y) [IsFiniteMeasure μ] (R : ι → Y → Prop)
    (denom : ∀ k, K.RealizationCell k → ℝ) {η δ : ℝ} (hδ : 0 < δ)
    (hdenom : ∀ k σ, 0 ≤ denom k σ) (k : ℕ) (σ : K.RealizationCell k) :
    measureWitnessStar K μ R denom η δ k σ ≤ ((μ Set.univ).toReal + η) / (denom k σ + δ) :=
  div_le_div_of_nonneg_right (add_le_add_left (ENNReal.toReal_mono (measure_ne_top μ Set.univ)
    (measure_mono (Set.subset_univ _))) η) (add_pos_of_nonneg_of_pos (hdenom k σ) hδ).le

section EuclideanMeasure

variable {V P : Type*} [LinearOrder ι]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Euclidean-volume specialization of `measureWitnessStar` with denominator `|σ|_k + δ`. -/
def measureWitnessVolumeStar (μ : Measure Y) (R : ι → Y → Prop) (x : ι → P) (η δ : ℝ) :
    ∀ k, K.RealizationCell k → ℝ :=
  measureWitnessStar K μ R (fun _ σ ↦ simplexVolume K x σ) η δ

@[simp, grind =]
theorem measureWitnessVolumeStar_apply (μ : Measure Y) (R : ι → Y → Prop) (x : ι → P)
    (η δ : ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    measureWitnessVolumeStar K μ R x η δ k σ =
      ((μ (witnessSet R σ.1.1)).toReal + η) / (simplexVolume K x σ + δ) := rfl

/-- For `η, δ > 0`, `measureWitnessVolumeStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_measureWitnessVolumeStar (μ : Measure Y) (R : ι → Y → Prop)
    (x : ι → P) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    K.IsPositiveSimplicialWeight (measureWitnessVolumeStar K μ R x η δ) :=
  isPositiveSimplicialWeight_measureWitnessStar K μ R _ hη hδ fun _ σ ↦ simplexVolume_nonneg K x σ

end EuclideanMeasure

end MeasureWitness

section CountingWitness

variable {ι Y : Type*} [Fintype Y]

/-- Number of common witnesses in a finite witness type `Y` for simplex `σ` under `R`. -/
def witnessCount (R : ι → Y → Prop) (σ : Finset ι) : ℕ :=
  let := Classical.propDecidable
  (Finset.univ.filter fun y : Y ↦ y ∈ witnessSet R σ).card

theorem witnessCount_def (R : ι → Y → Prop) (σ : Finset ι) : witnessCount R σ =
    let := Classical.propDecidable; (Finset.univ.filter fun y : Y ↦ y ∈ witnessSet R σ).card :=
  rfl

/-- `witnessCount R σ` is positive iff `σ` has at least one common witness. -/
theorem witnessCount_pos_iff (R : ι → Y → Prop) (σ : Finset ι) :
    0 < witnessCount R σ ↔ (witnessSet R σ).Nonempty := by
  classical
  rw [witnessCount_def, Finset.card_pos]; simp [Finset.Nonempty, Set.Nonempty]

/-- `witnessCount R σ` vanishes iff the witness set of `σ` is empty. -/
theorem witnessCount_eq_zero_iff (R : ι → Y → Prop) (σ : Finset ι) :
    witnessCount R σ = 0 ↔ witnessSet R σ = ∅ := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, witnessCount_pos_iff,
    Set.nonempty_iff_ne_empty]

/-- Every simplex in a Dowker complex has positive witness count. -/
theorem witnessCount_pos_of_mem_dowker {R : ι → Y → Prop} {hcov : ∀ x : ι, ∃ y : Y, R x y}
    {σ : Finset ι} (hσ : σ ∈ dowker R hcov) : 0 < witnessCount R σ :=
  (witnessCount_pos_iff R σ).mpr (mem_dowker_iff.mp hσ).2

/-- Witness counts are antitone in the simplex `σ`. -/
theorem witnessCount_anti (R : ι → Y → Prop) {τ σ : Finset ι} (hτσ : τ ⊆ σ) :
    witnessCount R σ ≤ witnessCount R τ := by
  classical
  exact Finset.card_le_card fun y hy ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, witnessSet_anti hτσ (Finset.mem_filter.mp hy).2⟩

/-- Witness counts are monotone in the relation `R`. -/
theorem witnessCount_mono_rel {R S : ι → Y → Prop} (hRS : ∀ x y, R x y → S x y) (σ : Finset ι) :
    witnessCount R σ ≤ witnessCount S σ := by
  classical
  refine Finset.card_le_card fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact witnessSet_mono_rel hRS σ (Finset.mem_filter.mp hy).2

/-- `witnessCount R σ` is at most the total cardinality of `Y`. -/
theorem witnessCount_le_card (R : ι → Y → Prop) (σ : Finset ι) :
    witnessCount R σ ≤ Fintype.card Y := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Under counting measure, `(Measure.count (witnessSet R σ)).toReal = witnessCount R σ`. -/
theorem measure_count_witnessSet_toReal [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (R : ι → Y → Prop) (σ : Finset ι) :
    (Measure.count (witnessSet R σ)).toReal = (witnessCount R σ : ℝ) := by
  classical
  have hs : ((Finset.univ.filter fun y : Y ↦ y ∈ witnessSet R σ : Finset Y) : Set Y) =
      witnessSet R σ := by ext y; simp
  rw [← hs, Measure.count_apply_finset, ENNReal.toReal_natCast, witnessCount_def]

variable (K : AbstractSimplicialComplex ι)

/-- Witness-counting Hodge star with prescribed nonnegative denominator `denom`. -/
def countingWitnessStar (R : ι → Y → Prop) (denom : ∀ k, K.RealizationCell k → ℝ) (η δ : ℝ) :
    ∀ k, K.RealizationCell k → ℝ :=
  fun k σ ↦ ((witnessCount R σ.1.1 : ℝ) + η) / (denom k σ + δ)

@[simp, grind =]
theorem countingWitnessStar_apply (R : ι → Y → Prop) (denom : ∀ k, K.RealizationCell k → ℝ)
    (η δ : ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    countingWitnessStar K R denom η δ k σ =
      ((witnessCount R σ.1.1 : ℝ) + η) / (denom k σ + δ) := rfl

/-- For `η, δ > 0` and nonnegative `denom`, `countingWitnessStar` is strictly positive. -/
theorem isPositiveSimplicialWeight_countingWitnessStar (R : ι → Y → Prop)
    (denom : ∀ k, K.RealizationCell k → ℝ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hdenom : ∀ k σ, 0 ≤ denom k σ) :
    K.IsPositiveSimplicialWeight (countingWitnessStar K R denom η δ) := fun k σ ↦
  div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hη)
    (add_pos_of_nonneg_of_pos (hdenom k σ) hδ)

/-- `countingWitnessStar` agrees with `measureWitnessStar Measure.count`. -/
theorem countingWitnessStar_eq_measureWitnessStar_count [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (R : ι → Y → Prop) (denom : ∀ k, K.RealizationCell k → ℝ)
    (η δ : ℝ) :
    countingWitnessStar K R denom η δ = measureWitnessStar K Measure.count R denom η δ := by
  ext k σ; simp [measure_count_witnessSet_toReal]

section EuclideanCounting

variable {V P : Type*} [LinearOrder ι]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Euclidean-volume specialization of `countingWitnessStar` using `simplexVolume K x σ + δ`. -/
def countingWitnessVolumeStar (R : ι → Y → Prop) (x : ι → P) (η δ : ℝ) :
    ∀ k, K.RealizationCell k → ℝ :=
  countingWitnessStar K R (fun _ σ ↦ simplexVolume K x σ) η δ

@[simp, grind =]
theorem countingWitnessVolumeStar_apply (R : ι → Y → Prop) (x : ι → P) (η δ : ℝ) (k : ℕ)
    (σ : K.RealizationCell k) :
    countingWitnessVolumeStar K R x η δ k σ =
      ((witnessCount R σ.1.1 : ℝ) + η) / (simplexVolume K x σ + δ) := rfl

/-- For `η, δ > 0`, `countingWitnessVolumeStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_countingWitnessVolumeStar (R : ι → Y → Prop) (x : ι → P)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    K.IsPositiveSimplicialWeight (countingWitnessVolumeStar K R x η δ) :=
  isPositiveSimplicialWeight_countingWitnessStar K R _ hη hδ fun _ σ ↦ simplexVolume_nonneg K x σ

/-- Agreement of `countingWitnessVolumeStar` and `measureWitnessVolumeStar` on count measure. -/
theorem countingWitnessVolumeStar_eq_measureWitnessVolumeStar_count [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (R : ι → Y → Prop) (x : ι → P) (η δ : ℝ) :
    countingWitnessVolumeStar K R x η δ = measureWitnessVolumeStar K Measure.count R x η δ := by
  ext k σ; simp [measure_count_witnessSet_toReal]

end EuclideanCounting

/-- Purely relational witness-supported Hodge star with unit denominator `1`. -/
def relWitnessStar (R : ι → Y → Prop) (η : ℝ) : ∀ k, K.RealizationCell k → ℝ :=
  fun _ σ ↦ ((witnessCount R σ.1.1 : ℝ) + η) / 1

@[simp, grind =]
theorem relWitnessStar_apply (R : ι → Y → Prop) (η : ℝ) (k : ℕ) (σ : K.RealizationCell k) :
    relWitnessStar K R η k σ = (witnessCount R σ.1.1 : ℝ) + η := by simp [relWitnessStar]

/-- For `η > 0`, `relWitnessStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_relWitnessStar (R : ι → Y → Prop) {η : ℝ} (hη : 0 < η) :
    K.IsPositiveSimplicialWeight (relWitnessStar K R η) := fun _ σ ↦ by
  simpa only [relWitnessStar_apply] using add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hη

/-- `relWitnessStar` specializes `countingWitnessStar` with `denom = 0` and `δ = 1`. -/
theorem relWitnessStar_eq_countingWitnessStar (R : ι → Y → Prop) (η : ℝ) :
    relWitnessStar K R η = countingWitnessStar K R (fun _ _ ↦ 0) η 1 := by ext k σ; simp

/-- `relWitnessStar` equals `measureWitnessStar Measure.count` with `denom = 0`, `δ = 1`. -/
theorem relWitnessStar_eq_measureWitnessStar_count [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (R : ι → Y → Prop) (η : ℝ) :
    relWitnessStar K R η = measureWitnessStar K Measure.count R (fun _ _ ↦ 0) η 1 := by
  rw [relWitnessStar_eq_countingWitnessStar, countingWitnessStar_eq_measureWitnessStar_count]

end CountingWitness

end WitnessSupportedStars

/-! ### 5. Soft witness support, soft witness Hodge star, and asymptotic decay rate -/

section SoftWitnessAndAsymptotics

section SoftSupportDefs

variable {ι Y Z : Type*} [PseudoMetricSpace Z]

/-- Sum of squared distances `D(σ, q) = ∑ i ∈ σ, dist (x i) q ^ 2`. -/
def witnessSqDistSum (x : ι → Z) (σ : Finset ι) (q : Z) : ℝ := ∑ i ∈ σ, dist (x i) q ^ 2

@[simp, grind =]
theorem witnessSqDistSum_apply (x : ι → Z) (σ : Finset ι) (q : Z) :
    witnessSqDistSum x σ q = ∑ i ∈ σ, dist (x i) q ^ 2 := rfl

/-- `witnessSqDistSum` is always nonnegative. -/
theorem witnessSqDistSum_nonneg (x : ι → Z) (σ : Finset ι) (q : Z) :
    0 ≤ witnessSqDistSum x σ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `witnessSqDistSum` is monotone under simplex inclusion. -/
theorem witnessSqDistSum_mono (x : ι → Z) {τ σ : Finset ι} (hτσ : τ ⊆ σ) (q : Z) :
    witnessSqDistSum x τ q ≤ witnessSqDistSum x σ q :=
  Finset.sum_le_sum_of_subset_of_nonneg hτσ fun _ _ _ ↦ sq_nonneg _

variable [Fintype Y]

/-- Soft witness support `s_t(σ; Y) = ∑ j : Y, exp (-(D(σ, y j) / t))`. -/
def softWitnessSupport (x : ι → Z) (y : Y → Z) (t : ℝ) (σ : Finset ι) : ℝ :=
  ∑ j : Y, Real.exp (-(witnessSqDistSum x σ (y j) / t))

@[simp, grind =]
theorem softWitnessSupport_apply (x : ι → Z) (y : Y → Z) (t : ℝ) (σ : Finset ι) :
    softWitnessSupport x y t σ = ∑ j : Y, Real.exp (-(witnessSqDistSum x σ (y j) / t)) := rfl

/-- `softWitnessSupport` is always nonnegative. -/
theorem softWitnessSupport_nonneg (x : ι → Z) (y : Y → Z) (t : ℝ) (σ : Finset ι) :
    0 ≤ softWitnessSupport x y t σ := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- When `Y` is nonempty, `softWitnessSupport` is strictly positive. -/
theorem softWitnessSupport_pos [Nonempty Y] (x : ι → Z) (y : Y → Z) (t : ℝ) (σ : Finset ι) :
    0 < softWitnessSupport x y t σ :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Soft witness support is monotone increasing in positive bandwidth `t`. -/
theorem softWitnessSupport_mono_bandwidth (x : ι → Z) (y : Y → Z) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht : t₁ ≤ t₂) (σ : Finset ι) :
    softWitnessSupport x y t₁ σ ≤ softWitnessSupport x y t₂ σ :=
  Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (witnessSqDistSum_nonneg x σ (y j)) ht₁ ht))

variable [Nonempty Y]

/-- Minimum squared-distance defect `D*(σ) = min_{y ∈ Y} D(σ, y)` over nonempty finite `Y`. -/
def minWitnessSqDist (x : ι → Z) (y : Y → Z) (σ : Finset ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Y ↦ witnessSqDistSum x σ (y j))

theorem minWitnessSqDist_def (x : ι → Z) (y : Y → Z) (σ : Finset ι) : minWitnessSqDist x y σ =
    Finset.univ.inf' Finset.univ_nonempty (fun j : Y ↦ witnessSqDistSum x σ (y j)) := rfl

/-- `minWitnessSqDist` is always nonnegative. -/
theorem minWitnessSqDist_nonneg (x : ι → Z) (y : Y → Z) (σ : Finset ι) :
    0 ≤ minWitnessSqDist x y σ :=
  (Finset.le_inf'_iff _ _).mpr fun j _ ↦ witnessSqDistSum_nonneg x σ (y j)

/-- `minWitnessSqDist x y σ` is at most `witnessSqDistSum x σ (y j)` for every `j : Y`. -/
theorem minWitnessSqDist_le (x : ι → Z) (y : Y → Z) (σ : Finset ι) (j : Y) :
    minWitnessSqDist x y σ ≤ witnessSqDistSum x σ (y j) := Finset.inf'_le _ (Finset.mem_univ j)

/-- `a ≤ minWitnessSqDist x y σ` iff `a ≤ witnessSqDistSum x σ (y j)` for all `j : Y`. -/
theorem le_minWitnessSqDist_iff (x : ι → Z) (y : Y → Z) (σ : Finset ι) (a : ℝ) :
    a ≤ minWitnessSqDist x y σ ↔ ∀ j : Y, a ≤ witnessSqDistSum x σ (y j) := by
  rw [minWitnessSqDist_def, Finset.le_inf'_iff]; simp

/-- Some witness `j₀ : Y` achieves `minWitnessSqDist x y σ`. -/
theorem exists_minWitnessSqDist_eq (x : ι → Z) (y : Y → Z) (σ : Finset ι) :
    ∃ j₀ : Y, minWitnessSqDist x y σ = witnessSqDistSum x σ (y j₀) :=
  let ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Y ↦ witnessSqDistSum x σ (y j))
  ⟨j₀, hj₀⟩

/-- `minWitnessSqDist x y σ < a` iff some witness `j : Y` has `witnessSqDistSum x σ (y j) < a`. -/
theorem minWitnessSqDist_lt_iff (x : ι → Z) (y : Y → Z) (σ : Finset ι) (a : ℝ) :
    minWitnessSqDist x y σ < a ↔ ∃ j : Y, witnessSqDistSum x σ (y j) < a := by
  rw [minWitnessSqDist_def, Finset.inf'_lt_iff]; simp

end SoftSupportDefs

section SoftWitnessStars

variable {ι V P : Type*} [LinearOrder ι]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable (K : AbstractSimplicialComplex ι)

/-- Soft witness Hodge star `w_k^{soft}(σ) = (s_t(σ; Y) + η) / (|σ|_k + δ)`. -/
def softWitnessStar {Y : Type*} [Fintype Y] (x : ι → P) (y : Y → P) (t η δ : ℝ) :
    ∀ k, K.RealizationCell k → ℝ :=
  fun _ σ ↦ (softWitnessSupport x y t σ.1.1 + η) / (simplexVolume K x σ + δ)

@[simp, grind =]
theorem softWitnessStar_apply {Y : Type*} [Fintype Y] (x : ι → P) (y : Y → P) (t η δ : ℝ)
    (k : ℕ) (σ : K.RealizationCell k) : softWitnessStar K x y t η δ k σ =
      (softWitnessSupport x y t σ.1.1 + η) / (simplexVolume K x σ + δ) := rfl

/-- For `η, δ > 0`, `softWitnessStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_softWitnessStar {Y : Type*} [Fintype Y] (x : ι → P)
    (y : Y → P) (t : ℝ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    K.IsPositiveSimplicialWeight (softWitnessStar K x y t η δ) :=
  fun _ σ ↦ div_pos (add_pos_of_nonneg_of_pos (softWitnessSupport_nonneg x y t σ.1.1) hη)
    (add_pos_of_nonneg_of_pos (simplexVolume_nonneg K x σ) hδ)

/-- Regularization lower bound `η / (|σ|_k + δ) ≤ w_k^{soft}(σ)` for `δ > 0`. -/
theorem div_le_softWitnessStar {Y : Type*} [Fintype Y] (x : ι → P) (y : Y → P) (t η : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (σ : K.RealizationCell k) :
    η / (simplexVolume K x σ + δ) ≤ softWitnessStar K x y t η δ k σ :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_left (softWitnessSupport_nonneg x y t σ.1.1))
    (add_pos_of_nonneg_of_pos (simplexVolume_nonneg K x σ) hδ).le

/-- Strict regularization lower bound `η / (|σ|_k + δ) < w_k^{soft}(σ)` for nonempty `Y`. -/
theorem div_lt_softWitnessStar {Y : Type*} [Fintype Y] [Nonempty Y] (x : ι → P) (y : Y → P)
    (t η : ℝ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (σ : K.RealizationCell k) :
    η / (simplexVolume K x σ + δ) < softWitnessStar K x y t η δ k σ :=
  div_lt_div_of_pos_right (lt_add_of_pos_left η (softWitnessSupport_pos x y t σ.1.1))
    (add_pos_of_nonneg_of_pos (simplexVolume_nonneg K x σ) hδ)

/-- Regularization upper bound `w_k^{soft}(σ) ≤ (s_t(σ; Y) + η) / δ` for `η ≥ 0`, `δ > 0`. -/
theorem softWitnessStar_le_div_delta {Y : Type*} [Fintype Y] (x : ι → P) (y : Y → P) (t : ℝ)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ) {k : ℕ} (σ : K.RealizationCell k) :
    softWitnessStar K x y t η δ k σ ≤ (softWitnessSupport x y t σ.1.1 + η) / δ :=
  div_le_div_of_nonneg_left (add_nonneg (softWitnessSupport_nonneg x y t σ.1.1) hη) hδ
    (le_add_of_nonneg_left (simplexVolume_nonneg K x σ))

/-- Self-witness specialization `Y = ι`, `y = x` of `softWitnessStar`. -/
def selfSoftWitnessStar [Fintype ι] (x : ι → P) (t η δ : ℝ) : ∀ k, K.RealizationCell k → ℝ :=
  softWitnessStar K x x t η δ

@[simp, grind =]
theorem selfSoftWitnessStar_apply [Fintype ι] (x : ι → P) (t η δ : ℝ) (k : ℕ)
    (σ : K.RealizationCell k) : selfSoftWitnessStar K x t η δ k σ =
      (softWitnessSupport x x t σ.1.1 + η) / (simplexVolume K x σ + δ) := rfl

/-- For `η, δ > 0`, `selfSoftWitnessStar` is a strictly positive simplicial weight. -/
theorem isPositiveSimplicialWeight_selfSoftWitnessStar [Fintype ι] (x : ι → P) (t : ℝ)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : K.IsPositiveSimplicialWeight
      (selfSoftWitnessStar K x t η δ) := isPositiveSimplicialWeight_softWitnessStar K x x t hη hδ

end SoftWitnessStars

section WitnessAsymptotics

variable {ι Y Z : Type*} [PseudoMetricSpace Z] [Fintype Y] [Nonempty Y]

/-- Lower bound `exp (-(D*(σ) / t)) ≤ s_t(σ; Y)` from the minimizing witness term. -/
theorem exp_neg_minWitnessSqDist_div_le_softWitnessSupport (x : ι → Z) (y : Y → Z) (t : ℝ)
    (σ : Finset ι) : Real.exp (-(minWitnessSqDist x y σ / t)) ≤ softWitnessSupport x y t σ := by
  obtain ⟨j₀, hj₀⟩ := exists_minWitnessSqDist_eq x y σ; rw [hj₀, softWitnessSupport_apply]
  exact Finset.single_le_sum (f := fun j : Y ↦ Real.exp (-(witnessSqDistSum x σ (y j) / t)))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)

/-- Upper bound `s_t(σ; Y) ≤ |Y| * exp (-(D*(σ) / t))` for nonnegative bandwidth `t ≥ 0`. -/
theorem softWitnessSupport_le_card_mul_exp (x : ι → Z) (y : Y → Z) {t : ℝ} (ht : 0 ≤ t)
    (σ : Finset ι) : softWitnessSupport x y t σ ≤
      (Fintype.card Y : ℝ) * Real.exp (-(minWitnessSqDist x y σ / t)) := by
  rw [softWitnessSupport_apply]
  exact (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right (minWitnessSqDist_le x y σ j) ht))).trans_eq (by simp)

/-- Logarithmic lower bound `D*(σ) - t * log |Y| ≤ -t * log s_t(σ; Y)` for `t > 0`. -/
theorem minWitnessSqDist_sub_mul_log_card_le (x : ι → Z) (y : Y → Z) {t : ℝ} (ht : 0 < t)
    (σ : Finset ι) : minWitnessSqDist x y σ - t * Real.log (Fintype.card Y) ≤
      -t * Real.log (softWitnessSupport x y t σ) := by
  have hlog : Real.log (softWitnessSupport x y t σ) ≤
      Real.log (Fintype.card Y) - minWitnessSqDist x y σ / t := by
    refine (Real.log_le_log (softWitnessSupport_pos x y t σ)
      (softWitnessSupport_le_card_mul_exp x y ht.le σ)).trans_eq ?_
    rw [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_pos _).ne',
      Real.log_exp, sub_eq_add_neg]
  have hmul := mul_le_mul_of_nonneg_left hlog ht.le
  rw [mul_sub, mul_div_cancel₀ _ ht.ne'] at hmul; linarith

/-- Logarithmic upper bound `-t * log s_t(σ; Y) ≤ D*(σ)` for `t > 0`. -/
theorem neg_mul_log_softWitnessSupport_le (x : ι → Z) (y : Y → Z) {t : ℝ} (ht : 0 < t)
    (σ : Finset ι) : -t * Real.log (softWitnessSupport x y t σ) ≤ minWitnessSqDist x y σ := by
  have hmul := mul_le_mul_of_nonneg_left ((Real.log_exp _).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) (exp_neg_minWitnessSqDist_div_le_softWitnessSupport x y t σ)))
    ht.le
  rw [mul_neg, mul_div_cancel₀ _ ht.ne'] at hmul; linarith

/-- Asymptotic small-bandwidth decay rate: `lim_{t → 0⁺} (-t * log s_t(σ; Y)) = D*(σ)`. -/
theorem tendsto_neg_mul_log_softWitnessSupport (x : ι → Z) (y : Y → Z) (σ : Finset ι) :
    Tendsto (fun t ↦ -t * Real.log (softWitnessSupport x y t σ))
      (𝓝[>] 0) (𝓝 (minWitnessSqDist x y σ)) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlow : Tendsto (fun t ↦ minWitnessSqDist x y σ - t * Real.log (Fintype.card Y))
      (𝓝[>] 0) (𝓝 (minWitnessSqDist x y σ)) := by
    simpa only [zero_mul, sub_zero] using
      tendsto_const_nhds.sub (hid.mul_const (Real.log (Fintype.card Y)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun _ ht ↦ minWitnessSqDist_sub_mul_log_card_le x y ht σ)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ neg_mul_log_softWitnessSupport_le x y ht σ)

end WitnessAsymptotics

end SoftWitnessAndAsymptotics

section WitnessSeparationAndCaveat

open PreDowker (witnessSet mem_witnessSet_iff metricRel metricRel_iff)

private lemma witnessSqDistSum_le_of_mem_witnessSet {ι Y Z : Type*} [PseudoMetricSpace Z]
    {x : ι → Z} {y : Y → Z} {ε : ℝ} {σ : Finset ι} {j₀ : Y}
    (hj₀ : j₀ ∈ witnessSet (metricRel x y ε) σ) :
    witnessSqDistSum x σ (y j₀) ≤ (σ.card : ℝ) * ε ^ 2 :=
  (Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ dist_nonneg
    (by simpa [metricRel_iff] using (mem_witnessSet_iff.mp hj₀) i hi) 2).trans_eq (by simp)

private lemma witnessSqDistSum_gt_of_notMem_witnessSet {ι Y Z : Type*} [PseudoMetricSpace Z]
    {x : ι → Z} {y : Y → Z} {ε : ℝ} (hε : 0 ≤ ε) {σ : Finset ι} {j : Y}
    (hnot : j ∉ witnessSet (metricRel x y ε) σ) :
    ε ^ 2 < witnessSqDistSum x σ (y j) := by
  rw [mem_witnessSet_iff] at hnot; push Not at hnot; obtain ⟨i, hi, hgt⟩ := hnot
  simp only [metricRel_iff, not_le] at hgt
  exact (pow_lt_pow_left₀ hgt hε (by decide : 2 ≠ 0)).trans_le
    (Finset.single_le_sum (fun u _ ↦ sq_nonneg (dist (x u) (y j))) hi)

section WitnessSeparation

variable {ι Y Z : Type*} [PseudoMetricSpace Z] [Fintype Y] [Nonempty Y]

/-- Decay-rate upper bound: if `σ ∈ D_ε(X, Y)`, then `D*(σ) ≤ #σ * ε^2`. -/
theorem minWitnessSqDist_le_of_mem_metricDowker {x : ι → Z} {y : Y → Z} {ε : ℝ}
    {hcov : ∀ i : ι, ∃ j : Y, dist (x i) (y j) ≤ ε} {σ : Finset ι}
    (hσ : σ ∈ metricDowker x y ε hcov) : minWitnessSqDist x y σ ≤ (σ.card : ℝ) * ε ^ 2 :=
  let ⟨_, j₀, hj₀⟩ := mem_dowker_iff.mp hσ
  (minWitnessSqDist_le x y σ j₀).trans (witnessSqDistSum_le_of_mem_witnessSet hj₀)

/-- Decay-rate lower bound: if `σ ∈ DR_ε(X, Y) \ D_ε(X, Y)`, then `ε^2 < D*(σ)`. -/
theorem sq_lt_minWitnessSqDist_of_mem_metricDowkerRips_notMem_metricDowker
    {x : ι → Z} {y : Y → Z} {ε : ℝ} {hcov : ∀ i : ι, ∃ j : Y, dist (x i) (y j) ≤ ε}
    {σ : Finset ι} (hDR : σ ∈ metricDowkerRips x y ε hcov)
    (hnotD : σ ∉ metricDowker x y ε hcov) : ε ^ 2 < minWitnessSqDist x y σ := by
  obtain ⟨hσne, _⟩ := mem_dowkerRips_iff.mp hDR
  obtain ⟨_, hj₀⟩ := hcov hσne.choose
  obtain ⟨j_min, hj_min⟩ := exists_minWitnessSqDist_eq x y σ
  exact hj_min ▸ witnessSqDistSum_gt_of_notMem_witnessSet (dist_nonneg.trans hj₀) fun hw ↦
    hnotD (mem_dowker_iff.mpr ⟨hσne, ⟨j_min, hw⟩⟩)

end WitnessSeparation

section FixedBandwidthCaveat

private def r2Pt (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then p.1 else p.2

private lemma dist_sq_r2Pt (p q : ℝ × ℝ) :
    dist (r2Pt p) (r2Pt q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [r2Pt, Real.dist_eq, sq_abs]

private lemma dist_r2Pt_le_one {p q : ℝ × ℝ} (h : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1) :
    dist (r2Pt p) (r2Pt q) ≤ 1 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_r2Pt]; exact Real.sqrt_le_one.mpr h

private lemma witnessSqDistSum_triple {ι Z : Type*} [PseudoMetricSpace Z] [DecidableEq ι]
    (x : ι → Z) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q : Z) :
    witnessSqDistSum x {a, b, c} q = dist (x a) q ^ 2 + dist (x b) q ^ 2 + dist (x c) q ^ 2 := by
  simp [witnessSqDistSum_apply, Finset.sum_insert, hab, hac, hbc, add_assoc]

private def caveatX : Fin 6 → ℝ × ℝ
  | 0 => (-1 / 2, 0) | 1 => (0, 11 / 10) | 2 => (1 / 2, 0)
  | 3 => (11, 0) | 4 => (9, 0) | 5 => (10, 1)

private def caveatY : Fin 4 → ℝ × ℝ
  | 0 => (-3 / 5, 1 / 2) | 1 => (3 / 5, 1 / 2) | 2 => (0, 0) | 3 => (10, 0)

/-- Fixed-bandwidth reversal caveat: at `t = 1` and `ε = 1`, there exist finite planar clouds
`X, Y ⊂ ℝ²`, a Dowker triangle `σ₁ ∈ D_ε(X, Y)`, and a flagified-only triangle
`σ₂ ∈ DR_ε(X, Y) \ D_ε(X, Y)` with `s_t(σ₁; Y) < s_t(σ₂; Y)` and `D*(σ₂) < D*(σ₁)`. -/
theorem exists_fixed_bandwidth_softWitnessSupport_reversal :
    ∃ (m n : ℕ) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
      (y : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (ε t : ℝ)
      (hcov : ∀ i : Fin (m + 1), ∃ j : Fin (n + 1), dist (x i) (y j) ≤ ε)
      (σ₁ σ₂ : Finset (Fin (m + 1))), 0 ≤ ε ∧ 0 < t ∧ σ₁ ∈ metricDowker x y ε hcov ∧
      σ₂ ∈ metricDowkerRips x y ε hcov ∧ σ₂ ∉ metricDowker x y ε hcov ∧
      softWitnessSupport x y t σ₁ < softWitnessSupport x y t σ₂ ∧
      minWitnessSqDist x y σ₂ < minWitnessSqDist x y σ₁ := by
  let x : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun i ↦ r2Pt (caveatX i)
  let y : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun j ↦ r2Pt (caveatY j)
  let wit : Fin 6 → Fin 4 | 0 => 2 | 1 => 0 | 2 => 2 | _ => 3
  have hcov : ∀ i : Fin 6, ∃ j : Fin 4, dist (x i) (y j) ≤ 1 := fun i ↦
    ⟨wit i, dist_r2Pt_le_one (by fin_cases i <;> dsimp [caveatX, caveatY, wit] <;> norm_num)⟩
  let σ₁ : Finset (Fin 6) := {3, 4, 5}
  let σ₂ : Finset (Fin 6) := {0, 1, 2}
  have hσ₁_mem : σ₁ ∈ metricDowker x y 1 hcov := mem_dowker_iff.mpr ⟨by simp [σ₁], ⟨3, fun u hu ↦ by
    rcases (by simpa [σ₁] using hu : u = 3 ∨ u = 4 ∨ u = 5) with rfl | rfl | rfl <;>
      exact dist_r2Pt_le_one (by dsimp [caveatX, caveatY]; norm_num)⟩⟩
  have hσ₂_DR : σ₂ ∈ metricDowkerRips x y 1 hcov := by
    refine mem_dowkerRips_iff.mpr ⟨by simp [σ₂], fun u hu v hv huv ↦ ?_⟩
    let w : Fin 6 → Fin 6 → Fin 4 | 0, 1 | 1, 0 => 0 | 0, 2 | 2, 0 => 2 | _, _ => 1
    refine ⟨w u v, dist_r2Pt_le_one ?_, dist_r2Pt_le_one ?_⟩ <;>
      · rcases (by simpa [σ₂] using hu : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;>
          rcases (by simpa [σ₂] using hv : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
          first | exact absurd rfl huv | (dsimp [caveatX, caveatY, w]; norm_num)
  have hσ₂_notD : σ₂ ∉ metricDowker x y 1 hcov := fun hmem ↦ by
    obtain ⟨_, j, hj⟩ := mem_dowker_iff.mp hmem
    let bad : Fin 4 → Fin 6 | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 0
    refine not_lt_of_ge ((mem_witnessSet_iff.mp hj) (bad j) (by fin_cases j <;> simp [σ₂, bad])) ?_
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_r2Pt]; exact Real.lt_sqrt_of_sq_lt
      (by simpa using by fin_cases j <;> dsimp [caveatX, caveatY, bad] <;> norm_num)
  have hD₁_sum3 : witnessSqDistSum x σ₁ (y 3) = 3 := by
    rw [witnessSqDistSum_triple x (by decide) (by decide) (by decide)]
    simp only [x, y, dist_sq_r2Pt, caveatX, caveatY]; norm_num
  have hD₁_other (j : Fin 4) (hj : j ≠ 3) : 192 ≤ witnessSqDistSum x σ₁ (y j) := by
    dsimp only [σ₁]; rw [witnessSqDistSum_triple x (by decide) (by decide) (by decide)]
    simp only [x, y, dist_sq_r2Pt]
    fin_cases j <;> first | exact absurd rfl hj | (dsimp [caveatX, caveatY]; norm_num)
  have hD₁_ge : 3 ≤ minWitnessSqDist x y σ₁ := (le_minWitnessSqDist_iff ..).mpr fun j ↦
    if hj : j = 3 then hj ▸ hD₁_sum3.ge else le_trans (by norm_num) (hD₁_other j hj)
  have hD₂_sum2 : witnessSqDistSum x σ₂ (y 2) = 171 / 100 := by
    rw [witnessSqDistSum_triple x (by decide) (by decide) (by decide)]
    simp only [x, y, dist_sq_r2Pt, caveatX, caveatY]; norm_num
  have hterm (j : Fin 4) (hj : j ≠ 3) :
      Real.exp (-(witnessSqDistSum x σ₁ (y j) / 1)) ≤ (1 / 190 : ℝ) * Real.exp (-3) := by
    rw [div_one]; refine (Real.exp_le_exp.mpr (neg_le_neg (hD₁_other j hj))).trans ?_
    rw [show Real.exp (-192) = Real.exp (-189) * Real.exp (-3) by rw [← Real.exp_add]; norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp 189))
  have hs₁_le : softWitnessSupport x y 1 σ₁ ≤ (193 / 190 : ℝ) * Real.exp (-3) := by
    have h3 : witnessSqDistSum x σ₁ (y 3) / 1 = 3 := by rw [div_one, hD₁_sum3]
    rw [softWitnessSupport_apply, Fin.sum_univ_four, h3]
    linarith [hterm 0 (by decide), hterm 1 (by decide), hterm 2 (by decide)]
  have hs₂_gt : Real.exp (-(171 / 100)) < softWitnessSupport x y 1 σ₂ := by
    have h2 : witnessSqDistSum x σ₂ (y 2) / 1 = 171 / 100 := by rw [div_one, hD₂_sum2]
    rw [softWitnessSupport_apply, Fin.sum_univ_four, h2]
    linarith [Real.exp_pos (-(witnessSqDistSum x σ₂ (y 0) / 1)),
      Real.exp_pos (-(witnessSqDistSum x σ₂ (y 1) / 1)),
      Real.exp_pos (-(witnessSqDistSum x σ₂ (y 3) / 1))]
  have hcmp : (193 / 190 : ℝ) * Real.exp (-3) < Real.exp (-(171 / 100)) := by
    have h1 := mul_lt_mul_of_pos_right ((by norm_num : (193 / 190 : ℝ) < 229 / 100).trans_le
      (le_trans (by norm_num) (Real.add_one_le_exp (129 / 100)))) (Real.exp_pos (-3))
    rwa [← Real.exp_add, show (129 / 100 : ℝ) + -3 = -(171 / 100) by norm_num] at h1
  exact ⟨5, 3, x, y, 1, 1, hcov, σ₁, σ₂, zero_le_one, zero_lt_one, hσ₁_mem, hσ₂_DR, hσ₂_notD,
    hs₁_le.trans_lt (hcmp.trans hs₂_gt), (minWitnessSqDist_le x y σ₂ 2).trans_lt (by linarith)⟩

end FixedBandwidthCaveat

namespace PreDowker

/-- Decay-rate upper bound in `PreDowker`: `D*(σ) ≤ #σ * ε^2` on `D_ε`. -/
theorem minWitnessSqDist_le_of_mem_metricDowker {ι Y Z : Type*} [PseudoMetricSpace Z]
    [Fintype Y] [Nonempty Y] {x : ι → Z} {y : Y → Z} {ε : ℝ} {σ : Finset ι}
    (hσ : σ ∈ metricDowker x y ε) :
    minWitnessSqDist x y σ ≤ (σ.card : ℝ) * ε ^ 2 :=
  let ⟨_, j₀, hj₀⟩ := mem_dowker_iff.mp hσ
  (minWitnessSqDist_le x y σ j₀).trans (witnessSqDistSum_le_of_mem_witnessSet hj₀)

/-- Decay-rate lower bound in `PreDowker`: `ε^2 < D*(σ)` on `DR_ε \ D_ε`. -/
theorem sq_lt_minWitnessSqDist_of_mem_metricDowkerRips_notMem_metricDowker
    {ι Y Z : Type*} [PseudoMetricSpace Z] [Fintype Y] [Nonempty Y]
    {x : ι → Z} {y : Y → Z} {ε : ℝ} {σ : Finset ι}
    (hDR : σ ∈ dowkerRips (metricRel x y ε)) (hnotD : σ ∉ metricDowker x y ε) :
    ε ^ 2 < minWitnessSqDist x y σ := by
  obtain ⟨hσne, hact, _⟩ := mem_dowkerRips_iff.mp hDR
  obtain ⟨_, hj₀⟩ := hact hσne.choose hσne.choose_spec
  obtain ⟨j_min, hj_min⟩ := exists_minWitnessSqDist_eq x y σ
  exact hj_min ▸ witnessSqDistSum_gt_of_notMem_witnessSet
    (dist_nonneg.trans (metricRel_iff.mp hj₀)) fun hw ↦
      hnotD (mem_dowker_iff.mpr ⟨hσne, ⟨j_min, hw⟩⟩)

end PreDowker

end WitnessSeparationAndCaveat

end Papers.arxiv_2607_18692
