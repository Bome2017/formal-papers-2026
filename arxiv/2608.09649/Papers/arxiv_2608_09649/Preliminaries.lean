module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Moore, "A pyramid with a Ramsey
   base is Ramsey", arXiv:2608.09649v1, https://arxiv.org/abs/2608.09649. Original paper
   copyright (c) 2026 Kenneth Moore, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.EuclideanRamsey.Basic
public import PaperLib.Combinatorics.EuclideanRamsey.Compactness
public import PaperLib.Combinatorics.EuclideanRamsey.Conjectures
public import PaperLib.Combinatorics.EuclideanRamsey.Simplex

/-!
# Preliminaries for Pyramid Euclidean Ramsey Theorem

Metric-space, coordinate-embedding, and classical Euclidean Ramsey preliminaries for
Kenneth Moore, *A pyramid with a Ramsey base is Ramsey* (`arXiv:2608.09649v1`, August 2026).

## Main declarations

- `Papers.arxiv_2608_09649.castLEEmb`: canonical linear isometric zero-padding embedding
  `ℝ^m →ₗᵢ[ℝ] ℝ^n` for `m ≤ n`, with `Papers.arxiv_2608_09649.euclideanArrow_of_dim_le` lifting
  congruence arrows along `m ≤ n`.
- `Papers.arxiv_2608_09649.tripleProdEquiv`: canonical linear isometric equivalence between
  `WithLp 2 (ℝ^{d₁} × WithLp 2 (ℝ^{d₂} × ℝ^{d₃}))` and `ℝ^{d₁ + d₂ + d₃}`.
- `Papers.arxiv_2608_09649.pyramid_of_sphericalRamseyConjecture`,
  `Papers.arxiv_2608_09649.isSpherical_of_subtransitiveRamseyConjecture`,
  `Papers.arxiv_2608_09649.ramsey_conjectures_comparison`: Section 1 classification conjectures
  `Set.SphericalRamseyConjecture` and `Set.SubtransitiveRamseyConjecture` (Conjecture 1.1) and
  their conditional consequences for finite and pyramid configurations.
- `Papers.arxiv_2608_09649.product_isEuclideanRamsey`: EGMRSS Product Theorem (Theorem 2.1).
- `Papers.arxiv_2608_09649.simplex_isEuclideanRamsey`: Frankl–Rödl Simplex Theorem (Theorem 2.2).
- `Papers.arxiv_2608_09649.exists_finite_euclideanArrow_witness`: de Bruijn–Erdős finite witness
  compactness in `ℝ^n` (Lemma 2.3).

## Source correspondence

Corresponds to `pyramids_ramsey.tex`, Sections 1–2:
- Conjecture 1.1: `Set.SphericalRamseyConjecture`, `Set.SubtransitiveRamseyConjecture`,
  `Papers.arxiv_2608_09649.pyramid_of_sphericalRamseyConjecture`,
  `Papers.arxiv_2608_09649.isSpherical_of_subtransitiveRamseyConjecture`,
  `Papers.arxiv_2608_09649.ramsey_conjectures_comparison`.
- Theorem 2.1: `Papers.arxiv_2608_09649.product_isEuclideanRamsey`.
- Theorem 2.2: `Papers.arxiv_2608_09649.simplex_isEuclideanRamsey`.
- Lemma 2.3: `Papers.arxiv_2608_09649.exists_finite_euclideanArrow_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2608_09649

/-! ### 1. Zero-Padding Coordinate Embeddings and Triple `L²` Equivalences -/

/-- Canonical linear isometric zero-padding embedding `ℝ^m →ₗᵢ[ℝ] ℝ^n` for `m ≤ n`. -/
def castLEEmb {m n : ℕ} (h : m ≤ n) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i : Fin n ↦ if hi : i.1 < m then x ⟨i.1, hi⟩ else 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    by_cases hi : i.1 < m
    · simp [hi]
    · simp [hi]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    by_cases hi : i.1 < m
    · simp [hi]
    · simp [hi]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    let emb : Finset (Fin n) := Finset.univ.image (Fin.castLE h)
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ emb →
        (if hi : i.1 < m then x ⟨i.1, hi⟩ else 0) ^ 2 = 0 := by
      intro i _ hi_mem
      have hnot : ¬ i.1 < m := by
        intro hlt
        apply hi_mem
        rw [Finset.mem_image]
        exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hnot]
    rw [← Finset.sum_subset (Finset.subset_univ emb) hzero,
      Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective h hab)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]

/-- Evaluation of `castLEEmb` on embedded indices `Fin.castLE h j`. -/
@[simp]
theorem castLEEmb_apply_castLE {m n : ℕ} (h : m ≤ n)
    (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    castLEEmb h x (Fin.castLE h j) = x j := by
  simp [castLEEmb, j.isLt]

/-- Vanishing of `castLEEmb` on padded tail coordinates `m ≤ i.1`. -/
@[simp]
theorem castLEEmb_apply_of_le {m n : ℕ} (h : m ≤ n)
    (x : EuclideanSpace ℝ (Fin m)) {i : Fin n} (hi : m ≤ i.1) :
    castLEEmb h x i = 0 := by
  have hnot : ¬ i.1 < m := Nat.not_lt.mpr hi
  simp [castLEEmb, hnot]

/-- Canonical linear isometric equivalence identifying
`WithLp 2 (ℝ^{d₁} × WithLp 2 (ℝ^{d₂} × ℝ^{d₃}))` with `ℝ^{d₁ + d₂ + d₃}`. -/
noncomputable def tripleProdEquiv (d₁ d₂ d₃ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
      WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d₁ + d₂ + d₃)) :=
  let eInner : WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
      WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃))) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin (d₂ + d₃))) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.fst, EuclideanSpace.prodEquivSum d₂ d₃ p.snd)
      invFun := fun q ↦ WithLp.toLp 2 (q.fst, (EuclideanSpace.prodEquivSum d₂ d₃).symm q.snd)
      left_inv := fun p ↦ by
        apply (WithLp.equiv 2 _).injective
        ext1
        · rfl
        · exact (EuclideanSpace.prodEquivSum d₂ d₃).symm_apply_apply p.snd
      right_inv := fun q ↦ by
        apply (WithLp.equiv 2 _).injective
        ext1
        · rfl
        · exact (EuclideanSpace.prodEquivSum d₂ d₃).apply_symm_apply q.snd
      map_add' := fun p q ↦ by
        apply (WithLp.equiv 2 _).injective
        ext1
        · rfl
        · exact (EuclideanSpace.prodEquivSum d₂ d₃).map_add p.snd q.snd
      map_smul' := fun c p ↦ by
        apply (WithLp.equiv 2 _).injective
        ext1
        · rfl
        · exact (EuclideanSpace.prodEquivSum d₂ d₃).map_smul c p.snd
      norm_map' := fun p ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        simp [(EuclideanSpace.prodEquivSum d₂ d₃).norm_map] }
  let eSum : EuclideanSpace ℝ (Fin (d₁ + (d₂ + d₃))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d₁ + d₂ + d₃)) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (Fin.cast (Nat.add_assoc d₁ d₂ d₃) i))
      invFun := fun y ↦ WithLp.toLp 2 (fun j ↦ y (Fin.cast (Nat.add_assoc d₁ d₂ d₃).symm j))
      left_inv := fun x ↦ PiLp.ext fun j ↦ by simp
      right_inv := fun y ↦ PiLp.ext fun i ↦ by simp
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by simp
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ by simp
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        exact Fintype.sum_equiv (finCongr (Nat.add_assoc d₁ d₂ d₃)) _ _ fun i ↦ rfl }
  (eInner.trans (EuclideanSpace.prodEquivSum d₁ (d₂ + d₃))).trans eSum

/-- Upward dimension monotonicity of `Set.EuclideanArrow` on ambient spaces `ℝ^m → ℝ^n`
(`m ≤ n`). -/
theorem euclideanArrow_of_dim_le {F : Type*} [PseudoMetricSpace F] {m n r : ℕ}
    (h : m ≤ n) {T : Set F}
    (hm : (Set.univ : Set (EuclideanSpace ℝ (Fin m))).EuclideanArrow r T) :
    (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanArrow r T :=
  hm.of_isometry (castLEEmb h).isometry (Set.subset_univ _)

/-! ### 2. Classification Conjectures and Classical Euclidean Ramsey Theorems -/

/-- Under `Set.SphericalRamseyConjecture`, adding a point outside the affine hull of a finite
Euclidean Ramsey set produces a Euclidean Ramsey set. -/
theorem pyramid_of_sphericalRamseyConjecture
    (hconj : Set.SphericalRamseyConjecture) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Set E} (hB : B.IsEuclideanRamsey) {z : E} (hz : z ∉ affineSpan ℝ B) :
    (insert z B).IsEuclideanRamsey :=
  Set.isEuclideanRamsey_insert_of_sphericalRamseyConjecture hconj hB hz

/-- Under `Set.SubtransitiveRamseyConjecture`, every finite Euclidean Ramsey configuration in a
real inner product space is spherical. -/
theorem isSpherical_of_subtransitiveRamseyConjecture
    (hconj : Set.SubtransitiveRamseyConjecture) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX : X.IsEuclideanRamsey) : X.IsSpherical :=
  ((hconj.isEuclideanRamsey_iff_isSubtransitive hX.finite).mp hX).isSpherical

/-- Characterization of finite Euclidean Ramsey configurations in a real inner product space under
`Set.SphericalRamseyConjecture` and `Set.SubtransitiveRamseyConjecture`. -/
theorem ramsey_conjectures_comparison {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (Set.SphericalRamseyConjecture →
      ∀ X : Set E, X.Finite → (X.IsEuclideanRamsey ↔ X.IsSpherical)) ∧
    (Set.SubtransitiveRamseyConjecture →
      ∀ X : Set E, X.Finite → (X.IsEuclideanRamsey ↔ X.IsSubtransitive)) :=
  ⟨fun hA _ hX ↦ hA.isEuclideanRamsey_iff_isSpherical hX,
   fun hB _ hX ↦ hB.isEuclideanRamsey_iff_isSubtransitive hX⟩

/-- **EGMRSS Product Theorem**: the Euclidean `L²` Cartesian product `A.euclidProd B` of two
Euclidean Ramsey configurations is Euclidean Ramsey. -/
theorem product_isEuclideanRamsey {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {A : Set E} {B : Set F} (hA : A.IsEuclideanRamsey) (hB : B.IsEuclideanRamsey) :
    (A.euclidProd B).IsEuclideanRamsey :=
  hA.euclidProd hB

/-- **Frankl–Rödl Simplex Theorem**: every finite affinely independent configuration in a real
inner product space is Euclidean Ramsey. -/
theorem simplex_isEuclideanRamsey {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS_fin : S.Finite)
    (hS_indep : AffineIndependent ℝ (Subtype.val : S → E)) : S.IsEuclideanRamsey :=
  Set.isEuclideanRamsey_of_affineIndependent hS_fin hS_indep

/-- **De Bruijn–Erdős Finite Witness Lemma**: if `ℝ^n` arrows a finite configuration `T` in `r`
colors, then some finite subset `A ⊆ ℝ^n` already arrows `T` in `r` colors. -/
theorem exists_finite_euclideanArrow_witness {F : Type*} [PseudoMetricSpace F]
    {n r : ℕ} {T : Set F} (hT : T.Finite)
    (h : (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanArrow r T) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Finite ∧ A.EuclideanArrow r T :=
  let ⟨A, _, hAfin, hA⟩ := Set.EuclideanArrow.exists_finite_subset hT h
  ⟨A, hAfin, hA⟩

end Papers.arxiv_2608_09649
