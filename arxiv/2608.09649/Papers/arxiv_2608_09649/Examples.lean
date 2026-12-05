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

public import Papers.arxiv_2608_09649.Pyramid

/-!
# Concrete Examples and Sharpness Witnesses

Concrete geometric applications and sharpness witnesses for Kenneth Moore,
*A pyramid with a Ramsey base is Ramsey* (`arXiv:2608.09649v1`, August 2026):

## Main declarations

- `Papers.arxiv_2608_09649.unitSquare2D`,
  `Papers.arxiv_2608_09649.isEuclideanRamsey_unitSquare2D`: the 4-vertex unit square in `ℝ²`,
  proved Euclidean Ramsey via `product_isEuclideanRamsey`.
- `Papers.arxiv_2608_09649.unitSquare3D`, `Papers.arxiv_2608_09649.squarePyramidApex`,
  `Papers.arxiv_2608_09649.squarePyramid3D`: an asymmetric 5-vertex pyramid in `ℝ³` over the lifted
  unit square base, instantiating `isEuclideanRamsey_insert_of_not_mem_affineSpan`
  (`squarePyramidApex_notMem_affineSpan`, `isEuclideanRamsey_squarePyramid3D`), non-simpliciality
  (`not_affineIndependent_squarePyramid3D`), and sphericity (`isSpherical_squarePyramid3D`).
- `Papers.arxiv_2608_09649.basisSimplexPyramid4D`,
  `Papers.arxiv_2608_09649.isEuclideanRamsey_basisSimplexPyramid4D`: off-hull extension of the
  regular `2`-simplex `EuclideanSpace.basisSimplex 3` into `ℝ⁴`.
- `Papers.arxiv_2608_09649.collinearPair1D`,
  `Papers.arxiv_2608_09649.collinearApex_mem_affineSpan`,
  `Papers.arxiv_2608_09649.not_isSpherical_insert_collinearApex`,
  `Papers.arxiv_2608_09649.not_isSubtransitive_insert_collinearApex`,
  `Papers.arxiv_2608_09649.not_isEuclideanRamsey_insert_collinearApex`: sharpness witness
  demonstrating that adding an in-hull point (`z ∈ affineSpan ℝ B`) breaks sphericity,
  subtransitivity, and Ramseyness.

## Source correspondence

Supports the main theorem (Theorem 1.2) and classification conjectures (Conjecture 1.1) of
`pyramids_ramsey.tex` with concrete geometric instantiations and hypothesis-sharpness checks.
-/

@[expose] public section

namespace Papers.arxiv_2608_09649

open Set EuclideanGeometry

/-! ### 1. Non-Simplex Concrete Witness: Asymmetric 3D Square Pyramid -/

/-- Unit square `{0, e₀, e₁, e₀ + e₁}` inside `ℝ²`. -/
noncomputable def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ),
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)}

/-- Definitional unfolding of `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D =
      {0, EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ),
        EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)} := rfl

private lemma prodEquivSum_one_one_single_zero :
    EuclideanSpace.prodEquivSum 1 1
      (WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin 1)))) = EuclideanSpace.single 0 (1 : ℝ) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change EuclideanSpace.prodEquivSum 1 1 _ (Fin.castAdd 1 0) = _
    rw [EuclideanSpace.prodEquivSum_apply_castAdd]
    simp [EuclideanSpace.single]
  · change EuclideanSpace.prodEquivSum 1 1 _ (Fin.natAdd 1 0) = _
    rw [EuclideanSpace.prodEquivSum_apply_natAdd]
    simp [EuclideanSpace.single]

private lemma prodEquivSum_one_one_zero_single :
    EuclideanSpace.prodEquivSum 1 1
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)),
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) = EuclideanSpace.single 1 (1 : ℝ) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change EuclideanSpace.prodEquivSum 1 1 _ (Fin.castAdd 1 0) = _
    rw [EuclideanSpace.prodEquivSum_apply_castAdd]
    simp [EuclideanSpace.single]
  · change EuclideanSpace.prodEquivSum 1 1 _ (Fin.natAdd 1 0) = _
    rw [EuclideanSpace.prodEquivSum_apply_natAdd]
    simp [EuclideanSpace.single]

/-- The unit square `unitSquare2D` in `ℝ²` is Euclidean Ramsey (via `product_isEuclideanRamsey`). -/
theorem isEuclideanRamsey_unitSquare2D : unitSquare2D.IsEuclideanRamsey := by
  let S₀₁ : Set (EuclideanSpace ℝ (Fin 1)) := {0, EuclideanSpace.single 0 (1 : ℝ)}
  have hS₀₁ : S₀₁.IsEuclideanRamsey := Set.isEuclideanRamsey_pair 0 _
  have hprod : (S₀₁.euclidProd S₀₁).IsEuclideanRamsey := product_isEuclideanRamsey hS₀₁ hS₀₁
  let φ := EuclideanSpace.prodEquivSum 1 1
  have himg : φ '' (S₀₁.euclidProd S₀₁) = unitSquare2D := by
    ext x
    simp only [Set.mem_image, Set.mem_euclidProd_iff, S₀₁, Set.mem_insert_iff,
      Set.mem_singleton_iff, unitSquare2D_def]
    constructor
    · rintro ⟨p, ⟨ha, hb⟩, rfl⟩
      change (p.fst = 0 ∨ p.fst = EuclideanSpace.single 0 (1 : ℝ)) at ha
      change (p.snd = 0 ∨ p.snd = EuclideanSpace.single 0 (1 : ℝ)) at hb
      rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
      · left
        have hp0 : p = 0 := by
          apply (WithLp.equiv 2 _).injective
          ext1 <;> simp [WithLp.equiv, ha0, hb0]
        rw [hp0, map_zero]
      · right; right; left
        have hp' : p = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)),
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
          apply (WithLp.equiv 2 _).injective
          ext1 <;> simp [WithLp.equiv, ha0, hb1]
        rw [hp']
        exact prodEquivSum_one_one_zero_single
      · right; left
        have hp' : p = WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
            (0 : EuclideanSpace ℝ (Fin 1))) := by
          apply (WithLp.equiv 2 _).injective
          ext1 <;> simp [WithLp.equiv, ha1, hb0]
        rw [hp']
        exact prodEquivSum_one_one_single_zero
      · right; right; right
        have hp' : p =
            WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
              (0 : EuclideanSpace ℝ (Fin 1))) +
            WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)),
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
          apply (WithLp.equiv 2 _).injective
          ext1 <;> simp [WithLp.equiv, ha1, hb1]
        rw [hp', map_add, prodEquivSum_one_one_single_zero, prodEquivSum_one_one_zero_single]
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨0, ⟨Or.inl rfl, Or.inl rfl⟩, map_zero φ⟩
      · refine ⟨WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
            (0 : EuclideanSpace ℝ (Fin 1))), ⟨Or.inr rfl, Or.inl rfl⟩, ?_⟩
        exact prodEquivSum_one_one_single_zero
      · refine ⟨WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)),
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), ⟨Or.inl rfl, Or.inr rfl⟩, ?_⟩
        exact prodEquivSum_one_one_zero_single
      · refine ⟨WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), ⟨Or.inr rfl, Or.inr rfl⟩, ?_⟩
        have hsum :
            WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
            WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
              (0 : EuclideanSpace ℝ (Fin 1))) +
            WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)),
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
          apply (WithLp.equiv 2 _).injective
          ext1 <;> simp [WithLp.equiv]
        rw [hsum, map_add, prodEquivSum_one_one_single_zero, prodEquivSum_one_one_zero_single]
  rw [← himg]
  exact hprod.image_isometry φ.isometry

/-- The unit square `unitSquare2D` is spherical (centered at `(1/2, 1/2)` with squared radius
`1/2`). -/
theorem isSpherical_unitSquare2D : unitSquare2D.IsSpherical := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let c : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (e₀ + e₁)
  refine ⟨c, (1 / 2 : ℝ), fun x hx ↦ ?_⟩
  rw [unitSquare2D_def] at hx
  rcases hx with rfl | rfl | rfl | hx4
  · rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [c, e₀, e₁, EuclideanSpace.single]
    norm_num
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [c, e₀, e₁, EuclideanSpace.single]
    norm_num
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [c, e₀, e₁, EuclideanSpace.single]
    norm_num
  · rw [Set.mem_singleton_iff] at hx4
    rw [hx4, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [c, e₀, e₁, EuclideanSpace.single]
    norm_num

/-- Lifted unit square inside the `z = 0` coordinate plane of `ℝ³`. -/
noncomputable def unitSquare3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  castLEEmb (by decide : 2 ≤ 3) '' unitSquare2D

/-- Definitional unfolding of `unitSquare3D`. -/
theorem unitSquare3D_def :
    unitSquare3D = castLEEmb (by decide : 2 ≤ 3) '' unitSquare2D := rfl

/-- Asymmetric off-plane apex `(1/3, 1/5, 2) ∈ ℝ³`. -/
noncomputable def squarePyramidApex : EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
    (1 / 5 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) +
    (2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)

/-- Definitional unfolding of `squarePyramidApex`. -/
theorem squarePyramidApex_def :
    squarePyramidApex =
      (1 / 3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
        (1 / 5 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) +
        (2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) := rfl

/-- Asymmetric 5-vertex 3D square pyramid `unitSquare3D ∪ {squarePyramidApex}` in `ℝ³`. -/
noncomputable def squarePyramid3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  insert squarePyramidApex unitSquare3D

/-- Definitional unfolding of `squarePyramid3D`. -/
theorem squarePyramid3D_def : squarePyramid3D = insert squarePyramidApex unitSquare3D := rfl

private lemma coord_two_eq_zero_of_mem_affineSpan_unitSquare3D
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affineSpan ℝ unitSquare3D) : x 2 = 0 := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := (LinearMap.ker L).toAffineSubspace
  have hsub : unitSquare3D ⊆ (K : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro _ ⟨y, _, rfl⟩
    change L (castLEEmb (by decide : 2 ≤ 3) y) = 0
    exact castLEEmb_apply_of_le (by decide : 2 ≤ 3) y (by decide : 2 ≤ (2 : Fin 3).1)
  have hle : affineSpan ℝ unitSquare3D ≤ K := affineSpan_le.mpr hsub
  exact hle hx

/-- The lifted unit square `unitSquare3D` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_unitSquare3D : unitSquare3D.IsEuclideanRamsey :=
  isEuclideanRamsey_unitSquare2D.image_isometry
    (castLEEmb (by decide : 2 ≤ 3)).isometry

/-- The asymmetric apex `squarePyramidApex` lies strictly outside the affine hull of
`unitSquare3D`. -/
theorem squarePyramidApex_notMem_affineSpan :
    squarePyramidApex ∉ affineSpan ℝ unitSquare3D := by
  intro hmem
  have hzero := coord_two_eq_zero_of_mem_affineSpan_unitSquare3D hmem
  have htwo : squarePyramidApex 2 = 2 := by
    simp [squarePyramidApex_def, EuclideanSpace.single]
  linarith

/-- Concrete application of `isEuclideanRamsey_insert_of_not_mem_affineSpan`:
the asymmetric 3D square pyramid `squarePyramid3D` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_squarePyramid3D : squarePyramid3D.IsEuclideanRamsey :=
  isEuclideanRamsey_insert_of_not_mem_affineSpan isEuclideanRamsey_unitSquare3D
    squarePyramidApex_notMem_affineSpan

/-- The 5-vertex pyramid `squarePyramid3D` is not affinely independent (hence genuinely beyond
the Frankl–Rödl simplex theorem). -/
theorem not_affineIndependent_squarePyramid3D :
    ¬ AffineIndependent ℝ (Subtype.val : squarePyramid3D → EuclideanSpace ℝ (Fin 3)) := by
  intro hind
  let ι := castLEEmb (by decide : 2 ≤ 3)
  let p : Fin 4 → squarePyramid3D
    | 0 => ⟨ι 0, Or.inr ⟨0, Or.inl rfl, rfl⟩⟩
    | 1 => ⟨ι (EuclideanSpace.single 0 (1 : ℝ)), Or.inr ⟨_, Or.inr (Or.inl rfl), rfl⟩⟩
    | 2 => ⟨ι (EuclideanSpace.single 1 (1 : ℝ)), Or.inr ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩⟩
    | 3 => ⟨ι (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)),
        Or.inr ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩⟩
  have hcoord : ∀ (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
      (ι v) (Fin.castLE (by decide : 2 ≤ 3) k) = v k :=
    fun v k ↦ castLEEmb_apply_castLE (by decide : 2 ≤ 3) v k
  have hp_inj : Function.Injective p := by
    intro a b hab
    have hc0 : (p a).1 (Fin.castLE (by decide : 2 ≤ 3) 0) =
        (p b).1 (Fin.castLE (by decide : 2 ≤ 3) 0) :=
      congrArg (fun q : squarePyramid3D ↦ q.1 (Fin.castLE (by decide : 2 ≤ 3) 0)) hab
    have hc1 : (p a).1 (Fin.castLE (by decide : 2 ≤ 3) 1) =
        (p b).1 (Fin.castLE (by decide : 2 ≤ 3) 1) :=
      congrArg (fun q : squarePyramid3D ↦ q.1 (Fin.castLE (by decide : 2 ≤ 3) 1)) hab
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [p, hcoord, EuclideanSpace.single] at hc0; norm_num at hc0
    · simp only [p, hcoord, EuclideanSpace.single] at hc1; norm_num at hc1
    · simp only [p, hcoord, PiLp.add_apply, EuclideanSpace.single] at hc0; norm_num at hc0
    · simp only [p, hcoord, EuclideanSpace.single] at hc0; norm_num at hc0
    · rfl
    · simp only [p, hcoord, EuclideanSpace.single] at hc0; norm_num at hc0
    · simp only [p, hcoord, PiLp.add_apply, EuclideanSpace.single] at hc1; norm_num at hc1
    · simp only [p, hcoord, EuclideanSpace.single] at hc1; norm_num at hc1
    · simp only [p, hcoord, EuclideanSpace.single] at hc0; norm_num at hc0
    · rfl
    · simp only [p, hcoord, PiLp.add_apply, EuclideanSpace.single] at hc0; norm_num at hc0
    · simp only [p, hcoord, PiLp.add_apply, EuclideanSpace.single] at hc0; norm_num at hc0
    · simp only [p, hcoord, PiLp.add_apply, EuclideanSpace.single] at hc1; norm_num at hc1
    · simp only [p, hcoord, PiLp.add_apply, EuclideanSpace.single] at hc0; norm_num at hc0
    · rfl
  have hp_ind : AffineIndependent ℝ (fun i : Fin 4 ↦ (p i : EuclideanSpace ℝ (Fin 3))) :=
    hind.comp_embedding ⟨p, hp_inj⟩
  rw [affineIndependent_iff] at hp_ind
  let w : Fin 4 → ℝ := fun i ↦ if i = 0 ∨ i = 3 then 1 else -1
  have hw_sum : ∑ i : Fin 4, w i = 0 := by
    rw [Fin.sum_univ_four]
    norm_num [w]
  have hw_lin : ∑ i : Fin 4, w i • (p i : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [w, p, ι]
    norm_num [map_add, map_zero]
    abel
  have hw0 := hp_ind Finset.univ w hw_sum hw_lin 0 (Finset.mem_univ 0)
  norm_num [w] at hw0

/-- The 3D square pyramid `squarePyramid3D` is spherical. -/
theorem isSpherical_squarePyramid3D : squarePyramid3D.IsSpherical := by
  have h3D_sph : unitSquare3D.IsSpherical := by
    have hcong : unitSquare3D.AreCongruent unitSquare2D :=
      (Set.AreCongruent.of_isometry (castLEEmb (by decide : 2 ≤ 3)).isometry
        (castLEEmb (by decide : 2 ≤ 3)).injective).symm
    exact hcong.isSpherical (isEuclideanRamsey_unitSquare3D.finite) isSpherical_unitSquare2D
  exact h3D_sph.insert_of_not_mem_affineSpan isEuclideanRamsey_unitSquare3D.finite
    squarePyramidApex_notMem_affineSpan

/-! ### 2. Off-Hull Extension of a Regular Simplex in `ℝ⁴` -/

/-- Off-hull one-point extension of `EuclideanSpace.basisSimplex 3` into `ℝ⁴`. -/
noncomputable def basisSimplexPyramid4D : Set (EuclideanSpace ℝ (Fin 4)) :=
  insert (EuclideanSpace.single 3 (1 : ℝ))
    (castLEEmb (by decide : 3 ≤ 4) '' EuclideanSpace.basisSimplex 3)

/-- Definitional unfolding of `basisSimplexPyramid4D`. -/
theorem basisSimplexPyramid4D_def :
    basisSimplexPyramid4D =
      insert (EuclideanSpace.single 3 (1 : ℝ))
        (castLEEmb (by decide : 3 ≤ 4) '' EuclideanSpace.basisSimplex 3) := rfl

/-- The off-hull extension `basisSimplexPyramid4D` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_basisSimplexPyramid4D : basisSimplexPyramid4D.IsEuclideanRamsey := by
  let B := castLEEmb (by decide : 3 ≤ 4) '' EuclideanSpace.basisSimplex 3
  have hB_ram : B.IsEuclideanRamsey :=
    (EuclideanSpace.isEuclideanRamsey_basisSimplex 3).image_isometry
      (castLEEmb (by decide : 3 ≤ 4)).isometry
  have hz : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∉ affineSpan ℝ B := by
    intro hmem
    let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v 3
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsub : B ⊆ ((LinearMap.ker L).toAffineSubspace : Set (EuclideanSpace ℝ (Fin 4))) := by
      rintro _ ⟨y, _, rfl⟩
      change L (castLEEmb (by decide : 3 ≤ 4) y) = 0
      exact castLEEmb_apply_of_le (by decide : 3 ≤ 4) y
        (by decide : 3 ≤ (3 : Fin 4).1)
    have hzero : L (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 0 :=
      (affineSpan_le.mpr hsub) hmem
    change (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 3 = 0 at hzero
    simp [EuclideanSpace.single] at hzero
  exact isEuclideanRamsey_insert_of_not_mem_affineSpan hB_ram hz

/-! ### 3. Sharpness Witness for the Off-Hull Hypothesis (`z ∈ affineSpan ℝ B`) -/

/-- Two-point Ramsey base `{0, e₀}` in `ℝ¹`. -/
noncomputable def collinearPair1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {0, EuclideanSpace.single 0 (1 : ℝ)}

/-- Definitional unfolding of `collinearPair1D`. -/
theorem collinearPair1D_def :
    collinearPair1D = {0, EuclideanSpace.single 0 (1 : ℝ)} := rfl

/-- Adding `z = 2 • e₀ ∈ affineSpan ℝ {0, e₀}` yields `Set.collinearThree 0`. -/
theorem insert_collinearApex_eq :
    insert ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) collinearPair1D = Set.collinearThree 0 := by
  ext x
  simp only [collinearPair1D, Set.collinearThree_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- The point `z = 2 • e₀` lies inside the affine hull of `{0, e₀}` in `ℝ¹`. -/
theorem collinearApex_mem_affineSpan :
    (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) ∈ affineSpan ℝ collinearPair1D := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hmem : AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 1)) e₀ (2 : ℝ) ∈
      affineSpan ℝ collinearPair1D :=
    AffineMap.lineMap_mem_affineSpan_pair (2 : ℝ) (0 : EuclideanSpace ℝ (Fin 1)) e₀
  simpa [AffineMap.lineMap_apply_module, vsub_eq_sub, vadd_eq_add, e₀] using hmem

/-- Adding the in-hull point `2 • e₀` to `collinearPair1D` fails to be spherical. -/
theorem not_isSpherical_insert_collinearApex :
    ¬ (insert ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) collinearPair1D).IsSpherical := by
  rw [insert_collinearApex_eq]
  exact Set.not_isSpherical_collinearThree 0

/-- Adding the in-hull point `2 • e₀` to `collinearPair1D` fails to be subtransitive. -/
theorem not_isSubtransitive_insert_collinearApex :
    ¬ (insert ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) collinearPair1D).IsSubtransitive := by
  rw [insert_collinearApex_eq]
  exact Set.not_isSubtransitive_collinearThree 0

/-- Unconditional sharpness witness for `isEuclideanRamsey_insert_of_not_mem_affineSpan`:
adding the in-hull point `2 • e₀ ∈ affineSpan ℝ {0, e₀}` to `collinearPair1D` yields a non-Ramsey
configuration (proved directly via a `4`-coloring by `⌊‖x‖²⌋ mod 4`). -/
theorem not_isEuclideanRamsey_insert_collinearApex :
    ¬ (insert ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) collinearPair1D).IsEuclideanRamsey := by
  rw [insert_collinearApex_eq]
  intro hram
  obtain ⟨n, hn⟩ := hram.exists_dim (by decide : 1 ≤ 4)
  let χ : EuclideanSpace ℝ (Fin n) → Fin 4 := fun x ↦
    ⟨(Int.emod ⌊‖x‖ ^ 2⌋ 4).toNat, by
      have hnn : 0 ≤ Int.emod ⌊‖x‖ ^ 2⌋ 4 := Int.emod_nonneg _ (by norm_num)
      have hlt : Int.emod ⌊‖x‖ ^ 2⌋ 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      omega⟩
  obtain ⟨c, T', ⟨e, he⟩, hmono⟩ := Set.euclideanArrow_univ_iff.mp hn χ
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin n) := (e ⟨0, Or.inl rfl⟩).1
  let p₁ : EuclideanSpace ℝ (Fin n) := (e ⟨e₀, Or.inr (Or.inl rfl)⟩).1
  let p₂ : EuclideanSpace ℝ (Fin n) := (e ⟨(2 : ℝ) • e₀, Or.inr (Or.inr rfl)⟩).1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hd01 : dist p₀ p₁ = 1 := by
    rw [← he.dist_eq ⟨0, Or.inl rfl⟩ ⟨e₀, Or.inr (Or.inl rfl)⟩]
    simp [dist_zero_left, he₀_norm]
  have hd12 : dist p₁ p₂ = 1 := by
    rw [← he.dist_eq ⟨e₀, Or.inr (Or.inl rfl)⟩ ⟨(2 : ℝ) • e₀, Or.inr (Or.inr rfl)⟩]
    rw [dist_eq_norm, show e₀ - (2 : ℝ) • e₀ = -e₀ by module, norm_neg, he₀_norm]
  have hd02 : dist p₀ p₂ = 2 := by
    rw [← he.dist_eq ⟨0, Or.inl rfl⟩ ⟨(2 : ℝ) • e₀, Or.inr (Or.inr rfl)⟩]
    simp [dist_zero_left, norm_smul, he₀_norm]
  have hmid : ‖(p₀ - p₁) + (p₂ - p₁)‖ ^ 2 = 0 := by
    have hpar := norm_add_sq_real (p₀ - p₁) (p₂ - p₁)
    have hsub := norm_sub_sq_real (p₀ - p₁) (p₂ - p₁)
    have h1 : ‖p₀ - p₁‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd01]; norm_num
    have h2 : ‖p₂ - p₁‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hd12]; norm_num
    have h3 : ‖(p₀ - p₁) - (p₂ - p₁)‖ ^ 2 = 4 := by
      rw [show (p₀ - p₁) - (p₂ - p₁) = p₀ - p₂ by abel, ← dist_eq_norm, hd02]
      norm_num
    linarith
  have hmid0 : (p₀ - p₁) + (p₂ - p₁) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hmid)
  have hv_eq : p₂ - p₁ = p₁ - p₀ := eq_sub_iff_add_eq.mpr (by
    calc (p₂ - p₁) + p₀ = ((p₀ - p₁) + (p₂ - p₁)) + p₁ := by abel
      _ = p₁ := by rw [hmid0, zero_add])
  have hnorm_rel : ‖p₀‖ ^ 2 + ‖p₂‖ ^ 2 - 2 * ‖p₁‖ ^ 2 = 2 := by
    let v : EuclideanSpace ℝ (Fin n) := p₁ - p₀
    have hp₀ : p₀ = p₁ - v := by dsimp [v]; abel
    have hp₂ : p₂ = p₁ + v := by
      have : p₂ - p₁ = v := hv_eq
      rw [← this]; abel
    have hv1 : ‖v‖ ^ 2 = 1 := by
      dsimp [v]; rw [norm_sub_rev, ← dist_eq_norm, hd01]; norm_num
    rw [hp₀, hp₂, norm_sub_sq_real, norm_add_sq_real]
    linarith
  have hc0 : Int.emod ⌊‖p₀‖ ^ 2⌋ 4 = (c.1 : ℤ) := by
    have hm := congrArg Fin.val (hmono p₀ (e ⟨0, Or.inl rfl⟩).2)
    change (Int.emod ⌊‖p₀‖ ^ 2⌋ 4).toNat = c.1 at hm
    have hnn : 0 ≤ Int.emod ⌊‖p₀‖ ^ 2⌋ 4 := Int.emod_nonneg _ (by norm_num)
    omega
  have hc1 : Int.emod ⌊‖p₁‖ ^ 2⌋ 4 = (c.1 : ℤ) := by
    have hm := congrArg Fin.val (hmono p₁ (e ⟨e₀, Or.inr (Or.inl rfl)⟩).2)
    change (Int.emod ⌊‖p₁‖ ^ 2⌋ 4).toNat = c.1 at hm
    have hnn : 0 ≤ Int.emod ⌊‖p₁‖ ^ 2⌋ 4 := Int.emod_nonneg _ (by norm_num)
    omega
  have hc2 : Int.emod ⌊‖p₂‖ ^ 2⌋ 4 = (c.1 : ℤ) := by
    have hm := congrArg Fin.val (hmono p₂ (e ⟨(2 : ℝ) • e₀, Or.inr (Or.inr rfl)⟩).2)
    change (Int.emod ⌊‖p₂‖ ^ 2⌋ 4).toNat = c.1 at hm
    have hnn : 0 ≤ Int.emod ⌊‖p₂‖ ^ 2⌋ 4 := Int.emod_nonneg _ (by norm_num)
    omega
  let q₀ : ℤ := Int.ediv ⌊‖p₀‖ ^ 2⌋ 4
  let q₁ : ℤ := Int.ediv ⌊‖p₁‖ ^ 2⌋ 4
  let q₂ : ℤ := Int.ediv ⌊‖p₂‖ ^ 2⌋ 4
  have hm0 : (⌊‖p₀‖ ^ 2⌋ : ℝ) = 4 * (q₀ : ℝ) + (c.1 : ℝ) := by
    exact_mod_cast (by
      have hd := Int.mul_ediv_add_emod ⌊‖p₀‖ ^ 2⌋ 4
      change 4 * q₀ + Int.emod ⌊‖p₀‖ ^ 2⌋ 4 = ⌊‖p₀‖ ^ 2⌋ at hd
      linarith)
  have hm1 : (⌊‖p₁‖ ^ 2⌋ : ℝ) = 4 * (q₁ : ℝ) + (c.1 : ℝ) := by
    exact_mod_cast (by
      have hd := Int.mul_ediv_add_emod ⌊‖p₁‖ ^ 2⌋ 4
      change 4 * q₁ + Int.emod ⌊‖p₁‖ ^ 2⌋ 4 = ⌊‖p₁‖ ^ 2⌋ at hd
      linarith)
  have hm2 : (⌊‖p₂‖ ^ 2⌋ : ℝ) = 4 * (q₂ : ℝ) + (c.1 : ℝ) := by
    exact_mod_cast (by
      have hd := Int.mul_ediv_add_emod ⌊‖p₂‖ ^ 2⌋ 4
      change 4 * q₂ + Int.emod ⌊‖p₂‖ ^ 2⌋ 4 = ⌊‖p₂‖ ^ 2⌋ at hd
      linarith)
  have hl0 := Int.floor_le (‖p₀‖ ^ 2)
  have hu0 := Int.lt_floor_add_one (‖p₀‖ ^ 2)
  have hl1 := Int.floor_le (‖p₁‖ ^ 2)
  have hu1 := Int.lt_floor_add_one (‖p₁‖ ^ 2)
  have hl2 := Int.floor_le (‖p₂‖ ^ 2)
  have hu2 := Int.lt_floor_add_one (‖p₂‖ ^ 2)
  have hlt1 : 4 * ((q₀ + q₂ - 2 * q₁ : ℤ) : ℝ) - 2 < 2 := by
    push_cast
    linarith
  have hlt2 : (2 : ℝ) < 4 * ((q₀ + q₂ - 2 * q₁ : ℤ) : ℝ) + 2 := by
    push_cast
    linarith
  have hk1 : q₀ + q₂ - 2 * q₁ < 1 := by
    exact_mod_cast (by linarith : ((q₀ + q₂ - 2 * q₁ : ℤ) : ℝ) < 1)
  have hk0 : 0 < q₀ + q₂ - 2 * q₁ := by
    exact_mod_cast (by linarith : (0 : ℝ) < ((q₀ + q₂ - 2 * q₁ : ℤ) : ℝ))
  omega

end Papers.arxiv_2608_09649
