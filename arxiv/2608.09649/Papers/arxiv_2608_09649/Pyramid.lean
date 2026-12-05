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

public import Papers.arxiv_2608_09649.Preliminaries

/-!
# Proof of the Pyramid Euclidean Ramsey Theorem

Complete proof (under standard Lean axioms) of Kenneth Moore's main theorem (*A pyramid with a
Ramsey base is Ramsey*, `arXiv:2608.09649v1`, August 2026, Section 3): if `B` is a finite Euclidean
Ramsey set in a real inner product space `E` and `z ∉ affineSpan ℝ B`, then `insert z B` is
Euclidean Ramsey.

## Main declarations

- `Papers.arxiv_2608_09649.pyramidCoordTarget`,
  `Papers.arxiv_2608_09649.pyramidCoordTarget_dist_sq`: orthogonal-height coordinate target
  `B₁ × {0} ∪ {(u, h)}` and squared apex distance formula (Section 3, eq. (2)).
- `Papers.arxiv_2608_09649.pyramidCatcherVec`,
  `Papers.arxiv_2608_09649.pyramidCatcherSimplex`,
  `Papers.arxiv_2608_09649.pyramidCatcherVec_linearIndependent`,
  `Papers.arxiv_2608_09649.pyramidCatcherSimplex_isEuclideanRamsey`: lifted witness simplex
  `s_i = (c_i, h e_i)` (`S`) and its Ramseyness via the Frankl–Rödl simplex theorem.
- `Papers.arxiv_2608_09649.pyramidBaseProd`,
  `Papers.arxiv_2608_09649.pyramidBaseProd_isEuclideanRamsey`: Euclidean `L²` product
  `P = B₁ ×₂ S` and its Ramseyness via the EGMRSS product theorem.
- `Papers.arxiv_2608_09649.pyramidApex`, `Papers.arxiv_2608_09649.pyramidApexSet`,
  `Papers.arxiv_2608_09649.pyramidFiber`, `Papers.arxiv_2608_09649.pyramidFiber_apex_dist_sq`,
  `Papers.arxiv_2608_09649.pyramidFiber_insert_apex_areCongruent`: apex points `a_i = (u, c_i, 0)`,
  fibers `P_i = B₁ ×₂ {s_i}`, distance identity (Section 3, eq. (3)), and congruence
  `P_i ∪ {a_i} ≅ X` (Section 3, eq. (4)).
- `Papers.arxiv_2608_09649.isEuclideanRamsey_insert_of_not_mem_affineSpan`: **Theorem 1.2**:
  every one-point off-hull extension `insert z B` of a Euclidean Ramsey configuration `B` in any
  real inner product space is Euclidean Ramsey.

## Source correspondence

Corresponds to `pyramids_ramsey.tex`:
- Section 3 (Equations (1)–(4)): coordinate construction, simplex, product, fiber–apex
  congruences, and `r`-color induction.
- Theorem 1.2: `Papers.arxiv_2608_09649.isEuclideanRamsey_insert_of_not_mem_affineSpan`.
-/

@[expose] public section

namespace Papers.arxiv_2608_09649

open Set EuclideanGeometry

private lemma areCongruent_of_dist_eq_on {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {S : Set E} {f : E → F} (hinj : Set.InjOn f S)
    (hdist : ∀ x ∈ S, ∀ y ∈ S, dist x y = dist (f x) (f y)) :
    S.AreCongruent (f '' S) :=
  ⟨Equiv.Set.imageOfInjOn f S hinj, congruent_iff_dist_eq.mpr fun x₁ x₂ ↦
    hdist x₁.1 x₁.2 x₂.1 x₂.2⟩

/-! ### 1. Orthogonal-Height Coordinate Target and Lifted Catcher Simplex -/

section Constructions

/-- Coordinate pyramid target `{(b', 0) : b' ∈ B₁} ∪ {(u, h)}` inside `WithLp 2 (ℝ^{d₁} × ℝ)`. -/
noncomputable def pyramidCoordTarget {d₁ : ℕ} (B₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (u : EuclideanSpace ℝ (Fin d₁)) (h : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ)) :=
  insert (WithLp.toLp 2 (u, h))
    ((fun b' : EuclideanSpace ℝ (Fin d₁) ↦ WithLp.toLp 2 (b', (0 : ℝ))) '' B₁)

/-- Definitional unfolding of `pyramidCoordTarget`. -/
theorem pyramidCoordTarget_def {d₁ : ℕ} (B₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (u : EuclideanSpace ℝ (Fin d₁)) (h : ℝ) :
    pyramidCoordTarget B₁ u h =
      insert (WithLp.toLp 2 (u, h))
        ((fun b' : EuclideanSpace ℝ (Fin d₁) ↦ WithLp.toLp 2 (b', (0 : ℝ))) '' B₁) := rfl

/-- Membership criterion for `pyramidCoordTarget`. -/
@[simp]
theorem mem_pyramidCoordTarget_iff {d₁ : ℕ} {B₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {u : EuclideanSpace ℝ (Fin d₁)} {h : ℝ}
    {q : WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ)} :
    q ∈ pyramidCoordTarget B₁ u h ↔
      q = WithLp.toLp 2 (u, h) ∨ ∃ b' ∈ B₁, WithLp.toLp 2 (b', (0 : ℝ)) = q := by
  simp [pyramidCoordTarget_def]

/-- Finiteness of `pyramidCoordTarget` for a finite base `B₁`. -/
theorem pyramidCoordTarget_finite {d₁ : ℕ} {B₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    (hB₁ : B₁.Finite) (u : EuclideanSpace ℝ (Fin d₁)) (h : ℝ) :
    (pyramidCoordTarget B₁ u h).Finite :=
  (hB₁.image _).insert _

/-- Orthogonal-height squared distance identity `‖(b', 0) - (u, h)‖² = ‖b' - u‖² + h²` in
`WithLp 2 (ℝ^{d₁} × ℝ)`. -/
theorem pyramidCoordTarget_dist_sq {d₁ : ℕ} (b' u : EuclideanSpace ℝ (Fin d₁)) (h : ℝ) :
    dist (WithLp.toLp 2 (b', (0 : ℝ))) (WithLp.toLp 2 (u, h)) ^ 2 =
      ‖b' - u‖ ^ 2 + h ^ 2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Lifted catcher simplex point `s_i = (c_i, h e_i) ∈ WithLp 2 (ℝ^{d₂} × ℝ^{d₃})`. -/
noncomputable def pyramidCatcherVec {d₂ d₃ : ℕ}
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ) (i : Fin d₃) :
    WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃)) :=
  WithLp.toLp 2 (c i, h • EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `pyramidCatcherVec`. -/
theorem pyramidCatcherVec_def {d₂ d₃ : ℕ}
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ) (i : Fin d₃) :
    pyramidCatcherVec c h i =
      WithLp.toLp 2 (c i, h • EuclideanSpace.single i (1 : ℝ)) := rfl

@[simp]
theorem pyramidCatcherVec_fst {d₂ d₃ : ℕ}
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ) (i : Fin d₃) :
    (pyramidCatcherVec c h i).fst = c i := rfl

@[simp]
theorem pyramidCatcherVec_snd {d₂ d₃ : ℕ}
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ) (i : Fin d₃) :
    (pyramidCatcherVec c h i).snd = h • EuclideanSpace.single i (1 : ℝ) := rfl

/-- Lifted catcher simplex `S = {s_1, ..., s_{d₃}} ⊆ WithLp 2 (ℝ^{d₂} × ℝ^{d₃})`. -/
noncomputable def pyramidCatcherSimplex {d₂ d₃ : ℕ}
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃))) :=
  Set.range (pyramidCatcherVec c h)

/-- Definitional unfolding of `pyramidCatcherSimplex`. -/
theorem pyramidCatcherSimplex_def {d₂ d₃ : ℕ}
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ) :
    pyramidCatcherSimplex c h = Set.range (pyramidCatcherVec c h) := rfl

/-- Linear independence of the lifted catcher simplex vectors `s_i = (c_i, h e_i)` for `h ≠ 0`. -/
theorem pyramidCatcherVec_linearIndependent {d₂ d₃ : ℕ}
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) {h : ℝ} (hh : h ≠ 0) :
    LinearIndependent ℝ (pyramidCatcherVec c h) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let coord :
      WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃)) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.snd j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcoord : coord (∑ i : Fin d₃, g i • pyramidCatcherVec c h i) = 0 := by
    rw [hg, map_zero]
  have hci : ∀ i : Fin d₃, coord (pyramidCatcherVec c h i) = if i = j then h else 0 := by
    intro i
    change (pyramidCatcherVec c h i).snd j = _
    rw [pyramidCatcherVec_snd]
    simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  rw [map_sum] at hcoord
  have hsum : ∑ i : Fin d₃, coord (g i • pyramidCatcherVec c h i) = g j * h := by
    rw [Finset.sum_eq_single j]
    · simp [map_smul, smul_eq_mul, hci]
    · intro i _ hij
      simp [map_smul, smul_eq_mul, hci, hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum] at hcoord
  exact (mul_eq_zero.mp hcoord).resolve_right hh

/-- The lifted catcher simplex `S` is Euclidean Ramsey when `h ≠ 0`. -/
theorem pyramidCatcherSimplex_isEuclideanRamsey {d₂ d₃ : ℕ}
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) {h : ℝ} (hh : h ≠ 0) :
    (pyramidCatcherSimplex c h).IsEuclideanRamsey := by
  rw [pyramidCatcherSimplex_def]
  exact isEuclideanRamsey_range_of_affineIndependent
    (pyramidCatcherVec_linearIndependent c hh).affineIndependent

/-! ### 2. Base Product, Fibers, Apexes, and Fiber–Apex Congruences -/

/-- Base-simplex product configuration `P = B₁ ×₂ S` inside
`WithLp 2 (ℝ^{d₁} × WithLp 2 (ℝ^{d₂} × ℝ^{d₃}))`. -/
noncomputable def pyramidBaseProd {d₁ d₂ d₃ : ℕ}
    (B₁ : Set (EuclideanSpace ℝ (Fin d₁))) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
      WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃)))) :=
  B₁.euclidProd (pyramidCatcherSimplex c h)

/-- Definitional unfolding of `pyramidBaseProd`. -/
theorem pyramidBaseProd_def {d₁ d₂ d₃ : ℕ}
    (B₁ : Set (EuclideanSpace ℝ (Fin d₁))) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ) :
    pyramidBaseProd B₁ c h = B₁.euclidProd (pyramidCatcherSimplex c h) := rfl

/-- The product configuration `P = B₁ ×₂ S` is Euclidean Ramsey when `B₁` is Ramsey and `h ≠ 0`. -/
theorem pyramidBaseProd_isEuclideanRamsey {d₁ d₂ d₃ : ℕ}
    {B₁ : Set (EuclideanSpace ℝ (Fin d₁))} (hB₁ : B₁.IsEuclideanRamsey)
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) {h : ℝ} (hh : h ≠ 0) :
    (pyramidBaseProd B₁ c h).IsEuclideanRamsey :=
  product_isEuclideanRamsey hB₁ (pyramidCatcherSimplex_isEuclideanRamsey c hh)

/-- Corresponding apex point `a_i = (u, c_i, 0)` inside
`WithLp 2 (ℝ^{d₁} × WithLp 2 (ℝ^{d₂} × ℝ^{d₃}))`. -/
noncomputable def pyramidApex {d₁ d₂ d₃ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (i : Fin d₃) :
    WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
      WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃))) :=
  WithLp.toLp 2 (u, WithLp.toLp 2 (c i, (0 : EuclideanSpace ℝ (Fin d₃))))

/-- Definitional unfolding of `pyramidApex`. -/
theorem pyramidApex_def {d₁ d₂ d₃ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (i : Fin d₃) :
    pyramidApex u c i =
      WithLp.toLp 2 (u, WithLp.toLp 2 (c i, (0 : EuclideanSpace ℝ (Fin d₃)))) := rfl

/-- Set of all apex points `A = {a_1, ..., a_{d₃}}`. -/
noncomputable def pyramidApexSet {d₁ d₂ d₃ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
      WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃)))) :=
  Set.range (pyramidApex u c)

/-- Definitional unfolding of `pyramidApexSet`. -/
theorem pyramidApexSet_def {d₁ d₂ d₃ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) :
    pyramidApexSet u c = Set.range (pyramidApex u c) := rfl

/-- Fiber `P_i = B₁ ×₂ {s_i}` inside `pyramidBaseProd B₁ c h`. -/
noncomputable def pyramidFiber {d₁ d₂ d₃ : ℕ}
    (B₁ : Set (EuclideanSpace ℝ (Fin d₁))) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ)
    (i : Fin d₃) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
      WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃)))) :=
  B₁.euclidProd {pyramidCatcherVec c h i}

/-- Definitional unfolding of `pyramidFiber`. -/
theorem pyramidFiber_def {d₁ d₂ d₃ : ℕ}
    (B₁ : Set (EuclideanSpace ℝ (Fin d₁))) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ)
    (i : Fin d₃) :
    pyramidFiber B₁ c h i = B₁.euclidProd {pyramidCatcherVec c h i} := rfl

/-- Each fiber `P_i` is a subset of the product configuration `P`. -/
theorem pyramidFiber_subset_baseProd {d₁ d₂ d₃ : ℕ}
    (B₁ : Set (EuclideanSpace ℝ (Fin d₁))) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ)
    (i : Fin d₃) :
    pyramidFiber B₁ c h i ⊆ pyramidBaseProd B₁ c h := by
  rw [pyramidFiber_def, pyramidBaseProd_def]
  exact Set.euclidProd_mono Set.Subset.rfl
    (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)

/-- Membership criterion for `pyramidFiber`. -/
@[simp]
theorem mem_pyramidFiber_iff {d₁ d₂ d₃ : ℕ}
    {B₁ : Set (EuclideanSpace ℝ (Fin d₁))} {c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)} {h : ℝ}
    {i : Fin d₃}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
      WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃)))} :
    p ∈ pyramidFiber B₁ c h i ↔ p.fst ∈ B₁ ∧ p.snd = pyramidCatcherVec c h i := by
  rw [pyramidFiber_def, Set.mem_euclidProd_iff]
  rfl

/-- Since `u` and `0` are constant, the apex set `A` is congruent to the witness set `C`. -/
theorem pyramidApexSet_areCongruent {d₁ d₂ d₃ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) {C : Set (EuclideanSpace ℝ (Fin d₂))}
    (eC : Fin d₃ ≃ C) :
    (pyramidApexSet u (fun i ↦ (eC i : EuclideanSpace ℝ (Fin d₂)))).AreCongruent C := by
  let emb : EuclideanSpace ℝ (Fin d₂) →
      WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
        WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃))) :=
    fun x ↦ WithLp.toLp 2 (u, WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin d₃))))
  have hemb_iso : Isometry emb := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [emb]
  have himg : emb '' C = pyramidApexSet u (fun i ↦ (eC i : EuclideanSpace ℝ (Fin d₂))) := by
    ext p
    simp only [Set.mem_image, pyramidApexSet_def, Set.mem_range, pyramidApex_def]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨eC.symm ⟨x, hx⟩, by simp [emb]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(eC i : EuclideanSpace ℝ (Fin d₂)), (eC i).2, rfl⟩
  have hcong := Set.AreCongruent.of_isometry (X := C) hemb_iso hemb_iso.injective
  rw [himg] at hcong
  exact hcong.symm

/-- Fiber–apex squared distance formula `‖(b', c_i, h e_i) - a_i‖² = ‖b' - u‖² + h²`. -/
theorem pyramidFiber_apex_dist_sq {d₁ d₂ d₃ : ℕ}
    (b' u : EuclideanSpace ℝ (Fin d₁)) (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) (h : ℝ)
    (i : Fin d₃) :
    dist (WithLp.toLp 2 (b', pyramidCatcherVec c h i)) (pyramidApex u c i) ^ 2 =
      ‖b' - u‖ ^ 2 + h ^ 2 := by
  rw [dist_eq_norm, pyramidApex_def, WithLp.prod_norm_sq_eq_of_L2]
  have hf : (WithLp.toLp 2 (b', pyramidCatcherVec c h i) -
      WithLp.toLp 2 (u, WithLp.toLp 2 (c i, (0 : EuclideanSpace ℝ (Fin d₃))))).fst =
      b' - u := rfl
  have hs : (WithLp.toLp 2 (b', pyramidCatcherVec c h i) -
      WithLp.toLp 2 (u, WithLp.toLp 2 (c i, (0 : EuclideanSpace ℝ (Fin d₃))))).snd =
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d₂)),
        h • EuclideanSpace.single i (1 : ℝ)) := by
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [WithLp.equiv, pyramidCatcherVec_def]
  rw [hf, hs, WithLp.prod_norm_sq_eq_of_L2]
  simp [norm_smul, Real.norm_eq_abs, PiLp.norm_single, sq_abs]

/-- Each extended fiber `P_i ∪ {a_i}` is congruent to the coordinate pyramid target
`pyramidCoordTarget B₁ u h` when `h ≠ 0`. -/
theorem pyramidFiber_insert_apex_areCongruent {d₁ d₂ d₃ : ℕ}
    (B₁ : Set (EuclideanSpace ℝ (Fin d₁))) (u : EuclideanSpace ℝ (Fin d₁))
    (c : Fin d₃ → EuclideanSpace ℝ (Fin d₂)) {h : ℝ} (hh : h ≠ 0) (i : Fin d₃) :
    (pyramidCoordTarget B₁ u h).AreCongruent
      (insert (pyramidApex u c i) (pyramidFiber B₁ c h i)) := by
  classical
  let f : WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ) →
      WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
        WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃))) :=
    fun q ↦ if q = WithLp.toLp 2 (u, h) then pyramidApex u c i
      else WithLp.toLp 2 (q.fst, pyramidCatcherVec c h i)
  have hf_apex : f (WithLp.toLp 2 (u, h)) = pyramidApex u c i := by simp [f]
  have hf_base : ∀ b' : EuclideanSpace ℝ (Fin d₁),
      f (WithLp.toLp 2 (b', (0 : ℝ))) =
        WithLp.toLp 2 (b', pyramidCatcherVec c h i) := by
    intro b'
    have hne : WithLp.toLp 2 (b', (0 : ℝ)) ≠ WithLp.toLp 2 (u, h) := by
      intro heq
      have h0 : (0 : ℝ) = h := congrArg (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ) ↦ p.snd)
        heq
      exact hh h0.symm
    simp [f, hne]
  have hdist : ∀ q₁ ∈ pyramidCoordTarget B₁ u h, ∀ q₂ ∈ pyramidCoordTarget B₁ u h,
      dist q₁ q₂ = dist (f q₁) (f q₂) := by
    intro q₁ hq₁ q₂ hq₂
    rw [mem_pyramidCoordTarget_iff] at hq₁ hq₂
    rcases hq₁ with rfl | ⟨b₁', _, rfl⟩ <;> rcases hq₂ with rfl | ⟨b₂', _, rfl⟩
    · simp
    · rw [hf_apex, hf_base, ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_comm,
        pyramidCoordTarget_dist_sq, dist_comm (pyramidApex u c i), pyramidFiber_apex_dist_sq]
    · rw [hf_base, hf_apex, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
        pyramidCoordTarget_dist_sq, pyramidFiber_apex_dist_sq]
    · rw [hf_base, hf_base, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
        dist_eq_norm, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      simp
  have hinj : Set.InjOn f (pyramidCoordTarget B₁ u h) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h0 : dist q₁ q₂ = 0 := by rw [hdist q₁ hq₁ q₂ hq₂, heq, dist_self]
    exact dist_eq_zero.mp h0
  have himg : f '' pyramidCoordTarget B₁ u h =
      insert (pyramidApex u c i) (pyramidFiber B₁ c h i) := by
    ext p
    simp only [Set.mem_image, mem_pyramidCoordTarget_iff, Set.mem_insert_iff,
      mem_pyramidFiber_iff]
    constructor
    · rintro ⟨q, rfl | ⟨b', hb', rfl⟩, rfl⟩
      · left; exact hf_apex
      · right; rw [hf_base]; exact ⟨hb', rfl⟩
    · rintro (rfl | ⟨hfst, hsnd⟩)
      · exact ⟨WithLp.toLp 2 (u, h), Or.inl rfl, hf_apex⟩
      · refine ⟨WithLp.toLp 2 (p.fst, (0 : ℝ)), Or.inr ⟨p.fst, hfst, rfl⟩, ?_⟩
        rw [hf_base]
        apply (WithLp.equiv 2 _).injective
        ext1
        · rfl
        · exact hsnd.symm
  rw [← himg]
  exact areCongruent_of_dist_eq_on hinj hdist

end Constructions

/-! ### 3. Base Case, Inductive Step, and Proof of Theorem 1.2 -/

private lemma pyramidCoordTarget_arrow_one {d₁ : ℕ}
    (B₁ : Set (EuclideanSpace ℝ (Fin d₁))) (u : EuclideanSpace ℝ (Fin d₁)) (h : ℝ) :
    ∃ n : ℕ, (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanArrow 1
      (pyramidCoordTarget B₁ u h) := by
  let e := EuclideanSpace.prodRealEquivSucc d₁
  refine ⟨d₁ + 1, Set.euclideanArrow_one_color_iff.mpr
    ⟨e '' pyramidCoordTarget B₁ u h, Set.subset_univ _,
      Set.AreCongruent.of_isometry e.isometry e.injective⟩⟩

private lemma pyramidCoordTarget_arrow_succ {d₁ : ℕ}
    {B₁ : Set (EuclideanSpace ℝ (Fin d₁))} (hB₁ : B₁.IsEuclideanRamsey)
    (u : EuclideanSpace ℝ (Fin d₁)) {h : ℝ} (hh : 0 < h)
    {r' : ℕ}
    (hIH : ∃ d₂ : ℕ, (Set.univ : Set (EuclideanSpace ℝ (Fin d₂))).EuclideanArrow r'
      (pyramidCoordTarget B₁ u h)) :
    ∃ N : ℕ, (Set.univ : Set (EuclideanSpace ℝ (Fin N))).EuclideanArrow (r' + 1)
      (pyramidCoordTarget B₁ u h) := by
  classical
  obtain ⟨d₂, hd₂⟩ := hIH
  let X := pyramidCoordTarget B₁ u h
  have hX_fin : X.Finite := pyramidCoordTarget_finite hB₁.finite u h
  obtain ⟨C, hC_fin, hC_arrow⟩ := exists_finite_euclideanArrow_witness hX_fin hd₂
  have : Finite C := hC_fin.to_subtype
  let d₃ : ℕ := Nat.card C
  let eC : Fin d₃ ≃ C := (Finite.equivFin C).symm
  let c : Fin d₃ → EuclideanSpace ℝ (Fin d₂) := fun i ↦ (eC i : EuclideanSpace ℝ (Fin d₂))
  let P := pyramidBaseProd B₁ c h
  let A := pyramidApexSet u c
  have hP_ram : P.IsEuclideanRamsey := pyramidBaseProd_isEuclideanRamsey hB₁ c hh.ne'
  obtain ⟨n₀, hn₀⟩ := hP_ram.exists_dim (by omega : 1 ≤ r' + 1)
  let N : ℕ := max n₀ (d₁ + d₂ + d₃)
  have hN_P : (Set.univ : Set (EuclideanSpace ℝ (Fin N))).EuclideanArrow (r' + 1) P :=
    euclideanArrow_of_dim_le (le_max_left n₀ (d₁ + d₂ + d₃)) hn₀
  let ι : WithLp 2 (EuclideanSpace ℝ (Fin d₁) ×
      WithLp 2 (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃))) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin N) :=
    (castLEEmb (le_max_right n₀ (d₁ + d₂ + d₃))).comp
      (tripleProdEquiv d₁ d₂ d₃).toLinearIsometry
  let P_N : Set (EuclideanSpace ℝ (Fin N)) := ι '' P
  have hP_cong : P.AreCongruent P_N := Set.AreCongruent.of_isometry ι.isometry ι.injective
  have hN_PN : (Set.univ : Set (EuclideanSpace ℝ (Fin N))).EuclideanArrow (r' + 1) P_N :=
    hN_P.of_areCongruent_right hP_cong
  refine ⟨N, Set.euclideanArrow_univ_iff.mpr fun χ ↦ ?_⟩
  obtain ⟨red, P', hP'cong, hP'mono⟩ := Set.euclideanArrow_univ_iff.mp hN_PN χ
  obtain ⟨eP', heP'⟩ := hP'cong
  obtain ⟨φtilde, hφtilde⟩ :=
    EuclideanGeometry.exists_affineIsometryEquiv_extending_congruence eP' heP'
  let a' : Fin d₃ → EuclideanSpace ℝ (Fin N) := fun i ↦ φtilde (ι (pyramidApex u c i))
  by_cases hred : ∃ i : Fin d₃, χ (a' i) = red
  · obtain ⟨i, hi_red⟩ := hred
    let T_i := insert (pyramidApex u c i) (pyramidFiber B₁ c h i)
    let T' : Set (EuclideanSpace ℝ (Fin N)) := φtilde '' (ι '' T_i)
    have hX_Ti : X.AreCongruent T_i := pyramidFiber_insert_apex_areCongruent B₁ u c hh.ne' i
    have hTi_ι : T_i.AreCongruent (ι '' T_i) :=
      Set.AreCongruent.of_isometry ι.isometry ι.injective
    have hι_T' : (ι '' T_i).AreCongruent T' :=
      Set.AreCongruent.of_isometry φtilde.isometry φtilde.injective
    refine ⟨red, T', (hX_Ti.trans hTi_ι).trans hι_T', fun x hx ↦ ?_⟩
    rcases hx with ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    rcases hw with rfl | hwP
    · exact hi_red
    · have hwPN : ι w ∈ P_N := ⟨w, pyramidFiber_subset_baseProd B₁ c h i hwP, rfl⟩
      rw [hφtilde (ι w) hwPN]
      exact hP'mono _ (eP' ⟨ι w, hwPN⟩).2
  · push Not at hred
    let A' : Set (EuclideanSpace ℝ (Fin N)) := φtilde '' (ι '' A)
    have hA'_ne_red : ∀ x ∈ A', χ x ≠ red := by
      rintro x ⟨y, ⟨w, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact hred i
    have hC_A' : C.AreCongruent A' := by
      have hAC : A.AreCongruent C := pyramidApexSet_areCongruent u eC
      have hA_ι : A.AreCongruent (ι '' A) :=
        Set.AreCongruent.of_isometry ι.isometry ι.injective
      have hι_A' : (ι '' A).AreCongruent A' :=
        Set.AreCongruent.of_isometry φtilde.isometry φtilde.injective
      exact hAC.symm.trans (hA_ι.trans hι_A')
    have hA'_arrow : A'.EuclideanArrow r' X := hC_arrow.of_areCongruent_left hC_A'
    let χ' : A' → Fin r' := fun y ↦ (Fin.exists_succAbove_eq (hA'_ne_red y.1 y.2)).choose
    obtain ⟨c', X', hX'sub, hX'cong, hX'mono⟩ := hA'_arrow χ'
    refine ⟨red.succAbove c', X', hX'cong, fun x hx ↦ ?_⟩
    have hc' : χ' ⟨x, hX'sub hx⟩ = c' := hX'mono x hx
    have hspec := (Fin.exists_succAbove_eq (hA'_ne_red x (hX'sub hx))).choose_spec
    exact hc' ▸ hspec.symm

/-- **Pyramid Euclidean Ramsey Theorem (Theorem 1.2)**: if `B` is a finite Euclidean Ramsey
configuration in a real inner product space `E` and `z ∉ affineSpan ℝ B`, then `insert z B` is
Euclidean Ramsey. -/
theorem isEuclideanRamsey_insert_of_not_mem_affineSpan {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Set E} (hB : B.IsEuclideanRamsey) {z : E} (hz : z ∉ affineSpan ℝ B) :
    (insert z B).IsEuclideanRamsey := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp
  · obtain ⟨d₁, B₁, u, h, hh_pos, _, hB_cong, hX_cong⟩ :=
      EuclideanGeometry.exists_orthogonal_height_embedding hB.finite hB_ne hz
    have hB₁_ram : B₁.IsEuclideanRamsey := hB.of_areCongruent hB_cong
    change (insert z B).AreCongruent (pyramidCoordTarget B₁ u h) at hX_cong
    rw [hX_cong.isEuclideanRamsey_iff]
    refine ⟨pyramidCoordTarget_finite hB₁_ram.finite u h, fun r hr ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    induction k with
    | zero => exact pyramidCoordTarget_arrow_one B₁ u h
    | succ k ih =>
      exact pyramidCoordTarget_arrow_succ hB₁_ram u hh_pos
        (ih (Nat.succ_pos k))

end Papers.arxiv_2608_09649
