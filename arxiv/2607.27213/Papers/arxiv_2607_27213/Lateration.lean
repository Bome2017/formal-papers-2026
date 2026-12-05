module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Souza, Wagner da Rocha, Carlile
   Lavor, "A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem",
   arXiv:2607.27213, https://arxiv.org/abs/2607.27213. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27213.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Euclidean K-Lateration, Hyperplane Reflection, and Branch-Code Embeddings

This module formalizes Euclidean `K`-lateration in `EuclideanSpace ℝ (Fin K)`, orientation
determinants and bits under hyperplane reflections, recursive branch-code embeddings `x^θ(s)`,
nondegenerate parameter choices, and the factorization
`|Ξ| = 2^f |Ξ_F|` from Sections 3 and 5 (`subproblems.tex`, `results.tex`) of Souza, da Rocha,
and Lavor (`arXiv:2607.27213`).

## Main declarations

- `Papers.arxiv_2607_27213.sphereInter`: Intersection of `K` spheres centered at `p j` with
  radii `r j`.
- `Papers.arxiv_2607_27213.orientationDet`, `Papers.arxiv_2607_27213.orientationBit`:
  Signed determinant and orientation bit in `ZMod 2` relative to a `K`-point frame.
- `Papers.arxiv_2607_27213.laterate`: Unique sphere-intersection point selected by orientation.
- `Papers.arxiv_2607_27213.branchEmbedding`: Physical realization `x^θ(s)` indexed by branch
  codes `s : ↥(branchVertices K n) → ZMod 2`.
- `Papers.arxiv_2607_27213.IsNondegenerateParams`: Nondegeneracy predicate.
- `Papers.arxiv_2607_27213.fullSolutionSet`,
  `Papers.arxiv_2607_27213.constrainedSolutionSet`,
  `Papers.arxiv_2607_27213.natCard_fullSolutionSet`: Solution sets `Ξ`, `Ξ_F`, and the free
  factorization `|Ξ| = 2^f |Ξ_F|`.

## Source correspondence

- `subproblems.tex` Section 3: `Ξ`, `Ξ_F`, and `|Ξ| = 2^f |Ξ_F|`.
- `results.tex` Section 5: Definition
  and local orientation toggle under hyperplane reflection.
-/

public section

namespace Papers.arxiv_2607_27213

/-! ### Free branch count API -/

/-- The free branch count `f` equals the cardinality of `freeBranches K G U`. -/
theorem freeBranchCount_eq_card {K n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) :
    freeBranchCount K G U = (freeBranches K G U).card :=
  freeBranchCount_def K G U

/-! ### Sphere intersection, orientation determinant, and hyperplane reflections -/

/-- The intersection of `K` spheres centered at `p j` with radii `r j`. -/
def sphereInter {K : ℕ} (p : Fin K → EuclideanSpace ℝ (Fin K)) (r : Fin K → ℝ) :
    Set (EuclideanSpace ℝ (Fin K)) :=
  {x | ∀ j, dist x (p j) = r j}

theorem sphereInter_def {K : ℕ} (p : Fin K → EuclideanSpace ℝ (Fin K)) (r : Fin K → ℝ) :
    sphereInter p r = {x | ∀ j, dist x (p j) = r j} := by
  unfold sphereInter
  rfl

@[simp, grind =]
theorem mem_sphereInter {K : ℕ} {p : Fin K → EuclideanSpace ℝ (Fin K)} {r : Fin K → ℝ}
    {x : EuclideanSpace ℝ (Fin K)} :
    x ∈ sphereInter p r ↔ ∀ j, dist x (p j) = r j := by
  unfold sphereInter
  rfl

private def orientationFrame {K : ℕ} (hK : 1 ≤ K) (p : Fin K → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) : Fin K → EuclideanSpace ℝ (Fin K) :=
  fun k ↦
    (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K))
      (fun j : Fin (K - 1) ↦ p ⟨j.1 + 1, by lia⟩ - p ⟨0, hK⟩)
      (x - p ⟨0, hK⟩)) (finCongr (by lia) k)

/-- Signed determinant of `[p₁ - p₀, ..., p_{K-1} - p₀, x - p₀]` in the standard orthonormal
basis of `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def orientationDet {K : ℕ} (hK : 1 ≤ K) (p : Fin K → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (EuclideanSpace.basisFun (Fin K) ℝ).toBasis.det (orientationFrame hK p x)

theorem orientationDet_def {K : ℕ} (hK : 1 ≤ K) (p : Fin K → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) :
    orientationDet hK p x =
      (EuclideanSpace.basisFun (Fin K) ℝ).toBasis.det
        (fun k ↦
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K))
            (fun j : Fin (K - 1) ↦ p ⟨j.1 + 1, by lia⟩ - p ⟨0, hK⟩)
            (x - p ⟨0, hK⟩)) (finCongr (by lia) k)) := by
  unfold orientationDet orientationFrame
  rfl

/-- Orientation bit in `ZMod 2`: `0` when `0 ≤ orientationDet hK p x`, else `1`. -/
noncomputable def orientationBit {K : ℕ} (hK : 1 ≤ K) (p : Fin K → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) : ZMod 2 :=
  if 0 ≤ orientationDet hK p x then 0 else 1

theorem orientationBit_def {K : ℕ} (hK : 1 ≤ K) (p : Fin K → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) :
    orientationBit hK p x = if 0 ≤ orientationDet hK p x then 0 else 1 := by
  unfold orientationBit
  rfl

private lemma orientationFrame_eq_vsub {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (x : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    orientationFrame hK p x k =
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ -ᵥ
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x (0 : Fin (K + 1)) := by
  have h0 : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x (0 : Fin (K + 1)) =
      p ⟨0, hK⟩ := by
    change Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x (Fin.castSucc ⟨0, hK⟩) =
      p ⟨0, hK⟩
    simp only [Fin.snoc_castSucc]
  rw [h0, vsub_eq_sub, orientationFrame]
  by_cases hk : k.1 < K - 1
  · have hcast : finCongr (by lia) k = (⟨k.1, hk⟩ : Fin (K - 1)).castSucc := by
      ext; rfl
    have hsnoc1 : (⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (K + 1)) =
        (⟨k.1 + 1, by lia⟩ : Fin K).castSucc := by
      ext; rfl
    rw [hcast, Fin.snoc_castSucc, hsnoc1, Fin.snoc_castSucc]
  · have hklast : k.1 = K - 1 := by lia
    have hcast : finCongr (by lia) k = Fin.last (K - 1) := by
      ext; simp [hklast]
    have hsnoc1 : (⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (K + 1)) = Fin.last K := by
      ext; simp [hklast]; lia
    rw [hcast, Fin.snoc_last, hsnoc1, Fin.snoc_last]

/-- If `p` is affinely independent and `x` lies outside `affineSpan ℝ (Set.range p)`, then the
orientation determinant is nonzero. -/
theorem orientationDet_ne_zero_of_affineIndependent {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (hp : AffineIndependent ℝ p)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∉ affineSpan ℝ (Set.range p)) :
    orientationDet hK p x ≠ 0 := by
  have hsnoc_sub :
      AffineIndependent ℝ fun y : { y : Fin (K + 1) // y ≠ Fin.last K } ↦
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x y := by
    let e : Fin K ≃ { y : Fin (K + 1) // y ≠ Fin.last K } :=
      { toFun := fun i ↦ ⟨i.castSucc, Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt)⟩
        invFun := fun y ↦ ⟨y.1.1, by
          have hy : y.1 ≠ Fin.last K := y.2
          have hyval : y.1.1 ≠ K := fun h ↦ hy (Fin.ext h)
          lia⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun y ↦ by ext; rfl }
    rw [← affineIndependent_equiv e]
    convert hp using 1
    funext i
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.snoc_castSucc]
  have hnot : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x (Fin.last K) ∉
      affineSpan ℝ
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x ''
          { y : Fin (K + 1) | y ≠ Fin.last K }) := by
    rw [Fin.snoc_last]
    have himg :
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x ''
          { y : Fin (K + 1) | y ≠ Fin.last K } = Set.range p := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyval : y.1 < K := by
          have : y ≠ Fin.last K := hy
          have : y.1 ≠ K := fun h ↦ this (Fin.ext h)
          lia
        refine ⟨⟨y.1, hyval⟩, ?_⟩
        have hycast : y = (⟨y.1, hyval⟩ : Fin K).castSucc := by ext; rfl
        conv_rhs => rw [hycast]
        simp only [Fin.snoc_castSucc]
      · rintro ⟨j, rfl⟩
        refine ⟨j.castSucc, Fin.ne_of_val_ne (Nat.ne_of_lt j.isLt), ?_⟩
        simp only [Fin.snoc_castSucc]
    rwa [himg]
  have hsnoc : AffineIndependent ℝ (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x) :=
    AffineIndependent.affineIndependent_of_notMem_span hsnoc_sub hnot
  have hli_sub :=
    (affineIndependent_iff_linearIndependent_vsub ℝ
      (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K)) p x) (0 : Fin (K + 1))).mp hsnoc
  let f : Fin K → { y : Fin (K + 1) // y ≠ 0 } :=
    fun k ↦ ⟨⟨k.1 + 1, by lia⟩, Fin.ne_of_val_ne (by simp)⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    have hval : k₁.1 + 1 = k₂.1 + 1 :=
      congrArg (fun y : { y : Fin (K + 1) // y ≠ 0 } ↦ y.1.1) hk
    ext; lia
  have hli : LinearIndependent ℝ (orientationFrame hK p x) := by
    have hcomp := hli_sub.comp f hf_inj
    convert hcomp using 1
    funext k
    exact orientationFrame_eq_vsub hK p x k
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hcard : Fintype.card (Fin K) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) := by
    simp
  have hspan : Submodule.span ℝ (Set.range (orientationFrame hK p x)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  have hunit : IsUnit (orientationDet hK p x) :=
    (Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin K) ℝ).toBasis).mp ⟨hli, hspan⟩
  exact hunit.ne_zero

/-- Applying an affine isometry equivalence multiplies `orientationDet` by the determinant of its
linear part. -/
theorem orientationDet_affineIsometry {K : ℕ} (hK : 1 ≤ K)
    (T : EuclideanSpace ℝ (Fin K) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin K))
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (x : EuclideanSpace ℝ (Fin K)) :
    orientationDet hK (T ∘ p) (T x) =
      LinearMap.det T.linear.toLinearMap * orientationDet hK p x := by
  have hframe : orientationFrame hK (T ∘ p) (T x) =
      T.linear.toLinearMap ∘ orientationFrame hK p x := by
    funext k
    simp only [orientationFrame, Function.comp_apply, LinearEquiv.coe_coe]
    by_cases hk : k.1 < K - 1
    · have hcast : finCongr (by lia) k = (⟨k.1, hk⟩ : Fin (K - 1)).castSucc := by ext; rfl
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc, ← vsub_eq_sub, ← vsub_eq_sub]
      exact (T.toAffineEquiv.toAffineMap.linear_apply_vsub _ _).symm
    · have hklast : k.1 = K - 1 := by lia
      have hcast : finCongr (by lia) k = Fin.last (K - 1) := by ext; simp [hklast]
      rw [hcast, Fin.snoc_last, Fin.snoc_last, ← vsub_eq_sub, ← vsub_eq_sub]
      exact (T.toAffineEquiv.toAffineMap.linear_apply_vsub _ _).symm
  simp only [orientationDet, hframe]
  exact (EuclideanSpace.basisFun (Fin K) ℝ).toBasis.det_comp T.linear.toLinearMap
    (orientationFrame hK p x)

/-- Reflection across an affine hyperplane in `EuclideanSpace ℝ (Fin K)` has determinant `-1`. -/
theorem det_reflection_hyperplane {K : ℕ} (hK : 1 ≤ K)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) [Nonempty H]
    (hH : Module.finrank ℝ H.direction = K - 1) :
    LinearMap.det (EuclideanGeometry.reflection H).linear.toLinearMap = -1 := by
  have hlin : (EuclideanGeometry.reflection H).linear.toLinearMap =
      H.direction.reflection.toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, hx⟩ := ‹Nonempty H›
    have h1 := EuclideanGeometry.reflection_apply_of_mem H (v +ᵥ x) hx
    have h2 : EuclideanGeometry.reflection H (v +ᵥ x) =
        (EuclideanGeometry.reflection H).linear v +ᵥ EuclideanGeometry.reflection H x :=
      (EuclideanGeometry.reflection H).toAffineEquiv.map_vadd x v
    rw [(EuclideanGeometry.reflection_eq_self_iff x).mpr hx] at h2
    rw [h2, vadd_vsub] at h1
    exact vadd_right_cancel x h1
  rw [hlin, Submodule.det_reflection]
  have hsum := Submodule.finrank_add_finrank_orthogonal H.direction
  rw [finrank_euclideanSpace_fin, hH] at hsum
  have horth : Module.finrank ℝ H.directionᗮ = 1 := by lia
  rw [horth, pow_one]

/-- Transforming `p` and `x` by an orientation-reversing affine isometry toggles `orientationBit`
in `ZMod 2`. -/
theorem orientationBit_reflection_comp {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (hp : AffineIndependent ℝ p)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∉ affineSpan ℝ (Set.range p))
    (T : EuclideanSpace ℝ (Fin K) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin K))
    (hT : LinearMap.det T.linear.toLinearMap = -1) :
    orientationBit hK (T ∘ p) (T x) = orientationBit hK p x + 1 := by
  have hne : orientationDet hK p x ≠ 0 :=
    orientationDet_ne_zero_of_affineIndependent hK hp hx
  have hdet : orientationDet hK (T ∘ p) (T x) = -orientationDet hK p x := by
    rw [orientationDet_affineIsometry, hT, neg_one_mul]
  rw [orientationBit_def, orientationBit_def, hdet]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : ¬ (0 ≤ orientationDet hK p x) := not_le.mpr hlt
    have h2 : 0 ≤ -orientationDet hK p x := by linarith
    simp only [h1, h2, ↓reduceIte]
    rw [one_add_one_eq_two]
    change (0 : ZMod 2) = ((2 : ℕ) : ZMod 2)
    exact (ZMod.natCast_self 2).symm
  · have h1 : 0 ≤ orientationDet hK p x := le_of_lt hgt
    have h2 : ¬ (0 ≤ -orientationDet hK p x) := by linarith
    simp only [h1, h2, ↓reduceIte]
    rw [zero_add]

private lemma vsub_mem_orthogonal_of_forall_dist_eq {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} {x y : EuclideanSpace ℝ (Fin K)}
    (hdist : ∀ j, dist y (p j) = dist x (p j)) :
    y -ᵥ x ∈ (affineSpan ℝ (Set.range p)).directionᗮ := by
  rw [direction_affineSpan,
    vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self (⟨0, hK⟩ : Fin K)),
    Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction (fun _ hx ↦ ?_) ?_ (fun u₁ u₂ _ _ h₁ h₂ ↦ ?_)
    (fun a u₁ _ h₁ ↦ ?_) hu
  · rcases hx with ⟨_, ⟨j, rfl⟩, rfl⟩
    have h1 : ‖y - p j‖ ^ 2 - ‖y - p ⟨0, hK⟩‖ ^ 2 =
        ‖x - p j‖ ^ 2 - ‖x - p ⟨0, hK⟩‖ ^ 2 := by
      simp_rw [← dist_eq_norm, hdist]
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real] at h1
    have h2 : inner ℝ y (p j) - inner ℝ y (p ⟨0, hK⟩) =
        inner ℝ x (p j) - inner ℝ x (p ⟨0, hK⟩) := by
      linarith
    dsimp only
    rw [vsub_eq_sub, vsub_eq_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith [real_inner_comm (p j) y, real_inner_comm (p ⟨0, hK⟩) y,
      real_inner_comm (p j) x, real_inner_comm (p ⟨0, hK⟩) x]
  · exact inner_zero_left _
  · rw [inner_add_left, h₁, h₂, add_zero]
  · rw [inner_smul_left, h₁, mul_zero]

private lemma dist_sq_eq_of_vsub_mem_orthogonal {K : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {z x₀ q : EuclideanSpace ℝ (Fin K)}
    (hx₀ : x₀ ∈ H) (hq : q ∈ H) (hz : z -ᵥ x₀ ∈ H.directionᗮ) :
    dist z q * dist z q = dist z x₀ * dist z x₀ + dist x₀ q * dist x₀ q := by
  have hdir : x₀ -ᵥ q ∈ H.direction := H.vsub_mem_direction hx₀ hq
  have hinner : inner ℝ (x₀ -ᵥ q) (z -ᵥ x₀) = 0 := by
    rw [Submodule.mem_orthogonal] at hz
    exact hz (x₀ -ᵥ q) hdir
  have hsum : z - q = (x₀ -ᵥ q) + (z -ᵥ x₀) := by simp [vsub_eq_sub]
  rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin K)) z x₀,
    dist_eq_norm_vsub (EuclideanSpace ℝ (Fin K)) x₀ q,
    dist_eq_norm, ← sq, ← sq, ← sq, hsum, norm_add_sq_real, hinner]
  ring

/-- If `p` is affinely independent and `x ∈ sphereInter p r` lies outside
`affineSpan ℝ (Set.range p)`, then `sphereInter p r` consists precisely of `x` and its reflection
across `affineSpan ℝ (Set.range p)`, and these two points are distinct. -/
theorem sphereInter_eq_pair_reflection {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (hp : AffineIndependent ℝ p)
    {r : Fin K → ℝ} {x : EuclideanSpace ℝ (Fin K)}
    (hx_mem : x ∈ sphereInter p r) (hx_not : x ∉ affineSpan ℝ (Set.range p)) :
    sphereInter p r =
        {x, (@EuclideanGeometry.reflection ℝ (EuclideanSpace ℝ (Fin K))
          (EuclideanSpace ℝ (Fin K)) _ _ _ _ _ (affineSpan ℝ (Set.range p))
          ⟨⟨p ⟨0, hK⟩, subset_affineSpan ℝ _ (Set.mem_range_self _)⟩⟩ inferInstance x)} ∧
      @EuclideanGeometry.reflection ℝ (EuclideanSpace ℝ (Fin K))
          (EuclideanSpace ℝ (Fin K)) _ _ _ _ _ (affineSpan ℝ (Set.range p))
          ⟨⟨p ⟨0, hK⟩, subset_affineSpan ℝ _ (Set.mem_range_self _)⟩⟩ inferInstance x ≠ x := by
  let H := affineSpan ℝ (Set.range p)
  let instH : Nonempty H := ⟨⟨p ⟨0, hK⟩, subset_affineSpan ℝ _ (Set.mem_range_self _)⟩⟩
  have hne : EuclideanGeometry.reflection H x ≠ x :=
    (EuclideanGeometry.reflection_eq_self_iff x).not.mpr hx_not
  refine ⟨?_, hne⟩
  ext y
  rw [mem_sphereInter, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    have hdist : ∀ j, dist y (p j) = dist x (p j) := fun j ↦ by
      rw [hy j, mem_sphereInter.mp hx_mem j]
    have hvsub : y -ᵥ x ∈ H.directionᗮ := vsub_mem_orthogonal_of_forall_dist_eq hK hdist
    let p₀ := p ⟨0, hK⟩
    have hp₀ : p₀ ∈ H := subset_affineSpan ℝ _ (Set.mem_range_self _)
    let x₀ : EuclideanSpace ℝ (Fin K) := H.direction.starProjection (x -ᵥ p₀) +ᵥ p₀
    have hx₀_mem : x₀ ∈ H :=
      AffineSubspace.vadd_mem_of_mem_direction (H.direction.starProjection_apply_mem _) hp₀
    have hx_orth : x -ᵥ x₀ ∈ H.directionᗮ := by
      have hsub : x -ᵥ x₀ = (x -ᵥ p₀) - H.direction.starProjection (x -ᵥ p₀) := by
        simp only [x₀, vsub_eq_sub, vadd_eq_add]
        abel
      rw [hsub]
      exact H.direction.sub_starProjection_mem_orthogonal (x -ᵥ p₀)
    have hy_orth : y -ᵥ x₀ ∈ H.directionᗮ := by
      have hsub : y -ᵥ x₀ = (y -ᵥ x) + (x -ᵥ x₀) := by simp [vsub_eq_sub]
      rw [hsub]
      exact Submodule.add_mem _ hvsub hx_orth
    have hpy := dist_sq_eq_of_vsub_mem_orthogonal hx₀_mem hp₀ hy_orth
    have hpx := dist_sq_eq_of_vsub_mem_orthogonal hx₀_mem hp₀ hx_orth
    have h0 : dist y p₀ = dist x p₀ := hdist ⟨0, hK⟩
    have hdist_orth : dist y x₀ * dist y x₀ = dist x x₀ * dist x x₀ := by
      rw [← h0, hpy] at hpx
      linarith
    have hfinH : Module.finrank ℝ H.direction = K - 1 := by
      rw [direction_affineSpan]
      exact hp.finrank_vectorSpan (by simp; lia)
    have hsum := Submodule.finrank_add_finrank_orthogonal H.direction
    rw [finrank_euclideanSpace_fin, hfinH] at hsum
    have horth : Module.finrank ℝ H.directionᗮ = 1 := by lia
    let vx : H.directionᗮ := ⟨x -ᵥ x₀, hx_orth⟩
    let vy : H.directionᗮ := ⟨y -ᵥ x₀, hy_orth⟩
    have hvx_ne : vx ≠ 0 := by
      intro h0v
      have hv0 : x -ᵥ x₀ = 0 := congrArg Subtype.val h0v
      rw [vsub_eq_zero_iff_eq] at hv0
      exact hx_not (hv0 ▸ hx₀_mem)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' vx hvx_ne).mp horth vy
    have hcval : y -ᵥ x₀ = c • (x -ᵥ x₀) := (congrArg Subtype.val hc).symm
    have hsq : c ^ 2 * (dist x x₀ * dist x x₀) = dist x x₀ * dist x x₀ := by
      have hdy : dist y x₀ = |c| * dist x x₀ := by
        rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin K)) y x₀,
          dist_eq_norm_vsub (EuclideanSpace ℝ (Fin K)) x x₀, hcval, norm_smul, Real.norm_eq_abs]
      calc c ^ 2 * (dist x x₀ * dist x x₀)
          = (|c| * dist x x₀) * (|c| * dist x x₀) := by rw [← sq_abs c]; ring
        _ = dist y x₀ * dist y x₀ := by rw [← hdy]
        _ = dist x x₀ * dist x x₀ := hdist_orth
    have hdx_ne : dist x x₀ ≠ 0 := dist_ne_zero.mpr (fun h ↦ hx_not (h ▸ hx₀_mem))
    have hc2 : c ^ 2 = 1 := mul_right_cancel₀ (mul_ne_zero hdx_ne hdx_ne) (by linarith)
    rcases sq_eq_one_iff.mp hc2 with rfl | rfl
    · left
      rw [one_smul] at hcval
      exact vsub_left_cancel hcval
    · right
      rw [neg_one_smul] at hcval
      have h1 : y = -(x -ᵥ x₀) +ᵥ x₀ := by rw [eq_vadd_iff_vsub_eq]; exact hcval
      have href : EuclideanGeometry.reflection H x = -(x -ᵥ x₀) +ᵥ x₀ := by
        have hxv : (x -ᵥ x₀) +ᵥ x₀ = x := vsub_vadd x x₀
        conv_lhs => rw [← hxv]
        exact EuclideanGeometry.reflection_orthogonal_vadd hx₀_mem hx_orth
      exact h1.trans href.symm
  · rintro (rfl | rfl)
    · exact mem_sphereInter.mp hx_mem
    · intro j
      have hpj : p j ∈ H := subset_affineSpan ℝ _ (Set.mem_range_self j)
      rw [dist_comm, EuclideanGeometry.dist_reflection_eq_of_mem H hpj x, dist_comm]
      exact mem_sphereInter.mp hx_mem j

/-- Conversely, if `sphereInter p r` consists of two distinct points `{a, b}`, then `p` is
affinely independent, `a ∉ affineSpan ℝ (Set.range p)`, `b` is the reflection of `a`, and the
direction of `affineSpan ℝ (Set.range p)` has dimension `K - 1`. -/
theorem affineIndependent_of_two_mem_sphereInter {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} {r : Fin K → ℝ}
    {a b : EuclideanSpace ℝ (Fin K)} (hab : a ≠ b) (hsph : sphereInter p r = {a, b}) :
    AffineIndependent ℝ p ∧
      a ∉ affineSpan ℝ (Set.range p) ∧
      b = @EuclideanGeometry.reflection ℝ (EuclideanSpace ℝ (Fin K))
          (EuclideanSpace ℝ (Fin K)) _ _ _ _ _ (affineSpan ℝ (Set.range p))
          ⟨⟨p ⟨0, hK⟩, subset_affineSpan ℝ _ (Set.mem_range_self _)⟩⟩ inferInstance a ∧
      Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction = K - 1 := by
  let H := affineSpan ℝ (Set.range p)
  let instH : Nonempty H := ⟨⟨p ⟨0, hK⟩, subset_affineSpan ℝ _ (Set.mem_range_self _)⟩⟩
  have ha_mem : a ∈ sphereInter p r := by rw [hsph]; exact Set.mem_insert a {b}
  have hb_mem : b ∈ sphereInter p r := by rw [hsph]; exact Set.mem_insert_of_mem a rfl
  have href_mem : ∀ z ∈ sphereInter p r, EuclideanGeometry.reflection H z ∈ sphereInter p r := by
    intro z hz j
    have hpj : p j ∈ H := subset_affineSpan ℝ _ (Set.mem_range_self j)
    rw [dist_comm, EuclideanGeometry.dist_reflection_eq_of_mem H hpj z, dist_comm]
    exact hz j
  have ha_not : a ∉ H := by
    intro haH
    by_cases hbH : b ∈ H
    · have hdist : ∀ j, dist b (p j) = dist a (p j) := fun j ↦ by
        rw [mem_sphereInter.mp hb_mem j, mem_sphereInter.mp ha_mem j]
      have horth : b -ᵥ a ∈ H.directionᗮ := vsub_mem_orthogonal_of_forall_dist_eq hK hdist
      have hdir : b -ᵥ a ∈ H.direction := AffineSubspace.vsub_mem_direction hbH haH
      have h0 : b -ᵥ a = 0 :=
        Submodule.disjoint_def.mp H.direction.orthogonal_disjoint _ hdir horth
      exact hab (vsub_eq_zero_iff_eq.mp h0).symm
    · have hrefb_mem : EuclideanGeometry.reflection H b ∈ sphereInter p r := href_mem b hb_mem
      rw [hsph, Set.mem_insert_iff, Set.mem_singleton_iff] at hrefb_mem
      have hrefb_ne : EuclideanGeometry.reflection H b ≠ b :=
        (EuclideanGeometry.reflection_eq_self_iff b).not.mpr hbH
      have hrefb_eq : EuclideanGeometry.reflection H b = a :=
        hrefb_mem.resolve_right hrefb_ne
      have hb_eq : b = EuclideanGeometry.reflection H a := by
        rw [← hrefb_eq, EuclideanGeometry.reflection_reflection]
      rw [(EuclideanGeometry.reflection_eq_self_iff a).mpr haH] at hb_eq
      exact hab hb_eq.symm
  have hrefa_mem : EuclideanGeometry.reflection H a ∈ sphereInter p r := href_mem a ha_mem
  rw [hsph, Set.mem_insert_iff, Set.mem_singleton_iff] at hrefa_mem
  have hrefa_ne : EuclideanGeometry.reflection H a ≠ a :=
    (EuclideanGeometry.reflection_eq_self_iff a).not.mpr ha_not
  have hb_eq : b = EuclideanGeometry.reflection H a :=
    (hrefa_mem.resolve_left hrefa_ne).symm
  have hfin_le : Module.finrank ℝ H.direction ≤ K - 1 := by
    rw [direction_affineSpan]
    exact finrank_vectorSpan_range_le ℝ p (by simp; lia)
  have hfin_eq : Module.finrank ℝ H.direction = K - 1 := by
    by_contra hne
    have hlt : Module.finrank ℝ H.direction < K - 1 := lt_of_le_of_ne hfin_le hne
    have hsum := Submodule.finrank_add_finrank_orthogonal H.direction
    rw [finrank_euclideanSpace_fin] at hsum
    have horth_ge : 2 ≤ Module.finrank ℝ H.directionᗮ := by lia
    let p₀ := p ⟨0, hK⟩
    have hp₀ : p₀ ∈ H := subset_affineSpan ℝ _ (Set.mem_range_self _)
    let x₀ : EuclideanSpace ℝ (Fin K) := H.direction.starProjection (a -ᵥ p₀) +ᵥ p₀
    have hx₀_mem : x₀ ∈ H :=
      AffineSubspace.vadd_mem_of_mem_direction (H.direction.starProjection_apply_mem _) hp₀
    let v : EuclideanSpace ℝ (Fin K) := a -ᵥ x₀
    have hv_mem : v ∈ H.directionᗮ := by
      have hsub : v = (a -ᵥ p₀) - H.direction.starProjection (a -ᵥ p₀) := by
        simp only [v, x₀, vsub_eq_sub, vadd_eq_add]
        abel
      rw [hsub]
      exact H.direction.sub_starProjection_mem_orthogonal (a -ᵥ p₀)
    have hv_ne : v ≠ 0 := by
      intro hv0
      exact ha_not ((vsub_eq_zero_iff_eq.mp hv0) ▸ hx₀_mem)
    have hK1_le : ℝ ∙ v ≤ H.directionᗮ := (Submodule.span_singleton_le_iff_mem v _).mpr hv_mem
    have hdim_sub := Submodule.finrank_add_inf_finrank_orthogonal hK1_le
    have hdim_span : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv_ne
    have hdim_inf : 1 ≤ Module.finrank ℝ ((ℝ ∙ v)ᗮ ⊓ H.directionᗮ : Submodule ℝ _) := by lia
    have hbot : (ℝ ∙ v)ᗮ ⊓ H.directionᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim_inf
      lia
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    rcases hw_mem with ⟨hw_orth_v, hw_orth_H⟩
    have hvw : inner ℝ v w = 0 := by
      have hw_orth_v' : w ∈ (ℝ ∙ v)ᗮ := hw_orth_v
      rw [Submodule.mem_orthogonal] at hw_orth_v'
      exact hw_orth_v' v (Submodule.mem_span_singleton_self v)
    have hnorm_v_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hnorm_w_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let w' : EuclideanSpace ℝ (Fin K) := (‖v‖ / ‖w‖) • w
    have hw'_orth_H : w' ∈ H.directionᗮ := Submodule.smul_mem _ _ hw_orth_H
    have hw'_norm : ‖w'‖ = ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnorm_v_pos.le hnorm_w_pos.le),
        div_mul_cancel₀ _ hnorm_w_pos.ne']
    have hvw' : inner ℝ v w' = 0 := by
      rw [inner_smul_right, hvw, mul_zero]
    let c : EuclideanSpace ℝ (Fin K) := w' +ᵥ x₀
    have hcw_orth : c -ᵥ x₀ ∈ H.directionᗮ := by
      dsimp only [c]
      rwa [vadd_vsub]
    have hc_mem : c ∈ sphereInter p r := by
      intro j
      have hpj : p j ∈ H := subset_affineSpan ℝ _ (Set.mem_range_self j)
      have hpc := dist_sq_eq_of_vsub_mem_orthogonal hx₀_mem hpj hcw_orth
      have hpa := dist_sq_eq_of_vsub_mem_orthogonal hx₀_mem hpj hv_mem
      have hdist_cx : dist c x₀ = dist a x₀ := by
        rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin K)) c x₀,
          dist_eq_norm_vsub (EuclideanSpace ℝ (Fin K)) a x₀]
        dsimp only [c, v]
        rw [vadd_vsub]
        exact hw'_norm
      have hsq : dist c (p j) * dist c (p j) = dist a (p j) * dist a (p j) := by
        rw [hpc, hpa, hdist_cx]
      have hpos_c : 0 ≤ dist c (p j) := dist_nonneg
      have hpos_a : 0 ≤ dist a (p j) := dist_nonneg
      have heq : dist c (p j) = dist a (p j) := by nlinarith
      rw [heq, mem_sphereInter.mp ha_mem j]
    rw [hsph, Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
    rcases hc_mem with hca | hcb
    · have hwv : w' = v := by
        have hsub := congrArg (· -ᵥ x₀) hca
        dsimp only [c] at hsub
        rwa [vadd_vsub] at hsub
      rw [hwv, inner_self_eq_zero] at hvw'
      exact hv_ne hvw'
    · have hb_vadd : b = -v +ᵥ x₀ := by
        have ha_vadd : a = v +ᵥ x₀ := (vsub_vadd a x₀).symm
        rw [hb_eq, ha_vadd]
        exact EuclideanGeometry.reflection_orthogonal_vadd hx₀_mem hv_mem
      have hwnv : w' = -v := by
        have hsub := congrArg (· -ᵥ x₀) hcb
        dsimp only [c] at hsub
        rw [hb_vadd, vadd_vsub, vadd_vsub] at hsub
        exact hsub
      rw [hwnv, inner_neg_right, neg_eq_zero, inner_self_eq_zero] at hvw'
      exact hv_ne hvw'
  have hp_indep : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ p (n := K - 1) (by simp; lia)]
    rwa [← direction_affineSpan]
  exact ⟨hp_indep, ha_not, hb_eq, hfin_eq⟩

/-! ### Local lateration operator -/

/-- The unique point in `sphereInter p r` with orientation bit `b`, or `0` when the
orientation-selected intersection is not a singleton. -/
noncomputable def laterate {K : ℕ} (hK : 1 ≤ K) (p : Fin K → EuclideanSpace ℝ (Fin K))
    (r : Fin K → ℝ) (b : ZMod 2) : EuclideanSpace ℝ (Fin K) :=
  let _ := Classical.propDecidable
  if h : ∃! y, y ∈ sphereInter p r ∧ orientationBit hK p y = b then h.choose else 0

theorem laterate_def {K : ℕ} (hK : 1 ≤ K) (p : Fin K → EuclideanSpace ℝ (Fin K))
    (r : Fin K → ℝ) (b : ZMod 2) :
    laterate hK p r b =
      @dite _ (∃! y, y ∈ sphereInter p r ∧ orientationBit hK p y = b)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  unfold laterate
  rfl

private lemma existsUnique_laterate {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (hp : AffineIndependent ℝ p)
    {r : Fin K → ℝ}
    (hex : ∃ x ∉ affineSpan ℝ (Set.range p), x ∈ sphereInter p r)
    (b : ZMod 2) :
    ∃! y, y ∈ sphereInter p r ∧ orientationBit hK p y = b := by
  rcases hex with ⟨x, hx_not, hx_mem⟩
  let H := affineSpan ℝ (Set.range p)
  let instH : Nonempty H := ⟨⟨p ⟨0, hK⟩, subset_affineSpan ℝ _ (Set.mem_range_self _)⟩⟩
  have ⟨hsph, _⟩ := sphereInter_eq_pair_reflection hK hp hx_mem hx_not
  have hfinH : Module.finrank ℝ H.direction = K - 1 := by
    rw [direction_affineSpan]
    exact hp.finrank_vectorSpan (by simp; lia)
  have hdet : LinearMap.det (EuclideanGeometry.reflection H).linear.toLinearMap = -1 :=
    det_reflection_hyperplane hK H hfinH
  have hcomp : (EuclideanGeometry.reflection H : _ → _) ∘ p = p := by
    funext j
    exact (EuclideanGeometry.reflection_eq_self_iff (p j)).mpr
      (subset_affineSpan ℝ _ (Set.mem_range_self j))
  have hbit : orientationBit hK p (EuclideanGeometry.reflection H x) =
      orientationBit hK p x + 1 := by
    have h := orientationBit_reflection_comp hK hp hx_not (EuclideanGeometry.reflection H) hdet
    rwa [hcomp] at h
  have href_mem : EuclideanGeometry.reflection H x ∈ sphereInter p r := by
    rw [hsph]; exact Set.mem_insert_of_mem x rfl
  have hzmod : ∀ c : ZMod 2, b = c ∨ b = c + 1 := by
    intro c
    fin_cases b <;> fin_cases c
    · left; rfl
    · right; rfl
    · right; rfl
    · left; rfl
  have hne_succ : ∀ c : ZMod 2, c ≠ c + 1 := by
    intro c hc
    have hsub := congrArg (· - c) hc
    simp at hsub
  rcases hzmod (orientationBit hK p x) with h0 | h1
  · refine ⟨x, ⟨hx_mem, h0.symm⟩, ?_⟩
    rintro y ⟨hy_mem, hy_bit⟩
    rw [hsph, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
    rcases hy_mem with rfl | rfl
    · rfl
    · exfalso
      rw [hbit, ← h0] at hy_bit
      exact hne_succ b hy_bit.symm
  · refine ⟨EuclideanGeometry.reflection H x, ⟨href_mem, (hbit.trans h1.symm)⟩, ?_⟩
    rintro y ⟨hy_mem, hy_bit⟩
    rw [hsph, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
    rcases hy_mem with rfl | rfl
    · exfalso
      rw [h1] at hy_bit
      exact hne_succ _ hy_bit
    · rfl

/-- Under affine independence and non-coplanar sphere intersection, `laterate hK p r b` lies in
`sphereInter p r`. -/
theorem laterate_mem_sphereInter {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (hp : AffineIndependent ℝ p)
    {r : Fin K → ℝ} (hex : ∃ x ∉ affineSpan ℝ (Set.range p), x ∈ sphereInter p r)
    (b : ZMod 2) :
    laterate hK p r b ∈ sphereInter p r := by
  have hu := existsUnique_laterate hK hp hex b
  rw [laterate_def, dite_eq_left hu]
  exact hu.choose_spec.1.1

/-- Under affine independence and non-coplanar sphere intersection, `laterate hK p r b` has
orientation bit `b`. -/
theorem laterate_orientationBit {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (hp : AffineIndependent ℝ p)
    {r : Fin K → ℝ} (hex : ∃ x ∉ affineSpan ℝ (Set.range p), x ∈ sphereInter p r)
    (b : ZMod 2) :
    orientationBit hK p (laterate hK p r b) = b := by
  have hu := existsUnique_laterate hK hp hex b
  rw [laterate_def, dite_eq_left hu]
  exact hu.choose_spec.1.2

/-- Under affine independence and non-coplanar sphere intersection, `laterate hK p r b` lies
outside `affineSpan ℝ (Set.range p)`. -/
theorem laterate_notMem_affineSpan {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (hp : AffineIndependent ℝ p)
    {r : Fin K → ℝ} (hex : ∃ x ∉ affineSpan ℝ (Set.range p), x ∈ sphereInter p r)
    (b : ZMod 2) :
    laterate hK p r b ∉ affineSpan ℝ (Set.range p) := by
  rcases hex with ⟨x, hx_not, hx_mem⟩
  have ⟨hsph, _⟩ := sphereInter_eq_pair_reflection hK hp hx_mem hx_not
  have hmem := laterate_mem_sphereInter hK hp ⟨x, hx_not, hx_mem⟩ b
  rw [hsph, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h2
  · rwa [h1]
  · rw [h2]
    intro href
    let H := affineSpan ℝ (Set.range p)
    let instH : Nonempty H := ⟨⟨p ⟨0, hK⟩, subset_affineSpan ℝ _ (Set.mem_range_self _)⟩⟩
    have hfix := (EuclideanGeometry.reflection_eq_self_iff (EuclideanGeometry.reflection H x)).mpr
      href
    rw [EuclideanGeometry.reflection_reflection] at hfix
    exact hx_not (hfix ▸ href)

/-- Any point in `sphereInter p r` outside `affineSpan ℝ (Set.range p)` with orientation bit `b`
equals `laterate hK p r b`. -/
theorem laterate_eq_of_mem_sphereInter {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (hp : AffineIndependent ℝ p)
    {r : Fin K → ℝ} {y : EuclideanSpace ℝ (Fin K)}
    (hy_mem : y ∈ sphereInter p r) (hy_not : y ∉ affineSpan ℝ (Set.range p))
    {b : ZMod 2} (hy_bit : orientationBit hK p y = b) :
    laterate hK p r b = y := by
  have hu := existsUnique_laterate hK hp ⟨y, hy_not, hy_mem⟩ b
  rw [laterate_def, dite_eq_left hu]
  exact (hu.choose_spec.2 y ⟨hy_mem, hy_bit⟩).symm

/-- An orientation-reversing affine isometry toggles the orientation bit in `laterate`. -/
theorem laterate_affineIsometry_neg {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (hp : AffineIndependent ℝ p)
    {r : Fin K → ℝ} (hex : ∃ x ∉ affineSpan ℝ (Set.range p), x ∈ sphereInter p r)
    (T : EuclideanSpace ℝ (Fin K) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin K))
    (hT : LinearMap.det T.linear.toLinearMap = -1) (b : ZMod 2) :
    laterate hK (T ∘ p) r (b + 1) = T (laterate hK p r b) := by
  let y := laterate hK p r b
  have hy_mem : y ∈ sphereInter p r := laterate_mem_sphereInter hK hp hex b
  have hy_bit : orientationBit hK p y = b := laterate_orientationBit hK hp hex b
  have hy_not : y ∉ affineSpan ℝ (Set.range p) := laterate_notMem_affineSpan hK hp hex b
  have hTp : AffineIndependent ℝ (T ∘ p) :=
    (T.toAffineEquiv.affineIndependent_iff).mpr hp
  have hTy_mem : T y ∈ sphereInter (T ∘ p) r := by
    intro j
    rw [Function.comp_apply, T.dist_map]
    exact hy_mem j
  have hTy_not : T y ∉ affineSpan ℝ (Set.range (T ∘ p)) := by
    have himg : Set.range (T ∘ p) = T.toAffineMap '' Set.range p := Set.range_comp T p
    rw [himg, ← AffineSubspace.map_span]
    rintro ⟨z, hz, hTz⟩
    exact hy_not ((T.injective hTz) ▸ hz)
  have hTy_bit : orientationBit hK (T ∘ p) (T y) = b + 1 := by
    rw [orientationBit_reflection_comp hK hp hy_not T hT, hy_bit]
  exact laterate_eq_of_mem_sphereInter hK hTp hTy_mem hTy_not hTy_bit

/-! ### Recursive branch-code embedding -/

private noncomputable def branchEmbeddingAux {K n : ℕ} (hK : 1 ≤ K)
    {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) (s : ↥(branchVertices K n) → ZMod 2)
    (m : ℕ) : EuclideanSpace ℝ (Fin K) :=
  if hm : m < n then
    let i : Fin n := ⟨m, hm⟩
    if hi : i.val < K then
      x₀ ⟨i, hi⟩
    else
      let hiK : K ≤ i.val := Nat.le_of_not_lt hi
      let p : Fin K → EuclideanSpace ℝ (Fin K) := fun j ↦
        branchEmbeddingAux hK hU x₀ d s (predEnum hU hiK j).val
      let r : Fin K → ℝ := fun j ↦ d s(predEnum hU hiK j, i)
      laterate hK p r (s ⟨i, mem_branchVertices.mpr hiK⟩)
  else 0
termination_by m
decreasing_by
  exact predEnum_lt hU hiK j

/-- Physical lateration embedding `x^θ(s)` indexed by a full binary branch code `s : ↥B → ZMod 2`,
defined by strong recursion along the DDGP vertex order. -/
noncomputable def branchEmbedding {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) (s : ↥(branchVertices K n) → ZMod 2)
    (i : Fin n) : EuclideanSpace ℝ (Fin K) :=
  branchEmbeddingAux hK hU x₀ d s i.val

/-- On seed vertices (`i.val < K`), `branchEmbedding` returns the prescribed seed coordinates. -/
theorem branchEmbedding_seed {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) (s : ↥(branchVertices K n) → ZMod 2)
    {i : Fin n} (hi : i.val < K) :
    branchEmbedding hK hU x₀ d s i = x₀ ⟨i, hi⟩ := by
  unfold branchEmbedding
  rw [branchEmbeddingAux, dite_eq_left_of_eq_true (eq_true i.isLt)]
  dsimp only
  have hi' : (⟨i.val, i.isLt⟩ : Fin n).val < K := hi
  rw [dite_eq_left_of_eq_true (eq_true hi')]

/-- On non-seed vertices (`K ≤ i.val`), `branchEmbedding` applies `laterate` to the predecessor
frame and distance values selected by `s`. -/
theorem branchEmbedding_succ {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) (s : ↥(branchVertices K n) → ZMod 2)
    {i : Fin n} (hi : K ≤ i.val) :
    branchEmbedding hK hU x₀ d s i =
      laterate hK
        (fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hi j))
        (fun j ↦ d s(predEnum hU hi j, i))
        (s ⟨i, mem_branchVertices.mpr hi⟩) := by
  unfold branchEmbedding
  conv_lhs => rw [branchEmbeddingAux]
  rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
  dsimp only
  have hnot : ¬ (⟨i.val, i.isLt⟩ : Fin n).val < K := not_lt_of_ge hi
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- `branchEmbedding ... s i` depends only on the values of `s` at non-seed vertices in
`fixingSet U i`. -/
theorem branchEmbedding_eq_of_eqOn_fixingSet {K n : ℕ} (hK : 1 ≤ K)
    {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) {s₁ s₂ : ↥(branchVertices K n) → ZMod 2} {i : Fin n}
    (hagree : ∀ j ∈ fixingSet U i, ∀ hj : K ≤ j.val,
      s₁ ⟨j, mem_branchVertices.mpr hj⟩ = s₂ ⟨j, mem_branchVertices.mpr hj⟩) :
    branchEmbedding hK hU x₀ d s₁ i = branchEmbedding hK hU x₀ d s₂ i := by
  suffices h : ∀ m (hm : m < n) (i : Fin n), i.val = m →
      (∀ j ∈ fixingSet U i, ∀ hj : K ≤ j.val,
        s₁ ⟨j, mem_branchVertices.mpr hj⟩ = s₂ ⟨j, mem_branchVertices.mpr hj⟩) →
      branchEmbedding hK hU x₀ d s₁ i = branchEmbedding hK hU x₀ d s₂ i from
    h i.val i.isLt i rfl hagree
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm i hival hi_agree
    by_cases hiK : i.val < K
    · rw [branchEmbedding_seed hK hU x₀ d s₁ hiK, branchEmbedding_seed hK hU x₀ d s₂ hiK]
    · have hi : K ≤ i.val := Nat.le_of_not_lt hiK
      rw [branchEmbedding_succ hK hU x₀ d s₁ hi, branchEmbedding_succ hK hU x₀ d s₂ hi]
      have hs_eq : s₁ ⟨i, mem_branchVertices.mpr hi⟩ = s₂ ⟨i, mem_branchVertices.mpr hi⟩ :=
        hi_agree i (self_mem_fixingSet U i) hi
      have hp_eq :
          (fun j ↦ branchEmbedding hK hU x₀ d s₁ (predEnum hU hi j)) =
            (fun j ↦ branchEmbedding hK hU x₀ d s₂ (predEnum hU hi j)) := by
        funext j
        have hlt : (predEnum hU hi j).val < m := hival ▸ predEnum_lt hU hi j
        refine ih _ hlt (predEnum hU hi j).isLt _ rfl ?_
        intro w hw hwK
        exact hi_agree w (fixingSet_subset_of_mem hU (predEnum_mem hU hi j) hw) hwK
      rw [hp_eq, hs_eq]

/-- If two branch codes agree on `constrainedBranches K G U`, their embeddings coincide on every
vertex in `relevantVertices K G U`. -/
theorem branchEmbedding_eq_of_eqOn_constrained {K n : ℕ} (hK : 1 ≤ K)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) {s₁ s₂ : ↥(branchVertices K n) → ZMod 2}
    (hagree : ∀ j (hj : j ∈ constrainedBranches K G U),
      s₁ ⟨j, constrainedBranches_subset_branchVertices K G U hj⟩ =
        s₂ ⟨j, constrainedBranches_subset_branchVertices K G U hj⟩)
    {i : Fin n} (hi : i ∈ relevantVertices K G U) :
    branchEmbedding hK hU x₀ d s₁ i = branchEmbedding hK hU x₀ d s₂ i := by
  refine branchEmbedding_eq_of_eqOn_fixingSet hK hU x₀ d ?_
  intro j hj hjK
  have hjL : j ∈ relevantVertices K G U := fixingSet_subset_relevantVertices hU hi hj
  have hjBc : j ∈ constrainedBranches K G U := mem_constrainedBranches.mpr ⟨hjL, hjK⟩
  exact hagree j hjBc

/-! ### Nondegenerate parameters (`def:nondegenerate-params`) -/

/-- Nondegenerate DDGP parameters (Definition ): at every
non-seed vertex `i` and branch code `s`, the `K`-sphere intersection centered at the predecessor
positions consists of two distinct points. -/
def IsNondegenerateParams {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ (s : ↥(branchVertices K n) → ZMod 2) (i : Fin n) (hi : K ≤ i.val),
    let p := fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hi j)
    let r := fun j ↦ d s(predEnum hU hi j, i)
    ∃ a b, a ≠ b ∧ sphereInter p r = {a, b}

theorem isNondegenerateParams_def {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) :
    IsNondegenerateParams hK hU x₀ d ↔
      ∀ (s : ↥(branchVertices K n) → ZMod 2) (i : Fin n) (hi : K ≤ i.val),
        let p := fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hi j)
        let r := fun j ↦ d s(predEnum hU hi j, i)
        ∃ a b, a ≠ b ∧ sphereInter p r = {a, b} := by
  unfold IsNondegenerateParams
  rfl

/-- Under nondegeneracy, the `K` predecessor positions of every non-seed vertex `i` are affinely
independent and span an affine hyperplane. -/
theorem branchEmbedding_pred_affineIndependent {K n : ℕ} {hK : 1 ≤ K}
    {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    (hnd : IsNondegenerateParams hK hU x₀ d) (s : ↥(branchVertices K n) → ZMod 2)
    {i : Fin n} (hi : K ≤ i.val) :
    AffineIndependent ℝ (fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hi j)) ∧
      Module.finrank ℝ
          (affineSpan ℝ
            (Set.range (fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hi j)))).direction =
        K - 1 := by
  rcases hnd s i hi with ⟨a, b, hab, hsph⟩
  have h := affineIndependent_of_two_mem_sphereInter hK hab hsph
  exact ⟨h.1, h.2.2.2⟩

/-- Under nondegeneracy, every discretization edge from a predecessor `u ∈ U i` to `i` has exact
Euclidean distance `d s(u, i)`. -/
theorem branchEmbedding_dist_discretization {K n : ℕ} {hK : 1 ≤ K}
    {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    (hnd : IsNondegenerateParams hK hU x₀ d) (s : ↥(branchVertices K n) → ZMod 2)
    {i : Fin n} (hi : K ≤ i.val) {u : Fin n} (hu : u ∈ U i) :
    dist (branchEmbedding hK hU x₀ d s i) (branchEmbedding hK hU x₀ d s u) = d s(u, i) := by
  rcases hnd s i hi with ⟨a, b, hab, hsph⟩
  obtain ⟨hp, ha_not, _, _⟩ := affineIndependent_of_two_mem_sphereInter hK hab hsph
  have ha_mem : a ∈ sphereInter
      (fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hi j))
      (fun j ↦ d s(predEnum hU hi j, i)) := by
    rw [hsph]; exact Set.mem_insert a {b}
  have hsucc := branchEmbedding_succ hK hU x₀ d s hi
  have hmem := laterate_mem_sphereInter hK hp ⟨a, ha_not, ha_mem⟩
    (s ⟨i, mem_branchVertices.mpr hi⟩)
  rw [← hsucc] at hmem
  have hu_range : u ∈ Set.range (predEnum hU hi) := by
    rw [range_predEnum hU hi]; exact hu
  rcases hu_range with ⟨j, rfl⟩
  exact hmem j

/-! ### Solution sets `Ξ`, `Ξ_F`, and the free factorization `|Ξ| = 2^f |Ξ_F|` -/

/-- Restriction of a full branch code `s : ↥B → ZMod 2` to the pruning-constrained coordinates
`↥B_c → ZMod 2`. -/
def restrictToConstrained (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (s : ↥(branchVertices K n) → ZMod 2) :
    ↥(constrainedBranches K G U) → ZMod 2 :=
  fun j ↦ s ⟨j.1, constrainedBranches_subset_branchVertices K G U j.2⟩

@[simp, grind =]
theorem restrictToConstrained_apply (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (s : ↥(branchVertices K n) → ZMod 2)
    (j : ↥(constrainedBranches K G U)) :
    restrictToConstrained K G U s j =
      s ⟨j.1, constrainedBranches_subset_branchVertices K G U j.2⟩ := by
  unfold restrictToConstrained
  rfl

/-- Extension of a constrained branch code `sc : ↥B_c → ZMod 2` to `↥B → ZMod 2` by zero on the
free branch set `B_f`. -/
def extendZero (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (sc : ↥(constrainedBranches K G U) → ZMod 2) :
    ↥(branchVertices K n) → ZMod 2 :=
  fun j ↦ if hj : j.1 ∈ constrainedBranches K G U then sc ⟨j.1, hj⟩ else 0

@[simp]
theorem extendZero_apply_of_mem {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (sc : ↥(constrainedBranches K G U) → ZMod 2)
    {j : ↥(branchVertices K n)} (hj : j.1 ∈ constrainedBranches K G U) :
    extendZero K G U sc j = sc ⟨j.1, hj⟩ := by
  unfold extendZero
  exact dite_eq_left hj

@[simp]
theorem extendZero_apply_of_notMem {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (sc : ↥(constrainedBranches K G U) → ZMod 2)
    {j : ↥(branchVertices K n)} (hj : j.1 ∉ constrainedBranches K G U) :
    extendZero K G U sc j = 0 := by
  unfold extendZero
  exact dite_eq_right hj

@[simp]
theorem restrictToConstrained_extendZero (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n))
    (sc : ↥(constrainedBranches K G U) → ZMod 2) :
    restrictToConstrained K G U (extendZero K G U sc) = sc := by
  ext ⟨j, hj⟩
  simp [restrictToConstrained_apply, hj]

/-- The full solution code set `Ξ`. -/
def fullSolutionSet {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) : Set (↥(branchVertices K n) → ZMod 2) :=
  {s | ∀ e ∈ G.edgeFinset, ∀ a b, e = s(a, b) →
    dist (branchEmbedding hK hU x₀ d s a) (branchEmbedding hK hU x₀ d s b) = d e}

@[simp, grind =]
theorem mem_fullSolutionSet {K n : ℕ} {hK : 1 ≤ K} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    {s : ↥(branchVertices K n) → ZMod 2} :
    s ∈ fullSolutionSet hK hU x₀ d ↔
      ∀ e ∈ G.edgeFinset, ∀ a b, e = s(a, b) →
        dist (branchEmbedding hK hU x₀ d s a) (branchEmbedding hK hU x₀ d s b) = d e := by
  unfold fullSolutionSet
  rfl

/-- The constrained solution code set `Ξ_F`. -/
def constrainedSolutionSet {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) : Set (↥(constrainedBranches K G U) → ZMod 2) :=
  {sc | ∀ e ∈ activeEdges K G U, ∀ a b, e = s(a, b) →
    dist (branchEmbedding hK hU x₀ d (extendZero K G U sc) a)
      (branchEmbedding hK hU x₀ d (extendZero K G U sc) b) = d e}

@[simp, grind =]
theorem mem_constrainedSolutionSet {K n : ℕ} {hK : 1 ≤ K} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    {sc : ↥(constrainedBranches K G U) → ZMod 2} :
    sc ∈ constrainedSolutionSet hK hU x₀ d ↔
      ∀ e ∈ activeEdges K G U, ∀ a b, e = s(a, b) →
        dist (branchEmbedding hK hU x₀ d (extendZero K G U sc) a)
          (branchEmbedding hK hU x₀ d (extendZero K G U sc) b) = d e := by
  unfold constrainedSolutionSet
  rfl

/-- Well-definedness of `Ξ_F` under any full extension `s` of `sc`: the active-edge distances of
`branchEmbedding ... s` depend only on `restrictToConstrained K G U s`. -/
theorem mem_constrainedSolutionSet_iff_of_restrict {K n : ℕ} {hK : 1 ≤ K}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)}
    {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    {s : ↥(branchVertices K n) → ZMod 2} {sc : ↥(constrainedBranches K G U) → ZMod 2}
    (hres : restrictToConstrained K G U s = sc) :
    sc ∈ constrainedSolutionSet hK hU x₀ d ↔
      ∀ e ∈ activeEdges K G U, ∀ a b, e = s(a, b) →
        dist (branchEmbedding hK hU x₀ d s a) (branchEmbedding hK hU x₀ d s b) = d e := by
  have hagree : ∀ j (hj : j ∈ constrainedBranches K G U),
      s ⟨j, constrainedBranches_subset_branchVertices K G U hj⟩ =
        extendZero K G U sc ⟨j, constrainedBranches_subset_branchVertices K G U hj⟩ := by
    intro j hj
    have h1 := congrFun hres ⟨j, hj⟩
    rw [restrictToConstrained_apply] at h1
    rw [h1, extendZero_apply_of_mem sc hj]
  rw [mem_constrainedSolutionSet]
  constructor
  · intro hsc e he a b hab
    have haL : a ∈ relevantVertices K G U :=
      activeEdges_endpoints_mem he (hab ▸ Sym2.mem_iff.mpr (Or.inl rfl))
    have hbL : b ∈ relevantVertices K G U :=
      activeEdges_endpoints_mem he (hab ▸ Sym2.mem_iff.mpr (Or.inr rfl))
    rw [branchEmbedding_eq_of_eqOn_constrained hK hU x₀ d hagree haL,
      branchEmbedding_eq_of_eqOn_constrained hK hU x₀ d hagree hbL]
    exact hsc e he a b hab
  · intro hs e he a b hab
    have haL : a ∈ relevantVertices K G U :=
      activeEdges_endpoints_mem he (hab ▸ Sym2.mem_iff.mpr (Or.inl rfl))
    have hbL : b ∈ relevantVertices K G U :=
      activeEdges_endpoints_mem he (hab ▸ Sym2.mem_iff.mpr (Or.inr rfl))
    rw [← branchEmbedding_eq_of_eqOn_constrained hK hU x₀ d hagree haL,
      ← branchEmbedding_eq_of_eqOn_constrained hK hU x₀ d hagree hbL]
    exact hs e he a b hab

private lemma dist_eq_of_pair_eq {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) (s : ↥(branchVertices K n) → ZMod 2)
    {u v a b : Fin n} (hab : s(u, v) = s(a, b))
    (huv : dist (branchEmbedding hK hU x₀ d s v) (branchEmbedding hK hU x₀ d s u) = d s(u, v)) :
    dist (branchEmbedding hK hU x₀ d s a) (branchEmbedding hK hU x₀ d s b) = d s(a, b) := by
  rw [← hab]
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [dist_comm]; exact huv
  · exact huv

/-- Under nondegeneracy and existence of at least one full realization, a branch code `s` lies in
`Ξ` if and only if its constrained restriction lies in `Ξ_F`. -/
theorem mem_fullSolutionSet_iff {K n : ℕ} {hK : 1 ≤ K} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)}
    {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    (hnd : IsNondegenerateParams hK hU x₀ d)
    (hne : (fullSolutionSet hK hU x₀ d).Nonempty)
    (s : ↥(branchVertices K n) → ZMod 2) :
    s ∈ fullSolutionSet hK hU x₀ d ↔
      restrictToConstrained K G U s ∈ constrainedSolutionSet hK hU x₀ d := by
  rw [mem_constrainedSolutionSet_iff_of_restrict rfl]
  constructor
  · intro hs e he a b hab
    exact hs e (activeEdges_subset_edgeFinset G U hU he) a b hab
  · intro hsF e he a b hab
    by_cases heD : e ∈ discretizationEdges K n U
    · rw [mem_discretizationEdges] at heD
      rcases heD with ⟨u, hu, v, hv, huv, rfl⟩ | ⟨i, hi, u, hu, rfl⟩
      · rcases hne with ⟨s₀, hs₀⟩
        rw [mem_seedVertices] at hu hv
        have hadj : G.Adj u v := hU.seed_clique hu hv huv
        have heG : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        have h0 := hs₀ s(u, v) heG a b hab
        have ha : a ∈ seedVertices K n := by
          have ha_mem : a ∈ s(u, v) := hab ▸ Sym2.mem_iff.mpr (Or.inl rfl)
          rw [Sym2.mem_iff] at ha_mem
          rcases ha_mem with rfl | rfl <;> exact mem_seedVertices.mpr ‹_›
        have hb : b ∈ seedVertices K n := by
          have hb_mem : b ∈ s(u, v) := hab ▸ Sym2.mem_iff.mpr (Or.inr rfl)
          rw [Sym2.mem_iff] at hb_mem
          rcases hb_mem with rfl | rfl <;> exact mem_seedVertices.mpr ‹_›
        rw [branchEmbedding_seed hK hU x₀ d s (mem_seedVertices.mp ha),
          branchEmbedding_seed hK hU x₀ d s (mem_seedVertices.mp hb),
          ← branchEmbedding_seed hK hU x₀ d s₀ (mem_seedVertices.mp ha),
          ← branchEmbedding_seed hK hU x₀ d s₀ (mem_seedVertices.mp hb)]
        exact h0
      · rw [mem_branchVertices] at hi
        have huv := branchEmbedding_dist_discretization hnd s hi hu
        rw [hab]
        exact dist_eq_of_pair_eq hK hU x₀ d s hab huv
    · have heP : e ∈ pruningEdges K G U := mem_pruningEdges.mpr ⟨he, heD⟩
      exact hsF e (pruningEdges_subset_activeEdges K G U heP) a b hab

private lemma freeBranches_subset_branchVertices {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} :
    freeBranches K G U ⊆ branchVertices K n := by
  intro i hi
  rw [mem_freeBranches] at hi
  exact mem_branchVertices.mpr hi.1

private lemma mem_freeBranches_of_notMem {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} {i : Fin n}
    (hiB : i ∈ branchVertices K n) (hiBc : i ∉ constrainedBranches K G U) :
    i ∈ freeBranches K G U := by
  rw [mem_branchVertices] at hiB
  rw [mem_freeBranches]
  refine ⟨hiB, fun hiL ↦ hiBc (mem_constrainedBranches.mpr ⟨hiL, hiB⟩)⟩

private def splitBranchCodeEquiv (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    (↥(branchVertices K n) → ZMod 2) ≃
      (↥(constrainedBranches K G U) → ZMod 2) × (↥(freeBranches K G U) → ZMod 2) where
  toFun s :=
    (restrictToConstrained K G U s,
      fun j ↦ s ⟨j.1, freeBranches_subset_branchVertices j.2⟩)
  invFun p j :=
    if hj : j.1 ∈ constrainedBranches K G U then p.1 ⟨j.1, hj⟩
    else p.2 ⟨j.1, mem_freeBranches_of_notMem j.2 hj⟩
  left_inv s := by
    funext j
    by_cases hj : j.1 ∈ constrainedBranches K G U
    · dsimp only
      rw [dite_eq_left hj, restrictToConstrained_apply]
    · dsimp only
      rw [dite_eq_right hj]
  right_inv p := by
    apply Prod.ext
    · funext ⟨j, hj⟩
      dsimp only
      rw [restrictToConstrained_apply, dite_eq_left hj]
    · funext ⟨j, hj⟩
      have hjnot : j ∉ constrainedBranches K G U :=
        (Finset.disjoint_right.mp (disjoint_constrainedBranches_freeBranches K G U)) hj
      dsimp only
      rw [dite_eq_right hjnot]

private lemma splitBranchCodeEquiv_fst (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) (s : ↥(branchVertices K n) → ZMod 2) :
    (splitBranchCodeEquiv K G U s).1 = restrictToConstrained K G U s :=
  rfl

/-- Factorization of the full solution count `|Ξ| = 2^f |Ξ_F|` under nondegenerate parameters
and existence of a reference realization. -/
theorem natCard_fullSolutionSet {K n : ℕ} {hK : 1 ≤ K} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)}
    {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    (hnd : IsNondegenerateParams hK hU x₀ d)
    (hne : (fullSolutionSet hK hU x₀ d).Nonempty) :
    Nat.card (fullSolutionSet hK hU x₀ d) =
      2 ^ freeBranchCount K G U * Nat.card (constrainedSolutionSet hK hU x₀ d) := by
  let eSplit := splitBranchCodeEquiv K G U
  let eSol : ↥(fullSolutionSet hK hU x₀ d) ≃
      ↥(constrainedSolutionSet hK hU x₀ d) × (↥(freeBranches K G U) → ZMod 2) :=
    { toFun := fun ⟨s, hs⟩ ↦
        ⟨⟨(eSplit s).1, by
          rw [splitBranchCodeEquiv_fst]
          exact (mem_fullSolutionSet_iff hnd hne s).mp hs⟩, (eSplit s).2⟩
      invFun := fun ⟨⟨sc, hsc⟩, sf⟩ ↦
        ⟨eSplit.symm (sc, sf), by
          rw [mem_fullSolutionSet_iff hnd hne, ← splitBranchCodeEquiv_fst]
          have h1 : (eSplit (eSplit.symm (sc, sf))).1 = sc :=
            congrArg Prod.fst (eSplit.apply_symm_apply (sc, sf))
          rw [h1]
          exact hsc⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (eSplit.symm_apply_apply s)
      right_inv := fun ⟨⟨sc, hsc⟩, sf⟩ ↦ by
        dsimp only
        apply Prod.ext
        · exact Subtype.ext (congrArg Prod.fst (eSplit.apply_symm_apply (sc, sf)))
        · have h2 := congrArg Prod.snd (eSplit.apply_symm_apply (sc, sf))
          exact h2 }
  rw [Nat.card_congr eSol, Nat.card_prod, Nat.card_fun, Nat.card_zmod]
  have hcard : Nat.card ↥(freeBranches K G U) = (freeBranches K G U).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard, freeBranchCount_eq_card, mul_comm]

end Papers.arxiv_2607_27213
