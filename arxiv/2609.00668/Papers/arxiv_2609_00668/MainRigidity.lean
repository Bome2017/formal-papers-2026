module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongha Lee, Suhwan Lee, Jae Won Lee,
   "Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations",
   arXiv:2609.00668, https://arxiv.org/abs/2609.00668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00668.SeparationFlatness

/-!
# Finite-Dilation Rigidity and Affine / Coordinate Hyperplane Characterization

This module proves the main rigidity theorem: for `3 ≤ n` and positive pair-sum nonresonant
weights `g`, a connected embedded `C^2` hypersurface `S ⊂ ℝ^n` has Euclidean minimal diagonal
images `D_t S` for `n.choose 2` distinct positive parameters `t` (equivalently, for all `t > 0`)
if and only if `S` is a connected open subset of an affine hyperplane. It also derives the
three-dilation criterion in `ℝ^3` and the coordinate-hyperplane classification in the
`D_t`-invariant case, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_00668.affineHyperplane`, `Papers.arxiv_2609_00668.coordHyperplane`,
  `Papers.arxiv_2609_00668.isRegularDefiningFunction_affineHyperplane`,
  `Papers.arxiv_2609_00668.isEmbeddedAnalyticHypersurface_affineHyperplane_inter`,
  `Papers.arxiv_2609_00668.isEuclideanMinimal_affineHyperplane_inter`,
  `Papers.arxiv_2609_00668.image_diagDilation_affineHyperplane`: affine and coordinate
  hyperplanes, their minimality, and their transformation under diagonal dilations.
- `Papers.arxiv_2609_00668.thm_main`, `Papers.arxiv_2609_00668.thm_main_exactCard`,
  `Papers.arxiv_2609_00668.ex_affine`: finite-dilation rigidity and affine hyperplane
  characterization in dimension `n ≥ 3`.
- `Papers.arxiv_2609_00668.cor_3d`: three distinct dilations suffice for rigidity in `ℝ^3` under
  pairwise distinct positive weights.
- `Papers.arxiv_2609_00668.IsConnectedOpenInCoordHyperplane`,
  `Papers.arxiv_2609_00668.cor_invariant`, `Papers.arxiv_2609_00668.cor_invariant_iff`:
  classification of `D_t`-invariant minimal hypersurfaces in the nonresonant regime as connected
  `D_t`-invariant open subsets of coordinate hyperplanes.

## Source correspondence

- `\label{thm:main}`: `thm_main`, `thm_main_exactCard`.
- `\label{ex:affine}`: `image_diagDilation_affineHyperplane`, `ex_affine`.
- `\label{cor:3d}`: `cor_3d`.
- `\label{cor:invariant}`: `IsConnectedOpenInCoordHyperplane`, `cor_invariant`,
  `isEuclideanMinimal_coordHyperplane`, `image_diagDilation_coordHyperplane`, `cor_invariant_iff`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_00668

/-! ### 1. Affine and coordinate hyperplanes under diagonal dilations -/

section AffineHyperplanes

/-- The affine hyperplane `{x : EuclideanSpace ℝ (Fin n) | ⟪a, x⟫ = b}`. -/
def affineHyperplane {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪a, x⟫ = b}

theorem mem_affineHyperplane_iff {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)} {b : ℝ} :
    x ∈ affineHyperplane a b ↔ ⟪a, x⟫ = b := by rfl

/-- The `i`-th coordinate hyperplane `{x : EuclideanSpace ℝ (Fin n) | x i = 0}`. -/
def coordHyperplane (n : ℕ) (i : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x i = 0}

theorem mem_coordHyperplane_iff {n : ℕ} {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordHyperplane n i ↔ x i = 0 := by rfl

/-- Coordinate hyperplanes as affine hyperplanes with standard basis normal. -/
theorem coordHyperplane_eq_affineHyperplane {n : ℕ} (i : Fin n) :
    coordHyperplane n i = affineHyperplane (EuclideanSpace.single i 1) 0 := by
  ext x
  simp [coordHyperplane, affineHyperplane, EuclideanSpace.inner_single_left]

private theorem fderiv_affineDefiningFun {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪a, z⟫ - b) x = innerSL ℝ a := by
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪a, z⟫ - b) (innerSL ℝ a) x := by
    simpa using (innerSL ℝ a).hasFDerivAt.sub_const b
  exact hd.fderiv

private theorem gradient_affineDefiningFun {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪a, z⟫ - b) x = a := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_affineDefiningFun, innerSL_apply_apply]

private theorem levelSetMinOp_affineDefiningFun {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    levelSetMinOp (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪a, z⟫ - b) x = 0 := by
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪a, z⟫ - b) = fun _ ↦ innerSL ℝ a :=
    funext (fderiv_affineDefiningFun a b)
  have hhess : ∀ i j : Fin n,
      coordHessian (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪a, z⟫ - b) i j x = 0 := by
    intro i j
    rw [coordHessian_def, hessianBilin_def, hfd]
    simp
  rw [levelSetMinOp_def, laplacian_def, hessianBilin_def, hfd]
  simp [hhess]

/-- On any open set `U`, `x ↦ ⟪a, x⟫ - b` (`a ≠ 0`) is a regular defining function for
`affineHyperplane a b ∩ U`. -/
theorem isRegularDefiningFunction_affineHyperplane {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ≠ 0) (b : ℝ) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsRegularDefiningFunction (affineHyperplane a b ∩ U) U (fun x ↦ ⟪a, x⟫ - b) := by
  rw [isRegularDefiningFunction_iff]
  refine ⟨hU, ((innerSL ℝ a).contDiff.sub contDiff_const).contDiffOn, ?_, ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_affineHyperplane_iff, mem_ofPred_eq, sub_eq_zero]
    tauto
  · intro x _
    rw [gradient_affineDefiningFun]
    exact ha

/-- Every open piece `affineHyperplane a b ∩ U` (`1 ≤ n`, `a ≠ 0`) is an embedded `C^2`
hypersurface. -/
theorem isEmbeddedC2Hypersurface_affineHyperplane_inter {n : ℕ} (hn : 1 ≤ n)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsEmbeddedC2Hypersurface (affineHyperplane a b ∩ U) :=
  isEmbeddedC2Hypersurface_of_global_regularDefiningFunction hn inter_subset_right
    (isRegularDefiningFunction_affineHyperplane ha b hU)

/-- Every open piece `affineHyperplane a b ∩ U` (`2 ≤ n`, `a ≠ 0`) is Euclidean minimal. -/
theorem isEuclideanMinimal_affineHyperplane_inter {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsEuclideanMinimal (affineHyperplane a b ∩ U) := by
  rw [prop_minop hn inter_subset_right (isRegularDefiningFunction_affineHyperplane ha b hU)]
  intro x _
  exact levelSetMinOp_affineDefiningFun a b x

/-- **Diagonal image of an affine hyperplane**: for `t > 0`,
`diagDilation g t '' affineHyperplane a b = {y | ∑ i, a i * t ^ (-g i) * y i = b}`. -/
theorem image_diagDilation_affineHyperplane {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    diagDilation g t '' affineHyperplane a b =
      {y : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, a i * t ^ (-g i) * y i = b} := by
  ext y
  simp only [mem_image, mem_affineHyperplane_iff, mem_ofPred_eq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diagDilation_apply, Real.rpow_neg ht.le]
    have hpos : t ^ g i ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    calc
      a.ofLp i * (t ^ g i)⁻¹ * (t ^ g i * x.ofLp i) =
          a.ofLp i * x.ofLp i * ((t ^ g i)⁻¹ * t ^ g i) := by ring
      _ = x.ofLp i * a.ofLp i := by rw [inv_mul_cancel₀ hpos, mul_one, mul_comm]
  · intro hy
    refine ⟨diagDilation g t⁻¹ y, ?_, diagDilation_apply_inv g ht y⟩
    rw [← hy]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diagDilation_apply]
    rw [Real.rpow_neg ht.le, Real.inv_rpow ht.le]
    ring

/-- Equivalent inner-product form `diagDilation g t '' affineHyperplane a b =
affineHyperplane (diagDilation g t⁻¹ a) b` for `t > 0`. -/
theorem image_diagDilation_affineHyperplane_eq {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    diagDilation g t '' affineHyperplane a b = affineHyperplane (diagDilation g t⁻¹ a) b := by
  rw [image_diagDilation_affineHyperplane g ht]
  ext y
  simp only [mem_ofPred_eq, mem_affineHyperplane_iff, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, diagDilation_apply]
  refine Eq.congr ?_ rfl
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_neg ht.le, Real.inv_rpow ht.le]
  ring

/-- `IsConnectedOpenInAffineHyperplane` is preserved by `diagDilation g t` for `t > 0`. -/
theorem IsConnectedOpenInAffineHyperplane.image_diagDilation {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsConnectedOpenInAffineHyperplane S)
    (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    IsConnectedOpenInAffineHyperplane (diagDilation g t '' S) := by
  obtain ⟨hconn, a, b, U, ha, hU, rfl⟩ := isConnectedOpenInAffineHyperplane_iff.1 hS
  let e := diagDilationEquiv g ht
  have he_img : ∀ T : Set (EuclideanSpace ℝ (Fin n)), diagDilation g t '' T = e '' T := fun T ↦ by
    ext y; simp [e, diagDilationEquiv_apply]
  rw [isConnectedOpenInAffineHyperplane_iff]
  refine ⟨hconn.image _ (diagDilation g t).continuous.continuousOn,
    diagDilation g t⁻¹ a, b, diagDilation g t '' U, ?_, ?_, ?_⟩
  · intro h0
    apply ha
    have h1 := congrArg (diagDilation g t) h0
    rwa [diagDilation_apply_inv g ht, map_zero] at h1
  · rw [he_img U]
    exact e.toHomeomorph.isOpenMap U hU
  · change diagDilation g t '' (affineHyperplane a b ∩ U) =
      affineHyperplane (diagDilation g t⁻¹ a) b ∩ diagDilation g t '' U
    rw [he_img (affineHyperplane a b ∩ U), Set.image_inter e.injective,
      ← he_img (affineHyperplane a b), ← he_img U, image_diagDilation_affineHyperplane_eq g ht]

/-- Every connected open subset of an affine hyperplane in `ℝ^n` (`2 ≤ n`) is Euclidean minimal. -/
theorem IsConnectedOpenInAffineHyperplane.isEuclideanMinimal {n : ℕ} (hn : 2 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsConnectedOpenInAffineHyperplane S) :
    IsEuclideanMinimal S := by
  obtain ⟨_, a, b, U, ha, hU, rfl⟩ := isConnectedOpenInAffineHyperplane_iff.1 hS
  exact isEuclideanMinimal_affineHyperplane_inter hn ha b hU

end AffineHyperplanes

/-! ### 2. Main rigidity theorem, affine example, and 3D corollary -/

section MainRigidity

/-- **Finite-dilation rigidity and affine characterization**: for `3 ≤ n`, a
connected embedded `C^2` hypersurface `S ⊂ ℝ^n`, and positive pair-sum nonresonant weights `g`, the
following are equivalent:
1. `diagDilation g t '' S` is Euclidean minimal for every `t > 0`;
2. `diagDilation g t '' S` is Euclidean minimal for at least `n.choose 2` distinct positive
   parameters `t`;
3. `S` is a connected open subset of an affine hyperplane. -/
theorem thm_main {n : ℕ} (hn : 3 ≤ n) {g : Fin n → ℝ}
    (_hg_pos : IsPosWeights g) (hg_nr : IsPairSumNonresonant g)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conn : IsConnected S)
    (hS : IsEmbeddedC2Hypersurface S) :
    List.TFAE
      [ ∀ t : ℝ, 0 < t → IsEuclideanMinimal (diagDilation g t '' S),
        ∃ T : Finset ℝ, n.choose 2 ≤ T.card ∧ (∀ t ∈ T, 0 < t) ∧
          ∀ t ∈ T, IsEuclideanMinimal (diagDilation g t '' S),
        IsConnectedOpenInAffineHyperplane S ] := by
  tfae_have 1 → 2 := by
    intro hall
    let T : Finset ℝ := (Finset.range (n.choose 2)).image fun k : ℕ ↦ (k : ℝ) + 1
    refine ⟨T, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h ↦ by exact_mod_cast add_right_cancel h),
        Finset.card_range]
    · intro t ht; rcases Finset.mem_image.1 ht with ⟨k, _, rfl⟩; positivity
    · intro t ht; rcases Finset.mem_image.1 ht with ⟨k, _, rfl⟩; exact hall _ (by positivity)
  tfae_have 2 → 3 := by
    rintro ⟨T, hT_card, hT_pos, hT_min⟩
    have hcoeff : ∀ x₀ ∈ S, ∃ U F, x₀ ∈ U ∧ IsRegularDefiningFunction S U F ∧
        ∀ x ∈ S ∩ U, ∀ i j : Fin n, pairCoeff F i j x = 0 := by
      intro x₀ hx₀
      obtain ⟨U, F, hx₀U, hF⟩ :=
        (isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction (by omega)).1 hS x₀ hx₀
      exact ⟨U, F, hx₀U, hF, fun x hx i j ↦ lem_separation hg_nr hF hT_card hT_pos hT_min hx i j⟩
    exact isConnectedOpenInAffineHyperplane_of_secondFundamentalFormVec_eq_zero (by omega)
      hS_conn hS (lem_allcoeffflat (by omega) hS hcoeff)
  tfae_have 3 → 1 :=
    fun haff t ht ↦ (haff.image_diagDilation g ht).isEuclideanMinimal (by omega)
  tfae_finish

/-- Pairwise equivalence form of **Theorem 3.1**. -/
theorem thm_main_iff {n : ℕ} (hn : 3 ≤ n) {g : Fin n → ℝ}
    (hg_pos : IsPosWeights g) (hg_nr : IsPairSumNonresonant g)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conn : IsConnected S)
    (hS : IsEmbeddedC2Hypersurface S) :
    ((∀ t : ℝ, 0 < t → IsEuclideanMinimal (diagDilation g t '' S)) ↔
      (∃ T : Finset ℝ, n.choose 2 ≤ T.card ∧ (∀ t ∈ T, 0 < t) ∧
        ∀ t ∈ T, IsEuclideanMinimal (diagDilation g t '' S))) ∧
    ((∃ T : Finset ℝ, n.choose 2 ≤ T.card ∧ (∀ t ∈ T, 0 < t) ∧
        ∀ t ∈ T, IsEuclideanMinimal (diagDilation g t '' S)) ↔
      IsConnectedOpenInAffineHyperplane S) ∧
    (IsConnectedOpenInAffineHyperplane S ↔
      ∀ t : ℝ, 0 < t → IsEuclideanMinimal (diagDilation g t '' S)) :=
  ⟨(thm_main hn hg_pos hg_nr hS_conn hS).out 1 2,
   (thm_main hn hg_pos hg_nr hS_conn hS).out 2 3,
   (thm_main hn hg_pos hg_nr hS_conn hS).out 3 1⟩

/-- Exact-cardinality (`T.card = n.choose 2`) version of **Theorem 3.1**. -/
theorem thm_main_exactCard {n : ℕ} (hn : 3 ≤ n) {g : Fin n → ℝ}
    (hg_pos : IsPosWeights g) (hg_nr : IsPairSumNonresonant g)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conn : IsConnected S)
    (hS : IsEmbeddedC2Hypersurface S) {T : Finset ℝ} (hT_card : T.card = n.choose 2)
    (hT_pos : ∀ t ∈ T, 0 < t)
    (hT_min : ∀ t ∈ T, IsEuclideanMinimal (diagDilation g t '' S)) :
    IsConnectedOpenInAffineHyperplane S := by
  have h23 := (thm_main hn hg_pos hg_nr hS_conn hS).out 2 3
  exact h23.1 ⟨T, le_of_eq hT_card.symm, hT_pos, hT_min⟩

/-- **Affine hyperplane converse example**: for `2 ≤ n`, every affine
hyperplane `P = affineHyperplane a b` (`a ≠ 0`) is Euclidean minimal, and for every `t > 0` its
diagonal image `diagDilation g t '' P` is an affine hyperplane and Euclidean minimal. -/
theorem ex_affine {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ) :
    IsEuclideanMinimal (affineHyperplane a b) ∧
      ∀ t > 0, IsEuclideanMinimal (diagDilation g t '' affineHyperplane a b) := by
  have hminP : IsEuclideanMinimal (affineHyperplane a b) := by
    simpa using isEuclideanMinimal_affineHyperplane_inter hn ha b isOpen_univ
  refine ⟨hminP, fun t ht ↦ ?_⟩
  rw [image_diagDilation_affineHyperplane_eq g ht]
  have ha' : diagDilation g t⁻¹ a ≠ 0 := by
    intro h0; apply ha
    have h1 := congrArg (diagDilation g t) h0
    rwa [diagDilation_apply_inv g ht, map_zero] at h1
  simpa using isEuclideanMinimal_affineHyperplane_inter hn ha' b isOpen_univ

/-- **Three dilations suffice in `ℝ^3`**: if `S ⊂ ℝ^3` is a connected embedded
`C^2` surface and `g : Fin 3 → ℝ` has pairwise distinct positive weights, then minimality of
`diagDilation g t '' S` for three distinct positive values `t ∈ T` forces `S` to be a connected
open subset of an affine plane. -/
theorem cor_3d {g : Fin 3 → ℝ} (hg_pos : IsPosWeights g) (hg_inj : Function.Injective g)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS_conn : IsConnected S)
    (hS : IsEmbeddedC2Hypersurface S) {T : Finset ℝ} (hT_card : T.card = 3)
    (hT_pos : ∀ t ∈ T, 0 < t)
    (hT_min : ∀ t ∈ T, IsEuclideanMinimal (diagDilation g t '' S)) :
    IsConnectedOpenInAffineHyperplane S :=
  thm_main_exactCard (by norm_num) hg_pos ((isPairSumNonresonant_fin3_iff g).2 hg_inj)
    hS_conn hS (by simpa using hT_card) hT_pos hT_min

end MainRigidity

/-! ### 3. `D_t`-invariant minimal hypersurfaces and coordinate hyperplanes -/

section InvariantCase

/-- A subset `S ⊆ EuclideanSpace ℝ (Fin n)` is a **connected open subset of the `i`-th coordinate
hyperplane** if `S` is connected and `S = coordHyperplane n i ∩ U` for some open set `U`. -/
def IsConnectedOpenInCoordHyperplane {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) : Prop :=
  IsConnected S ∧ ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S = coordHyperplane n i ∩ U

theorem isConnectedOpenInCoordHyperplane_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) :
    IsConnectedOpenInCoordHyperplane S i ↔
      IsConnected S ∧ ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧
        S = coordHyperplane n i ∩ U := by rfl

@[simp, grind =]
theorem isConnectedOpenInCoordHyperplane_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {i : Fin n} :
    IsConnectedOpenInCoordHyperplane S i ↔
      IsConnected S ∧ ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧
        S = coordHyperplane n i ∩ U := by rfl

/-- Every `IsConnectedOpenInCoordHyperplane S i` is in particular
`IsConnectedOpenInAffineHyperplane`. -/
theorem IsConnectedOpenInCoordHyperplane.isConnectedOpenInAffineHyperplane {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    (hS : IsConnectedOpenInCoordHyperplane S i) :
    IsConnectedOpenInAffineHyperplane S := by
  obtain ⟨hconn, U, hU, hS_eq⟩ := isConnectedOpenInCoordHyperplane_iff.1 hS
  rw [isConnectedOpenInAffineHyperplane_iff]
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  refine ⟨hconn, EuclideanSpace.single i (1 : ℝ), 0, U,
    fun h0 ↦ h1 (by
      simpa using congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp) h0) i),
    hU, ?_⟩
  rw [hS_eq]
  ext x
  simp [coordHyperplane, EuclideanSpace.inner_single_left]

private theorem affineHyperplane_normal_proportional_of_open_subset {n : ℕ}
    {a a' : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hne : (affineHyperplane a b ∩ U).Nonempty)
    (hsub : affineHyperplane a b ∩ U ⊆ affineHyperplane a' b) :
    ∃ κ : ℝ, a' = κ • a ∧ b = κ * b := by
  obtain ⟨x₀, hx₀P, hx₀U⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hU x₀ hx₀U
  have horth : ∀ v : EuclideanSpace ℝ (Fin n), ⟪a, v⟫ = 0 → ⟪a', v⟫ = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
      let s : ℝ := (r / 2) / ‖v‖
      have hs_pos : 0 < s := by positivity
      have hball : x₀ + s • v ∈ Metric.ball x₀ r := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le,
          div_mul_cancel₀ _ hnv.ne']
        linarith
      have hmemP : x₀ + s • v ∈ affineHyperplane a b := by
        rw [mem_affineHyperplane_iff, inner_add_right, inner_smul_right, hx₀P, hv, mul_zero,
          add_zero]
      have hmemP' : x₀ + s • v ∈ affineHyperplane a' b := hsub ⟨hmemP, hr_sub hball⟩
      rw [mem_affineHyperplane_iff, inner_add_right, inner_smul_right] at hmemP'
      have hx₀P' : ⟪a', x₀⟫ = b := hsub ⟨hx₀P, hx₀U⟩
      rw [hx₀P'] at hmemP'
      exact (mul_eq_zero.1 (add_eq_left.1 hmemP')).resolve_left hs_pos.ne'
  have hle_orth : (ℝ ∙ a)ᗮ ≤ (ℝ ∙ a')ᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv ⊢
    exact horth v hv
  have hle_span : ℝ ∙ a' ≤ ℝ ∙ a := by
    simpa [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le hle_orth
  obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.1 (hle_span (Submodule.mem_span_singleton_self a'))
  refine ⟨κ, hκ.symm, ?_⟩
  have hx₀P' : ⟪a', x₀⟫ = b := hsub ⟨hx₀P, hx₀U⟩
  rw [← hκ, inner_smul_left, starRingEnd_apply, star_trivial, hx₀P] at hx₀P'
  exact hx₀P'.symm

/-- **`D_t`-invariant case**: for `3 ≤ n` and positive pair-sum
nonresonant weights `g`, any connected embedded `C^2` minimal hypersurface `S ⊂ ℝ^n` invariant
under every `diagDilation g t` (`t > 0`) is a connected open subset of a coordinate hyperplane. -/
theorem cor_invariant {n : ℕ} (hn : 3 ≤ n) {g : Fin n → ℝ}
    (hg_pos : IsPosWeights g) (hg_nr : IsPairSumNonresonant g)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conn : IsConnected S)
    (hS : IsEmbeddedC2Hypersurface S) (hS_min : IsEuclideanMinimal S)
    (hS_inv : ∀ t : ℝ, 0 < t → diagDilation g t '' S = S) :
    ∃ i : Fin n, IsConnectedOpenInCoordHyperplane S i := by
  have hall_min : ∀ t : ℝ, 0 < t → IsEuclideanMinimal (diagDilation g t '' S) := fun t ht ↦ by
    rw [hS_inv t ht]; exact hS_min
  obtain ⟨_, a, b, U, ha, hU, hS_eq⟩ :=
    isConnectedOpenInAffineHyperplane_iff.1
      (((thm_main hn hg_pos hg_nr hS_conn hS).out 1 3).1 hall_min)
  have hne : (affineHyperplane a b ∩ U).Nonempty := hS_eq ▸ hS_conn.nonempty
  have hprop : ∀ t : ℝ, 0 < t →
      ∃ κ : ℝ, diagDilation g t⁻¹ a = κ • a ∧ b = κ * b := by
    intro t ht
    refine affineHyperplane_normal_proportional_of_open_subset hU hne ?_
    have hS_sub : S ⊆ affineHyperplane a b := by rw [hS_eq]; exact inter_subset_left
    change {x | ⟪a, x⟫ = b} ∩ U ⊆ affineHyperplane (diagDilation g t⁻¹ a) b
    rw [← hS_eq, ← image_diagDilation_affineHyperplane_eq g ht, ← hS_inv t ht]
    exact image_mono hS_sub
  have hb0 : b = 0 := by
    by_contra hb_ne
    obtain ⟨κ, hκa, hκb⟩ := hprop 2 (by norm_num)
    have hκ1 : κ = 1 := by
      have : b * 1 = b * κ := by simpa [mul_comm] using hκb
      exact (mul_left_cancel₀ hb_ne this).symm
    obtain ⟨i₀, hai₀⟩ : ∃ i₀ : Fin n, a i₀ ≠ 0 := by
      by_contra hall; push Not at hall; apply ha; ext i; exact hall i
    have hi₀ := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp) hκa) i₀
    simp only [diagDilation_apply, hκ1, one_smul, mul_eq_right₀ hai₀] at hi₀
    have hpow : (2⁻¹ : ℝ) ^ g i₀ = (2⁻¹ : ℝ) ^ (0 : ℝ) := by simpa using hi₀
    have hg0 := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) ≠ 1)).1 hpow
    have hpos := isPosWeights_iff.1 hg_pos i₀
    linarith
  obtain ⟨i₀, hai₀⟩ : ∃ i₀ : Fin n, a i₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply ha; ext i; exact hall i
  have ha_only : ∀ j : Fin n, j ≠ i₀ → a j = 0 := by
    intro j hj_ne
    by_contra haj
    obtain ⟨κ, hκa, _⟩ := hprop 2 (by norm_num)
    have hi₀ := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp) hκa) i₀
    have hj := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp) hκa) j
    simp only [diagDilation_apply, PiLp.smul_apply, smul_eq_mul] at hi₀ hj
    have hpow_i₀ : (2⁻¹ : ℝ) ^ g i₀ = κ := mul_right_cancel₀ hai₀ (by linarith)
    have hpow_j : (2⁻¹ : ℝ) ^ g j = κ := mul_right_cancel₀ haj (by linarith)
    have hg_eq := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) ≠ 1)).1 (hpow_i₀.trans hpow_j.symm)
    exact hj_ne (hg_nr.injective hn hg_eq.symm)
  have hP_eq : affineHyperplane a b = coordHyperplane n i₀ := by
    ext x
    simp only [mem_affineHyperplane_iff, mem_coordHyperplane_iff, hb0,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.sum_eq_single i₀
      (fun j _ hj ↦ by rw [ha_only j hj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    exact mul_eq_zero.trans ⟨fun h ↦ h.resolve_right hai₀, fun h ↦ Or.inl h⟩
  refine ⟨i₀, hS_conn, U, hU, ?_⟩
  rw [hS_eq]
  change affineHyperplane a b ∩ U = coordHyperplane n i₀ ∩ U
  rw [hP_eq]

/-- Every coordinate hyperplane `coordHyperplane n i` (`2 ≤ n`) is Euclidean minimal. -/
theorem isEuclideanMinimal_coordHyperplane {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    IsEuclideanMinimal (coordHyperplane n i) := by
  rw [coordHyperplane_eq_affineHyperplane]
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hne : (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := fun h0 ↦ h1 (by
    simpa using congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp) h0) i)
  simpa using isEuclideanMinimal_affineHyperplane_inter hn hne 0 isOpen_univ

/-- Every coordinate hyperplane `coordHyperplane n i` is invariant under every `diagDilation g t`
(`t > 0`). -/
theorem image_diagDilation_coordHyperplane {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (i : Fin n) :
    diagDilation g t '' coordHyperplane n i = coordHyperplane n i := by
  ext y
  simp only [mem_image, mem_coordHyperplane_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxi, rfl⟩
    simp [hxi]
  · intro hyi
    refine ⟨diagDilation g t⁻¹ y, ?_, diagDilation_apply_inv g ht y⟩
    simp [diagDilation_apply, hyi]

/-- Exact characterization of `D_t`-invariant minimal hypersurfaces in the nonresonant regime:
for `3 ≤ n` and positive pair-sum nonresonant weights `g`, a connected embedded `C^2` hypersurface
`S ⊂ ℝ^n` is Euclidean minimal and invariant under every `diagDilation g t` (`t > 0`) if and
only if `S` is a connected open subset of some coordinate hyperplane `coordHyperplane n i` that is
itself invariant under every `diagDilation g t` (`t > 0`). -/
theorem cor_invariant_iff {n : ℕ} (hn : 3 ≤ n) {g : Fin n → ℝ}
    (hg_pos : IsPosWeights g) (hg_nr : IsPairSumNonresonant g)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conn : IsConnected S)
    (hS : IsEmbeddedC2Hypersurface S) :
    (IsEuclideanMinimal S ∧ ∀ t : ℝ, 0 < t → diagDilation g t '' S = S) ↔
      ∃ i : Fin n, IsConnectedOpenInCoordHyperplane S i ∧
        ∀ t : ℝ, 0 < t → diagDilation g t '' S = S := by
  refine ⟨fun ⟨hmin, hinv⟩ ↦ ?_, fun ⟨i, hcoord, hinv⟩ ↦ ?_⟩
  · obtain ⟨i, hcoord⟩ := cor_invariant hn hg_pos hg_nr hS_conn hS hmin hinv
    exact ⟨i, hcoord, hinv⟩
  · exact ⟨hcoord.isConnectedOpenInAffineHyperplane.isEuclideanMinimal (by omega), hinv⟩

end InvariantCase

end Papers.arxiv_2609_00668
end
