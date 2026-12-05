module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Basic.Real.Basic
import Mathlib.Geometry.Euclidean.Basic

/-!
# Compositional Simplex Carriers and Affine Hyperplanes

Canonical carriers for the open $D$-part simplex $\mathcal{S}^D$, the closed simplex
$\overline{\mathcal{S}}^D$, the CLR sum-zero hyperplane $\mathcal{H}_D$, and the unit-sum affine
hull $\mathcal{A}_D$ inside `EuclideanSpace ℝ (Fin D)`, bridged to
`PaperLib.Analysis.Convex.CenteredLogRatio` (`Convexity.openSimplex`,
`Convexity.zeroSumHyperplane`).

## Main declarations

* `OpenSimplex`, `ClosedSimplex`: open and closed $D$-part probability simplices in
  `EuclideanSpace ℝ (Fin D)` bridged to `Convexity.openSimplex`, `ProbabilityTheory.IsProbDist`,
  and `PMF (Fin D)`.
* `OpenSimplex.toClosedSimplex`, `OpenSimplex.equivConvexity`, `OpenSimplex.toPMF`,
  `ClosedSimplex.toPMF`, `ClosedSimplex.midpoint`: canonical inclusions, probability-mass
  bridges, and midpoint mixture.
* `sumZeroHyperplane`, `sumZeroHyperplaneEquiv`, `coordSumLinear`, `simplexAffineHull`: the CLR
  sum-zero hyperplane $\mathcal{H}_D$ and the unit-sum affine hull $\mathcal{A}_D$, together with
  openness of `OpenSimplex D` inside `simplexAffineHull D`.

## Source correspondence

Formalizes the simplex and subspace carriers of `sec:background`, `app:incoherence`, and
`app:characterization` in `arXiv:2608.14712v1` (`main.tex` and `appendix.tex`).

## Formalization notes

None in the standing background carriers (`lem:quotient` in `appendix.tex` is treated in
`QuotientCharacterization.lean`).
-/

public section

namespace Papers.arxiv_2608_14712

/-! ### Simplex carriers and canonical bridges -/

/-- The open $D$-part simplex $\mathcal{S}^D = \{p \in \mathbb{R}^D_{>0} : \sum_i p_i = 1\}$,
represented inside `EuclideanSpace ℝ (Fin D)` via `Convexity.openSimplex (Fin D)`. -/
abbrev OpenSimplex (D : ℕ) : Type :=
  { p : EuclideanSpace ℝ (Fin D) // (p : Fin D → ℝ) ∈ Convexity.openSimplex (Fin D) }

/-- The closed $D$-part simplex $\overline{\mathcal{S}}^D$ of probability vectors in
`EuclideanSpace ℝ (Fin D)`, defined directly via `ProbabilityTheory.IsProbDist`. -/
abbrev ClosedSimplex (D : ℕ) : Type :=
  { p : EuclideanSpace ℝ (Fin D) // ProbabilityTheory.IsProbDist (p : Fin D → ℝ) }

namespace OpenSimplex

/-- Extensionality for points of the open simplex by coordinates. -/
@[ext]
theorem ext {D : ℕ} {p q : OpenSimplex D} (h : ∀ i, p.1 i = q.1 i) : p = q :=
  Subtype.ext (PiLp.ext h)

/-- Membership of the underlying vector in `Convexity.openSimplex (Fin D)`. -/
theorem mem_convexity_openSimplex {D : ℕ} (p : OpenSimplex D) :
    (p.1 : Fin D → ℝ) ∈ Convexity.openSimplex (Fin D) :=
  p.2

/-- Every coordinate of an element of `OpenSimplex D` is strictly positive. -/
theorem pos {D : ℕ} (p : OpenSimplex D) (i : Fin D) : 0 < p.1 i :=
  (Convexity.mem_openSimplex_iff.mp p.2).1 i

/-- Every coordinate of an element of `OpenSimplex D` is nonnegative. -/
theorem nonneg {D : ℕ} (p : OpenSimplex D) (i : Fin D) : 0 ≤ p.1 i :=
  (p.pos i).le

/-- The coordinates of an element of `OpenSimplex D` sum to `1`. -/
@[simp]
theorem sum_eq_one {D : ℕ} (p : OpenSimplex D) : ∑ i, p.1 i = 1 :=
  (Convexity.mem_openSimplex_iff.mp p.2).2

/-- An inhabited open simplex has positive ambient dimension `1 ≤ D`. -/
theorem one_le_dim {D : ℕ} (p : OpenSimplex D) : 1 ≤ D := by
  have := Convexity.nonempty_of_mem_openSimplex p.2
  exact Fin.pos_iff_nonempty.mpr this

/-- For `2 ≤ D`, every coordinate of an element of `OpenSimplex D` is strictly less than `1`. -/
theorem lt_one {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) (i : Fin D) : p.1 i < 1 :=
  Convexity.apply_lt_one_of_mem_openSimplex (by simpa using hD) p.2 i

/-- Every element of `OpenSimplex D` satisfies `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist {D : ℕ} (p : OpenSimplex D) :
    ProbabilityTheory.IsProbDist (p.1 : Fin D → ℝ) :=
  (Convexity.openSimplex_iff_isProbDist_pos.mp p.2).1

/-- Canonical equivalence between `OpenSimplex D` and `Convexity.openSimplex (Fin D)`. -/
noncomputable def equivConvexity (D : ℕ) : OpenSimplex D ≃ Convexity.openSimplex (Fin D) where
  toFun p := ⟨p.1, p.2⟩
  invFun p := ⟨WithLp.toLp 2 p.1, by simp [p.2]⟩
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

/-- Evaluation of `equivConvexity`. -/
@[simp]
theorem equivConvexity_apply {D : ℕ} (p : OpenSimplex D) (i : Fin D) :
    (equivConvexity D p).1 i = p.1 i := by
  rw [equivConvexity]; rfl

/-- Evaluation of `(equivConvexity D).symm`. -/
@[simp]
theorem equivConvexity_symm_apply {D : ℕ} (p : Convexity.openSimplex (Fin D)) (i : Fin D) :
    ((equivConvexity D).symm p).1 i = p.1 i := by
  rw [equivConvexity]; simp

/-- Inclusion of `OpenSimplex D` into `ClosedSimplex D`. -/
def toClosedSimplex {D : ℕ} (p : OpenSimplex D) : ClosedSimplex D :=
  ⟨p.1, p.isProbDist⟩

/-- `toClosedSimplex` preserves the underlying `EuclideanSpace` vector. -/
@[simp]
theorem coe_toClosedSimplex {D : ℕ} (p : OpenSimplex D) : p.toClosedSimplex.1 = p.1 := by
  rw [toClosedSimplex]

/-- `toClosedSimplex` is injective. -/
theorem toClosedSimplex_injective {D : ℕ} :
    Function.Injective (toClosedSimplex (D := D)) := fun p q h ↦ by
  ext i
  exact congrArg (fun x : ClosedSimplex D ↦ x.1 i) h

/-- Canonical conversion from `OpenSimplex D` to `PMF (Fin D)`. -/
noncomputable def toPMF {D : ℕ} (p : OpenSimplex D) : PMF (Fin D) :=
  p.isProbDist.toPMF

/-- Evaluation of `(p.toPMF i).toReal` recovers `p.1 i`. -/
@[simp]
theorem toReal_toPMF_apply {D : ℕ} (p : OpenSimplex D) (i : Fin D) :
    (p.toPMF i).toReal = p.1 i := by
  rw [toPMF, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]

/-- Canonical norm positivity in `EuclideanSpace ℝ (Fin D)`. -/
theorem norm_pos {D : ℕ} (p : OpenSimplex D) : 0 < ‖p.1‖ := by
  have hD := p.one_le_dim
  let i0 : Fin D := ⟨0, by omega⟩
  rw [norm_pos_iff]
  intro h0
  have hp := p.pos i0
  rw [h0] at hp
  simp at hp

/-- Underlying vector is nonzero in `EuclideanSpace ℝ (Fin D)`. -/
theorem val_ne_zero {D : ℕ} (p : OpenSimplex D) : p.1 ≠ 0 :=
  norm_pos_iff.mp p.norm_pos

end OpenSimplex

namespace ClosedSimplex

/-- Extensionality for points of the closed simplex by coordinates. -/
@[ext]
theorem ext {D : ℕ} {p q : ClosedSimplex D} (h : ∀ i, p.1 i = q.1 i) : p = q :=
  Subtype.ext (PiLp.ext h)

/-- Every coordinate of a closed simplex point is nonnegative. -/
theorem nonneg {D : ℕ} (p : ClosedSimplex D) (i : Fin D) : 0 ≤ p.1 i :=
  p.2.nonneg i

/-- The coordinates of a closed simplex point sum to `1`. -/
@[simp]
theorem sum_eq_one {D : ℕ} (p : ClosedSimplex D) : ∑ i, p.1 i = 1 :=
  p.2.sum_eq_one

/-- Every coordinate of a closed simplex point is at most `1`. -/
theorem le_one {D : ℕ} (p : ClosedSimplex D) (i : Fin D) : p.1 i ≤ 1 :=
  p.2.le_one i

/-- An inhabited closed simplex has positive ambient dimension `1 ≤ D`. -/
theorem one_le_dim {D : ℕ} (p : ClosedSimplex D) : 1 ≤ D := by
  by_contra h
  have h0 : D = 0 := by omega
  subst h0
  have hs := p.sum_eq_one
  simp at hs

/-- Every element of `ClosedSimplex D` is nonzero in `EuclideanSpace ℝ (Fin D)`. -/
theorem val_ne_zero {D : ℕ} (p : ClosedSimplex D) : p.1 ≠ 0 := by
  intro h0
  have hs := p.sum_eq_one
  simp [h0] at hs

/-- Norm positivity for every element of `ClosedSimplex D`. -/
theorem norm_pos {D : ℕ} (p : ClosedSimplex D) : 0 < ‖p.1‖ :=
  norm_pos_iff.mpr p.val_ne_zero

/-- Canonical conversion from `ClosedSimplex D` to `PMF (Fin D)`. -/
noncomputable def toPMF {D : ℕ} (p : ClosedSimplex D) : PMF (Fin D) :=
  p.2.toPMF

/-- Evaluation of `(p.toPMF i).toReal` recovers `p.1 i`. -/
@[simp]
theorem toReal_toPMF_apply {D : ℕ} (p : ClosedSimplex D) (i : Fin D) :
    (p.toPMF i).toReal = p.1 i := by
  rw [toPMF, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]

/-- `toPMF` is injective on `ClosedSimplex D`. -/
theorem toPMF_injective {D : ℕ} : Function.Injective (toPMF (D := D)) := by
  intro p q h
  ext i
  have := congrArg (fun μ : PMF (Fin D) ↦ (μ i).toReal) h
  simpa using this

/-- Midpoint convex combination in `ClosedSimplex D`. -/
noncomputable def midpoint {D : ℕ} (p q : ClosedSimplex D) : ClosedSimplex D :=
  ⟨(2⁻¹ : ℝ) • (p.1 + q.1),
    ⟨fun i ↦ by
      have hp := p.nonneg i
      have hq := q.nonneg i
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      positivity,
     by
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, p.sum_eq_one, q.sum_eq_one]
      norm_num⟩⟩

/-- Coordinate formula for `midpoint`. -/
@[simp]
theorem midpoint_apply {D : ℕ} (p q : ClosedSimplex D) (i : Fin D) :
    (midpoint p q).1 i = (p.1 i + q.1 i) / 2 := by
  rw [midpoint]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

end ClosedSimplex

/-- Converting `OpenSimplex.toPMF` passes through `toClosedSimplex.toPMF`. -/
theorem OpenSimplex.toPMF_eq_toClosedSimplex {D : ℕ} (p : OpenSimplex D) :
    p.toPMF = p.toClosedSimplex.toPMF := by
  ext i
  rw [OpenSimplex.toPMF, ClosedSimplex.toPMF, OpenSimplex.toClosedSimplex]

/-! ### Sum-zero hyperplane and unit-sum affine hull -/

/-- The CLR hyperplane $\mathcal{H}_D = \{x \in \mathbb{R}^D : \sum_i x_i = 0\}$,
defined as the pullback of `Convexity.zeroSumHyperplane (Fin D)` (`TauCeti.singleParityCheckCode`)
along the underlying coordinate projection `EuclideanSpace ℝ (Fin D) →ₗ[ℝ] (Fin D → ℝ)`. -/
def sumZeroHyperplane (D : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin D)) :=
  (Convexity.zeroSumHyperplane (Fin D)).comap
    ({ toFun := fun x ↦ (x : Fin D → ℝ)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      EuclideanSpace ℝ (Fin D) →ₗ[ℝ] (Fin D → ℝ))

/-- Membership in `sumZeroHyperplane D`. -/
@[simp, grind =]
theorem mem_sumZeroHyperplane_iff {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    x ∈ sumZeroHyperplane D ↔ ∑ i, x i = 0 := by
  rw [sumZeroHyperplane, Submodule.mem_comap]
  exact Convexity.mem_zeroSumHyperplane

/-- Canonical linear equivalence between `sumZeroHyperplane D` and
`Convexity.zeroSumHyperplane (Fin D)`. -/
noncomputable def sumZeroHyperplaneEquiv (D : ℕ) :
    sumZeroHyperplane D ≃ₗ[ℝ] Convexity.zeroSumHyperplane (Fin D) :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨(x.1 : Fin D → ℝ),
        Convexity.mem_zeroSumHyperplane.mpr ((mem_sumZeroHyperplane_iff x.1).mp x.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨fun x y h ↦ Subtype.ext (PiLp.ext fun i ↦ congrFun (congrArg Subtype.val h) i),
     fun y ↦ ⟨⟨WithLp.toLp 2 y.1, (mem_sumZeroHyperplane_iff _).mpr <| by
         simpa [PiLp.toLp_apply] using Convexity.mem_zeroSumHyperplane.mp y.2⟩,
       by ext i; rfl⟩⟩

/-- Evaluation of `sumZeroHyperplaneEquiv`. -/
@[simp]
theorem sumZeroHyperplaneEquiv_apply {D : ℕ} (x : sumZeroHyperplane D) (i : Fin D) :
    (sumZeroHyperplaneEquiv D x).1 i = x.1 i := by
  rw [sumZeroHyperplaneEquiv]; rfl

/-- Evaluation of `(sumZeroHyperplaneEquiv D).symm`. -/
@[simp]
theorem sumZeroHyperplaneEquiv_symm_apply {D : ℕ}
    (y : Convexity.zeroSumHyperplane (Fin D)) (i : Fin D) :
    ((sumZeroHyperplaneEquiv D).symm y).1 i = y.1 i := by
  have h := congrFun (congrArg Subtype.val ((sumZeroHyperplaneEquiv D).apply_symm_apply y)) i
  rw [← sumZeroHyperplaneEquiv_apply]
  exact h

/-- Linear functional $x \mapsto \sum_i x_i$ on `EuclideanSpace ℝ (Fin D)`. -/
def coordSumLinear (D : ℕ) : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

/-- Evaluation of `coordSumLinear`. -/
@[simp]
theorem coordSumLinear_apply {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    coordSumLinear D x = ∑ i, x i := by
  rw [coordSumLinear]; rfl

/-- `sumZeroHyperplane D` is the kernel of `coordSumLinear D`. -/
theorem sumZeroHyperplane_eq_ker (D : ℕ) :
    sumZeroHyperplane D = LinearMap.ker (coordSumLinear D) := by
  ext x; simp

/-- Dimension of the CLR hyperplane: $\dim \mathcal{H}_D = D - 1$ for $D \ge 1$,
via `Convexity.finrank_zeroSumHyperplane`. -/
theorem finrank_sumZeroHyperplane {D : ℕ} (hD : 1 ≤ D) :
    Module.finrank ℝ (sumZeroHyperplane D) = D - 1 := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  rw [(sumZeroHyperplaneEquiv D).finrank_eq, Convexity.finrank_zeroSumHyperplane,
    Fintype.card_fin]

/-- The affine hyperplane $\mathcal{A}_D = \{x \in \mathbb{R}^D : \sum_i x_i = 1\}$. -/
noncomputable def simplexAffineHull (D : ℕ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)) :=
  if h : 1 ≤ D then
    AffineSubspace.mk' (EuclideanSpace.single ⟨0, h⟩ 1) (sumZeroHyperplane D)
  else
    ⊥

/-- Unfolding lemma for `simplexAffineHull`. -/
theorem simplexAffineHull_def {D : ℕ} (hD : 1 ≤ D) :
    simplexAffineHull D =
      AffineSubspace.mk' (EuclideanSpace.single ⟨0, hD⟩ 1) (sumZeroHyperplane D) := by
  simp [simplexAffineHull, hD]

/-- Membership characterization for `simplexAffineHull D`. -/
theorem mem_simplexAffineHull_iff {D : ℕ} (hD : 1 ≤ D) (x : EuclideanSpace ℝ (Fin D)) :
    x ∈ simplexAffineHull D ↔ ∑ i, x i = 1 := by
  rw [simplexAffineHull_def hD, AffineSubspace.mem_mk', vsub_eq_sub,
    mem_sumZeroHyperplane_iff]
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
  have hs0 : ∑ i : Fin D, (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)) i = 1 := by
    simp [PiLp.single_apply]
  rw [hs0, sub_eq_zero]

/-- Direction of `simplexAffineHull D` is `sumZeroHyperplane D`. -/
theorem simplexAffineHull_direction {D : ℕ} (hD : 1 ≤ D) :
    (simplexAffineHull D).direction = sumZeroHyperplane D := by
  rw [simplexAffineHull_def hD, AffineSubspace.direction_mk']

/-- Dimension of the direction of `simplexAffineHull D` is `D - 1`. -/
theorem finrank_simplexAffineHull_direction {D : ℕ} (hD : 1 ≤ D) :
    Module.finrank ℝ (simplexAffineHull D).direction = D - 1 := by
  rw [simplexAffineHull_direction hD]
  exact finrank_sumZeroHyperplane hD

/-- Any element of `OpenSimplex D` lies in `simplexAffineHull D`. -/
theorem openSimplex_mem_affineHull {D : ℕ} (p : OpenSimplex D) :
    p.1 ∈ simplexAffineHull D :=
  (mem_simplexAffineHull_iff p.one_le_dim p.1).mpr p.sum_eq_one

/-- `OpenSimplex D` embeds as an open subset of `simplexAffineHull D`. -/
theorem isOpen_openSimplex_in_affineHull {D : ℕ} (hD : 1 ≤ D) :
    IsOpen { x : simplexAffineHull D |
      (x.1 : EuclideanSpace ℝ (Fin D)) ∈ Set.range (Subtype.val : OpenSimplex D → _) } := by
  have hsub : { x : simplexAffineHull D |
      (x.1 : EuclideanSpace ℝ (Fin D)) ∈ Set.range (Subtype.val : OpenSimplex D → _) } =
      ⋂ i : Fin D, { x : simplexAffineHull D | 0 < x.1 i } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_iInter, Subtype.exists]
    constructor
    · rintro ⟨v, hv, hxv⟩ i
      rw [← hxv]
      exact hv.1 i
    · intro hpos
      exact ⟨x.1, ⟨hpos, (mem_simplexAffineHull_iff hD x.1).mp x.2⟩, rfl⟩
  rw [hsub]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun x : simplexAffineHull D ↦ x.1 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  exact isOpen_lt continuous_const hcont

end Papers.arxiv_2608_14712

end
