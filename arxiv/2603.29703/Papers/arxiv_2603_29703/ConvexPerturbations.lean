module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On Lipschitzian properties of
   multifunctions defined implicitly by "split" feasibility problems", arXiv:2603.29703,
   https://arxiv.org/abs/2603.29703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_29703.ConvexTools
public import Papers.arxiv_2603_29703.DualRegularity
public import Papers.arxiv_2603_29703.Preliminaries

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Convex Parameterizations and the Aubin Property for Split Feasibility Problems

Formalization of Section 4 of Amos Uderzo, "On Lipschitzian properties of multifunctions defined
implicitly by 'split' feasibility problems" (`arXiv:2603.29703`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Jointly linear parameterization API**: `solMapLinear`, `shiftConstraint`, `linPartA`,
   preservation of `(a₁)`, graph convexity, lower semicontinuity, and inner semicontinuity under
   affine shifting, together with the equivalent linear DRC quantities `tauAQLinear`, `tauCLinear`,
   `drcModulusLinear`, and `IsDualRegularAtLinear`.
2. **Convexity of the solution map**: `isConvexMultifunction_solMapLinear`,
   `isConvexMultifunction_solMap_of_jointLinear`, and three sharpness counterexamples showing
   failure when any single convexity or joint-linearity hypothesis is dropped.
3. **Aubin property under convexity**: `solMapLinear_hasAubinAround_of_convex` and
   `solMap_hasAubinAround_of_convex` in general normed parameter and image spaces and Banach
   decision spaces, plus the finite-dimensional lower-semicontinuity variants
   `solMapLinear_hasAubinAround_of_convex_finiteDimensional` and
   `solMap_hasAubinAround_of_convex_finiteDimensional`.
4. **Non-degenerate intended-domain 2D witness**: `posLinearC`, `posLinearQ`, `posLinearA` on
   `P = ℝ`, `X = EuclideanSpace ℝ (Fin 2)`, `Y = ℝ` with nontrivial `p`- and `x`-dependence in
   `posLinearA`, jointly verifying all hypotheses, exact DRC moduli, solution-map convexity, and
   the Aubin property at `(0, 0)`.

## Main declarations

- **Jointly linear SFP & shift API**: `solMapLinear`, `solMapLinear_def`, `mem_solMapLinear_iff`,
  `solMapLinear_eq_inter_preimage`, `isClosed_solMapLinear`, `convex_solMapLinear`,
  `shiftConstraint`, `shiftConstraint_def`, `mem_shiftConstraint_iff`, `linPartA`, `linPartA_def`,
  `linPartA_apply`, `solMapLinear_eq_solMap`, `mem_graph_solMapLinear_iff`, `tauAQLinear`,
  `tauCLinear`, `drcModulusLinear`, `IsDualRegularAtLinearWith`, `IsDualRegularAtLinear`.
- **Convexity of `solMapLinear` & sharpness**: `isConvexMultifunction_solMapLinear`,
  `isConvexMultifunction_solMap_of_jointLinear`, `exists_not_isConvexMultifunction_drop_C`,
  `exists_not_isConvexMultifunction_drop_Q`, `exists_not_isConvexMultifunction_drop_A`.
- **Aubin property under convexity**: `solMapLinear_hasAubinAround_of_convex`,
  `solMapLinear_hasAubinAround_of_convex_linearDRC`, `solMap_hasAubinAround_of_convex`,
  `solMapLinear_hasAubinAround_of_convex_finiteDimensional`,
  `solMap_hasAubinAround_of_convex_finiteDimensional`.
- **2D Euclidean witness**: `posLinearC`, `posLinearQ`, `posLinearA`, `posLinear_a1`,
  `posLinear_mem_graph`, `posLinearC_isConvexMultifunction`, `posLinearQ_isConvexMultifunction`,
  `posLinearC_isInnerSemicontinuousAt`, `posLinearQ_isInnerSemicontinuousAt`,
  `posLinear_tauAQLinear_eq`, `posLinear_tauCLinear_eq`, `posLinear_drcModulusLinear_eq`,
  `posLinear_drcModulus_eq`, `posLinear_isDualRegularAt`, `posLinear_solMap_isConvexMultifunction`,
  `posLinear_solMap_hasAubinAround`, `posLinear_joint_witness`.

## Source correspondence

Anchored to `Reich80b.tex` (Section 4, lines 2050–2192):

- Proposition 4.1: `isConvexMultifunction_solMapLinear`,
  `isConvexMultifunction_solMap_of_jointLinear`.
- Sharpness discussion (lines 2108–2110): `exists_not_isConvexMultifunction_drop_C`,
  `exists_not_isConvexMultifunction_drop_Q`, `exists_not_isConvexMultifunction_drop_A`.
- Theorem 4.1: `solMapLinear_hasAubinAround_of_convex`,
  `solMap_hasAubinAround_of_convex`.
- Remark 4.1(ii) (lines 2181–2191): `solMapLinear_hasAubinAround_of_convex_finiteDimensional`,
  `solMap_hasAubinAround_of_convex_finiteDimensional`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_29703

/-! ### Jointly linear parameterization, affine shift reduction, and DRC equivalence -/

section JointlyLinearSFP

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Solution map $\Sigma(p) = \{x \in C(p) \mid A(p, x) \in Q(p)\}$ for a parameterized split
feasibility problem with a jointly continuous linear operator `A : P × X →L[ℝ] Y`. -/
def solMapLinear (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y) (p : P) : Set X :=
  {x ∈ C p | A (p, x) ∈ Q p}

/-- Definitional unfolding of `solMapLinear`. -/
theorem solMapLinear_def (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y) (p : P) :
    solMapLinear C Q A p = {x ∈ C p | A (p, x) ∈ Q p} := rfl

/-- Membership characterization for `solMapLinear`. -/
@[simp, grind =]
theorem mem_solMapLinear_iff {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    {p : P} {x : X} : x ∈ solMapLinear C Q A p ↔ x ∈ C p ∧ A (p, x) ∈ Q p := Iff.rfl

/-- Intersection-preimage representation of `solMapLinear`. -/
theorem solMapLinear_eq_inter_preimage (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p : P) : solMapLinear C Q A p = C p ∩ (fun x ↦ A (p, x)) ⁻¹' Q p := rfl

/-- If `C p` and `Q p` are closed, then `solMapLinear C Q A p` is closed. -/
theorem isClosed_solMapLinear {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y} {p : P}
    (hC : IsClosed (C p)) (hQ : IsClosed (Q p)) : IsClosed (solMapLinear C Q A p) :=
  hC.inter (hQ.preimage (A.continuous.comp (continuous_const.prodMk continuous_id)))

/-- If `C p` and `Q p` are convex, then `solMapLinear C Q A p` is convex. -/
theorem convex_solMapLinear {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y} {p : P}
    (hC : Convex ℝ (C p)) (hQ : Convex ℝ (Q p)) : Convex ℝ (solMapLinear C Q A p) := by
  rintro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_solMapLinear_iff] at hx₁ hx₂ ⊢
  refine ⟨hC hx₁.1 hx₂.1 ha hb hab, ?_⟩
  have hpair : (p, a • x₁ + b • x₂) = a • (p, x₁) + b • (p, x₂) := by
    ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    exact (by rw [← add_smul, hab, one_smul] : a • p + b • p = p).symm
  rw [hpair, map_add, map_smul, map_smul]
  exact hQ hx₁.2 hx₂.2 ha hb hab

/-- Parameter-dependent translation of `Q p` by `-A (p, 0)`, reducing a jointly continuous linear
operator `A : P × X →L[ℝ] Y` to the purely `X`-linear family `linPartA A`. -/
def shiftConstraint (Q : P → Set Y) (A : P × X →L[ℝ] Y) (p : P) : Set Y :=
  (fun y ↦ y - A (p, 0)) '' Q p

/-- Definitional unfolding of `shiftConstraint`. -/
theorem shiftConstraint_def (Q : P → Set Y) (A : P × X →L[ℝ] Y) (p : P) :
    shiftConstraint Q A p = (fun y ↦ y - A (p, 0)) '' Q p := rfl

/-- Membership characterization for `shiftConstraint`. -/
@[simp, grind =]
theorem mem_shiftConstraint_iff {Q : P → Set Y} {A : P × X →L[ℝ] Y} {p : P} {y : Y} :
    y ∈ shiftConstraint Q A p ↔ y + A (p, 0) ∈ Q p := by
  rw [shiftConstraint_def, Set.mem_image]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, sub_add_cancel],
    fun hy ↦ ⟨y + A (p, 0), hy, add_sub_cancel_right y _⟩⟩

/-- Preimage representation of `shiftConstraint`. -/
theorem shiftConstraint_eq_preimage (Q : P → Set Y) (A : P × X →L[ℝ] Y) (p : P) :
    shiftConstraint Q A p = (fun y ↦ y + A (p, 0)) ⁻¹' Q p := by
  ext y; exact mem_shiftConstraint_iff

/-- Linear part `x ↦ A (0, x)` of a jointly continuous linear operator `A : P × X →L[ℝ] Y`, viewed
as a constant family `P → X →L[ℝ] Y`. -/
def linPartA (A : P × X →L[ℝ] Y) : P → X →L[ℝ] Y :=
  fun _ ↦ A.comp (ContinuousLinearMap.inr ℝ P X)

/-- Definitional unfolding of `linPartA`. -/
theorem linPartA_def (A : P × X →L[ℝ] Y) (p : P) :
    linPartA A p = A.comp (ContinuousLinearMap.inr ℝ P X) := rfl

/-- Pointwise evaluation of `linPartA`. -/
@[simp, grind =]
theorem linPartA_apply (A : P × X →L[ℝ] Y) (p : P) (x : X) :
    linPartA A p x = A (0, x) := rfl

/-- Decomposition `A (0, x) + A (p, 0) = A (p, x)` of a jointly linear map `A : P × X →L[ℝ] Y`. -/
theorem linPartA_add_zero_eq (A : P × X →L[ℝ] Y) (p : P) (x : X) :
    linPartA A p x + A (p, 0) = A (p, x) := by
  rw [linPartA_apply, ← map_add]; congr 1; ext <;> simp

/-- Reduction of `solMapLinear` to `solMap` via `shiftConstraint` and `linPartA`. -/
theorem solMapLinear_eq_solMap (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y) :
    solMapLinear C Q A = solMap C (shiftConstraint Q A) (linPartA A) := by
  funext p; ext x
  rw [mem_solMapLinear_iff, mem_solMap_iff, mem_shiftConstraint_iff, linPartA_add_zero_eq]

/-- Graph equivalence between `solMapLinear C Q A` and `solMap C (shiftConstraint Q A)
(linPartA A)`. -/
theorem mem_graph_solMapLinear_iff {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} :
    (p₀, x₀) ∈ SetValuedMap.graph (solMapLinear C Q A) ↔
      (p₀, x₀) ∈ SetValuedMap.graph (solMap C (shiftConstraint Q A) (linPartA A)) := by
  rw [solMapLinear_eq_solMap]

/-- Nonemptiness is preserved by `shiftConstraint`. -/
theorem nonempty_shiftConstraint {Q : P → Set Y} {A : P × X →L[ℝ] Y} {p : P}
    (hQ : (Q p).Nonempty) : (shiftConstraint Q A p).Nonempty := hQ.image _

/-- Closedness is preserved by `shiftConstraint`. -/
theorem isClosed_shiftConstraint {Q : P → Set Y} {A : P × X →L[ℝ] Y} {p : P}
    (hQ : IsClosed (Q p)) : IsClosed (shiftConstraint Q A p) := by
  rw [shiftConstraint_eq_preimage]
  exact hQ.preimage (continuous_id.add continuous_const)

/-- Pointwise convexity is preserved by `shiftConstraint`. -/
theorem convex_shiftConstraint {Q : P → Set Y} {A : P × X →L[ℝ] Y} {p : P}
    (hQ : Convex ℝ (Q p)) : Convex ℝ (shiftConstraint Q A p) := by
  rintro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_shiftConstraint_iff] at hy₁ hy₂ ⊢
  have heq : a • y₁ + b • y₂ + A (p, 0) = a • (y₁ + A (p, 0)) + b • (y₂ + A (p, 0)) := by
    calc a • y₁ + b • y₂ + A (p, 0)
        = a • y₁ + b • y₂ + (a + b) • A (p, 0) := by rw [hab, one_smul]
      _ = a • (y₁ + A (p, 0)) + b • (y₂ + A (p, 0)) := by
          rw [add_smul, smul_add, smul_add]; abel
  rw [heq]; exact hQ hy₁ hy₂ ha hb hab

/-- Standing `(a₁)` regularity is preserved by `shiftConstraint`. -/
theorem a1_shiftConstraint {Q : P → Set Y} (A : P × X →L[ℝ] Y)
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) :
    ∀ p, (shiftConstraint Q A p).Nonempty ∧ IsClosed (shiftConstraint Q A p) ∧
      Convex ℝ (shiftConstraint Q A p) := fun p ↦
  ⟨nonempty_shiftConstraint (hQ p).1, isClosed_shiftConstraint (hQ p).2.1,
    convex_shiftConstraint (hQ p).2.2⟩

/-- Graph convexity of `Q` is preserved by `shiftConstraint` when `A` is jointly linear. -/
theorem isConvexMultifunction_shiftConstraint {Q : P → Set Y} (A : P × X →L[ℝ] Y)
    (hQ : IsConvexMultifunction Q) : IsConvexMultifunction (shiftConstraint Q A) := by
  rw [isConvexMultifunction_iff] at hQ ⊢
  rintro ⟨p₁, y₁⟩ hy₁ ⟨p₂, y₂⟩ hy₂ a b ha hb hab
  rw [SetValuedMap.mem_graph_iff, mem_shiftConstraint_iff] at hy₁ hy₂ ⊢
  dsimp only at hy₁ hy₂
  have h0 : (a • p₁ + b • p₂, (0 : X)) = a • (p₁, 0) + b • (p₂, 0) := by ext <;> simp
  have hsum : a • y₁ + b • y₂ + A (a • p₁ + b • p₂, 0) =
      a • (y₁ + A (p₁, 0)) + b • (y₂ + A (p₂, 0)) := by
    rw [h0, map_add, map_smul, map_smul, smul_add, smul_add]; abel
  change a • y₁ + b • y₂ + A (a • p₁ + b • p₂, 0) ∈ Q (a • p₁ + b • p₂)
  rw [hsum]
  exact SetValuedMap.mem_graph_iff.mp
    (hQ ((SetValuedMap.mem_graph_iff (p := (p₁, _))).mpr hy₁)
      ((SetValuedMap.mem_graph_iff (p := (p₂, _))).mpr hy₂) ha hb hab)

/-- Local lower semicontinuity of `Q` at `(p₀, A (p₀, x₀))` is preserved by `shiftConstraint` at
`(p₀, linPartA A p₀ x₀)`. -/
theorem isLscMultiAt_shiftConstraint {Q : P → Set Y} (A : P × X →L[ℝ] Y) {p₀ : P} {x₀ : X}
    (hQ : IsLscMultiAt Q p₀ (A (p₀, x₀))) :
    IsLscMultiAt (shiftConstraint Q A) p₀ (linPartA A p₀ x₀) := by
  rw [isLscMultiAt_iff] at hQ ⊢
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · rw [SetValuedMap.mem_graph_iff, mem_shiftConstraint_iff, linPartA_add_zero_eq]; exact hQ.1
  · have hA0 : ContinuousAt (fun p ↦ A (p, (0 : X))) p₀ :=
      (A.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δ₁, hδ₁, hA_ball⟩ := Metric.continuousAt_iff.mp hA0 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hQ_ball⟩ := hQ.2 (ε / 2) (half_pos hε)
    refine ⟨min (δ₁ / 2) δ₂, by positivity, fun p hp ↦ ?_⟩
    have hp1 : dist p p₀ < δ₁ := (Metric.mem_closedBall.mp hp).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
    obtain ⟨q, hqQ, hq_ball⟩ :=
      hQ_ball p (Metric.closedBall_subset_closedBall (min_le_right _ _) hp)
    refine ⟨q - A (p, 0), by simpa [mem_shiftConstraint_iff] using hqQ, ?_⟩
    rw [Metric.mem_ball] at hq_ball ⊢
    have hdiff : (q - A (p, 0)) - linPartA A p₀ x₀ =
        (q - A (p₀, x₀)) - (A (p, 0) - A (p₀, 0)) := by
      rw [← linPartA_add_zero_eq A p₀ x₀]; abel
    rw [dist_eq_norm, hdiff]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [← dist_eq_norm, ← dist_eq_norm]; linarith [hA_ball hp1]

/-- Inner semicontinuity of `Q` at `p₀` is preserved by `shiftConstraint`. -/
theorem isInnerSemicontinuousAt_shiftConstraint {Q : P → Set Y} (A : P × X →L[ℝ] Y) {p₀ : P}
    (hQ : IsInnerSemicontinuousAt Q p₀) : IsInnerSemicontinuousAt (shiftConstraint Q A) p₀ := by
  rw [isInnerSemicontinuousAt_iff] at hQ ⊢
  intro ε hε
  have hA0 : ContinuousAt (fun p ↦ A (p, (0 : X))) p₀ :=
    (A.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  obtain ⟨r₁, hr₁, hA_ball⟩ := Metric.continuousAt_iff.mp hA0 (ε / 3) (by positivity)
  obtain ⟨r₂, hr₂, hQ_exc⟩ := hQ (ε / 3) (by positivity)
  refine ⟨min (r₁ / 2) r₂, by positivity, fun p hp ↦ ?_⟩
  have hp1 : dist p p₀ < r₁ := (Metric.mem_closedBall.mp hp).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hr₁))
  have hp2 : p ∈ Metric.closedBall p₀ r₂ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _) hp
  refine lt_of_le_of_lt (b := ENNReal.ofReal (2 * ε / 3)) ?_
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))
  rw [VariationalAnalysis.eExcess_le_iff]
  rintro y' ⟨y₀, hy₀, rfl⟩
  obtain ⟨y, hyQ, hy_lt⟩ := Metric.infEDist_lt_iff.mp
    ((VariationalAnalysis.infEDist_le_eExcess hy₀).trans_lt (hQ_exc p hp2))
  rw [edist_dist] at hy_lt
  have hdist_y : dist y₀ y < ε / 3 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy_lt
  have hdist_A : dist (A (p, 0)) (A (p₀, 0)) < ε / 3 := hA_ball hp1
  have hmem' : y - A (p, 0) ∈ shiftConstraint Q A p := by
    rw [shiftConstraint_def]; exact ⟨y, hyQ, rfl⟩
  refine (Metric.infEDist_le_edist_of_mem hmem').trans ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : (y₀ - A (p₀, 0)) - (y - A (p, 0)) = (y₀ - y) + (A (p, 0) - A (p₀, 0)) := by abel
  rw [dist_eq_norm, hsub]
  refine (norm_add_le _ _).trans ?_
  rw [← dist_eq_norm, ← dist_eq_norm]; linarith

omit [NormedSpace ℝ Y] in
private lemma infEDist_image_sub_eq {S : Set Y} (c y : Y) :
    Metric.infEDist y ((fun z ↦ z - c) '' S) = Metric.infEDist (y + c) S := by
  refine le_antisymm (Metric.le_infEDist.mpr fun z hz ↦ ?_) (Metric.le_infEDist.mpr ?_)
  · have h1 : y - (z - c) = (y + c) - z := by abel
    refine (Metric.infEDist_le_edist_of_mem (Set.mem_image_of_mem _ hz)).trans_eq ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, h1]
  · rintro _ ⟨z, hz, rfl⟩
    have h2 : (y + c) - z = y - (z - c) := by abel
    refine (Metric.infEDist_le_edist_of_mem hz).trans_eq ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, h2]

omit [NormedSpace ℝ Y] in
private lemma infDist_image_sub_eq {S : Set Y} (c y : Y) :
    Metric.infDist y ((fun z ↦ z - c) '' S) = Metric.infDist (y + c) S := by
  simp only [Metric.infDist, infEDist_image_sub_eq]

omit [NormedSpace ℝ Y] in
private lemma cthickening_image_sub_eq {S : Set Y} (c : Y) (r : ℝ) :
    Metric.cthickening r ((fun z ↦ z - c) '' S) = (fun z ↦ z - c) '' Metric.cthickening r S := by
  ext y
  rw [Metric.mem_cthickening_iff, infEDist_image_sub_eq, ← Metric.mem_cthickening_iff]
  exact ⟨fun hy ↦ ⟨y + c, hy, add_sub_cancel_right y c⟩,
    fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, sub_add_cancel]⟩

private lemma dualNormalCone_image_sub_eq {T : Set Y} (c y : Y) :
    VariationalAnalysis.dualNormalCone ((fun z ↦ z - c) '' T) y =
      VariationalAnalysis.dualNormalCone T (y + c) := by
  ext yStar; simp only [VariationalAnalysis.mem_dualNormalCone_iff]
  constructor
  · rintro ⟨⟨z, hz, hzy⟩, hcone⟩
    refine ⟨by rwa [← hzy, sub_add_cancel], fun u hu ↦ ?_⟩
    simpa only [show (u - c) - y = u - (y + c) by abel] using hcone (u - c) ⟨u, hu, rfl⟩
  · rintro ⟨hyc, hcone⟩
    refine ⟨⟨y + c, hyc, add_sub_cancel_right y c⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [show (u - c) - y = u - (y + c) by abel]; exact hcone u hu

noncomputable section LinearDRC

/-- Image-infeasibility dual regularity modulus $\tau_{A,Q}(\delta)$ directly for a jointly linear
parameterization `A : P × X →L[ℝ] Y`. -/
def tauAQLinear (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ,
    0 < Metric.infDist (A (p, x)) (Q p) ∧
    ∃ yStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (Metric.infDist (A (p, x)) (Q p)) (Q p)) (A (p, x)) ∩
        Metric.sphere 0 1,
    ∃ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
      x ∩ Metric.closedBall 0 1,
    s = ‖ContinuousLinearMap.precomp ℝ (linPartA A p) yStar + zStar‖ₑ}

/-- Definitional unfolding of `tauAQLinear`. -/
theorem tauAQLinear_def (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : tauAQLinear C Q A p₀ x₀ δ =
    sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ,
      0 < Metric.infDist (A (p, x)) (Q p) ∧
      ∃ yStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (Metric.infDist (A (p, x)) (Q p)) (Q p)) (A (p, x)) ∩
          Metric.sphere 0 1,
      ∃ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
        x ∩ Metric.closedBall 0 1,
      s = ‖ContinuousLinearMap.precomp ℝ (linPartA A p) yStar + zStar‖ₑ} := rfl

/-- Universal lower-bound characterization for `tauAQLinear`. -/
theorem le_tauAQLinear_iff {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} {b : ℝ≥0∞} : b ≤ tauAQLinear C Q A p₀ x₀ δ ↔
      ∀ p ∈ Metric.ball p₀ δ, ∀ x ∈ Metric.ball x₀ δ, 0 < Metric.infDist (A (p, x)) (Q p) →
      ∀ yStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (Metric.infDist (A (p, x)) (Q p)) (Q p)) (A (p, x)) ∩
          Metric.sphere 0 1,
      ∀ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
        x ∩ Metric.closedBall 0 1,
      b ≤ ‖ContinuousLinearMap.precomp ℝ (linPartA A p) yStar + zStar‖ₑ := by
  rw [tauAQLinear_def, le_sInf_iff]
  exact ⟨fun h p hp x hx hAQ yStar hyStar zStar hzStar ↦
      h _ ⟨p, hp, x, hx, hAQ, yStar, hyStar, zStar, hzStar, rfl⟩,
    fun h _ ⟨p, hp, x, hx, hAQ, yStar, hyStar, zStar, hzStar, hs⟩ ↦
      hs ▸ h p hp x hx hAQ yStar hyStar zStar hzStar⟩

/-- Membership upper bound for `tauAQLinear`. -/
theorem tauAQLinear_le_of_mem {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} {p : P} {x : X}
    (hp : p ∈ Metric.ball p₀ δ) (hx : x ∈ Metric.ball x₀ δ)
    (hAQ : 0 < Metric.infDist (A (p, x)) (Q p)) {yStar : StrongDual ℝ Y}
    (hyStar : yStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (Metric.infDist (A (p, x)) (Q p)) (Q p)) (A (p, x)) ∩
      Metric.sphere 0 1) {zStar : StrongDual ℝ X}
    (hzStar : zStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritC C p x) (C p)) x ∩ Metric.closedBall 0 1) :
    tauAQLinear C Q A p₀ x₀ δ ≤
      ‖ContinuousLinearMap.precomp ℝ (linPartA A p) yStar + zStar‖ₑ :=
  le_tauAQLinear_iff.mp le_rfl p hp x hx hAQ yStar hyStar zStar hzStar

/-- Exact equivalence `tauAQLinear C Q A = tauAQ C (shiftConstraint Q A) (linPartA A)`. -/
theorem tauAQLinear_eq_tauAQ (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) :
    tauAQLinear C Q A p₀ x₀ δ = tauAQ C (shiftConstraint Q A) (linPartA A) p₀ x₀ δ := by
  rw [tauAQLinear_def, tauAQ_def]; congr 1; ext s
  refine exists_congr fun p ↦ and_congr_right fun _ ↦
    exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hAQ_eq : meritAQ (shiftConstraint Q A) (linPartA A) p x =
      Metric.infDist (A (p, x)) (Q p) := by
    rw [meritAQ_def, shiftConstraint_def, infDist_image_sub_eq, linPartA_add_zero_eq]
  have hcone_eq : VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritAQ (shiftConstraint Q A) (linPartA A) p x)
        (shiftConstraint Q A p)) (linPartA A p x) =
      VariationalAnalysis.dualNormalCone
        (Metric.cthickening (Metric.infDist (A (p, x)) (Q p)) (Q p)) (A (p, x)) := by
    rw [hAQ_eq, shiftConstraint_def, cthickening_image_sub_eq, dualNormalCone_image_sub_eq,
      linPartA_add_zero_eq]
  rw [hcone_eq, hAQ_eq]

/-- Domain-infeasibility dual regularity modulus $\tau_C(\delta)$ directly for a jointly linear
parameterization `A : P × X →L[ℝ] Y`. -/
def tauCLinear (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ,
    Metric.infDist (A (p, x)) (Q p) = 0 ∧ 0 < meritC C p x ∧
    ∃ yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A (p, x)) ∩ Metric.closedBall 0 1,
    ∃ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
      x ∩ Metric.sphere 0 1,
    s = ‖ContinuousLinearMap.precomp ℝ (linPartA A p) yStar + zStar‖ₑ}

/-- Definitional unfolding of `tauCLinear`. -/
theorem tauCLinear_def (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : tauCLinear C Q A p₀ x₀ δ =
    sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ,
      Metric.infDist (A (p, x)) (Q p) = 0 ∧ 0 < meritC C p x ∧
      ∃ yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A (p, x)) ∩ Metric.closedBall 0 1,
      ∃ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
        x ∩ Metric.sphere 0 1,
      s = ‖ContinuousLinearMap.precomp ℝ (linPartA A p) yStar + zStar‖ₑ} := rfl

/-- Universal lower-bound characterization for `tauCLinear`. -/
theorem le_tauCLinear_iff {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} {b : ℝ≥0∞} : b ≤ tauCLinear C Q A p₀ x₀ δ ↔
      ∀ p ∈ Metric.ball p₀ δ, ∀ x ∈ Metric.ball x₀ δ,
      Metric.infDist (A (p, x)) (Q p) = 0 → 0 < meritC C p x →
      ∀ yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A (p, x)) ∩ Metric.closedBall 0 1,
      ∀ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
        x ∩ Metric.sphere 0 1,
      b ≤ ‖ContinuousLinearMap.precomp ℝ (linPartA A p) yStar + zStar‖ₑ := by
  rw [tauCLinear_def, le_sInf_iff]
  exact ⟨fun h p hp x hx hAQ hC yStar hyStar zStar hzStar ↦
      h _ ⟨p, hp, x, hx, hAQ, hC, yStar, hyStar, zStar, hzStar, rfl⟩,
    fun h _ ⟨p, hp, x, hx, hAQ, hC, yStar, hyStar, zStar, hzStar, hs⟩ ↦
      hs ▸ h p hp x hx hAQ hC yStar hyStar zStar hzStar⟩

/-- Membership upper bound for `tauCLinear`. -/
theorem tauCLinear_le_of_mem {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} {p : P} {x : X}
    (hp : p ∈ Metric.ball p₀ δ) (hx : x ∈ Metric.ball x₀ δ)
    (hAQ : Metric.infDist (A (p, x)) (Q p) = 0) (hC : 0 < meritC C p x)
    {yStar : StrongDual ℝ Y}
    (hyStar : yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A (p, x)) ∩ Metric.closedBall 0 1)
    {zStar : StrongDual ℝ X}
    (hzStar : zStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritC C p x) (C p)) x ∩ Metric.sphere 0 1) :
    tauCLinear C Q A p₀ x₀ δ ≤
      ‖ContinuousLinearMap.precomp ℝ (linPartA A p) yStar + zStar‖ₑ :=
  le_tauCLinear_iff.mp le_rfl p hp x hx hAQ hC yStar hyStar zStar hzStar

/-- Exact equivalence `tauCLinear C Q A = tauC C (shiftConstraint Q A) (linPartA A)`. -/
theorem tauCLinear_eq_tauC (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) :
    tauCLinear C Q A p₀ x₀ δ = tauC C (shiftConstraint Q A) (linPartA A) p₀ x₀ δ := by
  rw [tauCLinear_def, tauC_def]; congr 1; ext s
  refine exists_congr fun p ↦ and_congr_right fun _ ↦
    exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hAQ_eq : meritAQ (shiftConstraint Q A) (linPartA A) p x =
      Metric.infDist (A (p, x)) (Q p) := by
    rw [meritAQ_def, shiftConstraint_def, infDist_image_sub_eq, linPartA_add_zero_eq]
  have hcone_eq : VariationalAnalysis.dualNormalCone (shiftConstraint Q A p) (linPartA A p x) =
      VariationalAnalysis.dualNormalCone (Q p) (A (p, x)) := by
    rw [shiftConstraint_def, dualNormalCone_image_sub_eq, linPartA_add_zero_eq]
  rw [hcone_eq, hAQ_eq]

/-- Combined dual regularity modulus for a jointly linear operator `A : P × X →L[ℝ] Y`. -/
def drcModulusLinear (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : ℝ≥0∞ :=
  min (tauAQLinear C Q A p₀ x₀ δ) (tauCLinear C Q A p₀ x₀ δ)

/-- Definitional unfolding of `drcModulusLinear`. -/
theorem drcModulusLinear_def (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : drcModulusLinear C Q A p₀ x₀ δ =
    min (tauAQLinear C Q A p₀ x₀ δ) (tauCLinear C Q A p₀ x₀ δ) := rfl

/-- Exact equivalence `drcModulusLinear C Q A = drcModulus C (shiftConstraint Q A) (linPartA A)`. -/
theorem drcModulusLinear_eq_drcModulus (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : drcModulusLinear C Q A p₀ x₀ δ =
    drcModulus C (shiftConstraint Q A) (linPartA A) p₀ x₀ δ := by
  rw [drcModulusLinear_def, drcModulus_def, tauAQLinear_eq_tauAQ, tauCLinear_eq_tauC]

/-- Dual regularity condition for `solMapLinear` at `(p₀, x₀)` with explicit radius `δ > 0`. -/
def IsDualRegularAtLinearWith (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : Prop :=
  (p₀, x₀) ∈ SetValuedMap.graph (solMapLinear C Q A) ∧ 0 < δ ∧
    0 < drcModulusLinear C Q A p₀ x₀ δ

/-- Definitional unfolding of `IsDualRegularAtLinearWith`. -/
theorem isDualRegularAtLinearWith_def (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : IsDualRegularAtLinearWith C Q A p₀ x₀ δ =
    ((p₀, x₀) ∈ SetValuedMap.graph (solMapLinear C Q A) ∧ 0 < δ ∧
      0 < drcModulusLinear C Q A p₀ x₀ δ) := rfl

/-- Equivalence between `IsDualRegularAtLinearWith` and `IsDualRegularAtWith`. -/
@[simp, grind =]
theorem isDualRegularAtLinearWith_iff {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} : IsDualRegularAtLinearWith C Q A p₀ x₀ δ ↔
    IsDualRegularAtWith C (shiftConstraint Q A) (linPartA A) p₀ x₀ δ := by
  rw [isDualRegularAtLinearWith_def, isDualRegularAtWith_iff, mem_graph_solMapLinear_iff,
    drcModulusLinear_eq_drcModulus]

/-- Dual regularity condition for `solMapLinear` near `(p₀, x₀)`. -/
def IsDualRegularAtLinear (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) : Prop :=
  ∃ δ, IsDualRegularAtLinearWith C Q A p₀ x₀ δ

/-- Definitional unfolding of `IsDualRegularAtLinear`. -/
theorem isDualRegularAtLinear_def (C : P → Set X) (Q : P → Set Y) (A : P × X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) :
    IsDualRegularAtLinear C Q A p₀ x₀ = ∃ δ, IsDualRegularAtLinearWith C Q A p₀ x₀ δ := rfl

/-- Equivalence between `IsDualRegularAtLinear` and `IsDualRegularAt`. -/
@[simp, grind =]
theorem isDualRegularAtLinear_iff {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} : IsDualRegularAtLinear C Q A p₀ x₀ ↔
    IsDualRegularAt C (shiftConstraint Q A) (linPartA A) p₀ x₀ := by
  simp only [isDualRegularAtLinear_def, isDualRegularAt_def, isDualRegularAtLinearWith_iff]

end LinearDRC

/-- When `A : P → X →L[ℝ] Y` comes from a jointly linear `L : P × X →L[ℝ] Y`, `shiftConstraint Q L`
coincides with `Q`. -/
theorem shiftConstraint_of_jointLinear (Q : P → Set Y) {A : P → X →L[ℝ] Y}
    {L : P × X →L[ℝ] Y} (hL : ∀ p x, A p x = L (p, x)) : shiftConstraint Q L = Q := by
  funext p; ext y
  have hL0 : L (p, (0 : X)) = 0 := by rw [← hL p 0, map_zero]
  rw [mem_shiftConstraint_iff, hL0, add_zero]

/-- When `A : P → X →L[ℝ] Y` comes from a jointly linear `L : P × X →L[ℝ] Y`, `linPartA L`
coincides with `A`. -/
theorem linPartA_of_jointLinear {A : P → X →L[ℝ] Y} {L : P × X →L[ℝ] Y}
    (hL : ∀ p x, A p x = L (p, x)) : linPartA L = A := by
  funext p; ext x
  have hL0 : L (p, (0 : X)) = 0 := by rw [← hL p 0, map_zero]
  have hsum : linPartA L p x + L (p, 0) = L (p, x) := linPartA_add_zero_eq L p x
  rw [hL0, add_zero] at hsum; rw [hsum, ← hL p x]

/-- When `A : P → X →L[ℝ] Y` comes from a jointly linear `L : P × X →L[ℝ] Y`, `solMap C Q A`
coincides with `solMapLinear C Q L`. -/
theorem solMap_eq_solMapLinear_of_jointLinear (C : P → Set X) (Q : P → Set Y)
    {A : P → X →L[ℝ] Y} {L : P × X →L[ℝ] Y} (hL : ∀ p x, A p x = L (p, x)) :
    solMap C Q A = solMapLinear C Q L := by
  funext p; ext x; simp only [mem_solMap_iff, mem_solMapLinear_iff, hL]

end JointlyLinearSFP

/-! ### Convexity of the solution map and sharpness counterexamples -/

section ConvexitySolutionMap

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `C` and `Q` are convex multifunctions and `A : P × X →L[ℝ] Y` is jointly linear, then
the solution multifunction `solMapLinear C Q A` is convex on `P`. -/
theorem isConvexMultifunction_solMapLinear
    {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    (hC : IsConvexMultifunction C) (hQ : IsConvexMultifunction Q) :
    IsConvexMultifunction (solMapLinear C Q A) := by
  rw [isConvexMultifunction_iff] at hC hQ ⊢
  rintro ⟨p₁, x₁⟩ hx₁ ⟨p₂, x₂⟩ hx₂ a b ha hb hab
  rw [SetValuedMap.mem_graph_iff, mem_solMapLinear_iff] at hx₁ hx₂ ⊢
  dsimp only at hx₁ hx₂
  refine ⟨hC hx₁.1 hx₂.1 ha hb hab, ?_⟩
  have hpair : (a • p₁ + b • p₂, a • x₁ + b • x₂) = a • (p₁, x₁) + b • (p₂, x₂) := rfl
  change A (a • p₁ + b • p₂, a • x₁ + b • x₂) ∈ Q (a • p₁ + b • p₂)
  rw [hpair, map_add, map_smul, map_smul]
  exact SetValuedMap.mem_graph_iff.mp
    (hQ ((SetValuedMap.mem_graph_iff (p := (p₁, _))).mpr hx₁.2)
      ((SetValuedMap.mem_graph_iff (p := (p₂, _))).mpr hx₂.2) ha hb hab)

/-- Corollary of solution-map convexity for `solMap C Q A` when `A : P → X →L[ℝ] Y` factors
through a jointly continuous linear map `L : P × X →L[ℝ] Y`. -/
theorem isConvexMultifunction_solMap_of_jointLinear
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    (hC : IsConvexMultifunction C) (hQ : IsConvexMultifunction Q)
    (hA : ∃ L : P × X →L[ℝ] Y, ∀ p x, A p x = L (p, x)) :
    IsConvexMultifunction (solMap C Q A) := by
  rcases hA with ⟨L, hL⟩
  rw [solMap_eq_solMapLinear_of_jointLinear C Q hL]
  exact isConvexMultifunction_solMapLinear hC hQ

/-- Sharpness counterexample when graph convexity of `C` is dropped: `Q` is a convex
multifunction, `A` is jointly linear, `C` still has nonempty closed convex values, yet
`solMapLinear C Q A` fails to be convex. -/
theorem exists_not_isConvexMultifunction_drop_C :
    ∃ (C : ℝ → Set ℝ) (Q : ℝ → Set ℝ) (A : ℝ × ℝ →L[ℝ] ℝ),
      (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
      (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
      IsConvexMultifunction Q ∧ ¬ IsConvexMultifunction C ∧
      ¬ IsConvexMultifunction (solMapLinear C Q A) := by
  let C : ℝ → Set ℝ := fun p ↦ Set.Iic (p ^ 2)
  let Q : ℝ → Set ℝ := fun _ ↦ Set.Ici 0
  let A : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨C, Q, A, fun p ↦ ⟨⟨p ^ 2, le_rfl⟩, isClosed_Iic, convex_Iic _⟩,
    fun _ ↦ ⟨⟨0, le_rfl⟩, isClosed_Ici, convex_Ici _⟩, ?_, ?_, ?_⟩
  · rw [isConvexMultifunction_iff]
    rintro ⟨_, y₁⟩ hy₁ ⟨_, y₂⟩ hy₂ a b ha hb _
    change 0 ≤ a * y₁ + b * y₂
    exact add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂)
  · intro hC; rw [isConvexMultifunction_iff] at hC
    have hmid := hC (x := (-1, 1)) (by simp [C]) (y := (1, 1)) (by simp [C])
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [SetValuedMap.mem_graph_iff, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, C] at hmid
    norm_num at hmid
  · intro hS; rw [isConvexMultifunction_iff] at hS
    have h1 : ((-1 : ℝ), (1 : ℝ)) ∈ SetValuedMap.graph (solMapLinear C Q A) := by simp [C, Q, A]
    have h2 : ((1 : ℝ), (1 : ℝ)) ∈ SetValuedMap.graph (solMapLinear C Q A) := by simp [C, Q, A]
    have hmid := hS h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [SetValuedMap.mem_graph_iff, mem_solMapLinear_iff] at hmid
    have hc : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ C ((1 / 2 : ℝ) • (-1 : ℝ) +
        (1 / 2 : ℝ) • (1 : ℝ)) := hmid.1
    simp only [C, smul_eq_mul, Set.mem_Iic] at hc
    norm_num at hc

/-- Sharpness counterexample when graph convexity of `Q` is dropped: `C` is a convex
multifunction, `A` is jointly linear, `Q` still has nonempty closed convex values, yet
`solMapLinear C Q A` fails to be convex. -/
theorem exists_not_isConvexMultifunction_drop_Q :
    ∃ (C : ℝ → Set ℝ) (Q : ℝ → Set ℝ) (A : ℝ × ℝ →L[ℝ] ℝ),
      (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
      (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
      IsConvexMultifunction C ∧ ¬ IsConvexMultifunction Q ∧
      ¬ IsConvexMultifunction (solMapLinear C Q A) := by
  let C : ℝ → Set ℝ := fun _ ↦ Set.univ
  let Q : ℝ → Set ℝ := fun p ↦ Set.Iic (p ^ 2)
  let A : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨C, Q, A, fun _ ↦ ⟨⟨0, Set.mem_univ _⟩, isClosed_univ, convex_univ⟩,
    fun p ↦ ⟨⟨p ^ 2, le_rfl⟩, isClosed_Iic, convex_Iic _⟩, ?_, ?_, ?_⟩
  · rw [isConvexMultifunction_iff]; intro _ _ _ _ _ _ _ _ _; exact Set.mem_univ _
  · intro hQ; rw [isConvexMultifunction_iff] at hQ
    have hmid := hQ (x := (-1, 1)) (by simp [Q]) (y := (1, 1)) (by simp [Q])
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [SetValuedMap.mem_graph_iff, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, Q] at hmid
    norm_num at hmid
  · intro hS; rw [isConvexMultifunction_iff] at hS
    have h1 : ((-1 : ℝ), (1 : ℝ)) ∈ SetValuedMap.graph (solMapLinear C Q A) := by simp [C, Q, A]
    have h2 : ((1 : ℝ), (1 : ℝ)) ∈ SetValuedMap.graph (solMapLinear C Q A) := by simp [C, Q, A]
    have hmid := hS h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [SetValuedMap.mem_graph_iff, mem_solMapLinear_iff] at hmid
    have hq : A ((1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ),
        (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ)) ∈
        Q ((1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ)) := hmid.2
    simp only [A, Q, ContinuousLinearMap.coe_snd', smul_eq_mul, Set.mem_Iic] at hq
    norm_num at hq

/-- Sharpness counterexample when joint linearity of `A` is dropped: `C` and `Q` are convex
multifunctions with nonempty closed convex values, `A p = p • id` satisfies `(a₂)`, yet `A` is not
jointly linear and `solMap C Q A` fails to be convex. -/
theorem exists_not_isConvexMultifunction_drop_A :
    ∃ (C : ℝ → Set ℝ) (Q : ℝ → Set ℝ) (A : ℝ → ℝ →L[ℝ] ℝ),
      (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
      (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
      IsConvexMultifunction C ∧ IsConvexMultifunction Q ∧
      ¬ (∃ L : ℝ × ℝ →L[ℝ] ℝ, ∀ p x, A p x = L (p, x)) ∧
      ¬ IsConvexMultifunction (solMap C Q A) := by
  let C : ℝ → Set ℝ := fun _ ↦ Set.univ
  let Q : ℝ → Set ℝ := fun _ ↦ Set.Ici 1
  let A : ℝ → ℝ →L[ℝ] ℝ := fun p ↦ p • ContinuousLinearMap.id ℝ ℝ
  refine ⟨C, Q, A, fun _ ↦ ⟨⟨0, Set.mem_univ _⟩, isClosed_univ, convex_univ⟩,
    fun _ ↦ ⟨⟨1, le_rfl⟩, isClosed_Ici, convex_Ici _⟩, ?_, ?_, ?_, ?_⟩
  · rw [isConvexMultifunction_iff]; intro _ _ _ _ _ _ _ _ _; exact Set.mem_univ _
  · rw [isConvexMultifunction_iff]
    rintro ⟨_, y₁⟩ hy₁ ⟨_, y₂⟩ hy₂ a b ha hb _
    change 1 ≤ a * y₁ + b * y₂
    have hy₁' : 1 ≤ y₁ := hy₁
    have hy₂' : 1 ≤ y₂ := hy₂
    nlinarith
  · rintro ⟨L, hL⟩
    have h1 := hL 1 1; have h2 := hL 1 0; have h3 := hL 0 1
    have hadd : L (1, 1) = L (1, 0) + L (0, 1) := by
      rw [← map_add]; congr 1; ext <;> simp
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
      mul_zero] at h1 h2 h3
    linarith
  · intro hS; rw [isConvexMultifunction_iff] at hS
    have h1 : ((1 : ℝ), (1 : ℝ)) ∈ SetValuedMap.graph (solMap C Q A) := by simp [C, Q, A]
    have h2 : ((-1 : ℝ), (-1 : ℝ)) ∈ SetValuedMap.graph (solMap C Q A) := by simp [C, Q, A]
    have hmid := hS h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [SetValuedMap.mem_graph_iff, mem_solMap_iff] at hmid
    have hq : A ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ))
        ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ)) ∈
        Q ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ)) := hmid.2
    simp only [A, Q, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Set.mem_Ici] at hq
    norm_num at hq

end ConvexitySolutionMap

/-! ### The Aubin property under convexity (general normed spaces and finite dimensions) -/

section AubinUnderConvexity

private lemma isMapLipAround_of_locallyLipschitzOn_open {E : Type*} [NormedAddCommGroup E]
    {U : Set E} {f : E → ℝ} {q₀ : E} (hU_open : IsOpen U) (hq₀ : q₀ ∈ U)
    (hloc : LocallyLipschitzOn U f) : IsMapLipAround f q₀ := by
  obtain ⟨K, t, ht, hKt⟩ := hloc hq₀
  rw [hU_open.nhdsWithin_eq hq₀] at ht
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  refine ⟨(K : ℝ) + 1, by positivity, r, hr, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  exact ((hKt.mono hr_sub).dist_le_mul q₁ hq₁ q₂ hq₂).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

private lemma convexOn_infDist_open_prod {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y}
    (hC_conv : IsConvexMultifunction C) (hQ_conv : IsConvexMultifunction Q)
    {p₀ : P} {x₀ : X} {ζ η : ℝ}
    (hne : ∀ p ∈ Metric.closedBall p₀ ζ, (solMapLinear C Q A p ∩ Metric.closedBall x₀ η).Nonempty) :
    ConvexOn ℝ (Metric.ball p₀ ζ ×ˢ Metric.ball x₀ η)
      (fun q : P × X ↦ Metric.infDist q.2 (solMapLinear C Q A q.1)) := by
  have hconv_dom := convexOn_infDist_of_isConvexMultifunction
    (isConvexMultifunction_solMapLinear (A := A) hC_conv hQ_conv)
  have hU_sub : Metric.ball p₀ ζ ×ˢ Metric.ball x₀ η ⊆
      SetValuedMap.dom (solMapLinear C Q A) ×ˢ Set.univ := by
    rintro ⟨p, x⟩ ⟨hp, _⟩
    exact ⟨(hne p (Metric.ball_subset_closedBall hp)).mono Set.inter_subset_left, Set.mem_univ x⟩
  exact hconv_dom.subset hU_sub ((convex_ball p₀ ζ).prod (convex_ball x₀ η))

/-- **Aubin property under convexity**: in general real normed parameter and image spaces `P, Y`
and a real Banach decision space `X`, if `C` and `Q` have nonempty closed convex values, are
convex multifunctions inner semicontinuous at `p₀`, `A : P × X →L[ℝ] Y` is jointly continuous
linear, and `(DRC)` holds at `(p₀, x₀) ∈ graph (solMapLinear C Q A)`, then `solMapLinear C Q A`
has the Aubin property around `(p₀, x₀)`. -/
theorem solMapLinear_hasAubinAround_of_convex
    {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMapLinear C Q A))
    (hC_conv : IsConvexMultifunction C) (hC_isc : IsInnerSemicontinuousAt C p₀)
    (hQ_conv : IsConvexMultifunction Q) (hQ_isc : IsInnerSemicontinuousAt Q p₀)
    (hdrc : IsDualRegularAt C (shiftConstraint Q A) (linPartA A) p₀ x₀) :
    HasAubinAround (solMapLinear C Q A) p₀ x₀ := by
  let Q' : P → Set Y := shiftConstraint Q A
  let A' : P → X →L[ℝ] Y := linPartA A
  have hQ' := a1_shiftConstraint A hQ
  have hsol' := mem_graph_solMapLinear_iff.mp hsol
  have hsol_parts := mem_solMapLinear_iff.mp (SetValuedMap.mem_graph_iff.mp hsol)
  have hC_lsc : IsLscMultiAt C p₀ x₀ := hC_isc.isLscMultiAt hsol_parts.1
  have hQ'_lsc : IsLscMultiAt Q' p₀ (A' p₀ x₀) :=
    isLscMultiAt_shiftConstraint A (hQ_isc.isLscMultiAt hsol_parts.2)
  rcases hdrc with ⟨δ, _, hδ, hτ⟩
  obtain ⟨η, hη, ζ, hζ, hne, hbound⟩ :=
    solMap_infDist_errorBound_of_drc hC hQ' hsol' hC_lsc hQ'_lsc continuousAt_const hδ hτ
  have hne' : ∀ p ∈ Metric.closedBall p₀ ζ,
      (solMapLinear C Q A p ∩ Metric.closedBall x₀ η).Nonempty :=
    fun p hp ↦ by simpa only [solMapLinear_eq_solMap] using hne p hp
  have hne_sol : ∀ p ∈ Metric.closedBall p₀ ζ, (solMapLinear C Q A p).Nonempty :=
    fun p hp ↦ (hne' p hp).mono Set.inter_subset_left
  rw [hasAubinAround_iff_isMapLipAround_infDist_of_nonempty hsol hζ hne_sol]
  let f : P × X → ℝ := fun q ↦ Metric.infDist q.2 (solMapLinear C Q A q.1)
  let U : Set (P × X) := Metric.ball p₀ ζ ×ˢ Metric.ball x₀ η
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hp₀x₀ : (p₀, x₀) ∈ U := ⟨Metric.mem_ball_self hζ, Metric.mem_ball_self hη⟩
  have hf_conv : ConvexOn ℝ U f := convexOn_infDist_open_prod hC_conv hQ_conv hne'
  have hmerit_cont : ContinuousAt (fun q : P × X ↦ meritFun C Q' A' q.1 q.2) (p₀, x₀) := by
    have hcomp : ContinuousAt (fun r : P × Y ↦ Metric.infDist r.2 (Q' r.1)) (p₀, A' p₀ x₀) :=
      hQ'_lsc.continuousAt_infDist
    have hmap : ContinuousAt (fun q : P × X ↦ (q.1, A' q.1 q.2)) (p₀, x₀) :=
      (continuous_fst.prodMk (A.continuous.comp
        ((continuous_const : Continuous (fun _ : P × X ↦ (0 : P))).prodMk
          continuous_snd))).continuousAt
    have h1 := ContinuousAt.comp_of_eq hcomp hmap rfl
    have heq : (fun q : P × X ↦ meritFun C Q' A' q.1 q.2) =
        fun q : P × X ↦ Metric.infDist (A' q.1 q.2) (Q' q.1) + Metric.infDist q.2 (C q.1) := by
      ext q; rw [meritFun_def]
    rw [heq]; exact h1.add hC_lsc.continuousAt_infDist
  have hmerit0 : meritFun C Q' A' p₀ x₀ = 0 :=
    (meritFun_eq_zero_iff_mem_solMap (hC p₀).1 (hC p₀).2.1 (hQ' p₀).1 (hQ' p₀).2.1).mpr
      (SetValuedMap.mem_graph_iff.mp hsol')
  let μ : ℝ := (drcModulus C Q' A' p₀ x₀ δ)⁻¹.toReal
  have hupper_tend :
      Tendsto (fun q : P × X ↦ μ * meritFun C Q' A' q.1 q.2) (𝓝 (p₀, x₀)) (𝓝 0) := by
    have h0 : μ * meritFun C Q' A' p₀ x₀ = 0 := by rw [hmerit0, mul_zero]
    rw [← h0]; exact tendsto_const_nhds.mul hmerit_cont.tendsto
  have hf_le_ev : ∀ᶠ q in 𝓝 (p₀, x₀), f q ≤ μ * meritFun C Q' A' q.1 q.2 := by
    filter_upwards [hU_open.mem_nhds hp₀x₀] with q hq
    simpa only [f, solMapLinear_eq_solMap] using
      hbound q.1 (Metric.ball_subset_closedBall hq.1) q.2 (Metric.ball_subset_closedBall hq.2)
  have hf0 : f (p₀, x₀) = 0 := Metric.infDist_zero_of_mem (SetValuedMap.mem_graph_iff.mp hsol)
  have hf_cont : ContinuousAt f (p₀, x₀) := by
    rw [ContinuousAt, hf0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) hf_le_ev
  have htfae : (∃ q ∈ U, ContinuousAt f q) ↔ LocallyLipschitzOn U f :=
    (hf_conv.continuousOn_tfae hU_open ⟨(p₀, x₀), hp₀x₀⟩).out 3 1
  exact isMapLipAround_of_locallyLipschitzOn_open hU_open hp₀x₀
    (htfae.mp ⟨(p₀, x₀), hp₀x₀, hf_cont⟩)

/-- Convenience formulation of the convex Aubin theorem using `IsDualRegularAtLinear`. -/
theorem solMapLinear_hasAubinAround_of_convex_linearDRC
    {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMapLinear C Q A))
    (hC_conv : IsConvexMultifunction C) (hC_isc : IsInnerSemicontinuousAt C p₀)
    (hQ_conv : IsConvexMultifunction Q) (hQ_isc : IsInnerSemicontinuousAt Q p₀)
    (hdrc : IsDualRegularAtLinear C Q A p₀ x₀) :
    HasAubinAround (solMapLinear C Q A) p₀ x₀ :=
  solMapLinear_hasAubinAround_of_convex hC hQ hsol hC_conv hC_isc hQ_conv hQ_isc
    (isDualRegularAtLinear_iff.mp hdrc)

/-- Corollary of the convex Aubin theorem for `solMap C Q A` when `A : P → X →L[ℝ] Y` factors
through a jointly continuous linear operator `L : P × X →L[ℝ] Y`. -/
theorem solMap_hasAubinAround_of_convex
    {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_conv : IsConvexMultifunction C) (hC_isc : IsInnerSemicontinuousAt C p₀)
    (hQ_conv : IsConvexMultifunction Q) (hQ_isc : IsInnerSemicontinuousAt Q p₀)
    (hA_joint : ∃ L : P × X →L[ℝ] Y, ∀ p x, A p x = L (p, x))
    (hdrc : IsDualRegularAt C Q A p₀ x₀) :
    HasAubinAround (solMap C Q A) p₀ x₀ := by
  rcases hA_joint with ⟨L, hL⟩
  have hsol_eq := solMap_eq_solMapLinear_of_jointLinear C Q hL
  have hQ_eq := shiftConstraint_of_jointLinear Q hL
  have hA_eq := linPartA_of_jointLinear hL
  rw [hsol_eq]
  exact solMapLinear_hasAubinAround_of_convex hC hQ (hsol_eq ▸ hsol) hC_conv hC_isc
    hQ_conv hQ_isc (by simpa only [hQ_eq, hA_eq] using hdrc)

/-- Finite-dimensional variant of the convex Aubin theorem: when `P` and `X` are finite-dimensional
real normed spaces, inner semicontinuity of `C` and `Q` at `p₀` weakens to local lower
semicontinuity at `(p₀, x₀)` and `(p₀, A (p₀, x₀))`. -/
theorem solMapLinear_hasAubinAround_of_convex_finiteDimensional
    {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMapLinear C Q A))
    (hC_conv : IsConvexMultifunction C) (hC_lsc : IsLscMultiAt C p₀ x₀)
    (hQ_conv : IsConvexMultifunction Q) (hQ_lsc : IsLscMultiAt Q p₀ (A (p₀, x₀)))
    (hdrc : IsDualRegularAt C (shiftConstraint Q A) (linPartA A) p₀ x₀) :
    HasAubinAround (solMapLinear C Q A) p₀ x₀ := by
  let Q' : P → Set Y := shiftConstraint Q A
  let A' : P → X →L[ℝ] Y := linPartA A
  have hQ' := a1_shiftConstraint A hQ
  have hsol' := mem_graph_solMapLinear_iff.mp hsol
  have hQ'_lsc := isLscMultiAt_shiftConstraint A hQ_lsc
  rcases hdrc with ⟨δ, _, hδ, hτ⟩
  obtain ⟨η, hη, ζ, hζ, hne, _⟩ :=
    solMap_infDist_errorBound_of_drc hC hQ' hsol' hC_lsc hQ'_lsc continuousAt_const hδ hτ
  have hne' : ∀ p ∈ Metric.closedBall p₀ ζ,
      (solMapLinear C Q A p ∩ Metric.closedBall x₀ η).Nonempty :=
    fun p hp ↦ by simpa only [solMapLinear_eq_solMap] using hne p hp
  have hne_sol : ∀ p ∈ Metric.closedBall p₀ ζ, (solMapLinear C Q A p).Nonempty :=
    fun p hp ↦ (hne' p hp).mono Set.inter_subset_left
  rw [hasAubinAround_iff_isMapLipAround_infDist_of_nonempty hsol hζ hne_sol]
  let f : P × X → ℝ := fun q ↦ Metric.infDist q.2 (solMapLinear C Q A q.1)
  let U : Set (P × X) := Metric.ball p₀ ζ ×ˢ Metric.ball x₀ η
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hp₀x₀ : (p₀, x₀) ∈ U := ⟨Metric.mem_ball_self hζ, Metric.mem_ball_self hη⟩
  have hf_conv : ConvexOn ℝ U f := convexOn_infDist_open_prod hC_conv hQ_conv hne'
  exact isMapLipAround_of_locallyLipschitzOn_open hU_open hp₀x₀ (hf_conv.locallyLipschitzOn hU_open)

/-- Finite-dimensional variant for `solMap C Q A` when `A : P → X →L[ℝ] Y` factors through a
jointly continuous linear operator `L : P × X →L[ℝ] Y`. -/
theorem solMap_hasAubinAround_of_convex_finiteDimensional
    {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_conv : IsConvexMultifunction C) (hC_lsc : IsLscMultiAt C p₀ x₀)
    (hQ_conv : IsConvexMultifunction Q) (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀))
    (hA_joint : ∃ L : P × X →L[ℝ] Y, ∀ p x, A p x = L (p, x))
    (hdrc : IsDualRegularAt C Q A p₀ x₀) :
    HasAubinAround (solMap C Q A) p₀ x₀ := by
  rcases hA_joint with ⟨L, hL⟩
  have hsol_eq := solMap_eq_solMapLinear_of_jointLinear C Q hL
  have hQ_eq := shiftConstraint_of_jointLinear Q hL
  have hA_eq := linPartA_of_jointLinear hL
  rw [hsol_eq]
  exact solMapLinear_hasAubinAround_of_convex_finiteDimensional hC hQ (hsol_eq ▸ hsol) hC_conv
    hC_lsc hQ_conv (by simpa only [hL] using hQ_lsc) (by simpa only [hQ_eq, hA_eq] using hdrc)

end AubinUnderConvexity

/-! ### Non-degenerate intended-domain 2D witness -/

section EuclideanWitness

private lemma realDual_norm_eq_abs_one (yStar : StrongDual ℝ ℝ) : ‖yStar‖ = |yStar 1| := by
  refine le_antisymm ?_ (by simpa [Real.norm_eq_abs] using yStar.le_opNorm (1 : ℝ))
  refine ContinuousLinearMap.opNorm_le_bound yStar (abs_nonneg _) fun t ↦ ?_
  have hy : yStar t = t * yStar 1 := by simpa [smul_eq_mul] using yStar.map_smul t (1 : ℝ)
  rw [hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]

private def e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private def e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private lemma norm_e1 : ‖e1‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e1]

private lemma finTwo_decomp (x : EuclideanSpace ℝ (Fin 2)) : x = x 0 • e0 + x 1 • e1 := by
  ext i; fin_cases i <;> simp [e0, e1]

private lemma finTwoDual_apply (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : f x = x 0 * f e0 + x 1 * f e1 := by
  conv_lhs => rw [finTwo_decomp x]
  simp [map_add, map_smul, smul_eq_mul]

private lemma finTwoDual_norm_eq_sqrt (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    ‖f‖ = Real.sqrt (f e0 ^ 2 + f e1 ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound f (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [finTwoDual_apply, Real.norm_eq_abs]
    have hcs : (x 0 * f e0 + x 1 * f e1) ^ 2 ≤ (Real.sqrt (f e0 ^ 2 + f e1 ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 * f e1 - x 1 * f e0)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by simpa [sq_abs] using hcs)
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![f e0, f e1]
    have hv_norm : ‖v‖ = Real.sqrt (f e0 ^ 2 + f e1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]
    by_cases hv0 : ‖v‖ = 0
    · rw [hv_norm] at hv0; rw [hv0]; exact norm_nonneg f
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have hfv : f v = f e0 ^ 2 + f e1 ^ 2 := by rw [finTwoDual_apply]; simp [v, sq]
      have hsq : ‖v‖ * ‖v‖ = f v := by
        rw [hfv, hv_norm, ← sq, Real.sq_sqrt (by positivity)]
      have hle : f v ≤ ‖f‖ * ‖v‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using f.le_opNorm v)
      rw [← hv_norm]; exact le_of_mul_le_mul_right (by linarith) hv_pos

private lemma mem_cthickening_Ici_iff {a r y : ℝ} (hr : 0 ≤ r) :
    y ∈ Metric.cthickening r (Set.Ici a) ↔ a - r ≤ y := by
  rw [TauCeti.mem_cthickening_iff_infDist_le Set.nonempty_Ici hr]
  constructor
  · intro hinf
    have hle : a - y ≤ Metric.infDist y (Set.Ici a) := by
      refine (Metric.le_infDist Set.nonempty_Ici).2 fun w hw ↦ ?_
      rw [Real.dist_eq, abs_sub_comm]
      exact (show a - y ≤ w - y by linarith [Set.mem_Ici.1 hw]).trans (le_abs_self _)
    linarith
  · intro hay
    refine (Metric.infDist_le_dist_of_mem (le_max_right y a : max y a ∈ Set.Ici a)).trans ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> rcases le_total y a with h | h <;> simp [h] <;> linarith

private lemma infDist_Ici_real (a y : ℝ) : Metric.infDist y (Set.Ici a) = max (a - y) 0 := by
  rcases le_or_gt a y with hay | hya
  · rw [Metric.infDist_zero_of_mem hay, max_eq_right (sub_nonpos.mpr hay)]
  · rw [max_eq_left (sub_nonneg.mpr hya.le)]
    refine le_antisymm ((Metric.infDist_le_dist_of_mem (le_rfl : a ∈ Set.Ici a)).trans_eq ?_)
      ((Metric.le_infDist ⟨a, le_rfl⟩).mpr fun w hw ↦ ?_)
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hya), neg_sub]
    · have haw : a ≤ w := hw
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hya.trans_le haw)), neg_sub]; linarith

private lemma mem_cthickening_snd_ge_iff {a r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Metric.cthickening r {u : EuclideanSpace ℝ (Fin 2) | a ≤ u 1} ↔ a - r ≤ x 1 := by
  have hne : {u : EuclideanSpace ℝ (Fin 2) | a ≤ u 1}.Nonempty :=
    ⟨WithLp.toLp 2 ![0, a], by simp⟩
  rw [TauCeti.mem_cthickening_iff_infDist_le hne hr]
  constructor
  · intro hinf
    have hle : a - x 1 ≤ Metric.infDist x {u : EuclideanSpace ℝ (Fin 2) | a ≤ u 1} := by
      refine (Metric.le_infDist hne).2 fun w (hw : a ≤ w 1) ↦ ?_
      have h1 : |w 1 - x 1| ≤ dist x w := by
        rw [dist_eq_norm, abs_sub_comm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x - w) 1
      exact (by linarith : a - x 1 ≤ w 1 - x 1).trans ((le_abs_self _).trans h1)
    linarith
  · intro hx
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, max (x 1) a]
    refine (Metric.infDist_le_dist_of_mem (by simp [w] : w ∈ {u | a ≤ u 1})).trans ?_
    have hdist : dist x w = max (x 1) a - x 1 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [w, PiLp.sub_apply, Matrix.cons_val_zero, sub_self, Real.norm_eq_abs, sq_abs, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Matrix.cons_val_one, zero_add,
        Real.sqrt_sq_eq_abs]
      exact (abs_of_nonpos (sub_nonpos.mpr (le_max_left (x 1) a))).trans (neg_sub _ _)
    rw [hdist]
    rcases le_total (x 1) a with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, sub_self]; exact hr

private lemma infDist_snd_ge_eq {a : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x {u : EuclideanSpace ℝ (Fin 2) | a ≤ u 1} = max (a - x 1) 0 := by
  have hne : {u : EuclideanSpace ℝ (Fin 2) | a ≤ u 1}.Nonempty :=
    ⟨WithLp.toLp 2 ![0, a], by simp⟩
  rcases le_or_gt a (x 1) with hax | hxa
  · rw [Metric.infDist_zero_of_mem (by simpa using hax), max_eq_right (sub_nonpos.mpr hax)]
  · rw [max_eq_left (sub_nonneg.mpr hxa.le)]
    refine le_antisymm ?_ ((Metric.le_infDist hne).2 fun w (hw : a ≤ w 1) ↦ ?_)
    · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, a]
      refine (Metric.infDist_le_dist_of_mem (by simp [w] : w ∈ {u | a ≤ u 1})).trans_eq ?_
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [w, PiLp.sub_apply, Matrix.cons_val_zero, sub_self, Real.norm_eq_abs, sq_abs, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Matrix.cons_val_one, zero_add,
        Real.sqrt_sq_eq_abs]
      rw [abs_of_neg (sub_neg.mpr hxa), neg_sub]
    · have h1 : |w 1 - x 1| ≤ dist x w := by
        rw [dist_eq_norm, abs_sub_comm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x - w) 1
      exact (by linarith : a - x 1 ≤ w 1 - x 1).trans ((le_abs_self _).trans h1)

/-- Domain constraint multifunction for the 2D convex witness: `{x | p ≤ x 1}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def posLinearC (p : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | p ≤ x 1}

/-- Definitional unfolding of `posLinearC`. -/
theorem posLinearC_def (p : ℝ) :
    posLinearC p = {x : EuclideanSpace ℝ (Fin 2) | p ≤ x 1} := rfl

/-- Membership characterization for `posLinearC`. -/
@[simp, grind =]
theorem mem_posLinearC_iff {p : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ posLinearC p ↔ p ≤ x 1 := Iff.rfl

/-- Target constraint multifunction for the 2D convex witness: `Set.Ici (-p)` on `ℝ`. -/
def posLinearQ (p : ℝ) : Set ℝ := Set.Ici (-p)

/-- Definitional unfolding of `posLinearQ`. -/
theorem posLinearQ_def (p : ℝ) : posLinearQ p = Set.Ici (-p) := rfl

/-- Membership characterization for `posLinearQ`. -/
@[simp, grind =]
theorem mem_posLinearQ_iff {p y : ℝ} : y ∈ posLinearQ p ↔ -p ≤ y := Iff.rfl

/-- Jointly continuous linear operator `(p, x) ↦ p + x 0 + x 1` on
`ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ` with nontrivial `p`- and `x`-dependence. -/
noncomputable def posLinearA : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)) +
    ((EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))))

/-- Definitional unfolding of `posLinearA`. -/
theorem posLinearA_def :
    posLinearA = ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)) +
      ((EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) := rfl

/-- Pointwise evaluation of `posLinearA`. -/
@[simp, grind =]
theorem posLinearA_apply (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    posLinearA (p, x) = p + x 0 + x 1 := by
  change p + (x 0 + x 1) = p + x 0 + x 1
  ring

/-- Standing `(a₁)` regularity of `posLinearC` and `posLinearQ`. -/
theorem posLinear_a1 :
    (∀ p : ℝ, (posLinearC p).Nonempty ∧ IsClosed (posLinearC p) ∧ Convex ℝ (posLinearC p)) ∧
    (∀ p : ℝ, (posLinearQ p).Nonempty ∧ IsClosed (posLinearQ p) ∧ Convex ℝ (posLinearQ p)) := by
  refine ⟨fun p ↦ ⟨⟨WithLp.toLp 2 ![0, p], by simp⟩, ?_, ?_⟩,
    fun p ↦ ⟨Set.nonempty_Ici, isClosed_Ici, convex_Ici (-p)⟩⟩
  · exact isClosed_Ici.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
  · exact (convex_Ici p).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap

/-- The origin `(0, 0)` belongs to `graph (solMapLinear posLinearC posLinearQ posLinearA)`. -/
theorem posLinear_mem_graph :
    (0, (0 : EuclideanSpace ℝ (Fin 2))) ∈
      SetValuedMap.graph (solMapLinear posLinearC posLinearQ posLinearA) := by
  simp [SetValuedMap.mem_graph_iff]

/-- Graph convexity of `posLinearC`. -/
theorem posLinearC_isConvexMultifunction : IsConvexMultifunction posLinearC := by
  rw [isConvexMultifunction_iff]
  rintro ⟨p₁, x₁⟩ hx₁ ⟨p₂, x₂⟩ hx₂ a b ha hb _
  simp only [SetValuedMap.mem_graph_iff, mem_posLinearC_iff, Prod.smul_mk, Prod.mk_add_mk,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx₁ hx₂ ⊢
  nlinarith

/-- Graph convexity of `posLinearQ`. -/
theorem posLinearQ_isConvexMultifunction : IsConvexMultifunction posLinearQ := by
  rw [isConvexMultifunction_iff]
  rintro ⟨p₁, y₁⟩ hy₁ ⟨p₂, y₂⟩ hy₂ a b ha hb _
  simp only [SetValuedMap.mem_graph_iff, mem_posLinearQ_iff, smul_eq_mul, Prod.smul_mk,
    Prod.mk_add_mk] at hy₁ hy₂ ⊢
  nlinarith

/-- Inner semicontinuity of `posLinearC` at `0`. -/
theorem posLinearC_isInnerSemicontinuousAt : IsInnerSemicontinuousAt posLinearC 0 := by
  rw [isInnerSemicontinuousAt_iff]; intro ε hε
  refine ⟨ε / 2, half_pos hε, fun p hp ↦ ?_⟩
  have hp_le : |p| ≤ ε / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  rw [VariationalAnalysis.eExcess_le_iff]; intro x₀ hx₀
  have hx₀1 : 0 ≤ x₀ 1 := hx₀
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀ 0, max (x₀ 1) p]
  refine (Metric.infEDist_le_edist_of_mem (by simp [x] : x ∈ posLinearC p)).trans ?_
  rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
  have hdist : dist x₀ x = |x₀ 1 - max (x₀ 1) p| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x, Real.sqrt_sq_eq_abs]
  rw [hdist]
  rcases le_total (x₀ 1) p with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [le_abs_self p]
  · rw [max_eq_left hle, sub_self, abs_zero]; exact (half_pos hε).le

/-- Inner semicontinuity of `posLinearQ` at `0`. -/
theorem posLinearQ_isInnerSemicontinuousAt : IsInnerSemicontinuousAt posLinearQ 0 := by
  rw [isInnerSemicontinuousAt_iff]; intro ε hε
  refine ⟨ε / 2, half_pos hε, fun p hp ↦ ?_⟩
  have hp_le : |p| ≤ ε / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  rw [VariationalAnalysis.eExcess_le_iff]; intro y₀ hy₀
  have hy₀_ge : 0 ≤ y₀ := by simpa [posLinearQ_def] using hy₀
  let y : ℝ := max y₀ (-p)
  refine (Metric.infEDist_le_edist_of_mem (by simp [y] : y ∈ posLinearQ p)).trans ?_
  rw [edist_dist, Real.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total y₀ (-p) with hle | hle
  · dsimp only [y]; rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith [neg_abs_le p]
  · dsimp only [y]; rw [max_eq_left hle, sub_self, abs_zero]; exact (half_pos hε).le

private lemma posLinearC_normalCone_e0_e1 {p : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))}
    (hz : zStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritC posLinearC p x) (posLinearC p)) x) :
    zStar e0 = 0 ∧ zStar e1 ≤ 0 := by
  have hz_cone := (VariationalAnalysis.mem_dualNormalCone_iff.1 hz).2
  have hzx_mem := (VariationalAnalysis.mem_dualNormalCone_iff.1 hz).1
  rw [posLinearC_def, mem_cthickening_snd_ge_iff meritC_nonneg] at hzx_mem
  have hz0 : zStar e0 = 0 := by
    have hplus : x + e0 ∈ Metric.cthickening (meritC posLinearC p x) (posLinearC p) := by
      rw [posLinearC_def, mem_cthickening_snd_ge_iff meritC_nonneg]; simpa [e0] using hzx_mem
    have hminus : x - e0 ∈ Metric.cthickening (meritC posLinearC p x) (posLinearC p) := by
      rw [posLinearC_def, mem_cthickening_snd_ge_iff meritC_nonneg]; simpa [e0] using hzx_mem
    have h1 := hz_cone (x + e0) hplus
    have h2 := hz_cone (x - e0) hminus
    rw [add_sub_cancel_left] at h1; rw [sub_sub_cancel_left, map_neg] at h2; linarith
  have hz1 : zStar e1 ≤ 0 := by
    have hplus : x + e1 ∈ Metric.cthickening (meritC posLinearC p x) (posLinearC p) := by
      rw [posLinearC_def, mem_cthickening_snd_ge_iff meritC_nonneg]
      simp only [PiLp.add_apply]; have he11 : e1 1 = 1 := by simp [e1]
      linarith
    have h1 := hz_cone (x + e1) hplus
    rwa [add_sub_cancel_left] at h1
  exact ⟨hz0, hz1⟩

/-- Exact value `tauAQLinear posLinearC posLinearQ posLinearA 0 0 δ = ENNReal.ofReal (Real.sqrt 2)`
for every `δ > 0`. -/
theorem posLinear_tauAQLinear_eq {δ : ℝ} (hδ : 0 < δ) :
    tauAQLinear posLinearC posLinearQ posLinearA 0 0 δ = ENNReal.ofReal (Real.sqrt 2) := by
  refine le_antisymm ?_ ?_
  · set t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-t, 0]
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Real.norm_eq_abs,
        abs_of_pos ht_pos, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Real.sqrt_sq ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hAQ_val : Metric.infDist (posLinearA (0, x)) (posLinearQ 0) = t := by
      rw [posLinearQ_def, posLinearA_apply, neg_zero, infDist_Ici_real]; simp [x, ht_pos.le]
    let yStar : StrongDual ℝ ℝ := -ContinuousLinearMap.id ℝ ℝ
    have hy : yStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (Metric.infDist (posLinearA (0, x)) (posLinearQ 0)) (posLinearQ 0))
        (posLinearA (0, x)) ∩ Metric.sphere 0 1 := by
      rw [hAQ_val, posLinearQ_def, neg_zero, Set.mem_inter_iff,
        VariationalAnalysis.mem_dualNormalCone_iff, Metric.mem_sphere, dist_zero_right,
        mem_cthickening_Ici_iff ht_pos.le]
      refine ⟨⟨by simp [x], fun y hy ↦ ?_⟩, by simp [yStar]⟩
      rw [mem_cthickening_Ici_iff ht_pos.le] at hy
      simp only [yStar, neg_apply, ContinuousLinearMap.id_apply, posLinearA_apply, x,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero]
      linarith
    have hC_val : meritC posLinearC 0 x = 0 := by
      rw [meritC_def, Metric.infDist_zero_of_mem (by simp [x])]
    have hz : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∈
        VariationalAnalysis.dualNormalCone
          (Metric.cthickening (meritC posLinearC 0 x) (posLinearC 0)) x ∩
        Metric.closedBall 0 1 := by
      rw [hC_val, posLinearC_def, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
        Metric.mem_closedBall, dist_zero_right, norm_zero, mem_cthickening_snd_ge_iff le_rfl]
      exact ⟨⟨by simp [x], fun _ _ ↦ by simp⟩, zero_le_one⟩
    have hnorm : ‖ContinuousLinearMap.precomp ℝ (linPartA posLinearA 0) yStar + 0‖ₑ =
        ENNReal.ofReal (Real.sqrt 2) := by
      rw [add_zero, ← ofReal_norm, finTwoDual_norm_eq_sqrt]
      congr 1
      have he0 : ContinuousLinearMap.precomp ℝ (linPartA posLinearA 0) yStar e0 = -1 := by
        simp [yStar, e0]
      have he1 : ContinuousLinearMap.precomp ℝ (linPartA posLinearA 0) yStar e1 = -1 := by
        simp [yStar, e1]
      rw [he0, he1]; norm_num
    exact (tauAQLinear_le_of_mem (Metric.mem_ball_self hδ) hx_ball (hAQ_val ▸ ht_pos) hy
      hz).trans_eq hnorm
  · rw [le_tauAQLinear_iff]; intro p _ x _ _ yStar hy zStar hz
    have hy1 : yStar 1 = -1 := by
      have hy_cone := (VariationalAnalysis.mem_dualNormalCone_iff.1 hy.1).2
      have hx_mem := (VariationalAnalysis.mem_dualNormalCone_iff.1 hy.1).1
      rw [posLinearQ_def, mem_cthickening_Ici_iff Metric.infDist_nonneg] at hx_mem
      have hmem1 : posLinearA (p, x) + 1 ∈
          Metric.cthickening (Metric.infDist (posLinearA (p, x)) (posLinearQ p))
            (posLinearQ p) := by
        rw [posLinearQ_def, mem_cthickening_Ici_iff Metric.infDist_nonneg]; linarith
      have h1 := hy_cone (posLinearA (p, x) + 1) hmem1; rw [add_sub_cancel_left] at h1
      have hy_abs : |yStar 1| = 1 := by
        rw [← realDual_norm_eq_abs_one, ← dist_zero_right yStar]; exact Metric.mem_sphere.1 hy.2
      rw [abs_of_nonpos h1] at hy_abs; linarith
    obtain ⟨hz0, hz1⟩ := posLinearC_normalCone_e0_e1 hz.1
    let f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ContinuousLinearMap.precomp ℝ (linPartA posLinearA p) yStar + zStar
    have hf0 : f e0 = -1 := by
      change yStar (linPartA posLinearA p e0) + zStar e0 = -1
      rw [show linPartA posLinearA p e0 = 1 by simp [e0], hy1, hz0, add_zero]
    have hf1 : f e1 ≤ -1 := by
      change yStar (linPartA posLinearA p e1) + zStar e1 ≤ -1
      rw [show linPartA posLinearA p e1 = 1 by simp [e1], hy1]; linarith
    have hnorm : Real.sqrt 2 ≤ ‖f‖ := by
      rw [finTwoDual_norm_eq_sqrt, hf0]; refine Real.sqrt_le_sqrt ?_
      have hsq : 1 ≤ f e1 ^ 2 := by nlinarith
      nlinarith
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm

/-- Exact value `tauCLinear posLinearC posLinearQ posLinearA 0 0 δ = 1` for every `δ > 0`. -/
theorem posLinear_tauCLinear_eq {δ : ℝ} (hδ : 0 < δ) :
    tauCLinear posLinearC posLinearQ posLinearA 0 0 δ = 1 := by
  refine le_antisymm ?_ ?_
  · set t : ℝ := min (δ / 4) (1 / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, -t]
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, norm_neg,
        abs_of_pos ht_pos]
      have hsqrt : Real.sqrt (t ^ 2 + t ^ 2) < 2 * t := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * t)]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      have ht_le : 2 * t ≤ δ / 2 := by linarith [min_le_left (δ / 4) (1 / 2)]
      linarith [half_lt_self hδ]
    have hAQ_val : Metric.infDist (posLinearA (0, x)) (posLinearQ 0) = 0 := by
      rw [posLinearQ_def, neg_zero, Metric.infDist_zero_of_mem]; simp [x]
    have hC_val : meritC posLinearC 0 x = t := by
      rw [meritC_def, posLinearC_def, infDist_snd_ge_eq]; simp [x, ht_pos.le]
    have hy : (0 : StrongDual ℝ ℝ) ∈
        VariationalAnalysis.dualNormalCone (posLinearQ 0) (posLinearA (0, x)) ∩
        Metric.closedBall 0 1 := by
      rw [posLinearQ_def, neg_zero, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
        Metric.mem_closedBall, dist_zero_right, norm_zero]
      exact ⟨⟨by simp [x], fun _ _ ↦ by simp⟩, zero_le_one⟩
    let zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := -EuclideanSpace.proj (1 : Fin 2)
    have hz : zStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritC posLinearC 0 x) (posLinearC 0)) x ∩
        Metric.sphere 0 1 := by
      rw [hC_val, posLinearC_def, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
        Metric.mem_sphere, dist_zero_right, mem_cthickening_snd_ge_iff ht_pos.le]
      refine ⟨⟨by simp [x], fun u hu ↦ ?_⟩, ?_⟩
      · rw [mem_cthickening_snd_ge_iff ht_pos.le] at hu
        simp only [zStar, neg_apply, PiLp.proj_apply, PiLp.sub_apply]
        have hx1 : x 1 = -t := by simp [x]
        linarith
      · rw [norm_neg, finTwoDual_norm_eq_sqrt]; simp [e0, e1]
    have hnorm : ‖ContinuousLinearMap.precomp ℝ (linPartA posLinearA 0) 0 + zStar‖ₑ = 1 := by
      rw [map_zero, zero_add, ← ofReal_norm, finTwoDual_norm_eq_sqrt]
      rw [show zStar e0 = 0 by simp [zStar, e0], show zStar e1 = -1 by simp [zStar, e1]]; norm_num
    exact (tauCLinear_le_of_mem (Metric.mem_ball_self hδ) hx_ball hAQ_val (hC_val ▸ ht_pos) hy
      hz).trans_eq hnorm
  · rw [le_tauCLinear_iff]; intro p _ x _ _ _ yStar hy zStar hz
    have hy_nonpos : yStar 1 ≤ 0 := by
      have hy_cone := (VariationalAnalysis.mem_dualNormalCone_iff.1 hy.1).2
      have hx_mem := (VariationalAnalysis.mem_dualNormalCone_iff.1 hy.1).1
      have hmem1 : posLinearA (p, x) + 1 ∈ posLinearQ p := by
        rw [posLinearQ_def, Set.mem_Ici] at hx_mem ⊢; linarith
      simpa using hy_cone (posLinearA (p, x) + 1) hmem1
    obtain ⟨hz0, hz1_le⟩ := posLinearC_normalCone_e0_e1 hz.1
    have hz1 : zStar e1 = -1 := by
      have hz_norm : ‖zStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz.2
      rw [finTwoDual_norm_eq_sqrt, hz0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
        abs_of_nonpos hz1_le] at hz_norm
      linarith
    let f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ContinuousLinearMap.precomp ℝ (linPartA posLinearA p) yStar + zStar
    have hf1 : f e1 ≤ -1 := by
      change yStar (linPartA posLinearA p e1) + zStar e1 ≤ -1
      rw [show linPartA posLinearA p e1 = 1 by simp [e1], hz1]; linarith
    have hnorm : (1 : ℝ) ≤ ‖f‖ := by
      calc (1 : ℝ) ≤ |f e1| := by rw [abs_of_nonpos (by linarith)]; linarith
        _ = ‖f e1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖e1‖ := f.le_opNorm e1
        _ = ‖f‖ := by rw [norm_e1, mul_one]
    rw [← ENNReal.ofReal_one, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm

/-- Exact value `drcModulusLinear posLinearC posLinearQ posLinearA 0 0 δ = 1` for `δ > 0`. -/
theorem posLinear_drcModulusLinear_eq {δ : ℝ} (hδ : 0 < δ) :
    drcModulusLinear posLinearC posLinearQ posLinearA 0 0 δ = 1 := by
  rw [drcModulusLinear_def, posLinear_tauAQLinear_eq hδ, posLinear_tauCLinear_eq hδ]
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt 2) := by
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact min_eq_right hle

/-- Exact value of the shifted DRC modulus for the 2D convex witness at `(0, 0)` (`= 1`). -/
theorem posLinear_drcModulus_eq {δ : ℝ} (hδ : 0 < δ) :
    drcModulus posLinearC (shiftConstraint posLinearQ posLinearA) (linPartA posLinearA) 0 0 δ =
      1 := by
  rw [← drcModulusLinear_eq_drcModulus]; exact posLinear_drcModulusLinear_eq hδ

/-- Positivity of `(DRC)` for the 2D convex witness at `(0, 0)`. -/
theorem posLinear_isDualRegularAt :
    IsDualRegularAt posLinearC (shiftConstraint posLinearQ posLinearA)
      (linPartA posLinearA) 0 0 := by
  refine ⟨1, mem_graph_solMapLinear_iff.mp posLinear_mem_graph, zero_lt_one, ?_⟩
  rw [posLinear_drcModulus_eq zero_lt_one]; exact zero_lt_one

/-- Graph convexity of `solMapLinear posLinearC posLinearQ posLinearA`. -/
theorem posLinear_solMap_isConvexMultifunction :
    IsConvexMultifunction (solMapLinear posLinearC posLinearQ posLinearA) :=
  isConvexMultifunction_solMapLinear
    posLinearC_isConvexMultifunction posLinearQ_isConvexMultifunction

/-- The Aubin property around `(0, 0)` for `solMapLinear posLinearC posLinearQ posLinearA`. -/
theorem posLinear_solMap_hasAubinAround :
    HasAubinAround (solMapLinear posLinearC posLinearQ posLinearA) 0 0 :=
  solMapLinear_hasAubinAround_of_convex posLinear_a1.1 posLinear_a1.2 posLinear_mem_graph
    posLinearC_isConvexMultifunction posLinearC_isInnerSemicontinuousAt
    posLinearQ_isConvexMultifunction posLinearQ_isInnerSemicontinuousAt posLinear_isDualRegularAt

/-- Joint verification bundling all hypotheses and conclusions of solution-map convexity and
the convex Aubin theorem on the non-degenerate 2D witness `(posLinearC, posLinearQ, posLinearA)`
over `P = ℝ`, `X = EuclideanSpace ℝ (Fin 2)`, `Y = ℝ`. -/
theorem posLinear_joint_witness :
    (∀ p : ℝ, (posLinearC p).Nonempty ∧ IsClosed (posLinearC p) ∧ Convex ℝ (posLinearC p)) ∧
    (∀ p : ℝ, (posLinearQ p).Nonempty ∧ IsClosed (posLinearQ p) ∧ Convex ℝ (posLinearQ p)) ∧
    ((0, (0 : EuclideanSpace ℝ (Fin 2))) ∈
      SetValuedMap.graph (solMapLinear posLinearC posLinearQ posLinearA)) ∧
    IsConvexMultifunction posLinearC ∧ IsInnerSemicontinuousAt posLinearC 0 ∧
    IsConvexMultifunction posLinearQ ∧ IsInnerSemicontinuousAt posLinearQ 0 ∧
    drcModulus posLinearC (shiftConstraint posLinearQ posLinearA) (linPartA posLinearA) 0 0 1 = 1 ∧
    IsDualRegularAt posLinearC (shiftConstraint posLinearQ posLinearA) (linPartA posLinearA) 0 0 ∧
    IsConvexMultifunction (solMapLinear posLinearC posLinearQ posLinearA) ∧
    HasAubinAround (solMapLinear posLinearC posLinearQ posLinearA) 0 0 :=
  ⟨posLinear_a1.1, posLinear_a1.2, posLinear_mem_graph, posLinearC_isConvexMultifunction,
    posLinearC_isInnerSemicontinuousAt, posLinearQ_isConvexMultifunction,
    posLinearQ_isInnerSemicontinuousAt, posLinear_drcModulus_eq zero_lt_one,
    posLinear_isDualRegularAt, posLinear_solMap_isConvexMultifunction,
    posLinear_solMap_hasAubinAround⟩

end EuclideanWitness

end Papers.arxiv_2603_29703
