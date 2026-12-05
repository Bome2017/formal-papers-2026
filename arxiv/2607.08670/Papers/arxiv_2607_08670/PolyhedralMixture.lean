/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2607_08670.GibbsEstimators

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Polyhedral Convex Piecewise Gaussian Mixture Representation

Formalization of the polyhedral convex example and cellwise truncated-Gaussian mixture
representation from Section 4 of Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches,
*Sharp bounds for stochastic proximal and projection estimators via radial dominance*
(`arXiv:2607.08670`, `Rate.tex`, standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2607.08670».polyMixtureCenter`, `fPoly`, `isProperPotential_fPoly`,
  `lowerSemicontinuous_fPoly`, `isWeakConvexEReal_zero_fPoly`, `interior_dom_fPoly_nonempty`.
- `Papers.«arxiv-2607.08670».activeRegion`, `isClosed_activeRegion`, `convex_activeRegion`,
  `iUnion_activeRegion`, `disjoint_interior_activeRegion`, `polyActivePartition`,
  `pairwise_disjoint_polyActivePartition`, `iUnion_polyActivePartition`,
  `measurableSet_polyActivePartition`, `polyActivePartition_subset_activeRegion`.
- `Papers.«arxiv-2607.08670».polyMixtureWeight`, `polyCellProb`, `polyTruncatedWeight`,
  `polyTruncatedMean`, `setIntegral_gibbsWeight_fPoly`, `setIntegral_gibbsWeight_smul_fPoly`,
  `sum_polyMixtureWeight_mul_polyCellProb_pos`, `polyTruncatedWeight_nonneg`,
  `sum_polyTruncatedWeight`, `polyTruncatedWeight_activePartition_nonneg`,
  `sum_polyTruncatedWeight_activePartition`.
- `Papers.«arxiv-2607.08670».proxEstimator_fPoly_eq_ratio`,
  `proxEstimator_fPoly_eq_sum_truncatedMean`, `proxEstimator_fPoly_eq_ratio_activePartition`,
  `proxEstimator_fPoly_eq_sum_truncatedMean_activePartition`,
  `polyTruncatedMean_eq_cond_integral`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670`, Section 4,
lines 844–903):

- Polyhedral convex objective and active polyhedral regions: `fPoly`, `activeRegion`,
  `isClosed_activeRegion`, `convex_activeRegion`, `iUnion_activeRegion`,
  `disjoint_interior_activeRegion`, `polyActivePartition`,
  `pairwise_disjoint_polyActivePartition`, `iUnion_polyActivePartition`,
  `measurableSet_polyActivePartition`, `polyActivePartition_subset_activeRegion`.
- Cellwise Gaussian mixture representation: `polyMixtureCenter`, `polyMixtureWeight`,
  `polyCellProb`, `polyTruncatedWeight`, `polyTruncatedMean`,
  `proxEstimator_fPoly_eq_ratio`, `proxEstimator_fPoly_eq_sum_truncatedMean`,
  `polyTruncatedWeight_activePartition_nonneg`, `sum_polyTruncatedWeight_activePartition`,
  `proxEstimator_fPoly_eq_ratio_activePartition`,
  `proxEstimator_fPoly_eq_sum_truncatedMean_activePartition`,
  `polyTruncatedMean_eq_cond_integral`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2607_08670

/-! ### Polyhedral Convex Piecewise Gaussian Mixture -/

/-- Shifted center `x - lam • a i` of the `i`-th Gaussian component. -/
@[expose] noncomputable def polyMixtureCenter {E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] {m : ℕ} (a : Fin m → E) (lam : ℝ) (x : E) (i : Fin m) : E :=
  x - lam • a i

/-- Definitional unfolding of `polyMixtureCenter`. -/
theorem polyMixtureCenter_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {m : ℕ} (a : Fin m → E) (lam : ℝ) (x : E) :
    polyMixtureCenter a lam x = fun i ↦ x - lam • a i :=
  rfl

/-- Pointwise evaluation of `polyMixtureCenter`. -/
@[simp, grind =]
theorem polyMixtureCenter_apply {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {m : ℕ} (a : Fin m → E) (lam : ℝ) (x : E) (i : Fin m) :
    polyMixtureCenter a lam x i = x - lam • a i :=
  rfl

section PolyhedralExample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- Polyhedral convex objective `y ↦ max_i (⟪a i, y⟫ + b i)` valued in `EReal`. -/
@[expose] noncomputable def fPoly [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ)
    (y : E) : EReal :=
  ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, y⟫ + b i : ℝ) : EReal)

/-- Definitional unfolding of `fPoly`. -/
theorem fPoly_def [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) :
    fPoly a b = fun y ↦
      ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, y⟫ + b i : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `fPoly`. -/
@[simp, grind =]
theorem fPoly_apply [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (y : E) :
    fPoly a b y =
      ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, y⟫ + b i : ℝ) : EReal) :=
  rfl

/-- `fPoly` never takes the value `⊤`. -/
theorem fPoly_ne_top [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (y : E) :
    fPoly a b y ≠ ⊤ :=
  EReal.coe_ne_top _

/-- `fPoly` never takes the value `⊥`. -/
theorem fPoly_ne_bot [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (y : E) :
    fPoly a b y ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `fPoly` is a proper extended-real potential. -/
theorem isProperPotential_fPoly [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) :
    VariationalAnalysis.IsProperPotential (fPoly a b) :=
  ⟨fPoly_ne_bot a b, 0, fPoly_ne_top a b 0⟩

/-- The real-valued part `y ↦ (fPoly a b y).toReal` is continuous. -/
theorem continuous_toReal_fPoly [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) :
    Continuous (fun y : E ↦ (fPoly a b y).toReal) := by
  have heq : (fun y : E ↦ (fPoly a b y).toReal) =
      fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, y⟫ + b i := by
    ext y; rw [fPoly_apply, EReal.toReal_coe]
  rw [heq]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    (continuous_const.inner continuous_id).add continuous_const

/-- `fPoly` is lower semicontinuous. -/
theorem lowerSemicontinuous_fPoly [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) :
    LowerSemicontinuous (fPoly a b) := by
  have heq : fPoly a b = fun y ↦ ((fPoly a b y).toReal : EReal) := by
    ext y; rw [fPoly_apply, EReal.toReal_coe]
  rw [heq]
  exact (continuous_coe_real_ereal.comp (continuous_toReal_fPoly a b)).lowerSemicontinuous

/-- `fPoly` is convex (`0`-weakly convex). -/
theorem isWeakConvexEReal_zero_fPoly [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) :
    IsWeakConvexEReal 0 (fPoly a b) := by
  rw [fPoly_def, isWeakConvexEReal_coe_iff]
  have heq :
      (fun y : E ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪a i, y⟫ + b i) +
        (0 : ℝ) / 2 * ‖y‖ ^ 2) =
      fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, y⟫ + b i := by
    ext y; ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  simp only [smul_eq_mul]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hlin : ⟪a i, t • x + s • y⟫ + b i = t * (⟪a i, x⟫ + b i) + s * (⟪a i, y⟫ + b i) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination b i * hts.symm
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ⟪a j, x⟫ + b j) (Finset.mem_univ i)) ht)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ⟪a j, y⟫ + b j) (Finset.mem_univ i)) hs)

/-- The effective domain of `fPoly` has nonempty interior (equal to `Set.univ`). -/
theorem interior_dom_fPoly_nonempty [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) :
    (interior {y : E | fPoly a b y ≠ ⊤}).Nonempty := by
  have heq : {y : E | fPoly a b y ≠ ⊤} = Set.univ := by
    ext y; simp only [Set.mem_ofPred_eq, ne_eq, fPoly_apply, EReal.coe_ne_top, not_false_eq_true,
      Set.mem_univ]
  rw [heq, interior_univ]
  exact ⟨0, Set.mem_univ 0⟩

/-- Active polyhedral region `C_i = {y | ⟪a i, y⟫ + b i = (fPoly a b y).toReal}` on which the
`i`-th affine piece attains the maximum. -/
@[expose] def activeRegion [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (i : Fin m) : Set E :=
  {y : E | ⟪a i, y⟫ + b i = (fPoly a b y).toReal}

/-- Definitional unfolding of `activeRegion`. -/
theorem activeRegion_def [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (i : Fin m) :
    activeRegion a b i = {y : E | ⟪a i, y⟫ + b i = (fPoly a b y).toReal} :=
  rfl

/-- Membership characterization for `activeRegion`. -/
@[simp, grind =]
theorem mem_activeRegion_iff [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (i : Fin m)
    (y : E) :
    y ∈ activeRegion a b i ↔ ⟪a i, y⟫ + b i = (fPoly a b y).toReal :=
  Iff.rfl

/-- Characterization of `activeRegion a b i` as the polyhedron where the `i`-th affine piece
dominates all others. -/
theorem mem_activeRegion_iff_forall [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (i : Fin m)
    (y : E) :
    y ∈ activeRegion a b i ↔ ∀ j : Fin m, ⟪a j, y⟫ + b j ≤ ⟪a i, y⟫ + b i := by
  rw [mem_activeRegion_iff, fPoly_apply, EReal.toReal_coe]
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · rw [h]; exact Finset.le_sup' (fun k ↦ ⟪a k, y⟫ + b k) (Finset.mem_univ j)
  · exact le_antisymm (Finset.le_sup' (fun k ↦ ⟪a k, y⟫ + b k) (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun j _ ↦ h j)

/-- Each active region `activeRegion a b i` is closed. -/
theorem isClosed_activeRegion [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (i : Fin m) :
    IsClosed (activeRegion a b i) :=
  isClosed_eq ((continuous_const.inner continuous_id).add continuous_const)
    (continuous_toReal_fPoly a b)

/-- Each active region `activeRegion a b i` is convex. -/
theorem convex_activeRegion [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (i : Fin m) :
    Convex ℝ (activeRegion a b i) := by
  intro x hx y hy t s ht hs hts
  rw [mem_activeRegion_iff_forall] at hx hy ⊢
  intro j
  have hlin (k : Fin m) : ⟪a k, t • x + s • y⟫ + b k =
      t * (⟪a k, x⟫ + b k) + s * (⟪a k, y⟫ + b k) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination b k * hts.symm
  rw [hlin j, hlin i]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx j) ht) (mul_le_mul_of_nonneg_left (hy j) hs)

/-- The active regions `activeRegion a b i` cover the entire space. -/
theorem iUnion_activeRegion [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) :
    (⋃ i : Fin m, activeRegion a b i) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, mem_activeRegion_iff, fPoly_apply, EReal.toReal_coe,
    Set.mem_univ, iff_true]
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ ⟪a i, y⟫ + b i)
  exact ⟨i, hi.symm⟩

/-- Distinct affine pieces `(a i, b i) ≠ (a j, b j)` have disjoint active-region interiors. -/
theorem disjoint_interior_activeRegion [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ)
    {i j : Fin m} (hij : a i ≠ a j ∨ b i ≠ b j) :
    Disjoint (interior (activeRegion a b i)) (interior (activeRegion a b j)) := by
  rw [Set.disjoint_left]
  intro y hyi hyj
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_interior.inter isOpen_interior) y ⟨hyi, hyj⟩
  have h_eq : ∀ v : E, ‖v‖ < ε → ⟪a i, y + v⟫ + b i = ⟪a j, y + v⟫ + b j := fun v hv ↦ by
    have hv_mem : y + v ∈ interior (activeRegion a b i) ∩ interior (activeRegion a b j) :=
      hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv)
    exact ((mem_activeRegion_iff a b i (y + v)).mp (interior_subset hv_mem.1)).trans
      ((mem_activeRegion_iff a b j (y + v)).mp (interior_subset hv_mem.2)).symm
  have h0 : ⟪a i, y⟫ + b i = ⟪a j, y⟫ + b j := by simpa using h_eq 0 (by simpa using hε)
  have ha : a i = a j := by
    by_contra hne
    set d : E := a i - a j
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    set t : ℝ := ε / (2 * ‖d‖)
    have ht : 0 < t := div_pos hε (by positivity [norm_pos_iff.mpr hd])
    have hnorm : ‖t • d‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      calc t * ‖d‖ = ε / 2 := by dsimp [t]; field_simp [hd_pos.ne']
        _ < ε := by linarith
    have heq_t := h_eq (t • d) hnorm
    rw [inner_add_right, inner_add_right] at heq_t
    have hdiff : ⟪d, t • d⟫ = 0 := by dsimp [d]; rw [inner_sub_left]; linarith
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at hdiff
    have hpos_prod : 0 < t * ‖d‖ ^ 2 := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hd))
    linarith
  have hb : b i = b j := by rw [ha] at h0; linarith
  rcases hij with h | h
  · exact h ha
  · exact h hb

/-- Canonical tie-breaking partition `D_i = C_i \ ⋃_{j < i} C_j` subordinate to the active
polyhedral regions `activeRegion a b`. -/
@[expose] def polyActivePartition [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ)
    (i : Fin m) : Set E :=
  activeRegion a b i \ ⋃ j < i, activeRegion a b j

/-- Definitional unfolding of `polyActivePartition`. -/
theorem polyActivePartition_def [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (i : Fin m) :
    polyActivePartition a b i = activeRegion a b i \ ⋃ j < i, activeRegion a b j :=
  rfl

/-- Membership characterization for `polyActivePartition`. -/
@[simp, grind =]
theorem mem_polyActivePartition_iff [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ)
    (i : Fin m) (y : E) :
    y ∈ polyActivePartition a b i ↔
      y ∈ activeRegion a b i ∧ ∀ j < i, y ∉ activeRegion a b j := by
  simp [polyActivePartition_def]

/-- Each cell `polyActivePartition a b i` is contained in `activeRegion a b i`. -/
theorem polyActivePartition_subset_activeRegion [Nonempty (Fin m)] (a : Fin m → E)
    (b : Fin m → ℝ) (i : Fin m) :
    polyActivePartition a b i ⊆ activeRegion a b i :=
  Set.sdiff_subset

/-- The cells `polyActivePartition a b i` are pairwise disjoint. -/
theorem pairwise_disjoint_polyActivePartition [Nonempty (Fin m)] (a : Fin m → E)
    (b : Fin m → ℝ) :
    Pairwise (Function.onFun Disjoint (polyActivePartition a b)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro y hyi hyj
  rw [mem_polyActivePartition_iff] at hyi hyj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hyj.2 i hlt hyi.1
  · exact hyi.2 j hgt hyj.1

/-- The canonical cells `polyActivePartition a b i` cover the entire space `Set.univ`. -/
theorem iUnion_polyActivePartition [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) :
    (⋃ i : Fin m, polyActivePartition a b i) = Set.univ := by
  classical
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hy_univ : y ∈ ⋃ i : Fin m, activeRegion a b i := by
    rw [iUnion_activeRegion]; exact Set.mem_univ y
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hy_univ
  set S : Finset (Fin m) := Finset.univ.filter fun i ↦ y ∈ activeRegion a b i
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  refine ⟨S.min' hS_ne, ?_⟩
  rw [mem_polyActivePartition_iff]
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2, fun j hj hyj ↦ ?_⟩
  exact not_le_of_gt hj
    (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩))

/-- Every cell `polyActivePartition a b i` is Borel measurable. -/
theorem measurableSet_polyActivePartition [MeasurableSpace E] [OpensMeasurableSpace E]
    [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) (i : Fin m) :
    MeasurableSet (polyActivePartition a b i) :=
  (isClosed_activeRegion a b i).measurableSet.diff
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      (isClosed_activeRegion a b j).measurableSet)

/-- Unnormalized weight `w_i(x) = exp(-(⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) / δ)` of the
`i`-th polyhedral Gaussian mixture component. -/
@[expose] noncomputable def polyMixtureWeight (a : Fin m → E) (b : Fin m → ℝ) (δ lam : ℝ) (x : E)
    (i : Fin m) : ℝ :=
  Real.exp (-(⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) / δ)

/-- Definitional unfolding of `polyMixtureWeight`. -/
theorem polyMixtureWeight_def (a : Fin m → E) (b : Fin m → ℝ) (δ lam : ℝ) (x : E) :
    polyMixtureWeight a b δ lam x =
      fun i ↦ Real.exp (-(⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) / δ) :=
  rfl

/-- Pointwise evaluation of `polyMixtureWeight`. -/
@[simp, grind =]
theorem polyMixtureWeight_apply (a : Fin m → E) (b : Fin m → ℝ) (δ lam : ℝ) (x : E) (i : Fin m) :
    polyMixtureWeight a b δ lam x i =
      Real.exp (-(⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) / δ) :=
  rfl

/-- `polyMixtureWeight` is strictly positive. -/
theorem polyMixtureWeight_pos (a : Fin m → E) (b : Fin m → ℝ) (δ lam : ℝ) (x : E) (i : Fin m) :
    0 < polyMixtureWeight a b δ lam x i :=
  Real.exp_pos _

/-- Gaussian probability `γ_{i,δ}(D_i)` of cell `D i` under `N(x - lam • a i, δ * lam * I)`. -/
@[expose] noncomputable def polyCellProb [FiniteDimensional ℝ E] [MeasurableSpace E]
    (a : Fin m → E) (δ lam : ℝ) (x : E) (D : Fin m → Set E) (i : Fin m) : ℝ :=
  ((isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam)) (D i)).toReal

/-- Definitional unfolding of `polyCellProb`. -/
theorem polyCellProb_def [FiniteDimensional ℝ E] [MeasurableSpace E] (a : Fin m → E)
    (δ lam : ℝ) (x : E) (D : Fin m → Set E) :
    polyCellProb a δ lam x D =
      fun i ↦ ((isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam)) (D i)).toReal :=
  rfl

/-- Pointwise evaluation of `polyCellProb`. -/
@[simp, grind =]
theorem polyCellProb_apply [FiniteDimensional ℝ E] [MeasurableSpace E] (a : Fin m → E)
    (δ lam : ℝ) (x : E) (D : Fin m → Set E) (i : Fin m) :
    polyCellProb a δ lam x D i =
      ((isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam)) (D i)).toReal :=
  rfl

/-- Normalized mixture weight `π_i(x) = w_i(x) γ_i(D_i) / ∑_j w_j(x) γ_j(D_j)`. -/
@[expose] noncomputable def polyTruncatedWeight [FiniteDimensional ℝ E] [MeasurableSpace E]
    (a : Fin m → E) (b : Fin m → ℝ) (δ lam : ℝ) (x : E) (D : Fin m → Set E) (i : Fin m) : ℝ :=
  (polyMixtureWeight a b δ lam x i * polyCellProb a δ lam x D i) /
    ∑ j : Fin m, polyMixtureWeight a b δ lam x j * polyCellProb a δ lam x D j

/-- Definitional unfolding of `polyTruncatedWeight`. -/
theorem polyTruncatedWeight_def [FiniteDimensional ℝ E] [MeasurableSpace E] (a : Fin m → E)
    (b : Fin m → ℝ) (δ lam : ℝ) (x : E) (D : Fin m → Set E) :
    polyTruncatedWeight a b δ lam x D = fun i ↦
      (polyMixtureWeight a b δ lam x i * polyCellProb a δ lam x D i) /
        ∑ j : Fin m, polyMixtureWeight a b δ lam x j * polyCellProb a δ lam x D j :=
  rfl

/-- Pointwise evaluation of `polyTruncatedWeight`. -/
@[simp, grind =]
theorem polyTruncatedWeight_apply [FiniteDimensional ℝ E] [MeasurableSpace E] (a : Fin m → E)
    (b : Fin m → ℝ) (δ lam : ℝ) (x : E) (D : Fin m → Set E) (i : Fin m) :
    polyTruncatedWeight a b δ lam x D i =
      (polyMixtureWeight a b δ lam x i * polyCellProb a δ lam x D i) /
        ∑ j : Fin m, polyMixtureWeight a b δ lam x j * polyCellProb a δ lam x D j :=
  rfl

/-- Truncated Gaussian mean `μ_i(x) = γ_i(D_i)⁻¹ • ∫_{D_i} y dγ_i(y)`. -/
@[expose] noncomputable def polyTruncatedMean [FiniteDimensional ℝ E] [MeasurableSpace E]
    (a : Fin m → E) (δ lam : ℝ) (x : E) (D : Fin m → Set E) (i : Fin m) : E :=
  (polyCellProb a δ lam x D i)⁻¹ •
    ∫ y in D i, y ∂(isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam))

/-- Definitional unfolding of `polyTruncatedMean`. -/
theorem polyTruncatedMean_def [FiniteDimensional ℝ E] [MeasurableSpace E] (a : Fin m → E)
    (δ lam : ℝ) (x : E) (D : Fin m → Set E) :
    polyTruncatedMean a δ lam x D = fun i ↦
      (polyCellProb a δ lam x D i)⁻¹ •
        ∫ y in D i, y ∂(isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam)) :=
  rfl

/-- Pointwise evaluation of `polyTruncatedMean`. -/
@[simp, grind =]
theorem polyTruncatedMean_apply [FiniteDimensional ℝ E] [MeasurableSpace E] (a : Fin m → E)
    (δ lam : ℝ) (x : E) (D : Fin m → Set E) (i : Fin m) :
    polyTruncatedMean a δ lam x D i =
      (polyCellProb a δ lam x D i)⁻¹ •
        ∫ y in D i, y ∂(isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam)) :=
  rfl

private lemma completing_the_square_poly [Nonempty (Fin m)] {a : Fin m → E} {b : Fin m → ℝ}
    {i : Fin m} {lam : ℝ} (hlam : 0 < lam) {x y : E} (hy : y ∈ activeRegion a b i) :
    (fPoly a b y).toReal + ‖y - x‖ ^ 2 / (2 * lam) =
      ‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * lam) +
        (⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) := by
  have hy_eq : (fPoly a b y).toReal = ⟪a i, y⟫ + b i :=
    ((mem_activeRegion_iff a b i y).mp hy).symm
  rw [hy_eq, polyMixtureCenter_apply]
  have hsub : y - (x - lam • a i) = (y - x) + lam • a i := by abel
  have hnorm : ‖(y - x) + lam • a i‖ ^ 2 =
      ‖y - x‖ ^ 2 + 2 * ⟪y - x, lam • a i⟫ + ‖lam • a i‖ ^ 2 :=
    norm_add_sq_real (y - x) (lam • a i)
  rw [hsub, hnorm, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow, inner_smul_right,
    inner_sub_left, real_inner_comm (y := a i), real_inner_comm (x := x) (y := a i)]
  have hlam_ne : (2 * lam : ℝ) ≠ 0 := by positivity
  field_simp [hlam_ne]
  ring

private lemma gaussian_density_mul_gibbsWeight_fPoly_eq
    [Nonempty (Fin m)] (a : Fin m → E) (b : Fin m → ℝ) {δ lam : ℝ} (hlam : 0 < lam)
    (x : E) {i : Fin m} {y : E} (hy : y ∈ activeRegion a b i) :
    (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam))) * gibbsWeight (fPoly a b) δ y =
      polyMixtureWeight a b δ lam x i *
        ((2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * (δ * lam)))) := by
  rw [gibbsWeight_eq_exp_neg_div (fPoly_ne_top a b y) (fPoly_ne_bot a b y) δ,
    polyMixtureWeight_apply]
  have hsq := completing_the_square_poly hlam (x := x) hy
  have hexp :
      -‖y - x‖ ^ 2 / (2 * (δ * lam)) + -(fPoly a b y).toReal / δ =
        -(⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) / δ +
          -‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * (δ * lam)) := by
    have hnum : -(fPoly a b y).toReal - ‖y - x‖ ^ 2 / (2 * lam) =
        -‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * lam) -
          (⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) := by
      calc -(fPoly a b y).toReal - ‖y - x‖ ^ 2 / (2 * lam)
          = -((fPoly a b y).toReal + ‖y - x‖ ^ 2 / (2 * lam)) := by ring
        _ = -(‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * lam) +
              (⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2)) := by rw [hsq]
        _ = -‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * lam) -
              (⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) := by ring
    calc -‖y - x‖ ^ 2 / (2 * (δ * lam)) + -(fPoly a b y).toReal / δ
        = (-(fPoly a b y).toReal - ‖y - x‖ ^ 2 / (2 * lam)) / δ := by ring
      _ = (-‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * lam) -
            (⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2)) / δ := by rw [hnum]
      _ = -(⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) / δ +
            -‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * (δ * lam)) := by ring
  calc (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam))) * Real.exp (-(fPoly a b y).toReal / δ)
      = (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam)) + -(fPoly a b y).toReal / δ) := by
          rw [mul_assoc, Real.exp_add]
    _ = (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) / δ +
            -‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * (δ * lam))) := by rw [hexp]
    _ = Real.exp (-(⟪a i, x⟫ + b i - (lam / 2) * ‖a i‖ ^ 2) / δ) *
          ((2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖y - polyMixtureCenter a lam x i‖ ^ 2 / (2 * (δ * lam)))) := by
          rw [Real.exp_add]; ring

private lemma setIntegral_withDensity_ofReal_eq {E : Type*} [MeasurableSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure E} {s : Set E}
    (hs : MeasurableSet s) {ρ : E → ℝ} (hρ_meas : Measurable ρ) (g : E → G) :
    ∫ y in s, g y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (ρ y)) =
      ∫ y in s, (ENNReal.ofReal (ρ y)).toReal • g y ∂μ := by
  rw [MeasureTheory.restrict_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul₀ hρ_meas.ennreal_ofReal.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]

end PolyhedralExample

section PolyhedralMixture

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} [Nonempty (Fin m)]

private lemma gibbsPartition_proxEnergy_fPoly_pos (a : Fin m → E) (b : Fin m → ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    0 < gibbsPartition (proxEnergy (fPoly a b) lam x) δ :=
  gibbsPartition_proxEnergy_pos_of_nonempty_interior (isProperPotential_fPoly a b)
    (lowerSemicontinuous_fPoly a b) (isWeakConvexEReal_zero_fPoly a b)
    (interior_dom_fPoly_nonempty a b) hδ hlam (by simp) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma scaled_proxEnergy_fPoly_props (a : Fin m → E) (b : Fin m → ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    VariationalAnalysis.IsStronglyConvexWith (δ⁻¹ * lam⁻¹)
        (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy (fPoly a b) lam x z) ∧
      LowerSemicontinuous (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy (fPoly a b) lam x z) ∧
      ∀ z : E, ((δ⁻¹ : ℝ) : EReal) * proxEnergy (fPoly a b) lam x z ≠ ⊥ := by
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · have hF := (isWeakConvexEReal_zero_fPoly a b).isStronglyConvexWith_proxEnergy hlam x
    simp only [sub_zero] at hF
    rw [VariationalAnalysis.isStronglyConvexWith_iff] at hF ⊢
    set H : E → EReal := fun z ↦
      proxEnergy (fPoly a b) lam x z - (((lam⁻¹ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    have heq :
        {p : E × ℝ | ((δ⁻¹ : ℝ) : EReal) * proxEnergy (fPoly a b) lam x p.1 -
          (((δ⁻¹ * lam⁻¹) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
        {p : E × ℝ | ((δ⁻¹ : ℝ) : EReal) * H p.1 ≤ p.2} := by
      ext ⟨z, r⟩
      simp only [Set.mem_ofPred_eq, H, proxEnergy_apply]
      have hf : fPoly a b z = ((fPoly a b z).toReal : EReal) :=
        (EReal.coe_toReal (fPoly_ne_top a b z) (fPoly_ne_bot a b z)).symm
      rw [hf, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]
      ring_nf
    rw [heq]
    exact (TauCeti.convex_epigraph_coe_mul_iff (inv_pos.mpr hδ) H).mpr hF
  · have hc : Continuous (fun z : E ↦ δ⁻¹ * ((fPoly a b z).toReal + ‖x - z‖ ^ 2 / (2 * lam))) :=
      continuous_const.mul ((continuous_toReal_fPoly a b).add
        (((continuous_const.sub continuous_id).norm.pow 2).div_const (2 * lam)))
    have heq : (fun z : E ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy (fPoly a b) lam x z) =
        fun z ↦ ((δ⁻¹ * ((fPoly a b z).toReal + ‖x - z‖ ^ 2 / (2 * lam)) : ℝ) : EReal) := by
      ext z; rw [proxEnergy_apply]
      have hf : fPoly a b z = ((fPoly a b z).toReal : EReal) :=
        (EReal.coe_toReal (fPoly_ne_top a b z) (fPoly_ne_bot a b z)).symm
      conv_lhs => rw [hf, ← EReal.coe_add, ← EReal.coe_mul]
    rw [heq]
    exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
  · rw [proxEnergy_apply]
    have hf : fPoly a b z = ((fPoly a b z).toReal : EReal) :=
      (EReal.coe_toReal (fPoly_ne_top a b z) (fPoly_ne_bot a b z)).symm
    rw [hf, ← EReal.coe_add, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exp_mul_gibbsWeight_fPoly {a : Fin m → E} {b : Fin m → ℝ}
    {δ lam : ℝ} (x y : E) :
    Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam))) * gibbsWeight (fPoly a b) δ y =
      gibbsWeight (proxEnergy (fPoly a b) lam x) δ y := by
  rw [gibbsWeight_eq_exp_neg_div (fPoly_ne_top a b y) (fPoly_ne_bot a b y) δ,
    gibbsWeight_eq_exp_neg_div (by simp [proxEnergy_apply])
      (proxEnergy_ne_bot (fPoly_ne_bot a b y) lam x) δ, ← Real.exp_add]
  have hf : fPoly a b y = ((fPoly a b y).toReal : EReal) :=
    (EReal.coe_toReal (fPoly_ne_top a b y) (fPoly_ne_bot a b y)).symm
  rw [proxEnergy_apply]
  conv_rhs => rw [hf, ← EReal.coe_add, EReal.toReal_coe]
  congr 1; rw [norm_sub_rev y x]; ring

private lemma integrable_gibbsWeight_fPoly (a : Fin m → E) (b : Fin m → ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    Integrable (gibbsWeight (fPoly a b) δ) (isotropicGaussian E x (δ * lam)) := by
  rw [isotropicGaussian_eq_withDensity x (mul_pos hδ hlam),
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  obtain ⟨hsc, hlsc, hbot⟩ := scaled_proxEnergy_fPoly_props a b hδ hlam x
  have hdom0 : ((δ⁻¹ : ℝ) : EReal) * proxEnergy (fPoly a b) lam x 0 ≠ ⊤ := by
    rw [proxEnergy_apply, fPoly_apply, ← EReal.coe_add, ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have hint_vol := MeasureTheory.integrable_erealNegExp
    (mul_pos (inv_pos.mpr hδ) (inv_pos.mpr hlam)) hsc hlsc hbot ⟨0, hdom0⟩
  set c : ℝ := (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have heq : (fun y : E ↦
      (ENNReal.ofReal (c * Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam))))).toReal •
        gibbsWeight (fPoly a b) δ y) =
      fun y : E ↦ c * gibbsWeight (proxEnergy (fPoly a b) lam x) δ y := by
    ext y; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc,
      exp_mul_gibbsWeight_fPoly x y]
  rw [heq]; exact hint_vol.const_mul c

private lemma integrable_gibbsWeight_smul_fPoly (a : Fin m → E) (b : Fin m → ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    Integrable (fun y : E ↦ gibbsWeight (fPoly a b) δ y • y)
      (isotropicGaussian E x (δ * lam)) := by
  rw [isotropicGaussian_eq_withDensity x (mul_pos hδ hlam),
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  obtain ⟨hsc, hlsc, hbot⟩ := scaled_proxEnergy_fPoly_props a b hδ hlam x
  have hZ : 0 < gibbsPartition (proxEnergy (fPoly a b) lam x) δ :=
    gibbsPartition_proxEnergy_fPoly_pos a b hδ hlam x
  have hprob : IsProbabilityMeasure
      (MeasureTheory.logConcaveERealMeasure
        (fun z ↦ ((δ⁻¹ : ℝ) : EReal) * proxEnergy (fPoly a b) lam x z)) :=
    MeasureTheory.isProbabilityMeasure_logConcaveERealMeasure
      (mul_pos (inv_pos.mpr hδ) (inv_pos.mpr hlam)) hsc hlsc hbot hZ
  have hint_id : Integrable (id : E → E) (gibbsMeasure (proxEnergy (fPoly a b) lam x) δ) := by
    rw [gibbsMeasure_eq_logConcaveERealMeasure]
    exact (MeasureTheory.memLp_id_two_logConcaveERealMeasure
      (mul_pos (inv_pos.mpr hδ) (inv_pos.mpr hlam)) hsc hlsc hbot hZ).integrable one_le_two
  rw [gibbsMeasure_def] at hint_id
  have hcont_w : Continuous (gibbsWeight (proxEnergy (fPoly a b) lam x) δ) := by
    have heq_w : gibbsWeight (proxEnergy (fPoly a b) lam x) δ =
        fun y ↦ Real.exp (-((fPoly a b y).toReal + ‖x - y‖ ^ 2 / (2 * lam)) / δ) := by
      ext y
      rw [gibbsWeight_eq_exp_neg_div (by simp [proxEnergy_apply])
        (proxEnergy_ne_bot (fPoly_ne_bot a b y) lam x) δ, proxEnergy_apply]
      have hf : fPoly a b y = ((fPoly a b y).toReal : EReal) :=
        (EReal.coe_toReal (fPoly_ne_top a b y) (fPoly_ne_bot a b y)).symm
      conv_lhs => rw [hf, ← EReal.coe_add, EReal.toReal_coe]
    rw [heq_w]
    exact Real.continuous_exp.comp
      ((((continuous_toReal_fPoly a b).add
        (((continuous_const.sub continuous_id).norm.pow 2).div_const (2 * lam))).neg).div_const δ)
  have hmeas_dens : AEMeasurable (fun y : E ↦
      ENNReal.ofReal ((gibbsPartition (proxEnergy (fPoly a b) lam x) δ)⁻¹ *
        gibbsWeight (proxEnergy (fPoly a b) lam x) δ y)) volume :=
    (continuous_const.mul hcont_w).measurable.ennreal_ofReal.aemeasurable
  rw [integrable_withDensity_iff_integrable_smul₀' hmeas_dens
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_id
  set Z : ℝ := gibbsPartition (proxEnergy (fPoly a b) lam x) δ
  set c : ℝ := (2 * Real.pi * (δ * lam)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  refine (hint_id.smul (Z * c)).congr (.of_forall fun y ↦ ?_)
  have hnn_Z : 0 ≤ Z⁻¹ * gibbsWeight (proxEnergy (fPoly a b) lam x) δ y :=
    mul_nonneg (inv_nonneg.mpr hZ.le) (gibbsWeight_nonneg _ _ _)
  simp only [Pi.smul_apply, id_eq]
  rw [ENNReal.toReal_ofReal hnn_Z, ENNReal.toReal_ofReal (by positivity), smul_smul, smul_smul]
  congr 1
  calc Z * c * (Z⁻¹ * gibbsWeight (proxEnergy (fPoly a b) lam x) δ y)
      = (Z * Z⁻¹) * (c * gibbsWeight (proxEnergy (fPoly a b) lam x) δ y) := by ring
    _ = c * gibbsWeight (proxEnergy (fPoly a b) lam x) δ y := by
        rw [mul_inv_cancel₀ hZ.ne', one_mul]
    _ = c * Real.exp (-‖y - x‖ ^ 2 / (2 * (δ * lam))) * gibbsWeight (fPoly a b) δ y := by
        rw [mul_assoc, exp_mul_gibbsWeight_fPoly x y]

omit [Nonempty (Fin m)] in
private lemma setIntegral_isotropicGaussian_eq_volume {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {s : Set E} (hs : MeasurableSet s) (μ : E) {v : ℝ} (hv : 0 < v)
    (g : E → G) :
    ∫ y in s, g y ∂(isotropicGaussian E μ v) =
      ∫ y in s, ((2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖y - μ‖ ^ 2 / (2 * v))) • g y ∂volume := by
  rw [isotropicGaussian_eq_withDensity μ hv, setIntegral_withDensity_ofReal_eq hs (by fun_prop)]
  refine setIntegral_congr_fun hs fun y _ ↦ ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- Cell-level scalar integral identity for a measurable subset `D i ⊆ activeRegion a b i`. -/
theorem setIntegral_gibbsWeight_fPoly {a : Fin m → E} {b : Fin m → ℝ} {D : Fin m → Set E}
    (hD_meas : ∀ i, MeasurableSet (D i)) (hD_sub : ∀ i, D i ⊆ activeRegion a b i)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) (i : Fin m) :
    ∫ y in D i, gibbsWeight (fPoly a b) δ y ∂(isotropicGaussian E x (δ * lam)) =
      polyMixtureWeight a b δ lam x i * polyCellProb a δ lam x D i := by
  have hv : 0 < δ * lam := mul_pos hδ hlam
  rw [setIntegral_isotropicGaussian_eq_volume (hD_meas i) x hv, polyCellProb_apply]
  set γ_i : Measure E := isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam)
  have h1 : (γ_i (D i)).toReal = ∫ y in D i, (1 : ℝ) ∂γ_i := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  rw [h1, show γ_i = isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam) from rfl,
    setIntegral_isotropicGaussian_eq_volume (hD_meas i) _ hv, ← integral_const_mul]
  refine setIntegral_congr_fun (hD_meas i) fun y hy ↦ ?_
  simp only [smul_eq_mul, mul_one]
  exact gaussian_density_mul_gibbsWeight_fPoly_eq a b hlam x (hD_sub i hy)

/-- Cell-level vector integral identity for a measurable subset `D i ⊆ activeRegion a b i`. -/
theorem setIntegral_gibbsWeight_smul_fPoly {a : Fin m → E} {b : Fin m → ℝ} {D : Fin m → Set E}
    (hD_meas : ∀ i, MeasurableSet (D i)) (hD_sub : ∀ i, D i ⊆ activeRegion a b i)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) (i : Fin m) :
    ∫ y in D i, gibbsWeight (fPoly a b) δ y • y ∂(isotropicGaussian E x (δ * lam)) =
      polyMixtureWeight a b δ lam x i •
        ∫ y in D i, y ∂(isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam)) := by
  have hv : 0 < δ * lam := mul_pos hδ hlam
  rw [setIntegral_isotropicGaussian_eq_volume (hD_meas i) x hv,
    setIntegral_isotropicGaussian_eq_volume (hD_meas i) _ hv, ← integral_smul]
  refine setIntegral_congr_fun (hD_meas i) fun y hy ↦ ?_
  rw [smul_smul, smul_smul,
    gaussian_density_mul_gibbsWeight_fPoly_eq a b hlam x (hD_sub i hy)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [Nonempty (Fin m)] in
private lemma integral_eq_sum_setIntegral_partition {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {μ : Measure E} {D : Fin m → Set E}
    (hD_disj : Pairwise (Function.onFun Disjoint D)) (hD_univ : (⋃ i, D i) = Set.univ)
    (hD_meas : ∀ i, MeasurableSet (D i)) {g : E → G} (hg : Integrable g μ) :
    ∫ y, g y ∂μ = ∑ i : Fin m, ∫ y in D i, g y ∂μ := by
  calc ∫ y, g y ∂μ = ∫ y in Set.univ, g y ∂μ := (setIntegral_univ).symm
    _ = ∫ y in (⋃ i ∈ (Finset.univ : Finset (Fin m)), D i), g y ∂μ := by simp [hD_univ]
    _ = ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ y in D i, g y ∂μ :=
        integral_biUnion_finset Finset.univ (fun i _ ↦ hD_meas i)
          (fun i _ j _ hij ↦ hD_disj hij) (fun i _ ↦ hg.integrableOn)

private lemma integral_gibbsWeight_fPoly_eq_sum {a : Fin m → E} {b : Fin m → ℝ}
    {D : Fin m → Set E} (hD_disj : Pairwise (Function.onFun Disjoint D))
    (hD_univ : (⋃ i, D i) = Set.univ) (hD_meas : ∀ i, MeasurableSet (D i))
    (hD_sub : ∀ i, D i ⊆ activeRegion a b i) {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (x : E) :
    ∫ y, gibbsWeight (fPoly a b) δ y ∂(isotropicGaussian E x (δ * lam)) =
      ∑ j : Fin m, polyMixtureWeight a b δ lam x j * polyCellProb a δ lam x D j := by
  rw [integral_eq_sum_setIntegral_partition hD_disj hD_univ hD_meas
    (integrable_gibbsWeight_fPoly a b hδ hlam x)]
  exact Finset.sum_congr rfl fun j _ ↦ setIntegral_gibbsWeight_fPoly hD_meas hD_sub hδ hlam x j

/-- Denominator positivity: for any measurable partition `D` subordinate to `activeRegion a b`,
`0 < ∑ j, w_j(x) γ_j(D_j)`. -/
theorem sum_polyMixtureWeight_mul_polyCellProb_pos {a : Fin m → E} {b : Fin m → ℝ}
    {D : Fin m → Set E} (hD_disj : Pairwise (Function.onFun Disjoint D))
    (hD_univ : (⋃ i, D i) = Set.univ) (hD_meas : ∀ i, MeasurableSet (D i))
    (hD_sub : ∀ i, D i ⊆ activeRegion a b i) {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (x : E) :
    0 < ∑ j : Fin m, polyMixtureWeight a b δ lam x j * polyCellProb a δ lam x D j := by
  rw [← integral_gibbsWeight_fPoly_eq_sum hD_disj hD_univ hD_meas hD_sub hδ hlam x,
    integral_gibbsWeight_isotropicGaussian_eq (fPoly a b) hδ hlam x]
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hδ hlam)) _)
    (gibbsPartition_proxEnergy_fPoly_pos a b hδ hlam x)

/-- Every normalized mixture weight `π_i(x)` is nonnegative. -/
theorem polyTruncatedWeight_nonneg {a : Fin m → E} {b : Fin m → ℝ} {D : Fin m → Set E}
    (hD_disj : Pairwise (Function.onFun Disjoint D)) (hD_univ : (⋃ i, D i) = Set.univ)
    (hD_meas : ∀ i, MeasurableSet (D i)) (hD_sub : ∀ i, D i ⊆ activeRegion a b i)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) (i : Fin m) :
    0 ≤ polyTruncatedWeight a b δ lam x D i := by
  rw [polyTruncatedWeight_apply]
  have hden := sum_polyMixtureWeight_mul_polyCellProb_pos hD_disj hD_univ hD_meas hD_sub hδ hlam x
  exact div_nonneg
    (mul_nonneg (polyMixtureWeight_pos a b δ lam x i).le ENNReal.toReal_nonneg) hden.le

/-- The normalized mixture weights `π_i(x)` sum to `1`. -/
theorem sum_polyTruncatedWeight {a : Fin m → E} {b : Fin m → ℝ} {D : Fin m → Set E}
    (hD_disj : Pairwise (Function.onFun Disjoint D)) (hD_univ : (⋃ i, D i) = Set.univ)
    (hD_meas : ∀ i, MeasurableSet (D i)) (hD_sub : ∀ i, D i ⊆ activeRegion a b i)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    ∑ i : Fin m, polyTruncatedWeight a b δ lam x D i = 1 := by
  simp only [polyTruncatedWeight_apply, ← Finset.sum_div]
  exact div_self (sum_polyMixtureWeight_mul_polyCellProb_pos
    hD_disj hD_univ hD_meas hD_sub hδ hlam x).ne'

/-- Ratio representation of `proxEstimator (fPoly a b) δ lam x` over a measurable partition
subordinate to the active polyhedral regions. -/
theorem proxEstimator_fPoly_eq_ratio {a : Fin m → E} {b : Fin m → ℝ} {D : Fin m → Set E}
    (hD_disj : Pairwise (Function.onFun Disjoint D)) (hD_univ : (⋃ i, D i) = Set.univ)
    (hD_meas : ∀ i, MeasurableSet (D i)) (hD_sub : ∀ i, D i ⊆ activeRegion a b i)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    proxEstimator (fPoly a b) δ lam x =
      (∑ i : Fin m, polyMixtureWeight a b δ lam x i * polyCellProb a δ lam x D i)⁻¹ •
        (∑ i : Fin m,
          polyMixtureWeight a b δ lam x i •
            ∫ y in D i, y ∂(isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam))) := by
  have hnum :
      ∫ y, gibbsWeight (fPoly a b) δ y • y ∂(isotropicGaussian E x (δ * lam)) =
        ∑ i : Fin m,
          polyMixtureWeight a b δ lam x i •
            ∫ y in D i, y ∂(isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam)) := by
    rw [integral_eq_sum_setIntegral_partition hD_disj hD_univ hD_meas
      (integrable_gibbsWeight_smul_fPoly a b hδ hlam x)]
    exact Finset.sum_congr rfl fun i _ ↦
      setIntegral_gibbsWeight_smul_fPoly hD_meas hD_sub hδ hlam x i
  rw [proxEstimator_def, integral_gibbsWeight_fPoly_eq_sum hD_disj hD_univ hD_meas hD_sub hδ hlam x,
    hnum]

/-- Convex-combination representation `m_δ(x; fPoly) = ∑_i π_i(x) • μ_i(x)` of truncated
Gaussian means. Holds unconditionally even if some cell has `γ_i(D_i) = 0`, in which case both
`π_i(x) • μ_i(x)` and `w_i(x) • ∫_{D_i} y dγ_i` vanish. -/
theorem proxEstimator_fPoly_eq_sum_truncatedMean {a : Fin m → E} {b : Fin m → ℝ}
    {D : Fin m → Set E} (hD_disj : Pairwise (Function.onFun Disjoint D))
    (hD_univ : (⋃ i, D i) = Set.univ) (hD_meas : ∀ i, MeasurableSet (D i))
    (hD_sub : ∀ i, D i ⊆ activeRegion a b i) {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (x : E) :
    proxEstimator (fPoly a b) δ lam x =
      ∑ i : Fin m, polyTruncatedWeight a b δ lam x D i • polyTruncatedMean a δ lam x D i := by
  rw [proxEstimator_fPoly_eq_ratio hD_disj hD_univ hD_meas hD_sub hδ hlam x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set Z : ℝ := ∑ j : Fin m, polyMixtureWeight a b δ lam x j * polyCellProb a δ lam x D j
  set p : ℝ := polyCellProb a δ lam x D i
  set γ_i : Measure E := isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam)
  rw [polyTruncatedWeight_apply, polyTruncatedMean_apply, smul_smul, smul_smul]
  by_cases hp : p = 0
  · have hnull : γ_i (D i) = 0 :=
      ((ENNReal.toReal_eq_zero_iff (γ_i (D i))).mp hp).resolve_right (measure_ne_top γ_i (D i))
    rw [setIntegral_measure_zero (fun y : E ↦ y) hnull, smul_zero, smul_zero]
  · have hsc : Z⁻¹ * polyMixtureWeight a b δ lam x i =
        ((polyMixtureWeight a b δ lam x i * p) / Z) * p⁻¹ := by field_simp [hp]
    rw [hsc]

/-- Unconditional nonnegativity of the mixture weights on the canonical subordinate partition
`polyActivePartition a b`. -/
theorem polyTruncatedWeight_activePartition_nonneg (a : Fin m → E) (b : Fin m → ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) (i : Fin m) :
    0 ≤ polyTruncatedWeight a b δ lam x (polyActivePartition a b) i :=
  polyTruncatedWeight_nonneg (pairwise_disjoint_polyActivePartition a b)
    (iUnion_polyActivePartition a b) (measurableSet_polyActivePartition a b)
    (polyActivePartition_subset_activeRegion a b) hδ hlam x i

/-- Unconditional unit-sum identity `∑_i π_i(x) = 1` for the mixture weights on the canonical
subordinate partition `polyActivePartition a b`. -/
theorem sum_polyTruncatedWeight_activePartition (a : Fin m → E) (b : Fin m → ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    ∑ i : Fin m, polyTruncatedWeight a b δ lam x (polyActivePartition a b) i = 1 :=
  sum_polyTruncatedWeight (pairwise_disjoint_polyActivePartition a b)
    (iUnion_polyActivePartition a b) (measurableSet_polyActivePartition a b)
    (polyActivePartition_subset_activeRegion a b) hδ hlam x

/-- Unconditional ratio representation of `proxEstimator (fPoly a b) δ lam x` over the canonical
subordinate measurable partition `polyActivePartition a b`. -/
theorem proxEstimator_fPoly_eq_ratio_activePartition (a : Fin m → E) (b : Fin m → ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    proxEstimator (fPoly a b) δ lam x =
      (∑ i : Fin m,
        polyMixtureWeight a b δ lam x i *
          polyCellProb a δ lam x (polyActivePartition a b) i)⁻¹ •
        (∑ i : Fin m,
          polyMixtureWeight a b δ lam x i •
            ∫ y in polyActivePartition a b i, y
              ∂(isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam))) :=
  proxEstimator_fPoly_eq_ratio (pairwise_disjoint_polyActivePartition a b)
    (iUnion_polyActivePartition a b) (measurableSet_polyActivePartition a b)
    (polyActivePartition_subset_activeRegion a b) hδ hlam x

/-- Unconditional convex-combination representation `m_δ(x; fPoly) = ∑_i π_i(x) • μ_i(x)` of
truncated Gaussian means on the canonical subordinate partition `polyActivePartition a b`. -/
theorem proxEstimator_fPoly_eq_sum_truncatedMean_activePartition (a : Fin m → E) (b : Fin m → ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    proxEstimator (fPoly a b) δ lam x =
      ∑ i : Fin m,
        polyTruncatedWeight a b δ lam x (polyActivePartition a b) i •
          polyTruncatedMean a δ lam x (polyActivePartition a b) i :=
  proxEstimator_fPoly_eq_sum_truncatedMean (pairwise_disjoint_polyActivePartition a b)
    (iUnion_polyActivePartition a b) (measurableSet_polyActivePartition a b)
    (polyActivePartition_subset_activeRegion a b) hδ hlam x

omit [BorelSpace E] [Nonempty (Fin m)] in
/-- The truncated Gaussian mean `polyTruncatedMean a δ lam x D i` equals the conditional
expectation `∫ y, y ∂(γ_i[|D i])`. -/
theorem polyTruncatedMean_eq_cond_integral (a : Fin m → E) (δ lam : ℝ) (x : E)
    (D : Fin m → Set E) (i : Fin m) :
    polyTruncatedMean a δ lam x D i =
      ∫ y, y ∂((isotropicGaussian E (polyMixtureCenter a lam x i) (δ * lam))[|D i]) := by
  rw [polyTruncatedMean_apply, polyCellProb_apply, ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv]

end PolyhedralMixture

end Papers.arxiv_2607_08670
