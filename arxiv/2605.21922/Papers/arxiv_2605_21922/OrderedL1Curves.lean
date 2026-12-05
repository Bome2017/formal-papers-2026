module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Mahboubeh
   Nezhadmoghaddam, Jesús Guillermo Falcón Cardona, "Exact Uniform L1 Spacing for
   Solow-Polasky Diversity on Lines and Ordered Pareto Fronts", arXiv:2605.21922,
   https://arxiv.org/abs/2605.21922v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21922.LineSpacing
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ordered $\ell_1$ Curves and Biobjective Pareto Fronts

This module formalizes Section 3 of Emmerich, Nezhadmoghaddam, and Falcón Cardona
(`arXiv:2605.21922`, `ENF2026L1v1.tex`) under standard Lean axioms:

- **Ordered $\ell_1$ curves and scalar length coordinate** (`IsOrderedL1Curve`, `curveSign`,
  `scalarCoord`, `totalL1Length`, Definition 1): a continuous curve `γ : [a, b] → ℝ^m` whose
  coordinate functions `t ↦ γ t r` are each monotone or antitone on `[a, b]`, with sign factors
  `σ_r ∈ {-1, 1}`, nondecreasing continuous accumulated $\ell_1$ coordinate
  `φ(t) = ∑_r σ_r (γ_r(t) - γ_r(a))`, and total $\ell_1$ length `L = φ(b) = ‖γ(b) - γ(a)‖₁`.
- **Isometry with an interval** (`orderedL1Curve_dist_eq`, `orderedL1Curve_isometryEquiv`,
  Proposition 2): `‖γ(t) - γ(s)‖₁ = |φ(t) - φ(s)|` for all `s, t ∈ [a, b]`, inducing an explicit
  `IsometryEquiv` between `γ '' [a, b]` and `[0, L]`.
- **Uniform $\ell_1$ spacing on ordered curves** (`l1_curve_uniform_spacing`, Theorem 2): for
  `L > 0`, `k ≥ 2`, and `β > 0`, the unique `k`-point subset of `γ '' [a, b]` maximizing
  `solowPolaskyDiversity β` is obtained at scalar coordinates `φ(t_i) = (i - 1) L / (k - 1)`
  (`i = 1, ..., k`), giving consecutive $\ell_1$ spacing `L / (k - 1)` and diversity
  `1 + (k - 1) tanh(β L / (2(k - 1)))`.
- **Biobjective Pareto fronts** (`biobjectiveCurve`, `biobjective_pareto_front_isometry`,
  `biobjective_pareto_front_uniform_spacing`, Corollary 1): specialization to continuous
  biobjective fronts `γ(t) = (f₁(t), f₂(t))` with `f₁` nondecreasing and `f₂` nonincreasing.
-/

namespace Papers.arxiv_2605_21922

open PaperLib

public section

/-! ### Definition 1: Ordered $\ell_1$ Curves and Scalar Coordinate -/

/-- The `m`-dimensional real space equipped with the $\ell_1$ (Manhattan) metric. -/
abbrev L1Space (m : ℕ) : Type :=
  PiLp 1 (fun _ : Fin m ↦ ℝ)

/-- **Definition 1 (`IsOrderedL1Curve`)**: A curve `γ : ℝ → L1Space m` is ordered in the
$\ell_1$ sense on `[a, b]` if it is continuous on `[a, b]` and each coordinate function
`t ↦ γ t r` is either monotone or antitone on `[a, b]`. -/
def IsOrderedL1Curve {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) : Prop :=
  ContinuousOn γ (Set.Icc a b) ∧
    ∀ r : Fin m, MonotoneOn (fun t ↦ γ t r) (Set.Icc a b) ∨
      AntitoneOn (fun t ↦ γ t r) (Set.Icc a b)

/-- Definitional unfolding of `IsOrderedL1Curve`. -/
theorem isOrderedL1Curve_def {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) :
    IsOrderedL1Curve a b γ ↔
      ContinuousOn γ (Set.Icc a b) ∧
        ∀ r : Fin m, MonotoneOn (fun t ↦ γ t r) (Set.Icc a b) ∨
          AntitoneOn (fun t ↦ γ t r) (Set.Icc a b) :=
  Iff.rfl

/-- Simplification rewriting `IsOrderedL1Curve` to its defining conjunction. -/
@[simp]
theorem isOrderedL1Curve_iff {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) :
    IsOrderedL1Curve a b γ ↔
      ContinuousOn γ (Set.Icc a b) ∧
        ∀ r : Fin m, MonotoneOn (fun t ↦ γ t r) (Set.Icc a b) ∨
          AntitoneOn (fun t ↦ γ t r) (Set.Icc a b) :=
  Iff.rfl

/-- Sign factor `σ_r ∈ {-1, 1}` chosen so that `t ↦ σ_r * γ_r(t)` is nondecreasing on `[a, b]`. -/
@[expose]
noncomputable def curveSign {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) (r : Fin m) : ℝ :=
  @ite _ (MonotoneOn (fun t ↦ γ t r) (Set.Icc a b)) (Classical.propDecidable _) 1 (-1)

/-- Definitional unfolding of `curveSign`. -/
theorem curveSign_def {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) (r : Fin m) :
    curveSign a b γ r =
      @ite _ (MonotoneOn (fun t ↦ γ t r) (Set.Icc a b)) (Classical.propDecidable _) 1 (-1) :=
  rfl

/-- Each sign factor satisfies `σ_r ^ 2 = 1`. -/
@[simp]
theorem curveSign_sq {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) (r : Fin m) :
    curveSign a b γ r ^ 2 = 1 := by
  rw [curveSign_def]
  split_ifs <;> norm_num

/-- Each sign factor belongs to `{-1, 1}`. -/
theorem curveSign_mem_pair {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) (r : Fin m) :
    curveSign a b γ r ∈ ({-1, 1} : Set ℝ) := by
  rw [curveSign_def]
  split_ifs <;> simp

/-- For an ordered $\ell_1$ curve `γ` on `[a, b]`, `t ↦ curveSign a b γ r * γ t r` is
nondecreasing on `[a, b]` for every coordinate `r`. -/
theorem IsOrderedL1Curve.monotoneOn_sign_mul {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m}
    (hγ : IsOrderedL1Curve a b γ) (r : Fin m) :
    MonotoneOn (fun t ↦ curveSign a b γ r * γ t r) (Set.Icc a b) := by
  rw [curveSign_def]
  split_ifs with hmon
  · simpa only [one_mul] using hmon
  · have hant : AntitoneOn (fun t ↦ γ t r) (Set.Icc a b) :=
      (((isOrderedL1Curve_def a b γ).mp hγ).2 r).resolve_left hmon
    intro s hs t ht hst
    have hle := hant hs ht hst
    linarith

/-- Accumulated $\ell_1$ scalar coordinate
`φ(t) = ∑_{r=1}^m σ_r (γ_r(t) - γ_r(a))` along `γ` from `a`. -/
@[expose]
noncomputable def scalarCoord {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) (t : ℝ) : ℝ :=
  ∑ r : Fin m, curveSign a b γ r * (γ t r - γ a r)

/-- Definitional unfolding of `scalarCoord`. -/
theorem scalarCoord_def {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) (t : ℝ) :
    scalarCoord a b γ t = ∑ r : Fin m, curveSign a b γ r * (γ t r - γ a r) :=
  rfl

/-- Evaluation of `scalarCoord`. -/
@[simp]
theorem scalarCoord_apply {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) (t : ℝ) :
    scalarCoord a b γ t = ∑ r : Fin m, curveSign a b γ r * (γ t r - γ a r) :=
  rfl

/-- Total $\ell_1$ length `L = φ(b)` of `γ` over `[a, b]`. -/
@[expose]
noncomputable def totalL1Length {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) : ℝ :=
  scalarCoord a b γ b

/-- Definitional unfolding of `totalL1Length`. -/
theorem totalL1Length_def {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) :
    totalL1Length a b γ = scalarCoord a b γ b :=
  rfl

/-- Evaluation of `totalL1Length`. -/
@[simp]
theorem totalL1Length_apply {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) :
    totalL1Length a b γ = scalarCoord a b γ b :=
  rfl

/-- At the left endpoint `a`, the scalar coordinate vanishes: `φ(a) = 0`. -/
theorem scalarCoord_left {m : ℕ} (a b : ℝ) (γ : ℝ → L1Space m) :
    scalarCoord a b γ a = 0 := by
  simp [scalarCoord_apply]

/-- For an ordered $\ell_1$ curve `γ` on `[a, b]`, the scalar coordinate `φ` is nondecreasing on
`[a, b]`. -/
theorem IsOrderedL1Curve.monotoneOn_scalarCoord {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m}
    (hγ : IsOrderedL1Curve a b γ) :
    MonotoneOn (scalarCoord a b γ) (Set.Icc a b) := by
  intro s hs t ht hst
  simp only [scalarCoord_def]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hle := hγ.monotoneOn_sign_mul r hs ht hst
  linarith

/-- For an ordered $\ell_1$ curve `γ` on `[a, b]`, the scalar coordinate `φ` is continuous on
`[a, b]`. -/
theorem IsOrderedL1Curve.continuousOn_scalarCoord {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m}
    (hγ : IsOrderedL1Curve a b γ) :
    ContinuousOn (scalarCoord a b γ) (Set.Icc a b) := by
  have hfun : scalarCoord a b γ = fun t ↦ ∑ r : Fin m, curveSign a b γ r * (γ t r - γ a r) :=
    funext (scalarCoord_def a b γ)
  rw [hfun]
  have hcoord : ∀ r : Fin m, Continuous (fun x : L1Space m ↦ x r) := fun r ↦
    (continuous_apply r).comp (PiLp.lipschitzWith_ofLp 1 (fun _ : Fin m ↦ ℝ)).continuous
  have hγr : ∀ r : Fin m, ContinuousOn (fun t ↦ γ t r) (Set.Icc a b) := fun r ↦
    (hcoord r).comp_continuousOn ((isOrderedL1Curve_def a b γ).mp hγ).1
  fun_prop

/-! ### Proposition 2: Ordered $\ell_1$ Curves Are Isometric to Intervals -/

/-- **Proposition 2 (Distance identity, `prop:l1-isometry`)**: For an ordered $\ell_1$ curve `γ`
on `[a, b]` and any `s, t ∈ [a, b]`, `dist (γ t) (γ s) = |φ(t) - φ(s)|`. -/
theorem orderedL1Curve_dist_eq {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m}
    (hγ : IsOrderedL1Curve a b γ) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    dist (γ t) (γ s) = |scalarCoord a b γ t - scalarCoord a b γ s| := by
  have hsub : ∀ u v : ℝ,
      scalarCoord a b γ u - scalarCoord a b γ v =
        ∑ r : Fin m, curveSign a b γ r * (γ u r - γ v r) := by
    intro u v
    simp only [scalarCoord_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hle_case : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      dist (γ v) (γ u) = |scalarCoord a b γ v - scalarCoord a b γ u| := by
    intro u v hu hv huv
    have hnonneg : ∀ r : Fin m, 0 ≤ curveSign a b γ r * (γ v r - γ u r) := by
      intro r
      have hle := hγ.monotoneOn_sign_mul r hu hv huv
      linarith
    have habs_eq : ∀ r : Fin m,
        |γ v r - γ u r| = curveSign a b γ r * (γ v r - γ u r) := by
      intro r
      have habs_prod : |curveSign a b γ r * (γ v r - γ u r)| = |γ v r - γ u r| := by
        rcases Set.mem_insert_iff.mp (curveSign_mem_pair a b γ r) with hm1 | h1
        · rw [hm1]
          simp [abs_sub_comm]
        · rw [Set.mem_singleton_iff.mp h1]
          simp
      rw [← habs_prod, abs_of_nonneg (hnonneg r)]
    have hsum_nonneg : 0 ≤ scalarCoord a b γ v - scalarCoord a b γ u := by
      rw [hsub]
      exact Finset.sum_nonneg fun r _ ↦ hnonneg r
    rw [PiLp.dist_eq_of_L1, abs_of_nonneg hsum_nonneg, hsub]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.dist_eq, habs_eq r]
  rcases le_total s t with hst | hts
  · exact hle_case hs ht hst
  · rw [dist_comm, abs_sub_comm]
    exact hle_case ht hs hts

/-- For `a ≤ b` and an ordered $\ell_1$ curve `γ` on `[a, b]`, the total $\ell_1$ length
`totalL1Length a b γ` equals the $\ell_1$ endpoint distance `dist (γ a) (γ b)`. -/
theorem IsOrderedL1Curve.totalL1Length_eq_dist {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m}
    (hγ : IsOrderedL1Curve a b γ) (hab : a ≤ b) :
    totalL1Length a b γ = dist (γ a) (γ b) := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
  have hnonneg : 0 ≤ scalarCoord a b γ b := by
    simpa only [scalarCoord_left] using hγ.monotoneOn_scalarCoord ha hb hab
  rw [totalL1Length_def, dist_comm, orderedL1Curve_dist_eq hγ ha hb, scalarCoord_left, sub_zero,
    abs_of_nonneg hnonneg]

private theorem scalarCoord_mem_Icc_totalL1Length {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m}
    (hab : a ≤ b) (hγ : IsOrderedL1Curve a b γ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    scalarCoord a b γ t ∈ Set.Icc (0 : ℝ) (totalL1Length a b γ) := by
  refine ⟨?_, ?_⟩
  · simpa only [scalarCoord_left] using
      hγ.monotoneOn_scalarCoord (Set.left_mem_Icc.mpr hab) ht ht.1
  · rw [totalL1Length_def]
    exact hγ.monotoneOn_scalarCoord ht (Set.right_mem_Icc.mpr hab) ht.2

private theorem scalarCoord_eq_of_curve_eq {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m}
    (hγ : IsOrderedL1Curve a b γ) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hst : γ s = γ t) :
    scalarCoord a b γ s = scalarCoord a b γ t := by
  have h0 : |scalarCoord a b γ s - scalarCoord a b γ t| = 0 := by
    rw [← orderedL1Curve_dist_eq hγ ht hs, hst, dist_self]
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

private noncomputable def scalarCoordPreimage {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) (u : ↥(Set.Icc (0 : ℝ) (totalL1Length a b γ))) : ℝ :=
  (intermediate_value_Icc hab hγ.continuousOn_scalarCoord
    (by simpa only [scalarCoord_left, totalL1Length_def] using u.2)).choose

private theorem scalarCoordPreimage_mem_Icc {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) (u : ↥(Set.Icc (0 : ℝ) (totalL1Length a b γ))) :
    scalarCoordPreimage hab hγ u ∈ Set.Icc a b :=
  (intermediate_value_Icc hab hγ.continuousOn_scalarCoord
    (by simpa only [scalarCoord_left, totalL1Length_def] using u.2)).choose_spec.1

private theorem scalarCoord_scalarCoordPreimage {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) (u : ↥(Set.Icc (0 : ℝ) (totalL1Length a b γ))) :
    scalarCoord a b γ (scalarCoordPreimage hab hγ u) = u.1 :=
  (intermediate_value_Icc hab hγ.continuousOn_scalarCoord
    (by simpa only [scalarCoord_left, totalL1Length_def] using u.2)).choose_spec.2

/-- **Proposition 2 (Isometric equivalence, `prop:l1-isometry`)**: For `a ≤ b` and an ordered
$\ell_1$ curve `γ` on `[a, b]`, the scalar coordinate map `γ(t) ↦ φ(t)` induces an isometric
equivalence between `γ '' [a, b]` (with the induced $\ell_1$ metric) and `[0, L]`. -/
noncomputable def orderedL1Curve_isometryEquiv {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) :
    ↥(γ '' Set.Icc a b) ≃ᵢ ↥(Set.Icc (0 : ℝ) (totalL1Length a b γ)) where
  toFun y := ⟨scalarCoord a b γ y.2.choose,
    scalarCoord_mem_Icc_totalL1Length hab hγ y.2.choose_spec.1⟩
  invFun u := ⟨γ (scalarCoordPreimage hab hγ u),
    ⟨scalarCoordPreimage hab hγ u, scalarCoordPreimage_mem_Icc hab hγ u, rfl⟩⟩
  left_inv y := by
    apply Subtype.ext
    have ht1 : y.2.choose ∈ Set.Icc a b := y.2.choose_spec.1
    have hy1 : γ y.2.choose = y.1 := y.2.choose_spec.2
    let u : ↥(Set.Icc (0 : ℝ) (totalL1Length a b γ)) :=
      ⟨scalarCoord a b γ y.2.choose, scalarCoord_mem_Icc_totalL1Length hab hγ ht1⟩
    have ht2 : scalarCoordPreimage hab hγ u ∈ Set.Icc a b :=
      scalarCoordPreimage_mem_Icc hab hγ u
    have hφ : scalarCoord a b γ (scalarCoordPreimage hab hγ u) = scalarCoord a b γ y.2.choose :=
      scalarCoord_scalarCoordPreimage hab hγ u
    have hdist : dist (γ (scalarCoordPreimage hab hγ u)) (γ y.2.choose) = 0 := by
      rw [orderedL1Curve_dist_eq hγ ht1 ht2, hφ, sub_self, abs_zero]
    exact (dist_eq_zero.mp hdist).trans hy1
  right_inv u := by
    apply Subtype.ext
    let y : ↥(γ '' Set.Icc a b) :=
      ⟨γ (scalarCoordPreimage hab hγ u),
        ⟨scalarCoordPreimage hab hγ u, scalarCoordPreimage_mem_Icc hab hγ u, rfl⟩⟩
    have hφ := scalarCoord_eq_of_curve_eq hγ y.2.choose_spec.1
      (scalarCoordPreimage_mem_Icc hab hγ u) y.2.choose_spec.2
    exact hφ.trans (scalarCoord_scalarCoordPreimage hab hγ u)
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    change dist (scalarCoord a b γ x.2.choose) (scalarCoord a b γ y.2.choose) = dist x.1 y.1
    rw [Real.dist_eq, ← orderedL1Curve_dist_eq hγ y.2.choose_spec.1 x.2.choose_spec.1,
      x.2.choose_spec.2, y.2.choose_spec.2]

/-- Evaluation of `orderedL1Curve_isometryEquiv` at any curve point `γ t` (`t ∈ [a, b]`). -/
theorem orderedL1Curve_isometryEquiv_apply {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (orderedL1Curve_isometryEquiv hab hγ ⟨γ t, t, ht, rfl⟩).1 = scalarCoord a b γ t := by
  let y : ↥(γ '' Set.Icc a b) := ⟨γ t, t, ht, rfl⟩
  exact scalarCoord_eq_of_curve_eq hγ y.2.choose_spec.1 ht y.2.choose_spec.2

/-! ### Theorem 2: Uniform $\ell_1$ Spacing on Ordered Curves -/

private theorem finiteMagAt_map_mul_of_pos {L : ℝ} (hL : 0 < L) (F : Finset ℝ) (β : ℝ) :
    Metric.finiteMagAt (F.map ⟨fun x ↦ L * x, mul_right_injective₀ hL.ne'⟩) β =
      Metric.finiteMagAt F (β * L) := by
  let emb : ℝ ↪ ℝ := ⟨fun x ↦ L * x, mul_right_injective₀ hL.ne'⟩
  let e : ↥F ≃ ↥(F.map emb) :=
    { toFun := fun x ↦ ⟨emb x.1, Finset.mem_map_of_mem emb x.2⟩
      invFun := fun y ↦ ⟨(Finset.mem_map.mp y.2).choose,
        (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext
        (emb.injective (Finset.mem_map.mp (Finset.mem_map_of_mem emb x.2)).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2 }
  rw [Metric.finiteMagAt_def, Metric.finiteMagAt_def, ← Matrix.magnitude_submatrix_equiv e]
  congr 1
  ext u v
  simp only [Matrix.submatrix_apply, MagnitudeHomology.similarityMatrix_apply]
  have hdist : dist (e u) (e v) = L * dist u v := by
    change dist (L * u.1) (L * v.1) = L * dist u.1 v.1
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL]
  rw [hdist, ← Real.exp_mul, ← Real.exp_mul]
  congr 1
  ring

private theorem exists_monotone_scalarCoord_grid {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) (hL : 0 < totalL1Length a b γ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ t : Fin k → ℝ,
      (∀ i : Fin k, t i ∈ Set.Icc a b) ∧
      Monotone t ∧
      ∀ i : Fin k, scalarCoord a b γ (t i) =
        (i : ℝ) * totalL1Length a b γ / ((k - 1 : ℕ) : ℝ) := by
  let L : ℝ := totalL1Length a b γ
  have hden_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_mem : ∀ i : Fin k,
      (i : ℝ) * L / ((k - 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) L := by
    intro i
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hL.le) hden_pos.le, ?_⟩
    have hi_le : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    calc
      (i : ℝ) * L / ((k - 1 : ℕ) : ℝ)
          ≤ ((k - 1 : ℕ) : ℝ) * L / ((k - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi_le hL.le) hden_pos.le
      _ = L := by field_simp [hden_pos.ne']
  let t : Fin k → ℝ := fun i ↦
    scalarCoordPreimage hab hγ ⟨(i : ℝ) * L / ((k - 1 : ℕ) : ℝ), hu_mem i⟩
  have ht_mem : ∀ i : Fin k, t i ∈ Set.Icc a b :=
    fun i ↦ scalarCoordPreimage_mem_Icc hab hγ _
  have ht_φ : ∀ i : Fin k, scalarCoord a b γ (t i) = (i : ℝ) * L / ((k - 1 : ℕ) : ℝ) :=
    fun i ↦ scalarCoord_scalarCoordPreimage hab hγ _
  refine ⟨t, ht_mem, fun i j hij ↦ ?_, ht_φ⟩
  by_contra hlt
  push Not at hlt
  have hmono := hγ.monotoneOn_scalarCoord (ht_mem j) (ht_mem i) hlt.le
  rw [ht_φ i, ht_φ j] at hmono
  have hij_lt : i < j := lt_of_le_of_ne hij (fun h ↦ by subst h; exact lt_irrefl _ hlt)
  have hlt_φ : (i : ℝ) * L / ((k - 1 : ℕ) : ℝ) < (j : ℝ) * L / ((k - 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij_lt) hL) hden_pos
  linarith

private noncomputable def curveToIntervalEmb {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) (S : Finset (L1Space m))
    (hS : (S : Set (L1Space m)) ⊆ γ '' Set.Icc a b) : ↥S ↪ ℝ :=
  ⟨fun x ↦ (orderedL1Curve_isometryEquiv hab hγ ⟨x.1, hS x.2⟩).1,
    fun x y hxy ↦ by
      have hsub := (orderedL1Curve_isometryEquiv hab hγ).injective (Subtype.ext hxy)
      exact Subtype.ext (congrArg (Subtype.val : ↥(γ '' Set.Icc a b) → L1Space m) hsub)⟩

private noncomputable def curveToIntervalFinset {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) (S : Finset (L1Space m))
    (hS : (S : Set (L1Space m)) ⊆ γ '' Set.Icc a b) : Finset ℝ :=
  S.attach.map (curveToIntervalEmb hab hγ S hS)

private theorem curveToIntervalFinset_card {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) (S : Finset (L1Space m))
    (hS : (S : Set (L1Space m)) ⊆ γ '' Set.Icc a b) :
    (curveToIntervalFinset hab hγ S hS).card = S.card := by
  simp [curveToIntervalFinset]

private theorem curveToIntervalFinset_subset {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) (S : Finset (L1Space m))
    (hS : (S : Set (L1Space m)) ⊆ γ '' Set.Icc a b) :
    (curveToIntervalFinset hab hγ S hS : Set ℝ) ⊆ Set.Icc 0 (totalL1Length a b γ) := by
  intro u hu
  rw [Finset.mem_coe, curveToIntervalFinset, Finset.mem_map] at hu
  rcases hu with ⟨x, _, rfl⟩
  exact (orderedL1Curve_isometryEquiv hab hγ ⟨x.1, hS x.2⟩).2

private theorem solowPolaskyDiversity_curveToIntervalFinset {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m}
    (hab : a ≤ b) (hγ : IsOrderedL1Curve a b γ) (β : ℝ) (S : Finset (L1Space m))
    (hS : (S : Set (L1Space m)) ⊆ γ '' Set.Icc a b) :
    solowPolaskyDiversity β S =
      solowPolaskyDiversity β (curveToIntervalFinset hab hγ S hS) := by
  have hiso : Isometry (curveToIntervalEmb hab hγ S hS) := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    change dist (orderedL1Curve_isometryEquiv hab hγ ⟨x.1, hS x.2⟩).1
      (orderedL1Curve_isometryEquiv hab hγ ⟨y.1, hS y.2⟩).1 = dist x y
    exact (orderedL1Curve_isometryEquiv hab hγ).dist_eq ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩
  rw [solowPolaskyDiversity_def, solowPolaskyDiversity_def]
  conv_lhs => rw [← Finset.attach_map_val (s := S)]
  change Metric.finiteMagAt (S.attach.map ⟨Subtype.val, Subtype.val_injective⟩) β = _
  rw [isometry_subtype_coe.finiteMagAt_map Subtype.val_injective S.attach β,
    ← hiso.finiteMagAt_map (curveToIntervalEmb hab hγ S hS).injective S.attach β]
  rfl

private theorem curveToIntervalFinset_injective {m : ℕ} {a b : ℝ} {γ : ℝ → L1Space m} (hab : a ≤ b)
    (hγ : IsOrderedL1Curve a b γ) {S₁ S₂ : Finset (L1Space m)}
    (hS₁ : (S₁ : Set (L1Space m)) ⊆ γ '' Set.Icc a b)
    (hS₂ : (S₂ : Set (L1Space m)) ⊆ γ '' Set.Icc a b)
    (heq : curveToIntervalFinset hab hγ S₁ hS₁ = curveToIntervalFinset hab hγ S₂ hS₂) :
    S₁ = S₂ := by
  ext x
  simp only [Finset.ext_iff, curveToIntervalFinset, Finset.mem_map, Finset.mem_attach,
    true_and, curveToIntervalEmb, Subtype.exists] at heq
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ :=
      (heq (orderedL1Curve_isometryEquiv hab hγ ⟨x, hS₁ hx⟩).1).mp ⟨x, hx, rfl⟩
    have hsub := (orderedL1Curve_isometryEquiv hab hγ).injective (Subtype.ext hyx)
    have hxy : y = x := congrArg (Subtype.val : ↥(γ '' Set.Icc a b) → L1Space m) hsub
    rwa [← hxy]
  · intro hx
    obtain ⟨y, hy, hyx⟩ :=
      (heq (orderedL1Curve_isometryEquiv hab hγ ⟨x, hS₂ hx⟩).1).mpr ⟨x, hx, rfl⟩
    have hsub := (orderedL1Curve_isometryEquiv hab hγ).injective (Subtype.ext hyx)
    have hxy : y = x := congrArg (Subtype.val : ↥(γ '' Set.Icc a b) → L1Space m) hsub
    rwa [← hxy]

/-- **Theorem 2 (`thm:l1-curve-uniform`)**: Let `γ : [a, b] → L1Space m` (`a ≤ b`) be an ordered
$\ell_1$ curve of total $\ell_1$ length `L > 0`. For `k ≥ 2` and `β > 0`, choosing
`t_1 ≤ ... ≤ t_k` in `[a, b]` with `φ(t_i) = (i - 1) L / (k - 1)` yields a `k`-point subset
`S_star = {γ(t_1), ..., γ(t_k)} ⊆ γ '' [a, b]` whose consecutive points are uniformly spaced in
$\ell_1$ distance by `L / (k - 1)`, which uniquely maximizes `solowPolaskyDiversity β` over all
`k`-point subsets of `γ '' [a, b]` with maximum value
`1 + (k - 1) tanh(β L / (2(k - 1)))`. -/
theorem l1_curve_uniform_spacing {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → L1Space m} (hγ : IsOrderedL1Curve a b γ)
    (hL : 0 < totalL1Length a b γ) {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β) :
    let L : ℝ := totalL1Length a b γ
    ∃ t : Fin k → ℝ,
      (∀ i : Fin k, t i ∈ Set.Icc a b) ∧
      Monotone t ∧
      (∀ i : Fin k, scalarCoord a b γ (t i) = (i : ℝ) * L / ((k - 1 : ℕ) : ℝ)) ∧
      (∀ i : Fin (k - 1),
        dist (γ (t ⟨i.1 + 1, by omega⟩)) (γ (t ⟨i.1, by omega⟩)) =
          L / ((k - 1 : ℕ) : ℝ)) ∧
      let S_star : Finset (L1Space m) := Finset.image (fun i ↦ γ (t i)) Finset.univ
      (S_star : Set (L1Space m)) ⊆ γ '' Set.Icc a b ∧
      S_star.card = k ∧
      solowPolaskyDiversity β S_star =
        1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β * L / (2 * ((k - 1 : ℕ) : ℝ))) ∧
      ∀ S : Finset (L1Space m),
        (S : Set (L1Space m)) ⊆ γ '' Set.Icc a b → S.card = k →
          solowPolaskyDiversity β S ≤
            1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β * L / (2 * ((k - 1 : ℕ) : ℝ))) ∧
          (solowPolaskyDiversity β S =
            1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β * L / (2 * ((k - 1 : ℕ) : ℝ))) ↔
              S = S_star) := by
  intro L
  obtain ⟨t, ht_mem, ht_mono, ht_φ⟩ := exists_monotone_scalarCoord_grid hab hγ hL hk
  have hden_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap : ∀ i : Fin (k - 1),
      dist (γ (t ⟨i.1 + 1, by omega⟩)) (γ (t ⟨i.1, by omega⟩)) = L / ((k - 1 : ℕ) : ℝ) := by
    intro i
    rw [orderedL1Curve_dist_eq hγ (ht_mem _) (ht_mem _), ht_φ, ht_φ]
    have hdiff : ((⟨i.1 + 1, by omega⟩ : Fin k) : ℝ) * L / ((k - 1 : ℕ) : ℝ) -
        ((⟨i.1, by omega⟩ : Fin k) : ℝ) * L / ((k - 1 : ℕ) : ℝ) =
        L / ((k - 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hdiff, abs_of_pos (div_pos hL hden_pos)]
  let S_star : Finset (L1Space m) := Finset.image (fun i ↦ γ (t i)) Finset.univ
  have hS_star_sub : (S_star : Set (L1Space m)) ⊆ γ '' Set.Icc a b := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨i, _, rfl⟩
    exact ⟨t i, ht_mem i, rfl⟩
  let scaleEmb : ℝ ↪ ℝ := ⟨fun x ↦ L * x, mul_right_injective₀ hL.ne'⟩
  let invEmb : ℝ ↪ ℝ := ⟨fun y ↦ L⁻¹ * y, mul_right_injective₀ (inv_ne_zero hL.ne')⟩
  have hT_star : curveToIntervalFinset hab hγ S_star hS_star_sub =
      (uniformLineGrid k).map scaleEmb := by
    ext u
    simp only [curveToIntervalFinset, curveToIntervalEmb, Finset.mem_map, Finset.mem_attach,
      true_and, uniformLineGrid_def, Subtype.exists]
    constructor
    · rintro ⟨y, hyS, rfl⟩
      rcases Finset.mem_image.mp hyS with ⟨i, _, rfl⟩
      refine ⟨uniformLineGridPoint k i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      change scaleEmb (uniformLineGridPoint k i) =
        (orderedL1Curve_isometryEquiv hab hγ ⟨γ (t i), t i, ht_mem i, rfl⟩).1
      rw [orderedL1Curve_isometryEquiv_apply hab hγ (ht_mem i), ht_φ i]
      simp only [scaleEmb, uniformLineGridPoint_apply, Function.Embedding.coeFn_mk]
      ring
    · rintro ⟨x, hxG, rfl⟩
      rcases Finset.mem_image.mp hxG with ⟨i, _, rfl⟩
      have hyS : γ (t i) ∈ S_star := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      refine ⟨γ (t i), hyS, ?_⟩
      change (orderedL1Curve_isometryEquiv hab hγ ⟨γ (t i), t i, ht_mem i, rfl⟩).1 =
        scaleEmb (uniformLineGridPoint k i)
      rw [orderedL1Curve_isometryEquiv_apply hab hγ (ht_mem i), ht_φ i]
      simp only [scaleEmb, uniformLineGridPoint_apply, Function.Embedding.coeFn_mk]
      ring
  have hS_star_card : S_star.card = k := by
    rw [← curveToIntervalFinset_card hab hγ S_star hS_star_sub, hT_star, Finset.card_map,
      uniformLineGrid_card hk]
  have hS_star_div : solowPolaskyDiversity β S_star =
      1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β * L / (2 * ((k - 1 : ℕ) : ℝ))) := by
    rw [solowPolaskyDiversity_curveToIntervalFinset hab hγ β S_star hS_star_sub, hT_star,
      solowPolaskyDiversity_def, finiteMagAt_map_mul_of_pos hL (uniformLineGrid k) β,
      ← solowPolaskyDiversity_def, solowPolaskyDiversity_uniformLineGrid hk (β * L)]
  refine ⟨t, ht_mem, ht_mono, ht_φ, hgap, hS_star_sub, hS_star_card, hS_star_div, ?_⟩
  intro S hS_sub hS_card
  let T : Finset ℝ := curveToIntervalFinset hab hγ S hS_sub
  let F : Finset ℝ := T.map invEmb
  have hF_sub : (F : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy_mem := curveToIntervalFinset_subset hab hγ S hS_sub hy
    simp only [invEmb, Function.Embedding.coeFn_mk, Set.mem_Icc]
    refine ⟨mul_nonneg (inv_nonneg.mpr hL.le) hy_mem.1, ?_⟩
    calc
      L⁻¹ * y ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left hy_mem.2 (inv_nonneg.mpr hL.le)
      _ = 1 := inv_mul_cancel₀ hL.ne'
  have hF_card : F.card = k := by
    rw [Finset.card_map, curveToIntervalFinset_card hab hγ S hS_sub, hS_card]
  have hF_scale : F.map scaleEmb = T := by
    ext y
    simp only [F, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simp only [scaleEmb, invEmb, Function.Embedding.coeFn_mk]
      rw [mul_inv_cancel_left₀ hL.ne']
      exact hz
    · intro hy
      refine ⟨L⁻¹ * y, ⟨y, hy, rfl⟩, ?_⟩
      simp only [scaleEmb, Function.Embedding.coeFn_mk]
      exact mul_inv_cancel_left₀ hL.ne' y
  have hS_div : solowPolaskyDiversity β S = solowPolaskyDiversity (β * L) F := by
    rw [solowPolaskyDiversity_curveToIntervalFinset hab hγ β S hS_sub]
    change solowPolaskyDiversity β T = _
    rw [← hF_scale, solowPolaskyDiversity_def, finiteMagAt_map_mul_of_pos hL F β,
      ← solowPolaskyDiversity_def]
  have hunit := (unit_line_uniform_spacing hk (mul_pos hβ hL)).2.2.2 F hF_sub hF_card
  rw [solowPolaskyDiversity_uniformLineGrid hk (β * L)] at hunit
  refine ⟨?_, ?_⟩
  · rw [hS_div]
    exact hunit.1
  · rw [hS_div, hunit.2]
    constructor
    · intro hF_eq
      apply curveToIntervalFinset_injective hab hγ hS_sub hS_star_sub
      change T = curveToIntervalFinset hab hγ S_star hS_star_sub
      rw [← hF_scale, hF_eq, hT_star]
    · rintro rfl
      have hT_eq : T = (uniformLineGrid k).map scaleEmb := hT_star
      rw [← hF_scale] at hT_eq
      exact Finset.map_injective scaleEmb hT_eq

/-! ### Corollary 1: Biobjective Pareto Fronts -/

/-- The curve `t ↦ (f₁(t), f₂(t))` in `L1Space 2` parameterizing a biobjective Pareto front. -/
@[expose]
noncomputable def biobjectiveCurve (f₁ f₂ : ℝ → ℝ) (t : ℝ) : L1Space 2 :=
  WithLp.toLp 1 ![f₁ t, f₂ t]

/-- Definitional unfolding of `biobjectiveCurve`. -/
theorem biobjectiveCurve_def (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    biobjectiveCurve f₁ f₂ t = WithLp.toLp 1 ![f₁ t, f₂ t] :=
  rfl

/-- Evaluation of `biobjectiveCurve`. -/
@[simp]
theorem biobjectiveCurve_apply (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    biobjectiveCurve f₁ f₂ t = WithLp.toLp 1 ![f₁ t, f₂ t] :=
  rfl

/-- First coordinate evaluation of `biobjectiveCurve`. -/
@[simp]
theorem biobjectiveCurve_apply_zero (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    biobjectiveCurve f₁ f₂ t 0 = f₁ t :=
  rfl

/-- Second coordinate evaluation of `biobjectiveCurve`. -/
@[simp]
theorem biobjectiveCurve_apply_one (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    biobjectiveCurve f₁ f₂ t 1 = f₂ t :=
  rfl

/-- **Corollary 1 (`cor:biobjective-pareto-fronts`, ordered-curve property)**: If `f₁` and `f₂`
are continuous on `[a, b]` with `f₁` nondecreasing and `f₂` nonincreasing on `[a, b]`, then
`t ↦ (f₁(t), f₂(t))` is an ordered $\ell_1$ curve on `[a, b]`. -/
theorem biobjectiveCurve_isOrderedL1Curve {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁_cont : ContinuousOn f₁ (Set.Icc a b)) (hf₂_cont : ContinuousOn f₂ (Set.Icc a b))
    (hf₁_mono : MonotoneOn f₁ (Set.Icc a b)) (hf₂_anti : AntitoneOn f₂ (Set.Icc a b)) :
    IsOrderedL1Curve a b (biobjectiveCurve f₁ f₂) := by
  refine ⟨?_, ?_⟩
  · have hpi : ContinuousOn (fun t : ℝ ↦ (![f₁ t, f₂ t] : Fin 2 → ℝ)) (Set.Icc a b) := by
      refine continuousOn_pi.mpr fun r ↦ ?_
      fin_cases r
      · exact hf₁_cont
      · exact hf₂_cont
    exact (PiLp.lipschitzWith_toLp 1 (fun _ : Fin 2 ↦ ℝ)).continuous.comp_continuousOn hpi
  · intro r
    fin_cases r
    · exact Or.inl hf₁_mono
    · exact Or.inr hf₂_anti

/-- **Corollary 1 (`cor:biobjective-pareto-fronts`, scalar coordinate formula)**: For `a ≤ b`,
`f₁` nondecreasing on `[a, b]`, `f₂` nonincreasing on `[a, b]`, and `t ∈ [a, b]`, the scalar
coordinate of `biobjectiveCurve f₁ f₂` is `φ(t) = (f₁(t) - f₁(a)) + (f₂(a) - f₂(t))`. -/
theorem biobjectiveCurve_scalarCoord_eq {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ}
    (hf₁_mono : MonotoneOn f₁ (Set.Icc a b)) (hf₂_anti : AntitoneOn f₂ (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    scalarCoord a b (biobjectiveCurve f₁ f₂) t = (f₁ t - f₁ a) + (f₂ a - f₂ t) := by
  rw [scalarCoord_def, Fin.sum_univ_two]
  have h0 : curveSign a b (biobjectiveCurve f₁ f₂) 0 *
      (biobjectiveCurve f₁ f₂ t 0 - biobjectiveCurve f₁ f₂ a 0) = f₁ t - f₁ a := by
    rw [curveSign_def]
    split_ifs with hmon
    · simp
    · exact False.elim (hmon hf₁_mono)
  have h1 : curveSign a b (biobjectiveCurve f₁ f₂) 1 *
      (biobjectiveCurve f₁ f₂ t 1 - biobjectiveCurve f₁ f₂ a 1) = f₂ a - f₂ t := by
    rw [curveSign_def]
    split_ifs with hmon
    · have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
      have hle1 : f₂ t ≤ f₂ a := hf₂_anti ha ht ht.1
      have hle2 : f₂ a ≤ f₂ t := hmon ha ht ht.1
      simp only [biobjectiveCurve_apply_one]
      linarith
    · simp only [biobjectiveCurve_apply_one]
      ring
  rw [h0, h1]

/-- Total $\ell_1$ length of a biobjective Pareto front on `[a, b]` (`a ≤ b`). -/
theorem biobjectiveCurve_totalL1Length_eq {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ}
    (hf₁_mono : MonotoneOn f₁ (Set.Icc a b)) (hf₂_anti : AntitoneOn f₂ (Set.Icc a b)) :
    totalL1Length a b (biobjectiveCurve f₁ f₂) = (f₁ b - f₁ a) + (f₂ a - f₂ b) := by
  rw [totalL1Length_def]
  exact biobjectiveCurve_scalarCoord_eq hab hf₁_mono hf₂_anti (Set.right_mem_Icc.mpr hab)

/-- **Corollary 1 (`cor:biobjective-pareto-fronts`, isometry with interval)**: A continuous
biobjective Pareto front `γ(t) = (f₁(t), f₂(t))` (`a ≤ b`, `f₁` nondecreasing, `f₂`
nonincreasing) is isometric under the $\ell_1$ norm to `[0, (f₁(b) - f₁(a)) + (f₂(a) - f₂(b))]`. -/
noncomputable def biobjective_pareto_front_isometry {a b : ℝ} (hab : a ≤ b)
    {f₁ f₂ : ℝ → ℝ} (hf₁_cont : ContinuousOn f₁ (Set.Icc a b))
    (hf₂_cont : ContinuousOn f₂ (Set.Icc a b))
    (hf₁_mono : MonotoneOn f₁ (Set.Icc a b))
    (hf₂_anti : AntitoneOn f₂ (Set.Icc a b)) :
    ↥((biobjectiveCurve f₁ f₂) '' Set.Icc a b) ≃ᵢ
      ↥(Set.Icc (0 : ℝ) ((f₁ b - f₁ a) + (f₂ a - f₂ b))) :=
  (orderedL1Curve_isometryEquiv hab
    (biobjectiveCurve_isOrderedL1Curve hf₁_cont hf₂_cont hf₁_mono hf₂_anti)).trans
    { toEquiv := Equiv.subtypeEquiv (Equiv.refl ℝ) fun x ↦ by
        rw [biobjectiveCurve_totalL1Length_eq hab hf₁_mono hf₂_anti]
        rfl
      isometry_toFun := fun _ _ ↦ rfl }

/-- **Corollary 1 (`cor:biobjective-pareto-fronts`, uniform spacing)**: For a continuous
biobjective Pareto front `γ(t) = (f₁(t), f₂(t))` (`a ≤ b`, `f₁` nondecreasing, `f₂`
nonincreasing) of positive total $\ell_1$ variation `L = (f₁(b) - f₁(a)) + (f₂(a) - f₂(b)) > 0`,
`k ≥ 2`, and `β > 0`, the unique maximizing `k`-point subset of `γ '' [a, b]` for
`solowPolaskyDiversity β` consists of points uniformly spaced in $\ell_1$ distance with step
`L / (k - 1)` and diversity `1 + (k - 1) tanh(β L / (2(k - 1)))`. -/
theorem biobjective_pareto_front_uniform_spacing {a b : ℝ} (hab : a ≤ b)
    {f₁ f₂ : ℝ → ℝ} (hf₁_cont : ContinuousOn f₁ (Set.Icc a b))
    (hf₂_cont : ContinuousOn f₂ (Set.Icc a b))
    (hf₁_mono : MonotoneOn f₁ (Set.Icc a b))
    (hf₂_anti : AntitoneOn f₂ (Set.Icc a b))
    (hL : 0 < (f₁ b - f₁ a) + (f₂ a - f₂ b))
    {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β) :
    let L : ℝ := (f₁ b - f₁ a) + (f₂ a - f₂ b)
    let γ : ℝ → L1Space 2 := biobjectiveCurve f₁ f₂
    ∃ t : Fin k → ℝ,
      (∀ i : Fin k, t i ∈ Set.Icc a b) ∧
      Monotone t ∧
      (∀ i : Fin k, (f₁ (t i) - f₁ a) + (f₂ a - f₂ (t i)) =
        (i : ℝ) * L / ((k - 1 : ℕ) : ℝ)) ∧
      (∀ i : Fin (k - 1),
        dist (γ (t ⟨i.1 + 1, by omega⟩)) (γ (t ⟨i.1, by omega⟩)) =
          L / ((k - 1 : ℕ) : ℝ)) ∧
      let S_star : Finset (L1Space 2) := Finset.image (fun i ↦ γ (t i)) Finset.univ
      (S_star : Set (L1Space 2)) ⊆ γ '' Set.Icc a b ∧
      S_star.card = k ∧
      solowPolaskyDiversity β S_star =
        1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β * L / (2 * ((k - 1 : ℕ) : ℝ))) ∧
      ∀ S : Finset (L1Space 2),
        (S : Set (L1Space 2)) ⊆ γ '' Set.Icc a b → S.card = k →
          solowPolaskyDiversity β S ≤
            1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β * L / (2 * ((k - 1 : ℕ) : ℝ))) ∧
          (solowPolaskyDiversity β S =
            1 + ((k - 1 : ℕ) : ℝ) * Real.tanh (β * L / (2 * ((k - 1 : ℕ) : ℝ))) ↔
              S = S_star) := by
  intro L γ
  have hγ := biobjectiveCurve_isOrderedL1Curve hf₁_cont hf₂_cont hf₁_mono hf₂_anti
  have hlen : totalL1Length a b γ = L :=
    biobjectiveCurve_totalL1Length_eq hab hf₁_mono hf₂_anti
  have hL' : 0 < totalL1Length a b γ := hlen ▸ hL
  obtain ⟨t, ht_mem, ht_mono, ht_φ, hgap, hS_star_sub, hS_star_card, hS_star_div, hopt⟩ :=
    l1_curve_uniform_spacing hab hγ hL' hk hβ
  rw [hlen] at ht_φ hgap hS_star_div hopt
  refine ⟨t, ht_mem, ht_mono, fun i ↦ ?_, hgap, hS_star_sub, hS_star_card, hS_star_div, hopt⟩
  rw [← biobjectiveCurve_scalarCoord_eq hab hf₁_mono hf₂_anti (ht_mem i)]
  exact ht_φ i

end

end Papers.arxiv_2605_21922
