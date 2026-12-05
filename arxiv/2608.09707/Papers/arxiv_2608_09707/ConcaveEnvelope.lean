module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Liu, Jan Kronqvist, Fabricio Oliveira,
   "Input convex neural networks as surrogates in mathematical optimisation", arXiv:2608.09707,
   https://arxiv.org/abs/2608.09707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2608_09707.Defs

import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Box Concave Envelopes, Strongest Relaxation, and Multi-Surrogate Stacking (`arxiv-2608.09707`)

Box extreme-point and vertex characterizations, multilinear convex interpolation, the lifted
concave-envelope LP, the augmented epigraph-envelope strongest continuous relaxation theorem, and
per-surrogate stacking for embedded input convex neural network surrogates in
Yu Liu, Jan Kronqvist, and Fabricio Oliveira,
*"Input convex neural networks as surrogates in mathematical optimisation"*.

## Main declarations

- **Box vertices and extreme points**: `Optimization.range_boxVertex_eq_extremePoints`,
  `Optimization.boxVertex_injective_of_lt`, `Optimization.ncard_extremePoints_boxSet_of_lt`,
  `Optimization.convexHull_range_boxVertex_eq_boxSet`.
- **Multilinear convex weights and LP attainment**: `Optimization.coordWeight_mem_Icc`,
  `Optimization.boxAlpha_nonneg`, `Optimization.sum_boxAlpha_eq_one`,
  `Optimization.sum_boxAlpha_smul_boxVertex_eq`, `Optimization.boxAlpha_mem_concaveEnvAlpha`,
  `Optimization.nonempty_concaveEnvAlpha`, `Optimization.isCompact_concaveEnvAlpha`,
  `Optimization.bddAbove_concaveEnvVal_image`, `Optimization.exists_isGreatest_concaveEnvVal`.
- **Concave envelope LP characterization**: `Optimization.le_concaveEnvLp_of_convexOn`,
  `Optimization.concaveOn_concaveEnvLp`, `Optimization.isConcaveMajorantOn_concaveEnvLp`,
  `Optimization.isConcaveEnvelopeOn_concaveEnvLp`,
  `Optimization.isConcaveEnvelopeOn_concaveEnvLp_ficnn`,
  `Optimization.isConvexEnvelopeOn_neg_concaveEnvLp`, `Optimization.concaveEnvLp_boxVertex`.
- **Augmented epigraph-envelope relaxation and convex hull optimality**:
  `Optimization.exists_concaveEnvAlpha_le_iff_le_concaveEnvLp`,
  `Optimization.Ficnn.exists_isEpigraphHidden_le_iff`,
  `Optimization.projectedEnvelopeSet_eq_sandwichGraphRegion`,
  `Optimization.convex_sandwichGraphRegion`,
  `Optimization.sandwichGraphRegion_eq_convexHull_graphOnBox`,
  `Optimization.projectedEnvelopeSet_eq_convexHull_graphOnBox`,
  `Optimization.projectedEnvelopeSet_subset_of_graphOnBox_subset`,
  `Optimization.projectedEnvelopeSet_mono`.
- **Multi-surrogate stacking and vertex enumeration**:
  `Optimization.multiBoxSet_eq_pi`, `Optimization.extremePoints_multiBoxSet`,
  `Optimization.multiEnvelopeRelaxFeasible_iff_sandwich`,
  `Optimization.multiEnvelopeRelaxFeasible_iff_convexHull`,
  `Optimization.card_multiSurrogate_vertices_eq`,
  `Optimization.card_multiSurrogate_product_vertices_eq`,
  `Optimization.ncard_extremePoints_multiBoxSet_of_lt`.

## Source correspondence

Anchored to `main.tex` (Sections 4.2 and 4.3):

- `\label{def:vertices}`: `range_boxVertex_eq_extremePoints`, `boxVertex_injective_of_lt`,
  `ncard_extremePoints_boxSet_of_lt`, `convexHull_range_boxVertex_eq_boxSet`.
- `\label{prop:concave_env}`, `\eqref{eq:concave_env}`: `coordWeight_mem_Icc`, `boxAlpha_nonneg`,
  `sum_boxAlpha_eq_one`, `sum_boxAlpha_smul_boxVertex_eq`, `boxAlpha_mem_concaveEnvAlpha`,
  `nonempty_concaveEnvAlpha`, `isCompact_concaveEnvAlpha`, `bddAbove_concaveEnvVal_image`,
  `exists_isGreatest_concaveEnvVal`, `le_concaveEnvLp_of_convexOn`, `concaveOn_concaveEnvLp`,
  `isConcaveMajorantOn_concaveEnvLp`, `isConcaveEnvelopeOn_concaveEnvLp`,
  `isConcaveEnvelopeOn_concaveEnvLp_ficnn`, `isConvexEnvelopeOn_neg_concaveEnvLp`,
  `concaveEnvLp_boxVertex`.
- `\eqref{eq:envelope_relax}`: `exists_concaveEnvAlpha_le_iff_le_concaveEnvLp`,
  `Ficnn.exists_isEpigraphHidden_le_iff`.
- `\label{thm:strongest_relax}`: `projectedEnvelopeSet_eq_sandwichGraphRegion`,
  `convex_sandwichGraphRegion`, `sandwichGraphRegion_eq_convexHull_graphOnBox`,
  `projectedEnvelopeSet_eq_convexHull_graphOnBox`,
  `projectedEnvelopeSet_subset_of_graphOnBox_subset`, `projectedEnvelopeSet_mono`.
- `\label{sec:icnn_bb}` (multi-surrogate stacking): `multiBoxSet_eq_pi`,
  `extremePoints_multiBoxSet`, `multiEnvelopeRelaxFeasible_iff_sandwich`,
  `multiEnvelopeRelaxFeasible_iff_convexHull`, `card_multiSurrogate_vertices_eq`,
  `card_multiSurrogate_product_vertices_eq`, `ncard_extremePoints_multiBoxSet_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Optimization

/-! ### 1. Box Vertices and Extreme Points -/

section BoxVertices

variable {n : ℕ}

/-- When `∀ j, l j ≤ u j`, the range of `boxVertex l u` equals the extreme points of
`boxSet l u` (for every dimension `n : ℕ`, including `n = 0` and degenerate axes `l j = u j`). -/
theorem range_boxVertex_eq_extremePoints {l u : Fin n → ℝ} (hlu : ∀ j, l j ≤ u j) :
    Set.range (boxVertex l u) = (boxSet l u).extremePoints ℝ := by
  classical
  rw [boxSet_eq_pi, extremePoints_pi]
  ext x
  simp only [Set.mem_range, Set.mem_univ_pi, Set.extremePoints_Icc (hlu _), Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩ j
    cases hb : b j
    · exact Or.inl (by simp [boxVertex_apply, hb])
    · exact Or.inr (by simp [boxVertex_apply, hb])
  · intro hx
    refine ⟨fun j ↦ decide (x j = u j), funext fun j ↦ ?_⟩
    rw [boxVertex_apply]
    by_cases hxu : x j = u j
    · simp [hxu]
    · rw [decide_eq_false hxu]
      exact ((hx j).resolve_right hxu).symm

/-- On a strictly nondegenerate box (`∀ j, l j < u j`), `boxVertex l u` is injective. -/
theorem boxVertex_injective_of_lt {l u : Fin n → ℝ} (hlu : ∀ j, l j < u j) :
    Function.Injective (boxVertex l u) := by
  intro b₁ b₂ h
  funext j
  have hj := congr_fun h j
  rw [boxVertex_apply, boxVertex_apply] at hj
  cases h₁ : b₁ j <;> cases h₂ : b₂ j <;> simp only [h₁, h₂, ↓reduceIte] at hj
  · rfl
  · exact absurd hj (hlu j).ne
  · exact absurd hj (hlu j).ne'
  · rfl

/-- On a strictly nondegenerate box (`∀ j, l j < u j`), the extreme points of `boxSet l u` have
cardinality `2 ^ n`. -/
theorem ncard_extremePoints_boxSet_of_lt {l u : Fin n → ℝ} (hlu : ∀ j, l j < u j) :
    ((boxSet l u).extremePoints ℝ).ncard = 2 ^ n := by
  rw [← range_boxVertex_eq_extremePoints fun j ↦ (hlu j).le,
    Set.ncard_range_of_injective (boxVertex_injective_of_lt hlu), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end BoxVertices

/-! ### 2. Multilinear Convex Interpolation and Concave-Envelope LP Attainment -/

section MultilinearWeights

variable {n : ℕ}

/-- Every coordinate weight `coordWeight l u x j` belongs to `[0, 1]` when `x ∈ boxSet l u`. -/
theorem coordWeight_mem_Icc {l u x : Fin n → ℝ} (hx : x ∈ boxSet l u) (j : Fin n) :
    0 ≤ coordWeight l u x j ∧ coordWeight l u x j ≤ 1 := by
  obtain ⟨hlx, hxu⟩ := mem_boxSet_iff.mp hx j
  rw [coordWeight_def]
  split_ifs with hlu
  · exact ⟨le_rfl, zero_le_one⟩
  · have hlt : l j < u j := lt_of_le_of_ne (hlx.trans hxu) hlu
    have hpos : 0 < u j - l j := sub_pos.mpr hlt
    exact ⟨div_nonneg (sub_nonneg.mpr hlx) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right hxu _)⟩

/-- Each multilinear vertex weight `boxAlpha l u x b` is nonnegative for `x ∈ boxSet l u`. -/
theorem boxAlpha_nonneg {l u x : Fin n → ℝ} (hx : x ∈ boxSet l u) (b : Fin n → Bool) :
    0 ≤ boxAlpha l u x b := by
  rw [boxAlpha_def]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  obtain ⟨hw0, hw1⟩ := coordWeight_mem_Icc hx j
  cases b j
  · exact sub_nonneg.mpr hw1
  · exact hw0

private lemma sum_bool_fun_prod (g : Fin n → Bool → ℝ) :
    ∑ b : Fin n → Bool, ∏ j : Fin n, g j (b j) = ∏ j : Fin n, (g j true + g j false) := by
  rw [← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]

/-- The multilinear vertex weights `boxAlpha l u x b` unconditionally sum to `1`. -/
theorem sum_boxAlpha_eq_one (l u x : Fin n → ℝ) :
    ∑ b : Fin n → Bool, boxAlpha l u x b = 1 := by
  let g : Fin n → Bool → ℝ :=
    fun j c ↦ if c then coordWeight l u x j else 1 - coordWeight l u x j
  have hsum : ∑ b : Fin n → Bool, boxAlpha l u x b =
      ∏ j : Fin n, (g j true + g j false) := by
    simpa [boxAlpha_def, g] using sum_bool_fun_prod g
  rw [hsum]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp [g]

/-- For every `x ∈ boxSet l u`, the multilinear vertex weights `boxAlpha l u x` reconstruct `x`
as a convex combination of `boxVertex l u`. -/
theorem sum_boxAlpha_smul_boxVertex_eq {l u x : Fin n → ℝ} (hx : x ∈ boxSet l u) :
    ∑ b : Fin n → Bool, boxAlpha l u x b • boxVertex l u b = x := by
  funext i
  rw [Finset.sum_apply]
  let w : Fin n → Bool → ℝ :=
    fun j c ↦ if c then coordWeight l u x j else 1 - coordWeight l u x j
  let g : Fin n → Bool → ℝ :=
    fun j c ↦ if j = i then w j c * (if c then u j else l j) else w j c
  have hterm : ∀ b : Fin n → Bool,
      (boxAlpha l u x b • boxVertex l u b) i = ∏ j : Fin n, g j (b j) := fun b ↦ by
    rw [Pi.smul_apply, smul_eq_mul, boxAlpha_def, boxVertex_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (b j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ w j (b j)) (Finset.mem_univ i)]
    have hrest :
        ∏ j ∈ Finset.univ.erase i, g j (b j) = ∏ j ∈ Finset.univ.erase i, w j (b j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [g, (Finset.mem_erase.mp hj).1]
    simp only [g, ↓reduceIte, hrest]
    ring
  have hsum :
      ∑ b : Fin n → Bool, (boxAlpha l u x b • boxVertex l u b) i =
        ∏ j : Fin n, (g j true + g j false) := by
    simp_rw [hterm]
    exact sum_bool_fun_prod g
  rw [hsum]
  have hcoord : coordWeight l u x i * u i + (1 - coordWeight l u x i) * l i = x i := by
    obtain ⟨hlx, hxu⟩ := mem_boxSet_iff.mp hx i
    rw [coordWeight_def]
    split_ifs with hlu
    · simp only [zero_mul, sub_zero, one_mul, zero_add]
      exact le_antisymm hlx (hlu ▸ hxu)
    · have hne : u i - l i ≠ 0 := sub_ne_zero.mpr (Ne.symm hlu)
      field_simp
      ring
  have hprod : ∏ j : Fin n, (g j true + g j false) =
      ∏ j : Fin n, if j = i then x i else 1 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simpa [g, w] using hcoord
    · simp [g, w, hji]
  rw [hprod, Finset.prod_ite_eq' Finset.univ i (fun _ ↦ x i)]
  simp

/-- When `∀ j, l j ≤ u j`, `boxSet l u` is the convex hull of `Set.range (boxVertex l u)`. -/
theorem convexHull_range_boxVertex_eq_boxSet {l u : Fin n → ℝ} (hlu : ∀ j, l j ≤ u j) :
    convexHull ℝ (Set.range (boxVertex l u)) = boxSet l u := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_boxSet l u)) fun x hx ↦ ?_
  · exact Set.range_subset_iff.mpr fun b ↦ boxVertex_mem_boxSet hlu b
  · exact mem_convexHull_of_exists_fintype (boxAlpha l u x) (boxVertex l u)
      (fun b ↦ boxAlpha_nonneg hx b) (sum_boxAlpha_eq_one l u x)
      (fun b ↦ Set.mem_range_self b) (sum_boxAlpha_smul_boxVertex_eq hx)

/-- The multilinear weight vector `boxAlpha l u x` belongs to `concaveEnvAlpha l u x` whenever
`x ∈ boxSet l u`. -/
theorem boxAlpha_mem_concaveEnvAlpha {l u x : Fin n → ℝ} (hx : x ∈ boxSet l u) :
    boxAlpha l u x ∈ concaveEnvAlpha l u x := by
  rw [mem_concaveEnvAlpha_iff]
  exact ⟨boxAlpha_nonneg hx, sum_boxAlpha_eq_one l u x, sum_boxAlpha_smul_boxVertex_eq hx⟩

/-- For every `x ∈ boxSet l u`, the concave-envelope LP feasible set `concaveEnvAlpha l u x` is
nonempty. -/
theorem nonempty_concaveEnvAlpha {l u x : Fin n → ℝ} (hx : x ∈ boxSet l u) :
    (concaveEnvAlpha l u x).Nonempty :=
  ⟨boxAlpha l u x, boxAlpha_mem_concaveEnvAlpha hx⟩

/-- The concave-envelope LP feasible set `concaveEnvAlpha l u x` is compact. -/
theorem isCompact_concaveEnvAlpha (l u x : Fin n → ℝ) :
    IsCompact (concaveEnvAlpha l u x) := by
  have hcube : IsCompact (Set.univ.pi fun _ : Fin n → Bool ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : concaveEnvAlpha l u x ⊆ Set.univ.pi fun _ : Fin n → Bool ↦ Set.Icc (0 : ℝ) 1 := by
    intro α hα b _
    obtain ⟨h0, hsum, _⟩ := mem_concaveEnvAlpha_iff.mp hα
    refine ⟨h0 b, ?_⟩
    calc
      α b ≤ ∑ c : Fin n → Bool, α c :=
        Finset.single_le_sum (fun c _ ↦ h0 c) (Finset.mem_univ b)
      _ = 1 := hsum
  have hclosed_nonneg : IsClosed {α : (Fin n → Bool) → ℝ | ∀ b, 0 ≤ α b} := by
    rw [show {α : (Fin n → Bool) → ℝ | ∀ b, 0 ≤ α b} = ⋂ b, {α | 0 ≤ α b} by ext; simp]
    exact isClosed_iInter fun b ↦ isClosed_le continuous_const (continuous_apply b)
  have hclosed_sum : IsClosed {α : (Fin n → Bool) → ℝ | ∑ b, α b = 1} :=
    isClosed_eq (continuous_finsetSum _ fun b _ ↦ continuous_apply b) continuous_const
  have hclosed_comb :
      IsClosed {α : (Fin n → Bool) → ℝ | ∑ b, α b • boxVertex l u b = x} :=
    isClosed_eq
      (continuous_finsetSum _ fun b _ ↦ (continuous_apply b).smul continuous_const)
      continuous_const
  have hset : concaveEnvAlpha l u x =
      {α | ∀ b, 0 ≤ α b} ∩ ({α | ∑ b, α b = 1} ∩ {α | ∑ b, α b • boxVertex l u b = x}) := by
    ext α
    simp only [mem_concaveEnvAlpha_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine IsCompact.of_isClosed_subset hcube ?_ hsub
  rw [hset]
  exact hclosed_nonneg.inter (hclosed_sum.inter hclosed_comb)

private lemma continuous_concaveEnvVal (l u : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    Continuous (concaveEnvVal l u f) := by
  have heq : concaveEnvVal l u f = fun α ↦ ∑ b : Fin n → Bool, α b * f (boxVertex l u b) :=
    funext fun α ↦ concaveEnvVal_def l u f α
  rw [heq]
  exact continuous_finsetSum _ fun b _ ↦ (continuous_apply b).mul continuous_const

/-- The objective image `concaveEnvVal l u f '' concaveEnvAlpha l u x` is bounded above. -/
theorem bddAbove_concaveEnvVal_image (l u : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    BddAbove (concaveEnvVal l u f '' concaveEnvAlpha l u x) :=
  (isCompact_concaveEnvAlpha l u x).bddAbove_image (continuous_concaveEnvVal l u f).continuousOn

/-- For every `x ∈ boxSet l u`, the concave-envelope LP attains its supremum at some feasible
weight vector `αStar ∈ concaveEnvAlpha l u x`. -/
theorem exists_isGreatest_concaveEnvVal {l u : Fin n → ℝ} (f : (Fin n → ℝ) → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ boxSet l u) :
    ∃ αStar ∈ concaveEnvAlpha l u x,
      IsGreatest (concaveEnvVal l u f '' concaveEnvAlpha l u x) (concaveEnvVal l u f αStar) ∧
      concaveEnvLp l u f x = concaveEnvVal l u f αStar := by
  obtain ⟨αStar, hα_mem, hα_max⟩ :=
    (isCompact_concaveEnvAlpha l u x).exists_isMaxOn (nonempty_concaveEnvAlpha hx)
      (continuous_concaveEnvVal l u f).continuousOn
  have hgreat :
      IsGreatest (concaveEnvVal l u f '' concaveEnvAlpha l u x) (concaveEnvVal l u f αStar) :=
    ⟨⟨αStar, hα_mem, rfl⟩, fun _ ⟨α, hα, heq⟩ ↦ heq ▸ hα_max hα⟩
  refine ⟨αStar, hα_mem, hgreat, ?_⟩
  rw [concaveEnvLp_def, hgreat.csSup_eq]

end MultilinearWeights

/-! ### 3. Concave Envelope LP Characterization -/

section ConcaveEnvelopeChar

variable {n : ℕ}

/-- Every convex function `f` on `boxSet l u` is pointwise bounded above by
`concaveEnvLp l u f`. -/
theorem le_concaveEnvLp_of_convexOn {l u : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ (boxSet l u) f) {x : Fin n → ℝ} (hx : x ∈ boxSet l u) :
    f x ≤ concaveEnvLp l u f x := by
  have hmem : ∀ b : Fin n → Bool, boxVertex l u b ∈ boxSet l u :=
    fun b ↦ boxVertex_mem_boxSet (le_of_mem_boxSet hx) b
  have hjensen : f (∑ b : Fin n → Bool, boxAlpha l u x b • boxVertex l u b) ≤
      ∑ b : Fin n → Bool, boxAlpha l u x b • f (boxVertex l u b) :=
    hf.map_sum_le (fun b _ ↦ boxAlpha_nonneg hx b) (sum_boxAlpha_eq_one l u x)
      (fun b _ ↦ hmem b)
  rw [sum_boxAlpha_smul_boxVertex_eq hx] at hjensen
  have hle : f x ≤ concaveEnvVal l u f (boxAlpha l u x) := by
    simpa only [concaveEnvVal_def, smul_eq_mul] using hjensen
  rw [concaveEnvLp_def]
  exact hle.trans (le_csSup (bddAbove_concaveEnvVal_image l u f x)
    ⟨boxAlpha l u x, boxAlpha_mem_concaveEnvAlpha hx, rfl⟩)

/-- For any function `f : (Fin n → ℝ) → ℝ`, the LP value function `concaveEnvLp l u f` is concave
on `boxSet l u`. -/
theorem concaveOn_concaveEnvLp (l u : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    ConcaveOn ℝ (boxSet l u) (concaveEnvLp l u f) := by
  refine ⟨convex_boxSet l u, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨α₁, hα₁, _, hlp₁⟩ := exists_isGreatest_concaveEnvVal f hx₁
  obtain ⟨α₂, hα₂, _, hlp₂⟩ := exists_isGreatest_concaveEnvVal f hx₂
  obtain ⟨hα₁0, hα₁1, hα₁x⟩ := mem_concaveEnvAlpha_iff.mp hα₁
  obtain ⟨hα₂0, hα₂1, hα₂x⟩ := mem_concaveEnvAlpha_iff.mp hα₂
  let α : (Fin n → Bool) → ℝ := fun v ↦ a * α₁ v + b * α₂ v
  have hα_mem : α ∈ concaveEnvAlpha l u (a • x₁ + b • x₂) := by
    rw [mem_concaveEnvAlpha_iff]
    refine ⟨fun v ↦ add_nonneg (mul_nonneg ha (hα₁0 v)) (mul_nonneg hb (hα₂0 v)), ?_, ?_⟩
    · simp only [α, Finset.sum_add_distrib, ← Finset.mul_sum, hα₁1, hα₂1, mul_one, hab]
    · calc
        ∑ v : Fin n → Bool, α v • boxVertex l u v
            = ∑ v : Fin n → Bool,
                ((a * α₁ v) • boxVertex l u v + (b * α₂ v) • boxVertex l u v) :=
              Finset.sum_congr rfl fun v _ ↦ add_smul _ _ _
        _ = (∑ v : Fin n → Bool, a • (α₁ v • boxVertex l u v)) +
              ∑ v : Fin n → Bool, b • (α₂ v • boxVertex l u v) := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun v _ ↦ mul_smul ..
        _ = a • (∑ v : Fin n → Bool, α₁ v • boxVertex l u v) +
              b • (∑ v : Fin n → Bool, α₂ v • boxVertex l u v) := by
            rw [← Finset.smul_sum, ← Finset.smul_sum]
        _ = a • x₁ + b • x₂ := by rw [hα₁x, hα₂x]
  have hval : concaveEnvVal l u f α =
      a • concaveEnvLp l u f x₁ + b • concaveEnvLp l u f x₂ := by
    rw [hlp₁, hlp₂, concaveEnvVal_def, concaveEnvVal_def, concaveEnvVal_def]
    simp only [α, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, smul_eq_mul]
  rw [← hval, concaveEnvLp_def]
  exact le_csSup (bddAbove_concaveEnvVal_image l u f (a • x₁ + b • x₂)) ⟨α, hα_mem, rfl⟩

/-- When `f` is convex on `boxSet l u`, `concaveEnvLp l u f` is a concave majorant of `f` on
`boxSet l u`. -/
theorem isConcaveMajorantOn_concaveEnvLp {l u : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ (boxSet l u) f) :
    IsConcaveMajorantOn (boxSet l u) f (concaveEnvLp l u f) := by
  rw [isConcaveMajorantOn_iff]
  exact ⟨concaveOn_concaveEnvLp l u f, fun _ hx ↦ le_concaveEnvLp_of_convexOn hf hx⟩

/-- When `f` is convex on `boxSet l u`, `concaveEnvLp l u f` is the concave envelope (least concave
majorant) of `f` on `boxSet l u`. -/
theorem isConcaveEnvelopeOn_concaveEnvLp {l u : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ (boxSet l u) f) :
    IsConcaveEnvelopeOn (boxSet l u) f (concaveEnvLp l u f) := by
  rw [isConcaveEnvelopeOn_iff]
  refine ⟨isConcaveMajorantOn_concaveEnvLp hf, fun φ hφ x hx ↦ ?_⟩
  obtain ⟨hφ_conc, hφ_maj⟩ := (isConcaveMajorantOn_iff _ _ _).mp hφ
  obtain ⟨αStar, hα_mem, _, hlp⟩ := exists_isGreatest_concaveEnvVal f hx
  obtain ⟨hα0, hα1, hαx⟩ := mem_concaveEnvAlpha_iff.mp hα_mem
  have hmem : ∀ b : Fin n → Bool, boxVertex l u b ∈ boxSet l u :=
    fun b ↦ boxVertex_mem_boxSet (le_of_mem_boxSet hx) b
  have hsum_le : ∑ b : Fin n → Bool, αStar b * f (boxVertex l u b) ≤
      ∑ b : Fin n → Bool, αStar b • φ (boxVertex l u b) :=
    Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hφ_maj _ (hmem b)) (hα0 b)
  have hjensen := hφ_conc.le_map_sum (fun b _ ↦ hα0 b) hα1 (fun b _ ↦ hmem b)
  rw [hαx] at hjensen
  rw [hlp, concaveEnvVal_def]
  exact hsum_le.trans hjensen

/-- For a single-output ReLU `Ficnn` with nonnegative weights, `concaveEnvLp l u (net.evalScalar
Real.relu)` is the concave envelope of `net.evalScalar Real.relu` on `boxSet l u`. -/
theorem isConcaveEnvelopeOn_concaveEnvLp_ficnn {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn n 1 width) (hW : net.IsNonnegWeights) (l u : Fin n → ℝ) :
    IsConcaveEnvelopeOn (boxSet l u) (net.evalScalar Real.relu)
      (concaveEnvLp l u (net.evalScalar Real.relu)) :=
  isConcaveEnvelopeOn_concaveEnvLp
    ((net.convexOn_evalScalar_relu hW).subset (Set.subset_univ _) (convex_boxSet l u))

/-- Negating `concaveEnvLp l u f` gives the `Convex.IsConvexEnvelopeOn` of `-f` on `boxSet l u`
whenever `f` is convex on `boxSet l u`. -/
theorem isConvexEnvelopeOn_neg_concaveEnvLp {l u : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ (boxSet l u) f) :
    Convex.IsConvexEnvelopeOn (boxSet l u) (fun x ↦ -f x) (fun x ↦ -(concaveEnvLp l u f x)) :=
  isConcaveEnvelopeOn_iff_isConvexEnvelopeOn_neg.mp (isConcaveEnvelopeOn_concaveEnvLp hf)

/-- At every box vertex `boxVertex l u b`, `concaveEnvLp l u f` agrees with `f` (even without
assuming convexity of `f`, and including degenerate axes `l j = u j`). -/
theorem concaveEnvLp_boxVertex {l u : Fin n → ℝ} (hlu : ∀ j, l j ≤ u j)
    (f : (Fin n → ℝ) → ℝ) (b : Fin n → Bool) :
    concaveEnvLp l u f (boxVertex l u b) = f (boxVertex l u b) := by
  have hv : boxVertex l u b ∈ boxSet l u := boxVertex_mem_boxSet hlu b
  obtain ⟨αStar, hα_mem, _, hlp⟩ := exists_isGreatest_concaveEnvVal f hv
  obtain ⟨hα0, hα1, hαx⟩ := mem_concaveEnvAlpha_iff.mp hα_mem
  have hsupport : ∀ c : Fin n → Bool, αStar c ≠ 0 → boxVertex l u c = boxVertex l u b := by
    intro c hc_ne
    have hc_pos : 0 < αStar c := lt_of_le_of_ne (hα0 c) hc_ne.symm
    funext j
    by_contra hne
    have hcomb_j : ∑ d : Fin n → Bool, αStar d * boxVertex l u d j = boxVertex l u b j := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hαx j
    cases hb : b j <;> cases hc : c j
    · rw [boxVertex_apply, boxVertex_apply, hb, hc] at hne
      exact hne rfl
    · have hlt : l j < u j := by
        simp only [boxVertex_apply, hb, hc, ↓reduceIte, Bool.false_eq_true] at hne
        exact lt_of_le_of_ne (hlu j) (Ne.symm hne)
      have hterm_nonneg :
          ∀ d ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ αStar d * (boxVertex l u d j - l j) :=
        fun d _ ↦ mul_nonneg (hα0 d)
          (sub_nonneg.mpr (mem_boxSet_iff.mp (boxVertex_mem_boxSet hlu d) j).1)
      have hsum_zero : ∑ d : Fin n → Bool, αStar d * (boxVertex l u d j - l j) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hcomb_j, hα1, one_mul, boxVertex_apply, hb]
        simp
      have hc0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero c
        (Finset.mem_univ c)
      simp only [boxVertex_apply, hc, ↓reduceIte] at hc0
      rcases mul_eq_zero.mp hc0 with h0 | h0
      · exact hc_pos.ne' h0
      · exact (sub_pos.mpr hlt).ne' h0
    · have hlt : l j < u j := by
        simp only [boxVertex_apply, hb, hc, ↓reduceIte, Bool.false_eq_true] at hne
        exact lt_of_le_of_ne (hlu j) hne
      have hterm_nonneg :
          ∀ d ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ αStar d * (u j - boxVertex l u d j) :=
        fun d _ ↦ mul_nonneg (hα0 d)
          (sub_nonneg.mpr (mem_boxSet_iff.mp (boxVertex_mem_boxSet hlu d) j).2)
      have hsum_zero : ∑ d : Fin n → Bool, αStar d * (u j - boxVertex l u d j) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hα1, one_mul, hcomb_j, boxVertex_apply, hb]
        simp
      have hc0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero c
        (Finset.mem_univ c)
      simp only [boxVertex_apply, hc, ↓reduceIte, Bool.false_eq_true] at hc0
      rcases mul_eq_zero.mp hc0 with h0 | h0
      · exact hc_pos.ne' h0
      · exact (sub_pos.mpr hlt).ne' h0
    · rw [boxVertex_apply, boxVertex_apply, hb, hc] at hne
      exact hne rfl
  rw [hlp, concaveEnvVal_def]
  calc
    ∑ c : Fin n → Bool, αStar c * f (boxVertex l u c)
        = ∑ c : Fin n → Bool, αStar c * f (boxVertex l u b) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hc : αStar c = 0
          · simp [hc]
          · rw [hsupport c hc]
    _ = (∑ c : Fin n → Bool, αStar c) * f (boxVertex l u b) := by rw [← Finset.sum_mul]
    _ = f (boxVertex l u b) := by rw [hα1, one_mul]

end ConcaveEnvelopeChar

/-! ### 4. Augmented Epigraph-Envelope Relaxation and Strongest Relaxation -/

section StrongestRelaxation

variable {k n : ℕ} {width : Fin (k + 1) → ℕ}

/-- For `x ∈ boxSet l u`, existence of a convex combination `α ∈ concaveEnvAlpha l u x` upper
bounding `y` by `concaveEnvVal l u f α` is equivalent to `y ≤ concaveEnvLp l u f x`. -/
theorem exists_concaveEnvAlpha_le_iff_le_concaveEnvLp {l u : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {y : ℝ} (hx : x ∈ boxSet l u) :
    (∃ α ∈ concaveEnvAlpha l u x, y ≤ concaveEnvVal l u f α) ↔ y ≤ concaveEnvLp l u f x := by
  constructor
  · rintro ⟨α, hα, hy⟩
    rw [concaveEnvLp_def]
    exact hy.trans (le_csSup (bddAbove_concaveEnvVal_image l u f x) ⟨α, hα, rfl⟩)
  · intro hy
    obtain ⟨αStar, hα_mem, _, hlp⟩ := exists_isGreatest_concaveEnvVal f hx
    exact ⟨αStar, hα_mem, hlp ▸ hy⟩

/-- Projection onto `(x, y)` of the ReLU `Ficnn` LP epigraph constraints is equivalent to
`net.evalScalar Real.relu x ≤ y` whenever `net.IsNonnegWeights`. -/
theorem Ficnn.exists_isEpigraphHidden_le_iff {net : Ficnn n 1 width} (hW : net.IsNonnegWeights)
    {x : Fin n → ℝ} {y : ℝ} :
    (∃ h, net.IsEpigraphHidden x h ∧ net.epigraphOutput x h 0 ≤ y) ↔
      net.evalScalar Real.relu x ≤ y := by
  constructor
  · rintro ⟨h, hh, hy⟩
    have hle : net.evalScalar Real.relu x ≤ net.epigraphOutput x h 0 := by
      rw [Ficnn.evalScalar_def]
      exact net.eval_le_of_isEpigraphFeasible hW ⟨hh, rfl⟩ 0
    exact hle.trans hy
  · intro hy
    refine ⟨net.evalHidden Real.relu x, net.isEpigraphHidden_evalHidden x, ?_⟩
    have heq :
        net.epigraphOutput x (net.evalHidden Real.relu x) 0 = net.evalScalar Real.relu x := by
      rw [Ficnn.evalScalar_def, net.epigraphOutput_evalHidden Real.relu x]
    exact heq ▸ hy

/-- Under `net.IsNonnegWeights`, the projected augmented envelope relaxation set equals the
sandwich region between `net.evalScalar Real.relu` and `concaveEnvLp l u (net.evalScalar
Real.relu)`. -/
theorem projectedEnvelopeSet_eq_sandwichGraphRegion {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) (l u : Fin n → ℝ) :
    projectedEnvelopeSet net l u = sandwichGraphRegion (net.evalScalar Real.relu) l u := by
  ext ⟨x, y⟩
  rw [mem_projectedEnvelopeSet_iff, mem_sandwichGraphRegion_iff]
  simp only [isEnvelopeRelaxFeasible_iff]
  constructor
  · rintro ⟨h, α, hx, hh, hy_epi, hα, hy_env⟩
    exact ⟨hx, (Ficnn.exists_isEpigraphHidden_le_iff hW).mp ⟨h, hh, hy_epi⟩,
      (exists_concaveEnvAlpha_le_iff_le_concaveEnvLp hx).mp ⟨α, hα, hy_env⟩⟩
  · rintro ⟨hx, hy_low, hy_high⟩
    obtain ⟨h, hh, hy_epi⟩ := (Ficnn.exists_isEpigraphHidden_le_iff hW).mpr hy_low
    obtain ⟨α, hα, hy_env⟩ := (exists_concaveEnvAlpha_le_iff_le_concaveEnvLp hx).mpr hy_high
    exact ⟨h, α, hx, hh, hy_epi, hα, hy_env⟩

/-- For any function `f` convex on `boxSet l u`, `sandwichGraphRegion f l u` is convex. -/
theorem convex_sandwichGraphRegion {l u : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ (boxSet l u) f) :
    Convex ℝ (sandwichGraphRegion f l u) := by
  have heq : sandwichGraphRegion f l u =
      {p : (Fin n → ℝ) × ℝ | p.1 ∈ boxSet l u ∧ f p.1 ≤ p.2} ∩
        {p : (Fin n → ℝ) × ℝ | p.1 ∈ boxSet l u ∧ p.2 ≤ concaveEnvLp l u f p.1} := by
    ext ⟨x, y⟩
    simp only [mem_sandwichGraphRegion_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact hf.convex_epigraph.inter (concaveOn_concaveEnvLp l u f).convex_hypograph

/-- For any function `f` convex on `boxSet l u`, `sandwichGraphRegion f l u` equals the convex
hull of the graph of `f` on `boxSet l u`. -/
theorem sandwichGraphRegion_eq_convexHull_graphOnBox {l u : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ (boxSet l u) f) :
    sandwichGraphRegion f l u = convexHull ℝ (graphOnBox f l u) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_sandwichGraphRegion hf))
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hfx, hyz⟩ := mem_sandwichGraphRegion_iff.mp hp
    obtain ⟨αStar, hα_mem, _, hlp⟩ := exists_isGreatest_concaveEnvVal f hx
    obtain ⟨hα0, hα1, hαx⟩ := mem_concaveEnvAlpha_iff.mp hα_mem
    have hbot : (x, f x) ∈ convexHull ℝ (graphOnBox f l u) :=
      subset_convexHull ℝ _ (mem_graphOnBox_iff.mpr ⟨hx, rfl⟩)
    have htop_sum :
        ∑ b : Fin n → Bool, αStar b • (boxVertex l u b, f (boxVertex l u b)) =
          (x, concaveEnvVal l u f αStar) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        simp only [Prod.smul_fst]
        exact hαx
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd, smul_eq_mul, concaveEnvVal_def]
    have htop : (x, concaveEnvVal l u f αStar) ∈ convexHull ℝ (graphOnBox f l u) :=
      mem_convexHull_of_exists_fintype αStar (fun b ↦ (boxVertex l u b, f (boxVertex l u b)))
        hα0 hα1 (fun b ↦ mem_graphOnBox_iff.mpr ⟨boxVertex_mem_boxSet (le_of_mem_boxSet hx) b, rfl⟩)
        htop_sum
    have hle : f x ≤ concaveEnvVal l u f αStar := hfx.trans (hlp ▸ hyz)
    obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := (Convex.mem_Icc hle).mp ⟨hfx, hlp ▸ hyz⟩
    have hcomb : a • (x, f x) + b • (x, concaveEnvVal l u f αStar) = (x, y) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, ← add_smul, hab, one_smul]
      · simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hy_eq
    rw [← hcomb]
    exact (convex_convexHull ℝ (graphOnBox f l u)) hbot htop ha hb hab
  · intro p hp
    obtain ⟨hx, hfx⟩ := mem_graphOnBox_iff.mp hp
    exact mem_sandwichGraphRegion_iff.mpr
      ⟨hx, hfx ▸ le_rfl, hfx ▸ le_concaveEnvLp_of_convexOn hf hx⟩

/-- **Strongest continuous relaxation**: under `net.IsNonnegWeights`, the projection of the
augmented epigraph-envelope relaxation onto `(x, y)` equals the convex hull of the graph of
`net.evalScalar Real.relu` over `boxSet l u`. -/
theorem projectedEnvelopeSet_eq_convexHull_graphOnBox {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) (l u : Fin n → ℝ) :
    projectedEnvelopeSet net l u = convexHull ℝ (graphOnBox (net.evalScalar Real.relu) l u) :=
  (projectedEnvelopeSet_eq_sandwichGraphRegion hW l u).trans
    (sandwichGraphRegion_eq_convexHull_graphOnBox
      ((net.convexOn_evalScalar_relu hW).subset (Set.subset_univ _) (convex_boxSet l u)))

/-- Optimality of the augmented epigraph-envelope relaxation: any convex set `C` containing the
graph of `net.evalScalar Real.relu` over `boxSet l u` contains `projectedEnvelopeSet net l u`
whenever `net.IsNonnegWeights`. -/
theorem projectedEnvelopeSet_subset_of_graphOnBox_subset {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) {l u : Fin n → ℝ} {C : Set ((Fin n → ℝ) × ℝ)}
    (hC : Convex ℝ C) (hsub : graphOnBox (net.evalScalar Real.relu) l u ⊆ C) :
    projectedEnvelopeSet net l u ⊆ C := by
  rw [projectedEnvelopeSet_eq_convexHull_graphOnBox hW l u]
  exact convexHull_min hsub hC

/-- Monotonicity of `projectedEnvelopeSet` under box inclusion when `net.IsNonnegWeights`. -/
theorem projectedEnvelopeSet_mono {net : Ficnn n 1 width} (hW : net.IsNonnegWeights)
    {l u l' u' : Fin n → ℝ} (hsub : boxSet l' u' ⊆ boxSet l u) :
    projectedEnvelopeSet net l' u' ⊆ projectedEnvelopeSet net l u := by
  rw [projectedEnvelopeSet_eq_convexHull_graphOnBox hW l' u',
    projectedEnvelopeSet_eq_convexHull_graphOnBox hW l u]
  exact convexHull_mono fun p hp ↦
    mem_graphOnBox_iff.mpr ⟨hsub (mem_graphOnBox_iff.mp hp).1, (mem_graphOnBox_iff.mp hp).2⟩

end StrongestRelaxation

/-! ### 5. Multi-Surrogate Stacking and Product-Box Vertex Enumeration -/

section MultiSurrogate

variable {κ : Type*} {dim : κ → ℕ} {depth : κ → ℕ} {widths : (s : κ) → Fin (depth s + 1) → ℕ}

/-- Identification of `multiBoxSet l u` with the indexed Cartesian product of coordinate boxes
`boxSet (l s) (u s)`. -/
theorem multiBoxSet_eq_pi (l u : (s : κ) → Fin (dim s) → ℝ) :
    multiBoxSet l u = Set.univ.pi (fun s ↦ boxSet (l s) (u s)) := by
  ext x
  simp only [mem_multiBoxSet_iff, Set.mem_univ_pi]

/-- Extreme points of the stacked product box `multiBoxSet l u` when `∀ s j, l s j ≤ u s j`. -/
theorem extremePoints_multiBoxSet {l u : (s : κ) → Fin (dim s) → ℝ}
    (hlu : ∀ s j, l s j ≤ u s j) :
    (multiBoxSet l u).extremePoints ℝ =
      Set.univ.pi (fun s ↦ Set.range (boxVertex (l s) (u s))) := by
  rw [multiBoxSet_eq_pi, extremePoints_pi]
  congr 1
  funext s
  exact (range_boxVertex_eq_extremePoints (hlu s)).symm

/-- Sandwich-region characterization of multi-surrogate epigraph-envelope feasibility when every
surrogate has nonnegative weights. -/
theorem multiEnvelopeRelaxFeasible_iff_sandwich
    {nets : (s : κ) → Ficnn (dim s) 1 (widths s)} (hW : ∀ s, (nets s).IsNonnegWeights)
    {l u : (s : κ) → Fin (dim s) → ℝ} {x : (s : κ) → Fin (dim s) → ℝ} {y : κ → ℝ} :
    (∃ h α, MultiEnvelopeRelaxFeasible nets l u x h α y) ↔
      ∀ s, (x s, y s) ∈ sandwichGraphRegion ((nets s).evalScalar Real.relu) (l s) (u s) := by
  constructor
  · rintro ⟨h, α, hfeas⟩ s
    rw [← projectedEnvelopeSet_eq_sandwichGraphRegion (hW s) (l s) (u s),
      mem_projectedEnvelopeSet_iff]
    exact ⟨h s, α s, (multiEnvelopeRelaxFeasible_iff _ _ _ _ _ _ _).mp hfeas s⟩
  · intro hs
    have h_ex :
        ∀ s, ∃ h_s α_s, IsEnvelopeRelaxFeasible (nets s) (l s) (u s) (x s) h_s α_s (y s) :=
      fun s ↦ mem_projectedEnvelopeSet_iff.mp
        ((projectedEnvelopeSet_eq_sandwichGraphRegion (hW s) (l s) (u s)).symm ▸ hs s)
    choose h α hfeas using h_ex
    exact ⟨h, α, (multiEnvelopeRelaxFeasible_iff _ _ _ _ _ _ _).mpr hfeas⟩

/-- Convex-hull characterization of multi-surrogate epigraph-envelope feasibility when every
surrogate has nonnegative weights. -/
theorem multiEnvelopeRelaxFeasible_iff_convexHull
    {nets : (s : κ) → Ficnn (dim s) 1 (widths s)} (hW : ∀ s, (nets s).IsNonnegWeights)
    {l u : (s : κ) → Fin (dim s) → ℝ} {x : (s : κ) → Fin (dim s) → ℝ} {y : κ → ℝ} :
    (∃ h α, MultiEnvelopeRelaxFeasible nets l u x h α y) ↔
      ∀ s, (x s, y s) ∈ convexHull ℝ (graphOnBox ((nets s).evalScalar Real.relu) (l s) (u s)) := by
  rw [multiEnvelopeRelaxFeasible_iff_sandwich hW]
  refine forall_congr' fun s ↦ ?_
  rw [← projectedEnvelopeSet_eq_sandwichGraphRegion (hW s) (l s) (u s),
    projectedEnvelopeSet_eq_convexHull_graphOnBox (hW s) (l s) (u s)]

/-- Per-surrogate vertex enumeration cost across a finite surrogate family equals
`∑ s, 2 ^ dim s`. -/
theorem card_multiSurrogate_vertices_eq [Fintype κ] (dim : κ → ℕ) :
    (∑ s : κ, Fintype.card (Fin (dim s) → Bool)) = ∑ s : κ, 2 ^ dim s :=
  Finset.sum_congr rfl fun s _ ↦ by
    simp [Fintype.card_bool, Fintype.card_fin]

/-- Naive joint product-box vertex count across a finite surrogate family equals
`2 ^ (∑ s, dim s)`. -/
theorem card_multiSurrogate_product_vertices_eq [Fintype κ] [DecidableEq κ] (dim : κ → ℕ) :
    Fintype.card ((s : κ) → Fin (dim s) → Bool) = 2 ^ (∑ s : κ, dim s) := by
  rw [Fintype.card_pi]
  have hprod : (∏ s : κ, Fintype.card (Fin (dim s) → Bool)) = ∏ s : κ, 2 ^ dim s :=
    Finset.prod_congr rfl fun s _ ↦ by simp [Fintype.card_bool, Fintype.card_fin]
  rw [hprod, Finset.prod_pow_eq_pow_sum]

/-- On a strictly nondegenerate stacked product box (`∀ s j, l s j < u s j`), the extreme points of
`multiBoxSet l u` have cardinality `2 ^ (∑ s, dim s)`. -/
theorem ncard_extremePoints_multiBoxSet_of_lt [Fintype κ]
    {l u : (s : κ) → Fin (dim s) → ℝ} (hlu : ∀ s j, l s j < u s j) :
    ((multiBoxSet l u).extremePoints ℝ).ncard = 2 ^ (∑ s : κ, dim s) := by
  classical
  let v : ((s : κ) → Fin (dim s) → Bool) → ((s : κ) → Fin (dim s) → ℝ) :=
    fun b s ↦ boxVertex (l s) (u s) (b s)
  have hv_range :
      Set.range v = Set.univ.pi (fun s ↦ Set.range (boxVertex (l s) (u s))) := by
    ext x
    simp only [Set.mem_range, Set.mem_univ_pi, v]
    constructor
    · rintro ⟨b, rfl⟩ s
      exact ⟨b s, rfl⟩
    · intro hx
      choose b hb using hx
      exact ⟨b, funext hb⟩
  have hv_inj : Function.Injective v := by
    intro b₁ b₂ h
    funext s
    exact boxVertex_injective_of_lt (hlu s) (congr_fun h s)
  rw [extremePoints_multiBoxSet fun s j ↦ (hlu s j).le, ← hv_range,
    Set.ncard_range_of_injective hv_inj, Nat.card_eq_fintype_card,
    card_multiSurrogate_product_vertices_eq]

end MultiSurrogate

end Optimization
