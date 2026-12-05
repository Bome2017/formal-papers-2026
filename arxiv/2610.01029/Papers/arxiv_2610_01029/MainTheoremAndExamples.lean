module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Trung Hieu, "A connectedness result for
   convex polynomial multi-objective optimization without boundedness", arXiv:2610.01029,
   https://arxiv.org/abs/2610.01029. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01029.Defs
public import Papers.arxiv_2610_01029.RecessionAndFrankWolfe
public import Papers.arxiv_2610_01029.ScalarizationAndBicriteria
public import Papers.arxiv_2610_01029.SemialgebraicPathConnected

/-!
# Main Connectedness Theorem and Worked Examples

This module formalizes Section 4 (`\label{sec:main}`, main theorem, core-and-wings decomposition,
path-connectedness, and weak-vs-Pareto inclusions) together with the worked examples and remarks
(`\label{eq:ex}`, `\label{rmk:D}`, `\label{rmk:segment}`, `\label{rmk:relax}`, `\label{ex:deg}`)
of `arXiv:2610.01029`:

- **Core-and-wings decomposition (`\label{eq:corewing}`, `\label{rmk:core}`)**: `wingSet`,
  `eq_corewing`, and `rmk_core_two_wings`.
- **Main theorem (`\label{thm:main}`)**: `thm_main_isPreconnected` (connectedness of `Sol^w(K, f)`
  for arbitrary convex polynomials `f_1, …, f_m` and `g_1, …, g_s`, including the empty-set
  convention) and `thm_main` (combining connectedness with `IsConnected` and `IsPathConnected`
  whenever `Sol^w(K, f)` is nonempty).
- **Weak vs. Pareto inclusions (`\label{rmk:pareto}`)**: `rmk_pareto_inclusions`.
- **Worked examples and remarks**: `ex_unbounded_theta` (`\label{eq:ex}`),
  `rmk_D_not_subspace` (`\label{rmk:D}`), `rmk_segment_tikhonov` (`\label{rmk:segment}`), and
  `ex_deg_quadratic_threshold` (`\label{ex:deg}` and `\label{rmk:relax}`).

## Main declarations

- `Papers.«arxiv-2610.01029».wingSet`
- `Papers.«arxiv-2610.01029».eq_corewing`
- `Papers.«arxiv-2610.01029».rmk_core_two_wings`
- `Papers.«arxiv-2610.01029».thm_main_isPreconnected`
- `Papers.«arxiv-2610.01029».thm_main`
- `Papers.«arxiv-2610.01029».rmk_pareto_inclusions`
- `Papers.«arxiv-2610.01029».rmk_segment_tikhonov`
- `Papers.«arxiv-2610.01029».ex_unbounded_theta`
- `Papers.«arxiv-2610.01029».rmk_D_not_subspace`
- `Papers.«arxiv-2610.01029».ex_deg_quadratic_threshold`

## Source correspondence

- `\label{eq:ex}` (`connected.tex:97-100`): `ex_unbounded_theta`.
- `\label{thm:main}` (`connected.tex:102-106`, proof `connected.tex:534-578`):
  `thm_main_isPreconnected`, `thm_main`.
- `\label{rmk:D}` (`connected.tex:234-241`): `rmk_D_not_subspace`.
- `\label{rmk:segment}` (`connected.tex:267-273`): `rmk_segment_tikhonov`.
- `\label{rmk:relax}` (`connected.tex:378-380`) & `\label{ex:deg}` (`connected.tex:431-454`):
  `ex_deg_quadratic_threshold`.
- `\label{eq:corewing}` (`connected.tex:552-555`) & `\label{rmk:core}` (`connected.tex:558-563`):
  `wingSet`, `eq_corewing`, `rmk_core_two_wings`.
- `\label{rmk:pareto}` (`connected.tex:594-599`): `rmk_pareto_inclusions`.
-/

@[expose] public section

namespace Papers.arxiv_2610_01029

open Set Filter Topology MvPolynomial

/-! ### Core-and-Wings Decomposition (`\label{eq:corewing}`) and Main Theorem
(`\label{thm:main}`) -/

section MainTheorem

variable {n m s : ℕ}

/-- The wing `Θ([ξ₀, ξ]) = ⋃_{t ∈ [0, 1]} Θ((1 - t) ξ₀ + t ξ)` issued from `ξ₀`
(`\label{rmk:core}`). -/
noncomputable def wingSet (K : Set (Fin n → ℝ)) (f : Fin m → MvPolynomial (Fin n) ℝ)
    (ξ₀ ξ : Fin m → ℝ) : Set (Fin n → ℝ) :=
  ⋃ t ∈ Set.Icc (0 : ℝ) 1, scalarSolutionMap K f ((1 - t) • ξ₀ + t • ξ)

@[simp]
theorem mem_wingSet_iff {K : Set (Fin n → ℝ)} {f : Fin m → MvPolynomial (Fin n) ℝ}
    {ξ₀ ξ : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ wingSet K f ξ₀ ξ ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, x ∈ scalarSolutionMap K f ((1 - t) • ξ₀ + t • ξ) := by
  simp only [wingSet, mem_iUnion, exists_prop]

/-- Identification of the wing `Θ([ξ₀, ξ])` with the bicriteria union `W_{[0, 1]}` for
`u = f_{ξ₀}` and `v = f_ξ` (`connected.tex:541-545`). -/
theorem wingSet_eq_bicriteriaUnion (K : Set (Fin n → ℝ)) (f : Fin m → MvPolynomial (Fin n) ℝ)
    (ξ₀ ξ : Fin m → ℝ) :
    wingSet K f ξ₀ ξ =
      bicriteriaUnion K (weightedPoly ξ₀ f) (weightedPoly ξ f) (Set.Icc 0 1) := by
  ext x
  simp only [mem_wingSet_iff, mem_bicriteriaUnion_iff]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have hw : weightedPoly ((1 - t) • ξ₀ + t • ξ) f =
      bicriteriaPoly (weightedPoly ξ₀ f) (weightedPoly ξ f) t := by
    rw [weightedPoly_def, bicriteriaPoly_def]
    simp [weightedPoly_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [scalarSolutionMap_def, bicriteriaSlice_def, hw]

/-- **Equation `\label{eq:corewing}` and Remark `\label{rmk:core}`**:
For any `ξ₀ ∈ Λ`, every wing `Θ([ξ₀, ξ])` (`ξ ∈ Λ`) is connected and contains the core
`Θ(ξ₀)`, and `Sol^w(K, f) = ⋃_{ξ ∈ Λ} Θ([ξ₀, ξ])`. -/
theorem eq_corewing {f : Fin m → MvPolynomial (Fin n) ℝ} (hf : ∀ i, IsConvexPoly (f i))
    {g : Fin s → MvPolynomial (Fin n) ℝ} (hg : ∀ j, IsConvexPoly (g j))
    (hK : (polyConstraintSet g).Nonempty)
    {ξ₀ : Fin m → ℝ} (hξ₀ : ξ₀ ∈ effectiveDomain (polyConstraintSet g) f) :
    Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x) =
      (⋃ ξ ∈ effectiveDomain (polyConstraintSet g) f,
        wingSet (polyConstraintSet g) f ξ₀ ξ) ∧
    ∀ ξ ∈ effectiveDomain (polyConstraintSet g) f,
      scalarSolutionMap (polyConstraintSet g) f ξ₀ ⊆
        wingSet (polyConstraintSet g) f ξ₀ ξ ∧
      IsConnected (wingSet (polyConstraintSet g) f ξ₀ ξ) := by
  let K := polyConstraintSet g
  let Λ := effectiveDomain K f
  have hwing : ∀ ξ ∈ Λ,
      scalarSolutionMap K f ξ₀ ⊆ wingSet K f ξ₀ ξ ∧ IsConnected (wingSet K f ξ₀ ξ) := by
    intro ξ hξ
    refine ⟨fun x hx ↦ mem_wingSet_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hx⟩, ?_⟩
    rw [wingSet_eq_bicriteriaUnion]
    obtain ⟨x₀, hx₀⟩ := hξ₀.2
    obtain ⟨x₁, hx₁⟩ := hξ.2
    have hbdd_u : BddBelow (polyEval (weightedPoly ξ₀ f) '' K) :=
      ⟨polyEval (weightedPoly ξ₀ f) x₀, by rintro _ ⟨y, hy, rfl⟩; exact hx₀.2 hy⟩
    have hbdd_v : BddBelow (polyEval (weightedPoly ξ f) '' K) :=
      ⟨polyEval (weightedPoly ξ f) x₁, by rintro _ ⟨y, hy, rfl⟩; exact hx₁.2 hy⟩
    exact prop_bi n hg hK (isConvexPoly_weightedPoly hξ₀.1 hf)
      (isConvexPoly_weightedPoly hξ.1 hf) hbdd_u hbdd_v
  refine ⟨?_, hwing⟩
  rw [weakParetoSet_eq_iUnion_scalarSolutionMap (convex_polyConstraintSet hg) hf]
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ξ, hξ, hx⟩
    refine ⟨ξ, hξ, mem_wingSet_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
    simpa using hx
  · rintro ⟨ξ, hξ, hxw⟩
    obtain ⟨t, ht, hxt⟩ := mem_wingSet_iff.mp hxw
    have hseg : (1 - t) • ξ₀ + t • ξ ∈ Λ :=
      (convex_effectiveDomain hf hg hK) hξ₀ hξ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    exact ⟨(1 - t) • ξ₀ + t • ξ, hseg, hxt⟩

/-- **Remark `\label{rmk:core}` (two wings join any two points)**:
Any two weak Pareto solutions lie in two wings whose union is connected. -/
theorem rmk_core_two_wings {f : Fin m → MvPolynomial (Fin n) ℝ} (hf : ∀ i, IsConvexPoly (f i))
    {g : Fin s → MvPolynomial (Fin n) ℝ} (hg : ∀ j, IsConvexPoly (g j))
    (hK : (polyConstraintSet g).Nonempty)
    {ξ₀ : Fin m → ℝ} (hξ₀ : ξ₀ ∈ effectiveDomain (polyConstraintSet g) f)
    {x₁ x₂ : Fin n → ℝ}
    (hx₁ : x₁ ∈ Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x))
    (hx₂ : x₂ ∈ Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)) :
    ∃ ξ₁ ∈ effectiveDomain (polyConstraintSet g) f,
    ∃ ξ₂ ∈ effectiveDomain (polyConstraintSet g) f,
      x₁ ∈ wingSet (polyConstraintSet g) f ξ₀ ξ₁ ∧
      x₂ ∈ wingSet (polyConstraintSet g) f ξ₀ ξ₂ ∧
      IsConnected (wingSet (polyConstraintSet g) f ξ₀ ξ₁ ∪
        wingSet (polyConstraintSet g) f ξ₀ ξ₂) := by
  obtain ⟨heq, hwing⟩ := eq_corewing hf hg hK hξ₀
  rw [heq, mem_iUnion] at hx₁ hx₂
  obtain ⟨ξ₁, hx₁'⟩ := hx₁
  rw [mem_iUnion] at hx₁'
  obtain ⟨hξ₁, hxw₁⟩ := hx₁'
  obtain ⟨ξ₂, hx₂'⟩ := hx₂
  rw [mem_iUnion] at hx₂'
  obtain ⟨hξ₂, hxw₂⟩ := hx₂'
  obtain ⟨xStar, hxStar⟩ := hξ₀.2
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, hxw₁, hxw₂, ?_⟩
  exact (hwing ξ₁ hξ₁).2.union ⟨xStar, (hwing ξ₁ hξ₁).1 hxStar, (hwing ξ₂ hξ₂).1 hxStar⟩
    (hwing ξ₂ hξ₂).2

/-- **Theorem `\label{thm:main}` (connectedness, including empty-set convention)**:
For arbitrary convex polynomials `f_1, …, f_m` and `g_1, …, g_s` on `Fin n → ℝ`,
`Sol^w(K, f)` is preconnected (hence connected in the sense of Section 2, where `∅` is
connected by convention). -/
theorem thm_main_isPreconnected {f : Fin m → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i, IsConvexPoly (f i)) {g : Fin s → MvPolynomial (Fin n) ℝ}
    (hg : ∀ j, IsConvexPoly (g j)) :
    IsPreconnected
      (Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)) := by
  let K := polyConstraintSet g
  let S := Multiobjective.weakParetoSet K (fun x i ↦ polyEval (f i) x)
  by_cases hK : K.Nonempty
  · by_cases hΛ : (effectiveDomain K f).Nonempty
    · obtain ⟨ξ₀, hξ₀⟩ := hΛ
      obtain ⟨heq, hwing⟩ := eq_corewing hf hg hK hξ₀
      obtain ⟨xStar, hxStar⟩ := hξ₀.2
      have : Nonempty (effectiveDomain K f) := ⟨⟨ξ₀, hξ₀⟩⟩
      have hconn : IsConnected (⋃ ξ : effectiveDomain K f, wingSet K f ξ₀ ξ.1) :=
        isConnected_iUnion_of_common (fun ξ ↦ (hwing ξ.1 ξ.2).2)
          (fun ξ ↦ (hwing ξ.1 ξ.2).1 hxStar)
      have hunion : S = ⋃ ξ : effectiveDomain K f, wingSet K f ξ₀ ξ.1 := by
        dsimp only [S]; rw [heq]; ext x; simp [K]
      change IsPreconnected S
      rw [hunion]
      exact hconn.isPreconnected
    · rw [Set.not_nonempty_iff_eq_empty] at hΛ
      have hS_empty : S = ∅ := by
        dsimp only [S]
        rw [weakParetoSet_eq_iUnion_scalarSolutionMap (convex_polyConstraintSet hg) hf, hΛ]
        simp
      change IsPreconnected S
      rw [hS_empty]
      exact isPreconnected_empty
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    have hS_empty : S = ∅ := by
      ext x
      simp only [S, Multiobjective.mem_weakParetoSet_iff, Multiobjective.isWeaklyEfficient_iff,
        K, hK, mem_empty_iff_false, false_and]
    change IsPreconnected S
    rw [hS_empty]
    exact isPreconnected_empty

/-- **Theorem `\label{thm:main}` (full statement)**:
For arbitrary convex polynomials `f_1, …, f_m` and `g_1, …, g_s` on `Fin n → ℝ`, `Sol^w(K, f)` is
connected (`IsPreconnected`, and `IsConnected` when nonempty) and path-connected whenever it is
nonempty. -/
theorem thm_main {f : Fin m → MvPolynomial (Fin n) ℝ} (hf : ∀ i, IsConvexPoly (f i))
    {g : Fin s → MvPolynomial (Fin n) ℝ} (hg : ∀ j, IsConvexPoly (g j)) :
    IsPreconnected
      (Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)) ∧
    ((Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)).Nonempty →
      IsConnected
        (Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)) ∧
      IsPathConnected
        (Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x))) := by
  have hpre := thm_main_isPreconnected hf hg
  refine ⟨hpre, fun hne ↦ ?_⟩
  have hconn : IsConnected
      (Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)) :=
    ⟨hne, hpre⟩
  exact ⟨hconn, isPathConnected_of_isConnected_of_isSemialgebraic hconn
    (isSemialgebraic_weakParetoSet f g)⟩

/-- **Remark `\label{rmk:pareto}` (weak versus Pareto solutions)**:
Every minimizer of `f_ξ` for `ξ ∈ Λ ∩ ri Δ` (where `∀ i, 0 < ξ i`) is Pareto efficient, and for
`0 < m` the Pareto set `Sol(K, f)` is contained in `Sol^w(K, f)`. -/
theorem rmk_pareto_inclusions {f : Fin m → MvPolynomial (Fin n) ℝ}
    {g : Fin s → MvPolynomial (Fin n) ℝ} :
    (⋃ (ξ : Fin m → ℝ) (_ : ξ ∈ effectiveDomain (polyConstraintSet g) f) (_ : ∀ i, 0 < ξ i),
      scalarSolutionMap (polyConstraintSet g) f ξ) ⊆
        Multiobjective.paretoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x) ∧
    (0 < m →
      Multiobjective.paretoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x) ⊆
        Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)) := by
  refine ⟨?_, fun hm ↦ ?_⟩
  · intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨ξ, _, hξ_pos, hx_sol⟩ := hx
    rw [Multiobjective.mem_paretoSet_iff]
    refine Multiobjective.isEfficient_of_isMinOn_weightedObj hx_sol.1 hξ_pos fun y hyK ↦ ?_
    simpa only [polyEval_weightedPoly] using hx_sol.2 hyK
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    exact Multiobjective.paretoSet_subset_weakParetoSet _ _

/-- **Remark `\label{rmk:segment}` (Tikhonov norm estimate)**:
For `v(x) = (1 / 2) ∑_i x_i^2`, any hierarchical minimizer `z^* ∈ argmin_{W_0} v` satisfies
`∑_i (x_t)_i^2 ≤ ∑_i (z^*)_i^2` for all `t ∈ (0, 1)` and `x_t ∈ W_t`. -/
theorem rmk_segment_tikhonov {K : Set (Fin n → ℝ)} {u : MvPolynomial (Fin n) ℝ}
    {zStar wStar : Fin n → ℝ}
    (hzStar : zStar ∈ argminSet
      (bicriteriaSlice K u (∑ i : Fin n, (1 / 2 : ℝ) • (MvPolynomial.X i ^ 2)) 0)
      (polyEval (∑ i : Fin n, (1 / 2 : ℝ) • (MvPolynomial.X i ^ 2))))
    (hwStar : wStar ∈ argminSet
      (bicriteriaSlice K u (∑ i : Fin n, (1 / 2 : ℝ) • (MvPolynomial.X i ^ 2)) 1)
      (polyEval u))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {xt : Fin n → ℝ}
    (hxt : xt ∈ bicriteriaSlice K u (∑ i : Fin n, (1 / 2 : ℝ) • (MvPolynomial.X i ^ 2)) t) :
    ∑ i : Fin n, xt i ^ 2 ≤ ∑ i : Fin n, zStar i ^ 2 := by
  have hv := (lm_segment_bound hzStar hwStar ht hxt).1
  simp only [polyEval_def, map_sum, smul_eq_C_mul, map_mul, eval_C, map_pow, eval_X] at hv
  have h1 : (1 / 2 : ℝ) * ∑ i : Fin n, xt i ^ 2 = ∑ i : Fin n, (1 / 2 : ℝ) * xt i ^ 2 :=
    Finset.mul_sum _ _ _
  have h2 : (1 / 2 : ℝ) * ∑ i : Fin n, zStar i ^ 2 = ∑ i : Fin n, (1 / 2 : ℝ) * zStar i ^ 2 :=
    Finset.mul_sum _ _ _
  linarith

end MainTheorem

/-! ### Worked Examples from the Paper (`\label{eq:ex}`, `\label{rmk:D}`, `\label{ex:deg}`) -/

section WorkedExamples

/-- **Example `\label{eq:ex}` (`connected.tex:97-100`)**:
For `f_1(x) = x_1^2 + x_2^2`, `f_2(x) = (x_1 - 1)^2`, and `K = ℝ^2`, the weight `ξ = (0, 1)`
gives `Θ(ξ) = {x ∈ ℝ^2 | x_1 = 1}`, which is unbounded. -/
theorem ex_unbounded_theta :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, (MvPolynomial.X 0 - C 1) ^ 2]
    let g : Fin 0 → MvPolynomial (Fin 2) ℝ := Fin.elim0
    let ξ : Fin 2 → ℝ := ![0, 1]
    ξ ∈ Multiobjective.stdSimplexSet 2 ∧
    scalarSolutionMap (polyConstraintSet g) f ξ = {x : Fin 2 → ℝ | x 0 = 1} ∧
    ¬ Bornology.IsBounded (scalarSolutionMap (polyConstraintSet g) f ξ) := by
  intro f g ξ
  have hξ_mem : ξ ∈ Multiobjective.stdSimplexSet 2 := by
    rw [Multiobjective.mem_stdSimplexSet_iff]
    refine ⟨fun i ↦ ?_, by simp [ξ, Fin.sum_univ_two]⟩
    fin_cases i <;> simp [ξ]
  have hK_univ : polyConstraintSet g = Set.univ := by
    ext x; rw [polyConstraintSet_def]; simp
  have hΘ_eq : scalarSolutionMap (polyConstraintSet g) f ξ = {x : Fin 2 → ℝ | x 0 = 1} := by
    ext x
    simp only [scalarSolutionMap_def, mem_argminSet_iff, hK_univ, mem_univ, true_and,
      IsMinOn, IsMinFilter, Filter.eventually_principal, mem_ofPred_eq,
      polyEval_weightedPoly, Multiobjective.weightedObj_apply, Fin.sum_univ_two, ξ,
      Matrix.cons_val_zero, Matrix.cons_val_one, f]
    simp only [polyEval_def, map_add, map_sub, map_pow, eval_X, eval_C]
    constructor
    · intro hmin
      have h1 := hmin (![1, 0] : Fin 2 → ℝ) trivial
      simp only [Matrix.cons_val_zero] at h1
      have hsq : (x 0 - 1) ^ 2 ≤ 0 := by linarith
      have h0 : x 0 - 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      linarith
    · intro hx0 y _
      rw [hx0]
      nlinarith [sq_nonneg (y 0 - 1)]
  refine ⟨hξ_mem, hΘ_eq, ?_⟩
  rw [hΘ_eq]
  intro hbdd
  rw [Metric.isBounded_iff_subset_closedBall (![1, 0] : Fin 2 → ℝ)] at hbdd
  obtain ⟨R, hR⟩ := hbdd
  let y : Fin 2 → ℝ := ![1, max 0 R + 1]
  have hy_mem : y ∈ {x : Fin 2 → ℝ | x 0 = 1} := rfl
  have hy_ball := hR hy_mem
  rw [Metric.mem_closedBall] at hy_ball
  have hR0 : 0 ≤ R := dist_nonneg.trans hy_ball
  rw [dist_pi_le_iff hR0] at hy_ball
  have h1 := hy_ball 1
  simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq, sub_zero] at h1
  have hpos : 0 < max 0 R + 1 := by have := le_max_left (0 : ℝ) R; linarith
  rw [abs_of_pos hpos] at h1
  linarith [le_max_right (0 : ℝ) R]

/-- **Remark `\label{rmk:D}` (`connected.tex:238-240`)**:
For `K = {x ∈ ℝ^2 | x_1 ≥ 0}` and `u = v = x_2^2`, `D = {(d_1, 0) | d_1 ≥ 0}` is a pointed convex
cone that is not a subspace (`(1, 0) ∈ D` while `(-1, 0) ∉ D`). -/
theorem rmk_D_not_subspace :
    let g : Fin 1 → MvPolynomial (Fin 2) ℝ := ![-MvPolynomial.X 0]
    let u : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 ^ 2
    let D := commonConstancyCone (polyConstraintSet g) u u
    (![1, 0] : Fin 2 → ℝ) ∈ D ∧ (![-1, 0] : Fin 2 → ℝ) ∉ D := by
  intro g u D
  refine ⟨?_, ?_⟩
  · rw [mem_commonConstancyCone_iff]
    refine ⟨?_, fun x σ ↦ ?_, fun x σ ↦ ?_⟩
    · rw [Set.mem_recessionCone]
      intro x hx t ht j
      fin_cases j
      have hx0 : 0 ≤ x 0 := by
        have := hx 0
        simpa [g, polyEval_def, eval_X] using this
      have hx0' : 0 ≤ Matrix.vecHead x := hx0
      simp [g, polyEval_def, map_neg, eval_X]
      linarith
    · simp [u, polyEval_def, map_pow, eval_X]; rfl
    · simp [u, polyEval_def, map_pow, eval_X]; rfl
  · intro hmem
    rw [mem_commonConstancyCone_iff] at hmem
    have h1 := (Set.mem_recessionCone.mp hmem.1) (0 : Fin 2 → ℝ)
      (fun j ↦ by fin_cases j; simp [g, polyEval_def]) 1 zero_le_one 0
    simp [g, polyEval_def] at h1
    linarith

/-- **Example `\label{ex:deg}` and Remark `\label{rmk:relax}` (`connected.tex:431-454`)**:
For `K = {x ∈ ℝ^2 | x_2^2 - x_1 ≤ 0 ∧ x_2^2 - 1 ≤ 0}`, `u = x_2^2`, `v = (x_2 - 1)^2`, and
`d = (1, 0) ∈ D \ {0}`, we have `K ∩ H = {0}` while `π_H(K) = {0} × [-1, 1]`, the translate
`K + (1, 0)` is disjoint from `H`, and `W_{[0,1]} = {x ∈ ℝ^2 | 0 ≤ x_2 ≤ 1 ∧ x_2^2 ≤ x_1}`. -/
theorem ex_deg_quadratic_threshold :
    let g : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0, MvPolynomial.X 1 ^ 2 - C 1]
    let u : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 ^ 2
    let v : MvPolynomial (Fin 2) ℝ := (MvPolynomial.X 1 - C 1) ^ 2
    let d : Fin 2 → ℝ := ![1, 0]
    d ∈ commonConstancyCone (polyConstraintSet g) u v ∧
    polyConstraintSet g ∩ (orthHyperplane d : Set (Fin 2 → ℝ)) = {(0 : Fin 2 → ℝ)} ∧
    orthProj d '' polyConstraintSet g =
      {z : Fin 2 → ℝ | z 0 = 0 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1} ∧
    ((fun x : Fin 2 → ℝ ↦ x + d) '' polyConstraintSet g) ∩
      (orthHyperplane d : Set (Fin 2 → ℝ)) = ∅ ∧
    bicriteriaUnion (polyConstraintSet g) u v (Set.Icc 0 1) =
      {x : Fin 2 → ℝ | 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ^ 2 ≤ x 0} := by
  intro g u v d
  have hK_iff : ∀ x : Fin 2 → ℝ, x ∈ polyConstraintSet g ↔ x 1 ^ 2 ≤ x 0 ∧ x 1 ^ 2 ≤ 1 := by
    intro x
    simp only [mem_polyConstraintSet_iff, Fin.forall_fin_two, g, Matrix.cons_val_zero,
      Matrix.cons_val_one, polyEval_def, map_sub, map_pow, eval_X, eval_C, sub_nonpos]
  have hH_iff : ∀ x : Fin 2 → ℝ, x ∈ (orthHyperplane d : Set (Fin 2 → ℝ)) ↔ x 0 = 0 := by
    intro x
    rw [SetLike.mem_coe, mem_orthHyperplane_iff, euclidDot_def]
    simp [Fin.sum_univ_two, d]
  have hd_mem : d ∈ commonConstancyCone (polyConstraintSet g) u v := by
    rw [mem_commonConstancyCone_iff]
    refine ⟨?_, fun x σ ↦ ?_, fun x σ ↦ ?_⟩
    · rw [Set.mem_recessionCone]
      intro x hx t ht
      rw [hK_iff] at hx ⊢
      simp only [Pi.add_apply, Pi.smul_apply, d, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_one, mul_zero, add_zero]
      exact ⟨by linarith [hx.1], hx.2⟩
    · simp [u, polyEval_def, map_pow, eval_X, d]; rfl
    · simp [v, polyEval_def, map_pow, map_sub, eval_X, d]; rfl
  have hKH : polyConstraintSet g ∩ (orthHyperplane d : Set (Fin 2 → ℝ)) = {(0 : Fin 2 → ℝ)} := by
    ext x
    simp only [mem_inter_iff, hK_iff, hH_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx1, _⟩, hx0⟩
      rw [hx0] at hx1
      have hx1_0 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hx1 (sq_nonneg _))
      ext i; fin_cases i <;> simp [hx0, hx1_0]
    · rintro rfl; simp
  have hproj_K : orthProj d '' polyConstraintSet g =
      {z : Fin 2 → ℝ | z 0 = 0 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1} := by
    have hdd : euclidDot d d = 1 := by
      rw [euclidDot_def]; simp [Fin.sum_univ_two, d]
    ext z
    simp only [mem_image, hK_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨_, hx2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [orthProj_def, dirCoord_def, euclidDot_def, Fin.sum_univ_two, d]
      · have h1 : orthProj d x 1 = x 1 := by
          simp [orthProj_def, dirCoord_def, d]
        rw [h1]; nlinarith
      · have h1 : orthProj d x 1 = x 1 := by
          simp [orthProj_def, dirCoord_def, d]
        rw [h1]; nlinarith
    · rintro ⟨hz0, hz_lo, hz_hi⟩
      refine ⟨![z 1 ^ 2, z 1], ⟨by simp, by simp [abs_le.mpr ⟨hz_lo, hz_hi⟩]⟩, ?_⟩
      ext i
      fin_cases i
      · simp [orthProj_def, dirCoord_def, euclidDot_def, Fin.sum_univ_two, d, hz0]
      · simp [orthProj_def, dirCoord_def, d]
  have htrans_empty : ((fun x : Fin 2 → ℝ ↦ x + d) '' polyConstraintSet g) ∩
      (orthHyperplane d : Set (Fin 2 → ℝ)) = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_image, hK_iff, hH_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨x, ⟨hx1, _⟩, rfl⟩ h0
    simp only [Pi.add_apply, d, Matrix.cons_val_zero] at h0
    nlinarith [sq_nonneg (x 1)]
  have hW_eq : bicriteriaUnion (polyConstraintSet g) u v (Set.Icc 0 1) =
      {x : Fin 2 → ℝ | 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ^ 2 ≤ x 0} := by
    ext x
    simp only [mem_bicriteriaUnion_iff, mem_bicriteriaSlice_iff, hK_iff,
      IsMinOn, IsMinFilter, Filter.eventually_principal, mem_ofPred_eq,
      polyEval_bicriteriaPoly, u, v]
    simp only [polyEval_def, map_pow, map_sub, eval_X, eval_C]
    constructor
    · rintro ⟨t, ht, ⟨hx1, hx2⟩, hmin⟩
      have hmin_t := hmin (![1, t] : Fin 2 → ℝ) (by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hmin_t
      have hsq : (x 1 - t) ^ 2 ≤ 0 := by
        have hid : (1 - t) * x 1 ^ 2 + t * (x 1 - 1) ^ 2 -
            ((1 - t) * t ^ 2 + t * (t - 1) ^ 2) = (x 1 - t) ^ 2 := by ring
        linarith
      have hxt : x 1 = t := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
      rw [hxt]
      exact ⟨ht.1, ht.2, by rwa [← hxt]⟩
    · rintro ⟨hx1_lo, hx1_hi, hx0⟩
      refine ⟨x 1, ⟨hx1_lo, hx1_hi⟩, ⟨hx0, by nlinarith⟩, fun y _ ↦ ?_⟩
      have hid : (1 - x 1) * y 1 ^ 2 + x 1 * (y 1 - 1) ^ 2 -
          ((1 - x 1) * x 1 ^ 2 + x 1 * (x 1 - 1) ^ 2) = (y 1 - x 1) ^ 2 := by ring
      nlinarith [sq_nonneg (y 1 - x 1)]
  exact ⟨hd_mem, hKH, hproj_K, htrans_empty, hW_eq⟩

end WorkedExamples

end Papers.arxiv_2610_01029
