module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel de Carvalho, "On the Kolmogorov
   Superposition Theorem and Regular Means", arXiv:2601.09659, https://arxiv.org/abs/2601.09659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2601_09659.RegularMeans

/-!
# Supremum-Norm Continuity and Stability of Regular Means

This module formalizes Section 2.3 (`\label{continuity}`, Theorem 4) and Section 4.3
(Equation `\label{MVT}` and quantitative perturbation bounds) of Miguel de Carvalho,
*On the Kolmogorov Superposition Theorem and Regular Means* (`arXiv:2601.09659`), together with
the portfolio geometric-mean return identity and second-order mean-variance expansion in
Example 1.

## Main declarations

* `Papers.arxiv_2601_09659.regularMeanContinuousMap`: the regular mean `M_g` as an element of
  `C(A, ℝ)` for a subset `A ⊆ [a, b]^n` and regular generator `g` on `[a, b]`.
* `Papers.arxiv_2601_09659.regularMeanOfCMap`,
  `Papers.arxiv_2601_09659.regularMeanOfMonotoneCMap`,
  `Papers.arxiv_2601_09659.IsLipschitzStrictMonotone`,
  `Papers.arxiv_2601_09659.regularMeanOfLICMap`: the regular-mean operator `g ↦ M_g` on strictly
  increasing continuous generators, strictly monotone (increasing or decreasing) continuous
  generators, and Lipschitz strictly monotone generators `C_{LI}([a, b])`.
* `Papers.arxiv_2601_09659.continuous_regularMeanOfCMap`,
  `Papers.arxiv_2601_09659.continuous_regularMeanOfMonotoneCMap`,
  `Papers.arxiv_2601_09659.continuous_regularMeanOfLICMap`: **Theorem 4**,
  proving continuity of `g ↦ M_g` in the supremum norm on `C([a, b], ℝ) → C(A, ℝ)` for `a ≤ b`,
  both on all strictly monotone continuous generators and on `C_{LI}([a, b])`.
* `Papers.arxiv_2601_09659.HasLowerSlopeOn.dist_invOnSet_le`,
  `Papers.arxiv_2601_09659.invOnSet_sub_invOnSet_le_of_lowerSlope`,
  `Papers.arxiv_2601_09659.dist_invOnSet_le_of_lowerSlope`,
  `Papers.arxiv_2601_09659.dist_regularMeanContinuousMap_le_of_lowerSlope`: quantitative
  inverse-perturbation bound and `(L + m⁻¹) ‖g - h‖_∞` stability inequality from
  Section 4.3, together with the non-degenerate joint-hypothesis witness
  `Papers.arxiv_2601_09659.exists_lowerSlope_stability_witness`.
* `Papers.arxiv_2601_09659.not_hasLowerSlopeOn_and_not_lipschitzOnWith_invOnSet_cube`,
  `Papers.arxiv_2601_09659.sum_not_mem_image_Icc_witness`: formal witnesses for the
  lower-slope/inverse-Lipschitz omission in Section 4.3 and the omitted `1/n` normalization in
  Section 2.3.
* `Papers.arxiv_2601_09659.portfolio_wealth_eq_regularMean_log`,
  `Papers.arxiv_2601_09659.finiteMean_sub_half_sq_eq`: portfolio compound-return identity and
  mean-variance quadratic identity from Section 2.3, Example 1.

## Source correspondence

* Section 2.3, Theorem 4 (`\label{cont}`, `paper.tex:268-277`): `regularMeanContinuousMap`,
  `regularMeanOfCMap`, `regularMeanOfMonotoneCMap`, `IsLipschitzStrictMonotone`,
  `regularMeanOfLICMap`, `continuous_regularMeanOfCMap`, `continuous_regularMeanOfMonotoneCMap`,
  `continuous_regularMeanOfLICMap`, `sum_not_mem_image_Icc_witness`.
* Section 2.3, Example 1 (`paper.tex:282-307`): `portfolio_wealth_eq_regularMean_log`,
  `finiteMean_sub_half_sq_eq`.
* Section 4.3, Equation (`\label{MVT}`, `paper.tex:482-503`): `HasLowerSlopeOn`,
  `HasLowerSlopeOn.dist_invOnSet_le`, `invOnSet_sub_invOnSet_le_of_lowerSlope`,
  `dist_invOnSet_le_of_lowerSlope`, `dist_regularMeanContinuousMap_le_of_lowerSlope`,
  `exists_lowerSlope_stability_witness`,
  `not_hasLowerSlopeOn_and_not_lipschitzOnWith_invOnSet_cube`.

## Formalization notes

In Section 2.3 (`\label{cont}`, `paper.tex:276`), the displayed formula for `M_g(x)` omits the
`1/n` factor inside `g⁻¹(...)` (restored in Section 4.3 via `Gᵢ = g(xᵢ)/n` at `paper.tex:491`);
`sum_not_mem_image_Icc_witness` confirms that the unnormalized sum leaves `id '' [1, 2]` at
`(2, 2)` while `regularMean` equals `2 ∈ [1, 2]`. Moreover, Section 4.3 (`paper.tex:483-489`)
treats `g⁻¹ ∈ C_{LI}(B)` and positive lower slope `m ≠ 0` as automatic for every `g ∈ C_{LI}(B)`
without assuming differentiability or a positive lower-slope bound;
`not_hasLowerSlopeOn_and_not_lipschitzOnWith_invOnSet_cube` refutes both properties for
`g(t) = t^3` on `[0, 1]`. Here Theorem 4 (`continuous_regularMeanOfMonotoneCMap` and
`continuous_regularMeanOfLICMap`) holds unconditionally for all `a ≤ b` and strictly monotone
(increasing or decreasing) continuous generators on `[a, b]`, while
`dist_regularMeanContinuousMap_le_of_lowerSlope` establishes `(L + m⁻¹) ‖g - h‖_∞` for any
Lipschitz constant `L` of `Real.invOnSet (extendIcc hab g.1) (Set.Icc a b)` on `g '' [a, b]` and
any lower slope `m > 0` of `g` on `[a, b]`.
-/

public section

namespace Papers.arxiv_2601_09659

open Filter Finset Set
open scoped NNReal Topology

/-! ### 1. Regular Means in `C(A, ℝ)` and Generator Extension -/

/-- The regular mean `M_g` as a continuous function in `C(A, ℝ)` on any subset
`A ⊆ [a, b]^n`. -/
noncomputable def regularMeanContinuousMap {a b : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : A ⊆ tupleDomain (Set.Icc a b) n) {g : ℝ → ℝ}
    (hg : IsRegularGenerator (Set.Icc a b) g) : C(A, ℝ) where
  toFun x := regularMean (Set.Icc a b) g n x.1
  continuous_toFun :=
    ((isRegularMeanAxioms_regularMean hg).continuousOn n).comp_continuous
      continuous_subtype_val (fun x ↦ hA x.2)

@[simp]
theorem regularMeanContinuousMap_apply {a b : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : A ⊆ tupleDomain (Set.Icc a b) n) {g : ℝ → ℝ}
    (hg : IsRegularGenerator (Set.Icc a b) g) (x : A) :
    regularMeanContinuousMap hA hg x = regularMean (Set.Icc a b) g n x.1 := by
  rw [regularMeanContinuousMap]
  rfl

/-- Clamping extension of a function `g : C(Set.Icc a b, ℝ)` (`a ≤ b`) to all of `ℝ`. -/
@[expose] def extendIcc {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) (x : ℝ) : ℝ :=
  g ⟨max a (min b x), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩

theorem extendIcc_apply {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) (x : ℝ) :
    extendIcc hab g x = g ⟨max a (min b x), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩ :=
  rfl

theorem extendIcc_eq_of_mem {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    extendIcc hab g x = g ⟨x, hx⟩ := by
  dsimp [extendIcc]
  congr 1
  ext
  simp [min_eq_right hx.2, max_eq_right hx.1]

/-- Any strictly increasing continuous function on `[a, b]` (`a ≤ b`) extends via `extendIcc`
to a regular generator on `[a, b]`. -/
theorem isRegularGenerator_extendIcc {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ))
    (hg : StrictMono g) :
    IsRegularGenerator (Set.Icc a b) (extendIcc hab g) := by
  refine IsRegularGenerator.mk' Set.ordConnected_Icc ⟨a, Set.left_mem_Icc.mpr hab⟩ ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    convert g.continuous using 1
    ext ⟨x, hx⟩
    exact extendIcc_eq_of_mem hab g hx
  · refine Or.inl fun x hx y hy hlt ↦ ?_
    rw [extendIcc_eq_of_mem hab g hx, extendIcc_eq_of_mem hab g hy]
    exact hg hlt

/-- Any strictly monotone (increasing or decreasing) continuous function on `[a, b]` (`a ≤ b`)
extends via `extendIcc` to a regular generator on `[a, b]`. -/
theorem isRegularGenerator_extendIcc_of_strictMono_or_anti {a b : ℝ} (hab : a ≤ b)
    (g : C(Set.Icc a b, ℝ)) (hg : StrictMono g ∨ StrictAnti g) :
    IsRegularGenerator (Set.Icc a b) (extendIcc hab g) := by
  rcases hg with hmono | hanti
  · exact isRegularGenerator_extendIcc hab g hmono
  · refine IsRegularGenerator.mk' Set.ordConnected_Icc ⟨a, Set.left_mem_Icc.mpr hab⟩ ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      ext ⟨x, hx⟩
      exact extendIcc_eq_of_mem hab g hx
    · refine Or.inr fun x hx y hy hlt ↦ ?_
      rw [extendIcc_eq_of_mem hab g hx, extendIcc_eq_of_mem hab g hy]
      exact hanti hlt

/-- The regular-mean operator `g ↦ M_g` from strictly increasing continuous generators on
`[a, b]` (`{g : C(Set.Icc a b, ℝ) // StrictMono g}`) to `C(A, ℝ)`. -/
noncomputable def regularMeanOfCMap {a b : ℝ} (hab : a ≤ b) {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : A ⊆ tupleDomain (Set.Icc a b) n)
    (g : {g : C(Set.Icc a b, ℝ) // StrictMono g}) : C(A, ℝ) :=
  regularMeanContinuousMap hA (isRegularGenerator_extendIcc hab g.1 g.2)

@[simp]
theorem regularMeanOfCMap_apply {a b : ℝ} (hab : a ≤ b) {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : A ⊆ tupleDomain (Set.Icc a b) n)
    (g : {g : C(Set.Icc a b, ℝ) // StrictMono g}) (x : A) :
    regularMeanOfCMap hab hA g x = regularMean (Set.Icc a b) (extendIcc hab g.1) n x.1 :=
  regularMeanContinuousMap_apply hA (isRegularGenerator_extendIcc hab g.1 g.2) x

/-- The regular-mean operator `g ↦ M_g` from strictly monotone (increasing or decreasing)
continuous generators on `[a, b]` to `C(A, ℝ)`. -/
noncomputable def regularMeanOfMonotoneCMap {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : A ⊆ tupleDomain (Set.Icc a b) n)
    (g : {g : C(Set.Icc a b, ℝ) // StrictMono g ∨ StrictAnti g}) : C(A, ℝ) :=
  regularMeanContinuousMap hA (isRegularGenerator_extendIcc_of_strictMono_or_anti hab g.1 g.2)

@[simp]
theorem regularMeanOfMonotoneCMap_apply {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : A ⊆ tupleDomain (Set.Icc a b) n)
    (g : {g : C(Set.Icc a b, ℝ) // StrictMono g ∨ StrictAnti g}) (x : A) :
    regularMeanOfMonotoneCMap hab hA g x =
      regularMean (Set.Icc a b) (extendIcc hab g.1) n x.1 :=
  regularMeanContinuousMap_apply hA
    (isRegularGenerator_extendIcc_of_strictMono_or_anti hab g.1 g.2) x

/-- Predicate characterizing the space `C_{LI}([a, b])` of Lipschitz continuous, strictly
monotone (increasing or decreasing) functions on `[a, b]`. -/
def IsLipschitzStrictMonotone {a b : ℝ} (g : C(Set.Icc a b, ℝ)) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K g) ∧ (StrictMono g ∨ StrictAnti g)

theorem isLipschitzStrictMonotone_def {a b : ℝ} (g : C(Set.Icc a b, ℝ)) :
    IsLipschitzStrictMonotone g ↔
      (∃ K : ℝ≥0, LipschitzWith K g) ∧ (StrictMono g ∨ StrictAnti g) := by
  rw [IsLipschitzStrictMonotone]

theorem IsLipschitzStrictMonotone.exists_lipschitzWith {a b : ℝ} {g : C(Set.Icc a b, ℝ)}
    (hg : IsLipschitzStrictMonotone g) : ∃ K : ℝ≥0, LipschitzWith K g :=
  (isLipschitzStrictMonotone_def g).mp hg |>.1

theorem IsLipschitzStrictMonotone.strictMonoOrAnti {a b : ℝ} {g : C(Set.Icc a b, ℝ)}
    (hg : IsLipschitzStrictMonotone g) : StrictMono g ∨ StrictAnti g :=
  (isLipschitzStrictMonotone_def g).mp hg |>.2

/-- The identity map on `[a, b]` belongs to `C_{LI}([a, b])` (with Lipschitz constant `1`),
establishing non-emptiness of the domain of `regularMeanOfLICMap`. -/
theorem isLipschitzStrictMonotone_subtype_val (a b : ℝ) :
    IsLipschitzStrictMonotone (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ)) :=
  ⟨⟨1, fun _ _ ↦ by rw [ENNReal.coe_one, one_mul]; exact le_rfl⟩, Or.inl fun _ _ hlt ↦ hlt⟩

/-- The regular-mean operator `g ↦ M_g` on the space `C_{LI}([a, b])` of Lipschitz strictly
monotone continuous generators on `[a, b]`. -/
noncomputable def regularMeanOfLICMap {a b : ℝ} (hab : a ≤ b) {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : A ⊆ tupleDomain (Set.Icc a b) n)
    (g : {g : C(Set.Icc a b, ℝ) // IsLipschitzStrictMonotone g}) : C(A, ℝ) :=
  regularMeanOfMonotoneCMap hab hA ⟨g.1, g.2.strictMonoOrAnti⟩

@[simp]
theorem regularMeanOfLICMap_apply {a b : ℝ} (hab : a ≤ b) {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : A ⊆ tupleDomain (Set.Icc a b) n)
    (g : {g : C(Set.Icc a b, ℝ) // IsLipschitzStrictMonotone g}) (x : A) :
    regularMeanOfLICMap hab hA g x = regularMean (Set.Icc a b) (extendIcc hab g.1) n x.1 :=
  regularMeanOfMonotoneCMap_apply hab hA ⟨g.1, g.2.strictMonoOrAnti⟩ x

/-! ### 2. Continuity in the Supremum Norm -/

private lemma regularMeanContinuousMap_eq_const_of_eq {a : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin n → ℝ)} (hA : A ⊆ tupleDomain (Set.Icc a a) n) {g : ℝ → ℝ}
    (hg : IsRegularGenerator (Set.Icc a a) g) :
    regularMeanContinuousMap hA hg = ContinuousMap.const A a := by
  ext x
  rw [regularMeanContinuousMap_apply, ContinuousMap.const_apply]
  have hz := regularMean_mem hg hn (hA x.2)
  exact le_antisymm hz.2 hz.1

private lemma continuous_regularMeanOfCMap_lt {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin n → ℝ)} [CompactSpace A] (hA : A ⊆ tupleDomain (Set.Icc a b) n) :
    Continuous (regularMeanOfCMap hab.le hA) := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [Metric.continuous_iff]
  intro g₀ ε hε
  set η := ε / 2
  have hη : 0 < η := half_pos hε
  -- Step 1: Uniform right-step lower bound `δ₁ > 0` for `g₀` on `{t ∈ [a, b] | t + η ≤ b}`.
  have hstepR : ∃ δ₁ > 0, ∀ t ∈ Set.Icc a b, t + η ≤ b →
      extendIcc hab.le g₀.1 t + δ₁ ≤ extendIcc hab.le g₀.1 (t + η) := by
    let S₁ : Set (Set.Icc a b) := {t | t.1 + η ≤ b}
    have hS₁_closed : IsClosed S₁ :=
      isClosed_le (continuous_subtype_val.add continuous_const) continuous_const
    have hS₁_comp : IsCompact S₁ := hS₁_closed.isCompact
    by_cases hS₁_ne : S₁.Nonempty
    · let φ₁ : Set.Icc a b → ℝ := fun t ↦
        extendIcc hab.le g₀.1 (t.1 + η) - extendIcc hab.le g₀.1 t.1
      have hφ₁_cont : Continuous φ₁ := by
        have h1 : Continuous (fun t : Set.Icc a b ↦ extendIcc hab.le g₀.1 (t.1 + η)) :=
          g₀.1.continuous.comp (Continuous.subtype_mk
            (continuous_const.max
              (continuous_const.min (continuous_subtype_val.add continuous_const))) _)
        have h2 : Continuous (fun t : Set.Icc a b ↦ extendIcc hab.le g₀.1 t.1) := by
          convert g₀.1.continuous using 1
          ext t
          exact extendIcc_eq_of_mem hab.le g₀.1 t.2
        exact h1.sub h2
      obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS₁_comp.exists_isMinOn hS₁_ne hφ₁_cont.continuousOn
      have hφ₁_pos : 0 < φ₁ t₀ := by
        dsimp [φ₁]
        have ht₀_plus : t₀.1 + η ∈ Set.Icc a b := ⟨by linarith [t₀.2.1], ht₀_mem⟩
        rw [extendIcc_eq_of_mem hab.le g₀.1 ht₀_plus, extendIcc_eq_of_mem hab.le g₀.1 t₀.2]
        exact sub_pos.mpr (g₀.2 (Subtype.mk_lt_mk.mpr (by linarith)))
      refine ⟨φ₁ t₀, hφ₁_pos, fun t ht htη ↦ ?_⟩
      have hle := ht₀_min (show (⟨t, ht⟩ : Set.Icc a b) ∈ S₁ from htη)
      dsimp [φ₁] at hle
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS₁_ne
      refine ⟨1, zero_lt_one, fun t ht htη ↦ False.elim ?_⟩
      have hmem : (⟨t, ht⟩ : Set.Icc a b) ∈ S₁ := htη
      rw [hS₁_ne] at hmem
      exact hmem
  -- Step 2: Uniform left-step lower bound `δ₂ > 0` for `g₀` on `{t ∈ [a, b] | a + η ≤ t}`.
  have hstepL : ∃ δ₂ > 0, ∀ t ∈ Set.Icc a b, a + η ≤ t →
      extendIcc hab.le g₀.1 (t - η) + δ₂ ≤ extendIcc hab.le g₀.1 t := by
    let S₂ : Set (Set.Icc a b) := {t | a + η ≤ t.1}
    have hS₂_closed : IsClosed S₂ :=
      isClosed_le continuous_const continuous_subtype_val
    have hS₂_comp : IsCompact S₂ := hS₂_closed.isCompact
    by_cases hS₂_ne : S₂.Nonempty
    · let φ₂ : Set.Icc a b → ℝ := fun t ↦
        extendIcc hab.le g₀.1 t.1 - extendIcc hab.le g₀.1 (t.1 - η)
      have hφ₂_cont : Continuous φ₂ := by
        have h1 : Continuous (fun t : Set.Icc a b ↦ extendIcc hab.le g₀.1 t.1) := by
          convert g₀.1.continuous using 1
          ext t
          exact extendIcc_eq_of_mem hab.le g₀.1 t.2
        have h2 : Continuous (fun t : Set.Icc a b ↦ extendIcc hab.le g₀.1 (t.1 - η)) :=
          g₀.1.continuous.comp (Continuous.subtype_mk
            (continuous_const.max
              (continuous_const.min (continuous_subtype_val.sub continuous_const))) _)
        exact h1.sub h2
      obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS₂_comp.exists_isMinOn hS₂_ne hφ₂_cont.continuousOn
      have hφ₂_pos : 0 < φ₂ t₀ := by
        dsimp [φ₂]
        have ht₀_minus : t₀.1 - η ∈ Set.Icc a b :=
          ⟨by linarith [show a + η ≤ t₀.1 from ht₀_mem], by linarith [t₀.2.2]⟩
        rw [extendIcc_eq_of_mem hab.le g₀.1 t₀.2, extendIcc_eq_of_mem hab.le g₀.1 ht₀_minus]
        exact sub_pos.mpr (g₀.2 (Subtype.mk_lt_mk.mpr (by linarith)))
      refine ⟨φ₂ t₀, hφ₂_pos, fun t ht htη ↦ ?_⟩
      have hle := ht₀_min (show (⟨t, ht⟩ : Set.Icc a b) ∈ S₂ from htη)
      dsimp [φ₂] at hle
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS₂_ne
      refine ⟨1, zero_lt_one, fun t ht htη ↦ False.elim ?_⟩
      have hmem : (⟨t, ht⟩ : Set.Icc a b) ∈ S₂ := htη
      rw [hS₂_ne] at hmem
      exact hmem
  rcases hstepR with ⟨δ₁, hδ₁, hR⟩
  rcases hstepL with ⟨δ₂, hδ₂, hL⟩
  refine ⟨min δ₁ δ₂ / 2, half_pos (lt_min hδ₁ hδ₂), fun g hg_dist ↦ ?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le hη.le).mpr fun x ↦ ?_) (half_lt_self hε)
  have hg₀_gen := isRegularGenerator_extendIcc hab.le g₀.1 g₀.2
  have hg_gen := isRegularGenerator_extendIcc hab.le g.1 g.2
  set z := regularMean (Set.Icc a b) (extendIcc hab.le g₀.1) n x.1
  set w := regularMean (Set.Icc a b) (extendIcc hab.le g.1) n x.1
  have hz_mem : z ∈ Set.Icc a b := regularMean_mem hg₀_gen hn (hA x.2)
  have hw_mem : w ∈ Set.Icc a b := regularMean_mem hg_gen hn (hA x.2)
  have hpt (t : ℝ) (ht : t ∈ Set.Icc a b) :
      |extendIcc hab.le g.1 t - extendIcc hab.le g₀.1 t| < min δ₁ δ₂ / 2 := by
    rw [extendIcc_eq_of_mem hab.le g.1 ht, extendIcc_eq_of_mem hab.le g₀.1 ht]
    have hnorm : ‖g.1 - g₀.1‖ < min δ₁ δ₂ / 2 := by
      rw [← dist_eq_norm]
      exact hg_dist
    exact (ContinuousMap.norm_coe_le_norm (g.1 - g₀.1) ⟨t, ht⟩).trans_lt hnorm
  have hmean_diff : |extendIcc hab.le g.1 w - extendIcc hab.le g₀.1 z| < min δ₁ δ₂ / 2 := by
    rw [apply_regularMean hg_gen hn (hA x.2), apply_regularMean hg₀_gen hn (hA x.2)]
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div, div_lt_iff₀ hn_pos]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    calc
      |∑ i : Fin n, (extendIcc hab.le g.1 (x.1 i) - extendIcc hab.le g₀.1 (x.1 i))|
          ≤ ∑ i : Fin n, |extendIcc hab.le g.1 (x.1 i) - extendIcc hab.le g₀.1 (x.1 i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _i : Fin n, (min δ₁ δ₂ / 2) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          hpt (x.1 i) (mem_tupleDomain_iff.mp (hA x.2) i)
      _ = (min δ₁ δ₂ / 2) * (n : ℝ) := by simp [mul_comm]
  have hwu : w - z < η := by
    by_contra! hge
    have hzη_mem : z + η ∈ Set.Icc a b := ⟨by linarith [hz_mem.1], by linarith [hw_mem.2]⟩
    have hgw_ge : extendIcc hab.le g.1 (z + η) ≤ extendIcc hab.le g.1 w :=
      (isRegularGenerator_extendIcc hab.le g.1 g.2).strictMonoOrAnti.resolve_right
        (fun hanti ↦ absurd (hanti hz_mem hzη_mem (by linarith))
          (not_lt.mpr (by
            rw [extendIcc_eq_of_mem hab.le g.1 hz_mem, extendIcc_eq_of_mem hab.le g.1 hzη_mem]
            exact (g.2 (Subtype.mk_lt_mk.mpr (by linarith))).le)))
        |>.monotoneOn hzη_mem hw_mem (by linarith)
    have h1 := abs_lt.mp (hpt (z + η) hzη_mem)
    have h2 := abs_lt.mp hmean_diff
    have h3 := hR z hz_mem (by linarith [hw_mem.2])
    have hmin1 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    linarith
  have hwl : z - w < η := by
    by_contra! hge
    have hzη_mem : z - η ∈ Set.Icc a b := ⟨by linarith [hw_mem.1], by linarith [hz_mem.2]⟩
    have hgw_le : extendIcc hab.le g.1 w ≤ extendIcc hab.le g.1 (z - η) :=
      (isRegularGenerator_extendIcc hab.le g.1 g.2).strictMonoOrAnti.resolve_right
        (fun hanti ↦ absurd (hanti hzη_mem hz_mem (by linarith))
          (not_lt.mpr (by
            rw [extendIcc_eq_of_mem hab.le g.1 hzη_mem, extendIcc_eq_of_mem hab.le g.1 hz_mem]
            exact (g.2 (Subtype.mk_lt_mk.mpr (by linarith))).le)))
        |>.monotoneOn hw_mem hzη_mem (by linarith)
    have h1 := abs_lt.mp (hpt (z - η) hzη_mem)
    have h2 := abs_lt.mp hmean_diff
    have h3 := hL z hz_mem (by linarith [hw_mem.1])
    have hmin2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    linarith
  rw [Real.dist_eq, regularMeanOfCMap, regularMeanOfCMap, regularMeanContinuousMap_apply,
    regularMeanContinuousMap_apply]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On any compact domain `A ⊆ [a, b]^n` (`a ≤ b`, `1 ≤ n`), the regular-mean operator `g ↦ M_g`
on strictly increasing generators is continuous with respect to the supremum norms on
`C([a, b], ℝ)` and `C(A, ℝ)`. -/
theorem continuous_regularMeanOfCMap {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin n → ℝ)} [CompactSpace A] (hA : A ⊆ tupleDomain (Set.Icc a b) n) :
    Continuous (regularMeanOfCMap hab hA) := by
  rcases lt_or_eq_of_le hab with hab_lt | rfl
  · exact continuous_regularMeanOfCMap_lt hab_lt hn hA
  · have hconst : regularMeanOfCMap hab hA = fun _ ↦ ContinuousMap.const A a := by
      funext g
      exact regularMeanContinuousMap_eq_const_of_eq hn hA (isRegularGenerator_extendIcc hab g.1 g.2)
    rw [hconst]
    exact continuous_const

private lemma continuousAt_regularMeanOfMonotoneCMap_of_strictMono {a b : ℝ} (hab : a < b)
    {n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ℝ)} [CompactSpace A]
    (hA : A ⊆ tupleDomain (Set.Icc a b) n)
    (g₀ : {g : C(Set.Icc a b, ℝ) // StrictMono g ∨ StrictAnti g}) (hg₀ : StrictMono g₀.1) :
    ContinuousAt (regularMeanOfMonotoneCMap hab.le hA) g₀ := by
  classical
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  let b₀ : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩
  have ha₀b₀ : a₀ < b₀ := Subtype.mk_lt_mk.mpr hab
  let δ : ℝ := (g₀.1 b₀ - g₀.1 a₀) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (hg₀ ha₀b₀))
  have hball_mono : ∀ g : {g : C(Set.Icc a b, ℝ) // StrictMono g ∨ StrictAnti g},
      dist g g₀ < δ → StrictMono g.1 := by
    intro g hg_dist
    have : Nonempty (Set.Icc a b) := ⟨a₀⟩
    have hlt : ∀ t : Set.Icc a b, dist (g.1 t) (g₀.1 t) < δ :=
      (ContinuousMap.dist_lt_iff_of_nonempty (α := Set.Icc a b) (β := ℝ)).mp hg_dist
    have hga : g.1 a₀ < g₀.1 a₀ + δ := by
      have h1 := abs_lt.mp (Real.dist_eq (g.1 a₀) (g₀.1 a₀) ▸ hlt a₀)
      linarith
    have hgb : g₀.1 b₀ - δ < g.1 b₀ := by
      have h2 := abs_lt.mp (Real.dist_eq (g.1 b₀) (g₀.1 b₀) ▸ hlt b₀)
      linarith
    have hgab : g.1 a₀ < g.1 b₀ := by
      dsimp [δ] at hga hgb
      linarith
    rcases g.2 with hmono | hanti
    · exact hmono
    · exact False.elim (not_lt_of_gt (hanti ha₀b₀) hgab)
  let proj : {g : C(Set.Icc a b, ℝ) // StrictMono g ∨ StrictAnti g} →
      {f : C(Set.Icc a b, ℝ) // StrictMono f} :=
    fun g ↦ if h : StrictMono g.1 then ⟨g.1, h⟩ else ⟨g₀.1, hg₀⟩
  have hproj_cont : ContinuousAt proj g₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min ε δ, lt_min hε hδ, fun {g} hg_dist ↦ ?_⟩
    have hg_mono : StrictMono g.1 := hball_mono g (lt_of_lt_of_le hg_dist (min_le_right _ _))
    have hpg : proj g = ⟨g.1, hg_mono⟩ := by
      dsimp [proj]
      split_ifs
      rfl
    have hpg₀ : proj g₀ = ⟨g₀.1, hg₀⟩ := by
      dsimp [proj]
      split_ifs
      rfl
    rw [hpg, hpg₀]
    exact lt_of_lt_of_le hg_dist (min_le_left _ _)
  have hev : regularMeanOfMonotoneCMap hab.le hA =ᶠ[𝓝 g₀]
      (regularMeanOfCMap hab.le hA ∘ proj) := by
    filter_upwards [Metric.ball_mem_nhds g₀ hδ] with g hg_mem
    have hg_mono : StrictMono g.1 := hball_mono g (Metric.mem_ball.mp hg_mem)
    have hpg : proj g = ⟨g.1, hg_mono⟩ := by
      dsimp [proj]
      split_ifs
      rfl
    ext x
    simp only [Function.comp_apply, regularMeanOfMonotoneCMap_apply, hpg,
      regularMeanOfCMap_apply]
  have hcomp := (continuous_regularMeanOfCMap hab.le hn hA).continuousAt.comp hproj_cont
  exact hcomp.congr_of_eventuallyEq hev

/-- On any compact domain `A ⊆ [a, b]^n` (`a ≤ b`, `1 ≤ n`), the regular-mean operator `g ↦ M_g`
on strictly monotone generators is continuous with respect to the supremum norms on
`{g : C([a, b], ℝ) // StrictMono g ∨ StrictAnti g}` and `C(A, ℝ)`. -/
theorem continuous_regularMeanOfMonotoneCMap {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin n → ℝ)} [CompactSpace A] (hA : A ⊆ tupleDomain (Set.Icc a b) n) :
    Continuous (regularMeanOfMonotoneCMap hab hA) := by
  rcases lt_or_eq_of_le hab with hab_lt | rfl
  · rw [continuous_iff_continuousAt]
    intro g₀
    rcases g₀.2 with hg₀ | hg₀
    · exact continuousAt_regularMeanOfMonotoneCMap_of_strictMono hab_lt hn hA g₀ hg₀
    · let negMap : {g : C(Set.Icc a b, ℝ) // StrictMono g ∨ StrictAnti g} →
          {g : C(Set.Icc a b, ℝ) // StrictMono g ∨ StrictAnti g} :=
        fun g ↦ ⟨-g.1, g.2.symm.elim (fun h ↦ Or.inl h.neg) (fun h ↦ Or.inr h.neg)⟩
      have hneg_cont : Continuous negMap :=
        (continuous_neg.comp continuous_subtype_val).subtype_mk _
      have heq : regularMeanOfMonotoneCMap hab_lt.le hA ∘ negMap =
          regularMeanOfMonotoneCMap hab_lt.le hA := by
        funext g
        ext x
        simp only [Function.comp_apply, regularMeanOfMonotoneCMap_apply]
        have hext : extendIcc hab_lt.le (-g.1) = fun t ↦ -extendIcc hab_lt.le g.1 t := by
          ext t
          rfl
        rw [hext, regularMean_neg_gen
          (isRegularGenerator_extendIcc_of_strictMono_or_anti hab_lt.le g.1 g.2) n (hA x.2)]
      have hat : ContinuousAt (regularMeanOfMonotoneCMap hab_lt.le hA) (negMap g₀) :=
        continuousAt_regularMeanOfMonotoneCMap_of_strictMono hab_lt hn hA (negMap g₀) hg₀.neg
      have hcomp := hat.comp hneg_cont.continuousAt
      rwa [heq] at hcomp
  · have hconst : regularMeanOfMonotoneCMap hab hA = fun _ ↦ ContinuousMap.const A a := by
      funext g
      exact regularMeanContinuousMap_eq_const_of_eq hn hA
        (isRegularGenerator_extendIcc_of_strictMono_or_anti hab g.1 g.2)
    rw [hconst]
    exact continuous_const

/-- On any compact domain `A ⊆ [a, b]^n` (`a ≤ b`, `1 ≤ n`), the regular-mean operator
`M : C_{LI}([a, b]) → C(A, ℝ)` on Lipschitz strictly monotone generators is continuous with
respect to the supremum norms. -/
theorem continuous_regularMeanOfLICMap {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin n → ℝ)} [CompactSpace A] (hA : A ⊆ tupleDomain (Set.Icc a b) n) :
    Continuous (regularMeanOfLICMap hab hA) :=
  (continuous_regularMeanOfMonotoneCMap hab hn hA).comp
    (continuous_subtype_val.subtype_mk _)

/-! ### 3. Quantitative Perturbation Bounds and Portfolio Identities -/

/-- A function `g : ℝ → ℝ` has positive lower slope `m > 0` on `Ω` if `m * (v - u) ≤ g v - g u`
for all `u ≤ v` in `Ω`. -/
def HasLowerSlopeOn (Ω : Set ℝ) (g : ℝ → ℝ) (m : ℝ) : Prop :=
  0 < m ∧ ∀ u ∈ Ω, ∀ v ∈ Ω, u ≤ v → m * (v - u) ≤ g v - g u

/-- The identity function on any `Ω ⊆ ℝ` has positive lower slope `1`. -/
theorem hasLowerSlopeOn_id (Ω : Set ℝ) : HasLowerSlopeOn Ω id 1 :=
  ⟨zero_lt_one, fun _ _ _ _ _ ↦ by simp⟩

/-- A function with positive lower slope on `Ω` is strictly increasing on `Ω`. -/
theorem HasLowerSlopeOn.strictMonoOn {Ω : Set ℝ} {g : ℝ → ℝ} {m : ℝ}
    (hg : HasLowerSlopeOn Ω g m) : StrictMonoOn g Ω := by
  intro u hu v hv huv
  have h := hg.2 u hu v hv huv.le
  have : 0 < m * (v - u) := mul_pos hg.1 (sub_pos.mpr huv)
  linarith

/-- If `g` has positive lower slope `m > 0` on `Ω`, then `Real.invOnSet g Ω` is `m⁻¹`-Lipschitz
on `g '' Ω`. -/
theorem HasLowerSlopeOn.dist_invOnSet_le {Ω : Set ℝ} {g : ℝ → ℝ} {m : ℝ}
    (hg : HasLowerSlopeOn Ω g m) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ g '' Ω) (hy₂ : y₂ ∈ g '' Ω) :
    |Real.invOnSet g Ω y₁ - Real.invOnSet g Ω y₂| ≤ m⁻¹ * |y₁ - y₂| := by
  set x₁ := Real.invOnSet g Ω y₁
  set x₂ := Real.invOnSet g Ω y₂
  have hx₁ : x₁ ∈ Ω := Real.invOnSet_mem_of_mem_image hy₁
  have hx₂ : x₂ ∈ Ω := Real.invOnSet_mem_of_mem_image hy₂
  rcases le_total x₁ x₂ with hle | hge
  · have hslope := hg.2 x₁ hx₁ x₂ hx₂ hle
    have hnonneg : 0 ≤ m * (x₂ - x₁) := mul_nonneg hg.1.le (sub_nonneg.mpr hle)
    rw [Real.apply_invOnSet_of_mem_image hy₁, Real.apply_invOnSet_of_mem_image hy₂] at hslope
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (by linarith)]
    rw [inv_mul_eq_div, le_div_iff₀ hg.1]
    linarith
  · have hslope := hg.2 x₂ hx₂ x₁ hx₁ hge
    have hnonneg : 0 ≤ m * (x₁ - x₂) := mul_nonneg hg.1.le (sub_nonneg.mpr hge)
    rw [Real.apply_invOnSet_of_mem_image hy₁, Real.apply_invOnSet_of_mem_image hy₂] at hslope
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (by linarith)]
    rw [inv_mul_eq_div, le_div_iff₀ hg.1]
    linarith

/-- If `g` and `h` both have positive lower slope `m > 0` on `Ω` and `sup_{t ∈ Ω} |g t - h t| ≤ D`,
then for any `y ∈ (g '' Ω) ∩ (h '' Ω)`, `|Real.invOnSet g Ω y - Real.invOnSet h Ω y| ≤ m⁻¹ * D`.
-/
theorem invOnSet_sub_invOnSet_le_of_lowerSlope {Ω : Set ℝ} {g h : ℝ → ℝ} {m D : ℝ}
    (hg : HasLowerSlopeOn Ω g m) (hh : HasLowerSlopeOn Ω h m)
    (hD : ∀ t ∈ Ω, |g t - h t| ≤ D) {y : ℝ} (hyg : y ∈ g '' Ω) (hyh : y ∈ h '' Ω) :
    |Real.invOnSet g Ω y - Real.invOnSet h Ω y| ≤ m⁻¹ * D := by
  set x := Real.invOnSet h Ω y
  have hx : x ∈ Ω := Real.invOnSet_mem_of_mem_image hyh
  have hgx : g x ∈ g '' Ω := ⟨x, hx, rfl⟩
  have hx_eq : Real.invOnSet g Ω (g x) = x :=
    Real.invOnSet_apply_of_injOn hg.strictMonoOn.injOn hx
  calc
    |Real.invOnSet g Ω y - Real.invOnSet h Ω y|
        = |Real.invOnSet g Ω y - Real.invOnSet g Ω (g x)| := by rw [hx_eq]
    _ ≤ m⁻¹ * |y - g x| := hg.dist_invOnSet_le hyg hgx
    _ = m⁻¹ * |g x - h x| := by
        rw [← Real.apply_invOnSet_of_mem_image hyh, abs_sub_comm]
    _ ≤ m⁻¹ * D := mul_le_mul_of_nonneg_left (hD x hx) (inv_nonneg.mpr hh.1.le)

private lemma abs_sub_extendIcc_le_dist {a b : ℝ} (hab : a ≤ b)
    (g h : C(Set.Icc a b, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |extendIcc hab g t - extendIcc hab h t| ≤ dist g h := by
  rw [extendIcc_eq_of_mem hab g ht, extendIcc_eq_of_mem hab h ht, dist_eq_norm]
  exact ContinuousMap.norm_coe_le_norm (g - h) ⟨t, ht⟩

/-- For generators `g, h ∈ C([a, b], ℝ)` both having positive lower slope `m > 0` on `[a, b]`,
on `(g '' [a, b]) ∩ (h '' [a, b])` the inverse deviation satisfies
`|g⁻¹(y) - h⁻¹(y)| ≤ m⁻¹ * ‖g - h‖_∞`. -/
theorem dist_invOnSet_le_of_lowerSlope {a b : ℝ} (hab : a ≤ b)
    {g h : {f : C(Set.Icc a b, ℝ) // StrictMono f}} {m : ℝ}
    (hg : HasLowerSlopeOn (Set.Icc a b) (extendIcc hab g.1) m)
    (hh : HasLowerSlopeOn (Set.Icc a b) (extendIcc hab h.1) m)
    {y : ℝ} (hyg : y ∈ (extendIcc hab g.1) '' Set.Icc a b)
    (hyh : y ∈ (extendIcc hab h.1) '' Set.Icc a b) :
    |Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) y -
      Real.invOnSet (extendIcc hab h.1) (Set.Icc a b) y| ≤ m⁻¹ * dist g.1 h.1 :=
  invOnSet_sub_invOnSet_le_of_lowerSlope hg hh
    (fun _ ht ↦ abs_sub_extendIcc_le_dist hab g.1 h.1 ht) hyg hyh

private lemma abs_sub_clamp_le {ga gb u H : ℝ} (hu : u ∈ Set.Icc ga gb) :
    |u - max ga (min gb H)| ≤ |u - H| := by
  have hgab : ga ≤ gb := hu.1.trans hu.2
  rcases le_total H ga with hH_lo | hH_lo
  · have hmin : min gb H = H := min_eq_right (hH_lo.trans hgab)
    have hmax : max ga (min gb H) = ga := by rw [hmin, max_eq_left hH_lo]
    rw [hmax, abs_of_nonneg (sub_nonneg.mpr hu.1),
      abs_of_nonneg (sub_nonneg.mpr (hH_lo.trans hu.1))]
    linarith
  · rcases le_total H gb with hH_hi | hH_hi
    · have hmin : min gb H = H := min_eq_right hH_hi
      have hmax : max ga (min gb H) = H := by rw [hmin, max_eq_right hH_lo]
      rw [hmax]
    · have hmin : min gb H = gb := min_eq_left hH_hi
      have hmax : max ga (min gb H) = gb := by rw [hmin, max_eq_right hgab]
      rw [hmax, abs_of_nonpos (sub_nonpos.mpr hu.2),
        abs_of_nonpos (sub_nonpos.mpr (hu.2.trans hH_hi))]
      linarith

/-- Quantitative supremum-norm stability inequality (`‖M_g - M_h‖_∞ ≤ (L + 1/m) ‖g - h‖_∞`):
when `g` has positive lower slope `m > 0` on `[a, b]` and `Real.invOnSet (extendIcc hab g.1)
(Set.Icc a b)` is `L`-Lipschitz on `g '' [a, b]`, `dist (M_g) (M_h) ≤ (L + m⁻¹) * dist g h` for
every strictly increasing `h ∈ C([a, b], ℝ)`. -/
theorem dist_regularMeanContinuousMap_le_of_lowerSlope {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (hn : 1 ≤ n) {A : Set (Fin n → ℝ)} [CompactSpace A]
    (hA : A ⊆ tupleDomain (Set.Icc a b) n)
    {g h : {f : C(Set.Icc a b, ℝ) // StrictMono f}} {m : ℝ} {L : ℝ≥0}
    (hgm : HasLowerSlopeOn (Set.Icc a b) (extendIcc hab g.1) m)
    (hLip : LipschitzOnWith L (Real.invOnSet (extendIcc hab g.1) (Set.Icc a b))
      ((extendIcc hab g.1) '' Set.Icc a b)) :
    dist (regularMeanOfCMap hab hA g) (regularMeanOfCMap hab hA h) ≤
      ((L : ℝ) + m⁻¹) * dist g.1 h.1 := by
  have hm_pos : 0 < m := hgm.1
  have h_nonneg : 0 ≤ ((L : ℝ) + m⁻¹) * dist g.1 h.1 :=
    mul_nonneg (add_nonneg L.coe_nonneg (inv_nonneg.mpr hm_pos.le)) dist_nonneg
  rw [ContinuousMap.dist_le h_nonneg]
  intro x
  have hg_gen := isRegularGenerator_extendIcc hab g.1 g.2
  have hh_gen := isRegularGenerator_extendIcc hab h.1 h.2
  set G := TauCeti.finiteMean ℝ (fun i ↦ extendIcc hab g.1 (x.1 i))
  set H := TauCeti.finiteMean ℝ (fun i ↦ extendIcc hab h.1 (x.1 i))
  have hG_mem : G ∈ extendIcc hab g.1 '' Set.Icc a b := finiteMean_image_mem hg_gen hn (hA x.2)
  have hH_mem : H ∈ extendIcc hab h.1 '' Set.Icc a b := finiteMean_image_mem hh_gen hn (hA x.2)
  let ga := g.1 ⟨a, Set.left_mem_Icc.mpr hab⟩
  let gb := g.1 ⟨b, Set.right_mem_Icc.mpr hab⟩
  have hgab : ga ≤ gb := g.2.monotone (Subtype.mk_le_mk.mpr hab)
  have himg_sub : extendIcc hab g.1 '' Set.Icc a b ⊆ Set.Icc ga gb := by
    rintro y ⟨t, ht, rfl⟩
    rw [extendIcc_eq_of_mem hab g.1 ht]
    exact ⟨g.2.monotone (Subtype.mk_le_mk.mpr ht.1), g.2.monotone (Subtype.mk_le_mk.mpr ht.2)⟩
  have hIcc_sub : Set.Icc ga gb ⊆ extendIcc hab g.1 '' Set.Icc a b := by
    have hga_eq : extendIcc hab g.1 a = ga := extendIcc_eq_of_mem hab g.1 (Set.left_mem_Icc.mpr hab)
    have hgb_eq : extendIcc hab g.1 b = gb :=
      extendIcc_eq_of_mem hab g.1 (Set.right_mem_Icc.mpr hab)
    rw [← hga_eq, ← hgb_eq]
    exact intermediate_value_Icc hab hg_gen.continuousOn
  let Hc := max ga (min gb H)
  have hHc_Icc : Hc ∈ Set.Icc ga gb := ⟨le_max_left _ _, max_le hgab (min_le_left _ _)⟩
  have hHc_mem : Hc ∈ extendIcc hab g.1 '' Set.Icc a b := hIcc_sub hHc_Icc
  have hGH_dist : |G - H| ≤ dist g.1 h.1 := by
    dsimp [G, H]
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div, div_le_iff₀ hn_pos]
    calc
      |∑ i : Fin n, (extendIcc hab g.1 (x.1 i) - extendIcc hab h.1 (x.1 i))|
          ≤ ∑ i : Fin n, |extendIcc hab g.1 (x.1 i) - extendIcc hab h.1 (x.1 i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, dist g.1 h.1 :=
        Finset.sum_le_sum fun i _ ↦
          abs_sub_extendIcc_le_dist hab g.1 h.1 (mem_tupleDomain_iff.mp (hA x.2) i)
      _ = dist g.1 h.1 * (n : ℝ) := by simp [mul_comm]
  have hGHc : |G - Hc| ≤ dist g.1 h.1 :=
    (abs_sub_clamp_le (himg_sub hG_mem)).trans hGH_dist
  set zH := Real.invOnSet (extendIcc hab h.1) (Set.Icc a b) H
  have hzH_mem : zH ∈ Set.Icc a b := Real.invOnSet_mem_of_mem_image hH_mem
  have hgzH_mem : extendIcc hab g.1 zH ∈ extendIcc hab g.1 '' Set.Icc a b := ⟨zH, hzH_mem, rfl⟩
  have hHc_gzH : |Hc - extendIcc hab g.1 zH| ≤ dist g.1 h.1 := by
    rw [abs_sub_comm]
    calc
      |extendIcc hab g.1 zH - Hc|
          ≤ |extendIcc hab g.1 zH - H| := abs_sub_clamp_le (himg_sub hgzH_mem)
      _ = |extendIcc hab g.1 zH - extendIcc hab h.1 zH| := by
          rw [Real.apply_invOnSet_of_mem_image hH_mem]
      _ ≤ dist g.1 h.1 := abs_sub_extendIcc_le_dist hab g.1 h.1 hzH_mem
  have hLip_bound :
      |Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) G -
        Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) Hc| ≤ (L : ℝ) * |G - Hc| := by
    simpa only [Real.dist_eq] using hLip.dist_le_mul G hG_mem Hc hHc_mem
  have hinv_eq :
      zH = Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) (extendIcc hab g.1 zH) :=
    (Real.invOnSet_apply_of_injOn hgm.strictMonoOn.injOn hzH_mem).symm
  have hbound :
      |Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) G -
        Real.invOnSet (extendIcc hab h.1) (Set.Icc a b) H| ≤ ((L : ℝ) + m⁻¹) * dist g.1 h.1 := by
    calc
      |Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) G -
          Real.invOnSet (extendIcc hab h.1) (Set.Icc a b) H|
          = |Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) G -
              Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) (extendIcc hab g.1 zH)| := by
            rw [← hinv_eq]
      _ ≤ |Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) G -
            Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) Hc| +
          |Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) Hc -
            Real.invOnSet (extendIcc hab g.1) (Set.Icc a b) (extendIcc hab g.1 zH)| :=
          abs_sub_le _ _ _
      _ ≤ (L : ℝ) * |G - Hc| + m⁻¹ * |Hc - extendIcc hab g.1 zH| :=
          add_le_add hLip_bound (hgm.dist_invOnSet_le hHc_mem hgzH_mem)
      _ ≤ (L : ℝ) * dist g.1 h.1 + m⁻¹ * dist g.1 h.1 :=
          add_le_add
            (mul_le_mul_of_nonneg_left hGHc L.coe_nonneg)
            (mul_le_mul_of_nonneg_left hHc_gzH (inv_nonneg.mpr hm_pos.le))
      _ = ((L : ℝ) + m⁻¹) * dist g.1 h.1 := by ring
  rw [Real.dist_eq, regularMeanOfCMap_apply, regularMeanOfCMap_apply,
    regularMean_def, ite_eq_left hn, regularMean_def, ite_eq_left hn]
  exact hbound

/-- **Non-degenerate joint-hypothesis witness** for
`dist_regularMeanContinuousMap_le_of_lowerSlope`: on `[0, 1]^2`, `g(t) = 2t` and `h(t) = t` satisfy
all hypotheses with `m = 1` and `L = 1/2` (strictly satisfying `(L : ℝ) < m⁻¹` and
`0 < dist g h`). -/
theorem exists_lowerSlope_stability_witness :
    ∃ (A : Set (Fin 2 → ℝ)) (_ : CompactSpace A)
      (hA : A ⊆ tupleDomain (Set.Icc (0 : ℝ) 1) 2)
      (g h : {f : C(Set.Icc (0 : ℝ) 1, ℝ) // StrictMono f}) (m : ℝ) (L : ℝ≥0),
      A = tupleDomain (Set.Icc (0 : ℝ) 1) 2 ∧
      A.Nonempty ∧
      (L : ℝ) < m⁻¹ ∧
      0 < dist g.1 h.1 ∧
      HasLowerSlopeOn (Set.Icc (0 : ℝ) 1) (extendIcc zero_le_one g.1) m ∧
      LipschitzOnWith L (Real.invOnSet (extendIcc zero_le_one g.1) (Set.Icc (0 : ℝ) 1))
        ((extendIcc zero_le_one g.1) '' Set.Icc (0 : ℝ) 1) ∧
      dist (regularMeanOfCMap zero_le_one hA g) (regularMeanOfCMap zero_le_one hA h) ≤
        ((L : ℝ) + m⁻¹) * dist g.1 h.1 := by
  let A : Set (Fin 2 → ℝ) := tupleDomain (Set.Icc (0 : ℝ) 1) 2
  have hA_eq : A = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [A, mem_tupleDomain_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
  have : CompactSpace A :=
    isCompact_iff_compactSpace.mp (hA_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hA_ne : A.Nonempty := ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let g₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ 2 * t.1, continuous_const.mul continuous_subtype_val⟩
  have hg₀_mono : StrictMono g₀ := fun _ _ hlt ↦ by
    dsimp [g₀]
    linarith [Subtype.mk_lt_mk.mp hlt]
  let h₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ t.1, continuous_subtype_val⟩
  have hh₀_mono : StrictMono h₀ := fun _ _ hlt ↦ Subtype.mk_lt_mk.mp hlt
  let g : {f : C(Set.Icc (0 : ℝ) 1, ℝ) // StrictMono f} := ⟨g₀, hg₀_mono⟩
  let h : {f : C(Set.Icc (0 : ℝ) 1, ℝ) // StrictMono f} := ⟨h₀, hh₀_mono⟩
  have hdist_pos : 0 < dist g.1 h.1 := by
    let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    have hnorm := ContinuousMap.norm_coe_le_norm (g.1 - h.1) t₁
    have hval : ‖(g.1 - h.1) t₁‖ = 1 := by
      dsimp [g, h, g₀, h₀, t₁]
      norm_num
    rw [← dist_eq_norm, hval] at hnorm
    linarith
  have hgm : HasLowerSlopeOn (Set.Icc (0 : ℝ) 1) (extendIcc zero_le_one g.1) 1 := by
    refine ⟨zero_lt_one, fun u hu v hv _ ↦ ?_⟩
    rw [extendIcc_eq_of_mem zero_le_one g.1 hu, extendIcc_eq_of_mem zero_le_one g.1 hv]
    dsimp [g, g₀]
    linarith
  have hLip : LipschitzOnWith (1 / 2 : ℝ≥0)
      (Real.invOnSet (extendIcc zero_le_one g.1) (Set.Icc (0 : ℝ) 1))
      ((extendIcc zero_le_one g.1) '' Set.Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    set x₁ := Real.invOnSet (extendIcc zero_le_one g.1) (Set.Icc (0 : ℝ) 1) y₁
    set x₂ := Real.invOnSet (extendIcc zero_le_one g.1) (Set.Icc (0 : ℝ) 1) y₂
    have hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1 := Real.invOnSet_mem_of_mem_image hy₁
    have hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1 := Real.invOnSet_mem_of_mem_image hy₂
    have hy₁_eq : 2 * x₁ = y₁ := by
      have heq := Real.apply_invOnSet_of_mem_image hy₁
      rw [extendIcc_eq_of_mem zero_le_one g.1 hx₁] at heq
      exact heq
    have hy₂_eq : 2 * x₂ = y₂ := by
      have heq := Real.apply_invOnSet_of_mem_image hy₂
      rw [extendIcc_eq_of_mem zero_le_one g.1 hx₂] at heq
      exact heq
    rw [Real.dist_eq, Real.dist_eq]
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe, ← hy₁_eq, ← hy₂_eq]
    have hmul : 2 * x₁ - 2 * x₂ = 2 * (x₁ - x₂) := by ring
    rw [hmul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hstab := dist_regularMeanContinuousMap_le_of_lowerSlope zero_le_one (by decide : 1 ≤ 2)
    (Subset.rfl : A ⊆ tupleDomain (Set.Icc (0 : ℝ) 1) 2) (h := h) hgm hLip
  exact ⟨A, this, Subset.rfl, g, h, 1, 1 / 2, rfl, hA_ne, by norm_num, hdist_pos, hgm, hLip,
    hstab⟩

/-- Counterexample showing that a Lipschitz strictly increasing generator on `[0, 1]` need not
have positive lower slope or a Lipschitz inverse: `g(t) = t^3` belongs to `C_{LI}([0, 1])`, yet
neither admits any `m : ℝ` with `HasLowerSlopeOn (Set.Icc 0 1) g m` nor admits any `L : ℝ≥0`
making `Real.invOnSet (extendIcc zero_le_one g) (Set.Icc 0 1)` Lipschitz on `g '' [0, 1]`. -/
theorem not_hasLowerSlopeOn_and_not_lipschitzOnWith_invOnSet_cube :
    let gCube : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun t ↦ t.1 ^ 3, continuous_subtype_val.pow 3⟩
    IsLipschitzStrictMonotone gCube ∧
      ¬ (∃ m : ℝ, HasLowerSlopeOn (Set.Icc (0 : ℝ) 1) (extendIcc zero_le_one gCube) m) ∧
      ¬ (∃ L : ℝ≥0, LipschitzOnWith L
        (Real.invOnSet (extendIcc zero_le_one gCube) (Set.Icc (0 : ℝ) 1))
        (extendIcc zero_le_one gCube '' Set.Icc (0 : ℝ) 1)) := by
  intro gCube
  have hgCube_mono : StrictMono gCube := fun u v huv ↦ by
    change u.1 ^ 3 < v.1 ^ 3
    exact pow_lt_pow_left₀ (Subtype.mk_lt_mk.mp huv) u.2.1 (by decide)
  have hgCube_lip : LipschitzWith 3 gCube := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    change |u.1 ^ 3 - v.1 ^ 3| ≤ ((3 : ℝ≥0) : ℝ) * |u.1 - v.1|
    have hfac : u.1 ^ 3 - v.1 ^ 3 = (u.1 - v.1) * (u.1 ^ 2 + u.1 * v.1 + v.1 ^ 2) := by ring
    have hquad_nonneg : 0 ≤ u.1 ^ 2 + u.1 * v.1 + v.1 ^ 2 := by nlinarith [u.2.1, v.2.1]
    have hquad_le : u.1 ^ 2 + u.1 * v.1 + v.1 ^ 2 ≤ 3 := by
      nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]
    rw [hfac, abs_mul, abs_of_nonneg hquad_nonneg, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    norm_num
    exact hquad_le
  have hLI : IsLipschitzStrictMonotone gCube := ⟨⟨3, hgCube_lip⟩, Or.inl hgCube_mono⟩
  have hno_slope :
      ¬ (∃ m : ℝ, HasLowerSlopeOn (Set.Icc (0 : ℝ) 1) (extendIcc zero_le_one gCube) m) := by
    rintro ⟨m, hm_pos, hm_slope⟩
    let t : ℝ := min 1 (m / 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hm_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_half : t ≤ m / 2 := min_le_right _ _
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le_one⟩
    have hle := hm_slope 0 h0 t ht ht_pos.le
    rw [extendIcc_eq_of_mem zero_le_one gCube h0, extendIcc_eq_of_mem zero_le_one gCube ht] at hle
    change m * (t - 0) ≤ t ^ 3 - (0 : ℝ) ^ 3 at hle
    have hm_le_sq : m ≤ t ^ 2 := by nlinarith
    nlinarith
  have hno_lip :
      ¬ (∃ L : ℝ≥0, LipschitzOnWith L
        (Real.invOnSet (extendIcc zero_le_one gCube) (Set.Icc (0 : ℝ) 1))
        (extendIcc zero_le_one gCube '' Set.Icc (0 : ℝ) 1)) := by
    rintro ⟨L, hLip⟩
    let t : ℝ := min 1 (((L : ℝ) + 1)⁻¹)
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have ht_pos : 0 < t := lt_min zero_lt_one (inv_pos.mpr hL1_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_inv : t ≤ ((L : ℝ) + 1)⁻¹ := min_le_right _ _
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le_one⟩
    have hinj : Set.InjOn (extendIcc zero_le_one gCube) (Set.Icc (0 : ℝ) 1) := by
      intro u hu v hv heq
      rw [extendIcc_eq_of_mem zero_le_one gCube hu,
        extendIcc_eq_of_mem zero_le_one gCube hv] at heq
      exact congrArg Subtype.val (hgCube_mono.injective heq)
    have hdist := hLip.dist_le_mul (extendIcc zero_le_one gCube t) ⟨t, ht, rfl⟩
      (extendIcc zero_le_one gCube 0) ⟨0, h0, rfl⟩
    rw [Real.invOnSet_apply_of_injOn hinj ht, Real.invOnSet_apply_of_injOn hinj h0,
      extendIcc_eq_of_mem zero_le_one gCube ht,
      extendIcc_eq_of_mem zero_le_one gCube h0] at hdist
    change dist t 0 ≤ (L : ℝ) * dist (t ^ 3) ((0 : ℝ) ^ 3) at hdist
    rw [Real.dist_eq, Real.dist_eq, sub_zero, zero_pow (by decide), sub_zero,
      abs_of_pos ht_pos, abs_of_pos (pow_pos ht_pos 3)] at hdist
    have hsq_le : t ^ 2 ≤ ((L : ℝ) + 1)⁻¹ := by nlinarith
    have hlt : (L : ℝ) * t ^ 2 < 1 := by
      calc
        (L : ℝ) * t ^ 2 ≤ (L : ℝ) * ((L : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hsq_le L.coe_nonneg
        _ = (L : ℝ) / ((L : ℝ) + 1) := (div_eq_mul_inv _ _).symm
        _ < 1 := (div_lt_one hL1_pos).mpr (by linarith)
    have hcube_lt : (L : ℝ) * t ^ 3 < t := by
      calc
        (L : ℝ) * t ^ 3 = ((L : ℝ) * t ^ 2) * t := by ring
        _ < 1 * t := mul_lt_mul_of_pos_right hlt ht_pos
        _ = t := one_mul t
    linarith
  exact ⟨hLI, hno_slope, hno_lip⟩

/-- Normalization witness showing that for `g = id` on `[1, 2]` and `x = ![2, 2]`, `x` lies in
`tupleDomain (Set.Icc 1 2) 2` and `regularMean (Set.Icc 1 2) id 2 x = 2 ∈ [1, 2]`, whereas the
unnormalized sum `∑ i, id (x i)` lies outside `id '' [1, 2]`. -/
theorem sum_not_mem_image_Icc_witness :
    let x : Fin 2 → ℝ := ![2, 2]
    x ∈ tupleDomain (Set.Icc (1 : ℝ) 2) 2 ∧
      (∑ i : Fin 2, (id : ℝ → ℝ) (x i)) ∉ (id : ℝ → ℝ) '' Set.Icc (1 : ℝ) 2 ∧
      regularMean (Set.Icc (1 : ℝ) 2) id 2 x = 2 ∧
      regularMean (Set.Icc (1 : ℝ) 2) id 2 x ∈ Set.Icc (1 : ℝ) 2 := by
  intro x
  have hx_dom : x ∈ tupleDomain (Set.Icc (1 : ℝ) 2) 2 := by
    rw [mem_tupleDomain_iff, Fin.forall_fin_two]
    simp only [x, Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hsum_not_mem :
      (∑ i : Fin 2, (id : ℝ → ℝ) (x i)) ∉ (id : ℝ → ℝ) '' Set.Icc (1 : ℝ) 2 := by
    rintro ⟨t, ht, hsum⟩
    simp only [x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq] at hsum
    linarith [ht.2]
  have hmean_eq : regularMean (Set.Icc (1 : ℝ) 2) id 2 x = 2 := by
    rw [regularMean_def, ite_eq_left (by decide : 1 ≤ 2)]
    have hmean_val : TauCeti.finiteMean ℝ (fun i : Fin 2 ↦ (id : ℝ → ℝ) (x i)) = id 2 := by
      simp only [x, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq]
      norm_num
    rw [hmean_val]
    exact Real.invOnSet_apply_of_injOn (strictMono_id.injective.injOn) ⟨by norm_num, le_rfl⟩
  refine ⟨hx_dom, hsum_not_mem, hmean_eq, ?_⟩
  rw [hmean_eq]
  exact ⟨by norm_num, le_rfl⟩

/-- Portfolio geometric-mean compounding identity: for initial wealth `w₀` and period returns
`r : Fin n → ℝ` with `1 + r t > 0` (`1 ≤ n`), final wealth equals `w₀` times the `n`-th power
of the geometric regular mean of `1 + r t`. -/
theorem portfolio_wealth_eq_regularMean_log {n : ℕ} (hn : 1 ≤ n) (w₀ : ℝ)
    {r : Fin n → ℝ} (hr : ∀ t, -1 < r t) :
    w₀ * ∏ t : Fin n, (1 + r t) =
      w₀ * (regularMean (Set.Ioi (0 : ℝ)) Real.log n (fun t ↦ 1 + r t)) ^ n := by
  have hx : ∀ t : Fin n, 0 < 1 + r t := fun t ↦ by linarith [hr t]
  have hprod_pos : 0 < ∏ t : Fin n, (1 + r t) := Finset.prod_pos fun t _ ↦ hx t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [regularMean_log_eq hn hx, ← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
    inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]

/-- Second-order mean-variance quadratic identity: the sample mean of `r t - (r t)^2 / 2`
equals `rbar - (rbar^2 + s^2) / 2`, where `rbar` is the sample mean and `s^2` is the empirical
variance of `r`. -/
theorem finiteMean_sub_half_sq_eq {n : ℕ} (r : Fin n → ℝ) :
    TauCeti.finiteMean ℝ (fun t ↦ r t - (r t) ^ 2 / 2) =
      TauCeti.finiteMean ℝ r -
        ((TauCeti.finiteMean ℝ r) ^ 2 +
          TauCeti.finiteMean ℝ (fun t ↦ (r t - TauCeti.finiteMean ℝ r) ^ 2)) / 2 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, sub_sq,
      div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    field_simp [hn_ne]
    ring

end Papers.arxiv_2601_09659
