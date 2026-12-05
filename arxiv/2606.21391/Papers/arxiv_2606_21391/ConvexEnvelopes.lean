module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Martin Kružík, Stephan Weis,
   "Extreme points and faces in the moment problem", arXiv:2606.21391 (v1),
   https://arxiv.org/abs/2606.21391v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21391.MatrixMinors
public import Papers.arxiv_2606_21391.MeasureLP

import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Generalized Convex Envelopes and Polyconvexity via Moment Problems

This module formalizes under standard Lean axioms the connection between parametrized generalized
moment problems with singleton moment targets and generalized convex envelopes, culminating in old
and new measure-linear-programming characterizations of Dacorogna's polyconvex envelope:

1. **Optimal value functions as `p`-convex envelopes**: for any measurable space `(X, ℱ)` with
   measurable singletons, arbitrary map `p : X → Fin d → ℝ`, and `f : X → (-∞, +∞]`, the singleton
   finitely atomic optimal value function `q ↦ optValFin p f {q}` is extended-real convex and agrees
   with `q ↦ optValAffIndep p f {q}`. Whenever `f` is bounded below by a `p`-convex function,
   `optValFin p f {q} ≠ ⊥` for all `q`, and the `p`-convex envelope satisfies
   `pConvexEnvelope p f x = optValFin p f {p x} = optValAffIndep p f {p x}`.
2. **`k`-atomic optimal values and Rockafellar's `(d + 1)`-point convex-hull formula**: we define
   `optValKAtomic m p f C` over `k`-atomic feasible measures with `k ≤ m`, establish
   `optValKAtomic (d + 1) p f C = optValFin p f C = optValAffIndep p f C` on closed convex targets,
   equate `optValKAtomic (d + 1) p f {q}` with the `(d + 1)`-tuple convex-combination infimum, and
   recover both Rockafellar's `(d + 1)`-point formula for `convexHullFun f` on `Fin d → ℝ` and its
   refinement to combinations with affinely independent positive-weight support.
3. **Borel and extreme-point moment LP representations**: when `Q ⊆ probSimplex X` is convex and
   contains `pointMeasures X`, and `f` is measurable and bounded below by a real constant, all four
   singleton optimal value functions `optVal`, `optValFin`, `optValAffIndep`, and `optValExt`
   coincide, and `pConvexEnvelope p f` equals their composition with `p`.
4. **Old and new representations of the polyconvex envelope**: specializing to `Matrix (Fin m)
   (Fin n) ℝ` and `p = matrixMinors` (`d = minorDim m n`), we establish Dacorogna's `(d + 1)`-matrix
   infimum formula for `polyconvexEnvelope f`, prove `radonProbSet = probSimplex` and
   `(momentConstraintSet (probSimplex _) matrixMinors {q}).extremePoints ℝ =
   affIndepMomentSet matrixMinors {q}`, derive the novel extreme-point and affinely-independent
   atomic representations `Pf = g_ext ∘ p = g_ai ∘ p = g ∘ p`, and verify all hypotheses and strict
   separation `Cf < Pf` on a `2 × 2` multi-well determinant energy density.

## Main declarations

* `Papers.arxiv_2606_21391.isExtendedConvex_optValFin_singleton`,
  `Papers.arxiv_2606_21391.optValFin_singleton_eq_optValAffIndep_singleton`,
  `Papers.arxiv_2606_21391.optValFin_singleton_ne_bot_of_bddBelow`,
  `Papers.arxiv_2606_21391.pConvexEnvelope_eq_optValFin_singleton`,
  `Papers.arxiv_2606_21391.pConvexEnvelope_eq_optValAffIndep_singleton`
* `Papers.arxiv_2606_21391.optValKAtomic`,
  `Papers.arxiv_2606_21391.optValFin_le_optValKAtomic`,
  `Papers.arxiv_2606_21391.optValKAtomic_succ_le_optValAffIndep`,
  `Papers.arxiv_2606_21391.optValKAtomic_succ_eq_optValFin`,
  `Papers.arxiv_2606_21391.optValKAtomic_succ_singleton_eq_sInf_fin_comb`,
  `Papers.arxiv_2606_21391.convexHullFun_eq_sInf_fin_comb`,
  `Papers.arxiv_2606_21391.convexHullFun_eq_sInf_affIndep_comb`
* `Papers.arxiv_2606_21391.optVal_singleton_and_pConvexEnvelope_eq`,
  `Papers.arxiv_2606_21391.pConvexEnvelope_eq_optVal_singleton`,
  `Papers.arxiv_2606_21391.pConvexEnvelope_eq_optValExt_singleton`
* `Papers.arxiv_2606_21391.polyconvexEnvelope_eq_sInf_fin_comb`,
  `Papers.arxiv_2606_21391.polyconvexEnvelope_eq_optValKAtomic`,
  `Papers.arxiv_2606_21391.polyconvexEnvelope_eq_optValFin`,
  `Papers.arxiv_2606_21391.polyconvexEnvelope_eq_optValAffIndep`,
  `Papers.arxiv_2606_21391.radonProbSet_matrix_eq_probSimplex`,
  `Papers.arxiv_2606_21391.extremePoints_momentConstraintSet_probSimplex_matrixMinors_eq`,
  `Papers.arxiv_2606_21391.polyconvexEnvelope_eq_optVal_and_optValExt`,
  `Papers.arxiv_2606_21391.example_det_well_polyconvexEnvelope`

## Source correspondence

Read against Section 4.3 (`\label{sec:Dacorogna-MP}`, lines 1487–1666) of
`2026-06-19T15-Extreme-points-and-faces-in-the-moment-problem.tex`:
* `\label{pro:Dacorogna}` (lines 1545–1590): `isExtendedConvex_optValFin_singleton`,
  `optValFin_singleton_eq_optValAffIndep_singleton`, `optValFin_singleton_ne_bot_of_bddBelow`,
  `pConvexEnvelope_eq_optValFin_singleton`, `pConvexEnvelope_eq_optValAffIndep_singleton`.
* `\label{exa:convex-env}` and `\label{eq:convex-hull}` (lines 1592–1609):
  `convexHullFun_eq_sInf_fin_comb`, `convexHullFun_eq_sInf_affIndep_comb`.
* `\label{cor:Dacorogna}` (lines 1611–1618): `optVal_singleton_and_pConvexEnvelope_eq`,
  `pConvexEnvelope_eq_optVal_singleton`, `pConvexEnvelope_eq_optValExt_singleton`.
* `\label{exa:polyconvex-envelope}`, and
  `\label{rem:envelopes}` (lines 1620–1666): `optValKAtomic`,
  `optValKAtomic_succ_eq_optValFin`, `optValKAtomic_succ_singleton_eq_sInf_fin_comb`,
  `polyconvexEnvelope_eq_sInf_fin_comb`, `polyconvexEnvelope_eq_optValKAtomic`,
  `polyconvexEnvelope_eq_optValFin`, `polyconvexEnvelope_eq_optValAffIndep`,
  `radonProbSet_matrix_eq_probSimplex`,
  `extremePoints_momentConstraintSet_probSimplex_matrixMinors_eq`,
  `polyconvexEnvelope_eq_optVal_and_optValExt`, `example_det_well_polyconvexEnvelope`.

## Formalization Notes

None.
-/

public section

open Set MeasureTheory

namespace Papers.arxiv_2606_21391

/-! ### 1. Optimal value functions as generalized `p`-convex envelopes -/

section DacorognaProposition

private lemma ereal_coe_mul_mono_left {a : ℝ} (ha : 0 ≤ a) {u v : EReal} (huv : u ≤ v) :
    (a : EReal) * u ≤ (a : EReal) * v := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · cases u <;> cases v
    · exact le_rfl
    · simp [EReal.coe_mul_bot_of_pos ha_pos]
    · simp [EReal.coe_mul_bot_of_pos ha_pos]
    · exact absurd huv (by simp)
    · simp only [← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp huv) ha
    · simp [EReal.coe_mul_top_of_pos ha_pos]
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · exact le_rfl

private lemma ereal_coe_nonneg_mul_ne_bot' {a : ℝ} (ha : 0 ≤ a) {u : EReal} (hu : u ≠ ⊥) :
    (a : EReal) * u ≠ ⊥ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · cases u with
    | bot => exact absurd rfl hu
    | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos ha_pos]; exact top_ne_bot

private lemma ereal_finset_sum_ne_bot {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    rw [Finset.sum_insert hit]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hg i (Finset.mem_insert_self i t), ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)⟩

/-- On any measurable space with measurable singletons and any `f : X → EReal` avoiding `⊥`,
`erealIntegral f` avoids `⊥` on `finAtomicProbSet X` without measurability assumptions on `f`. -/
private lemma erealIntegral_ne_bot_of_mem_finAtomicProbSet {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : X → EReal} (hf : ∀ x, f x ≠ ⊥)
    {s : SignedMeasure X} (hs : s ∈ finAtomicProbSet X) :
    erealIntegral f s ≠ ⊥ := by
  obtain ⟨k, x, w, -, hw_pos, -, rfl⟩ := mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs
  rw [erealIntegral_sum_diracSignedMeasure (fun j ↦ (hw_pos j).le) hf]
  exact ereal_finset_sum_ne_bot Finset.univ fun j _ ↦
    ereal_coe_nonneg_mul_ne_bot' (hw_pos j).le (hf (x j))

/-- Convex-combination linearity of `erealIntegral f` on `finAtomicProbSet X` for arbitrary
`f : X → EReal` avoiding `⊥` (requiring neither measurability nor a real lower bound). -/
private lemma erealIntegral_smul_add_of_mem_finAtomicProbSet {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : X → EReal} (hf : ∀ x, f x ≠ ⊥)
    {s₁ s₂ : SignedMeasure X} (hs₁ : s₁ ∈ finAtomicProbSet X) (hs₂ : s₂ ∈ finAtomicProbSet X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    erealIntegral f (a • s₁ + b • s₂) =
      (a : EReal) * erealIntegral f s₁ + (b : EReal) * erealIntegral f s₂ := by
  obtain ⟨k₁, x₁, w₁, -, hw₁_pos, -, rfl⟩ := mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs₁
  obtain ⟨k₂, x₂, w₂, -, hw₂_pos, -, rfl⟩ := mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs₂
  let e : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂) := finSumFinEquiv
  let x : Fin (k₁ + k₂) → X := Sum.elim x₁ x₂ ∘ e.symm
  let w : Fin (k₁ + k₂) → ℝ := Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j) ∘ e.symm
  have hw_nn : ∀ l : Fin (k₁ + k₂), 0 ≤ w l := by
    intro l
    change 0 ≤ Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j) (e.symm l)
    cases e.symm l with
    | inl i => exact mul_nonneg ha (hw₁_pos i).le
    | inr j => exact mul_nonneg hb (hw₂_pos j).le
  have hcomb : a • ∑ i, w₁ i • diracSignedMeasure (x₁ i) +
      b • ∑ j, w₂ j • diracSignedMeasure (x₂ j) =
      ∑ l, w l • diracSignedMeasure (x l) := by
    rw [← e.sum_comp (fun l ↦ w l • diracSignedMeasure (x l)), Fintype.sum_sum_type]
    simp only [x, w, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      mul_smul, ← Finset.smul_sum]
  rw [hcomb, erealIntegral_sum_diracSignedMeasure hw_nn hf,
    erealIntegral_sum_diracSignedMeasure (fun i ↦ (hw₁_pos i).le) hf,
    erealIntegral_sum_diracSignedMeasure (fun j ↦ (hw₂_pos j).le) hf,
    ← e.sum_comp (fun l ↦ (w l : EReal) * f (x l)), Fintype.sum_sum_type]
  simp only [x, w, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    EReal.coe_mul, mul_assoc]
  rw [EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha) (EReal.coe_ne_top a),
    EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hb) (EReal.coe_ne_top b)]

/-- For any measurable space `X` with measurable singletons, arbitrary moment map
`p : X → Fin d → ℝ`, and arbitrary objective `f : X → EReal` avoiding `⊥`, the finitely atomic
singleton optimal value function `q ↦ optValFin p f {q}` is extended-real convex on `Fin d → ℝ`. -/
theorem isExtendedConvex_optValFin_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ)
    {f : X → EReal} (hf : ∀ x, f x ≠ ⊥) :
    IsExtendedConvex (fun q ↦ optValFin p f {q}) := by
  let S : Set ((Fin d → ℝ) × ℝ) :=
    {qc | ∃ s ∈ finAtomicProbSet X, momentMap p s = qc.1 ∧ erealIntegral f s ≤ (qc.2 : EReal)}
  have hS_conv : Convex ℝ S := by
    rintro ⟨q₁, c₁⟩ ⟨s₁, hs₁, hmom₁, hint₁⟩ ⟨q₂, c₂⟩ ⟨s₂, hs₂, hmom₂, hint₂⟩ a b ha hb hab
    refine ⟨a • s₁ + b • s₂,
      isConvexFace_probSimplex_finAtomicProbSet.convex hs₁ hs₂ ha hb hab, ?_, ?_⟩
    · rw [(isAffineOn_finAtomicProbSet_momentMap p).map_add_smul hs₁ hs₂ ha hb hab, hmom₁, hmom₂]
      rfl
    · rw [erealIntegral_smul_add_of_mem_finAtomicProbSet hf hs₁ hs₂ ha hb]
      calc
        (a : EReal) * erealIntegral f s₁ + (b : EReal) * erealIntegral f s₂
          ≤ (a : EReal) * (c₁ : EReal) + (b : EReal) * (c₂ : EReal) :=
          add_le_add (ereal_coe_mul_mono_left ha hint₁) (ereal_coe_mul_mono_left hb hint₂)
        _ = ((a * c₁ + b * c₂ : ℝ) : EReal) := by
          simp [EReal.coe_add, EReal.coe_mul]
  have heq : (fun q ↦ optValFin p f {q}) =
      fun q ↦ sInf ((fun c : ℝ ↦ (c : EReal)) '' {c : ℝ | (q, c) ∈ S}) := by
    ext q
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨c, ⟨s, hs_fin, hmom, hint⟩, rfl⟩
      rw [optValFin_def]
      refine le_trans (sInf_le ?_) hint
      exact Set.mem_image_of_mem _
        (mem_finMomentSet_iff.mpr ⟨hs_fin, Set.mem_singleton_iff.mpr hmom⟩)
    · rw [optValFin_def, le_sInf_iff]
      rintro _ ⟨s, hs_mem, rfl⟩
      rcases eq_or_ne (erealIntegral f s) ⊤ with htop | hne_top
      · rw [htop]; exact le_top
      · obtain ⟨hs_fin, hs_q⟩ := mem_finMomentSet_iff.mp hs_mem
        have hne_bot := erealIntegral_ne_bot_of_mem_finAtomicProbSet hf hs_fin
        lift erealIntegral f s to ℝ using ⟨hne_top, hne_bot⟩ with c hc
        exact sInf_le ⟨c, ⟨s, hs_fin, Set.mem_singleton_iff.mp hs_q, hc.symm.le⟩, rfl⟩
  rw [heq]
  exact isExtendedConvex_sInf_fiber hS_conv

/-- For any `f : X → EReal` avoiding `⊥`, the singleton optimal value functions `optValFin` and
`optValAffIndep` coincide pointwise on `Fin d → ℝ`. -/
theorem optValFin_singleton_eq_optValAffIndep_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ)
    {f : X → EReal} (hf : ∀ x, f x ≠ ⊥) :
    (fun q ↦ optValFin p f {q}) = fun q ↦ optValAffIndep p f {q} := by
  ext q
  exact optValFin_eq_optValAffIndep p hf (convex_singleton q) isClosed_singleton

/-- Jensen lower bound for `optValFin`: if `h : (Fin d → ℝ) → EReal` is extended-real convex, avoids
`⊥`, and satisfies `h ∘ p ≤ f`, then `h q ≤ optValFin p f {q}` for all `q : Fin d → ℝ`. -/
private theorem le_optValFin_singleton_of_comp_le {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} {p : X → Fin d → ℝ} {f : X → EReal}
    {h : (Fin d → ℝ) → EReal} (hh_ne : ∀ y, h y ≠ ⊥) (hh_conv : IsExtendedConvex h)
    (hhf : h ∘ p ≤ f) (q : Fin d → ℝ) :
    h q ≤ optValFin p f {q} := by
  have hf_ne : ∀ x, f x ≠ ⊥ := fun x ↦ ne_bot_of_le_ne_bot (hh_ne (p x)) (hhf x)
  rw [optValFin_def]
  refine le_sInf ?_
  rintro _ ⟨s, hs_mem, rfl⟩
  obtain ⟨hs_fin, hs_q⟩ := mem_finMomentSet_iff.mp hs_mem
  obtain ⟨k, x, w, -, hw_pos, hw_sum, rfl⟩ := mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs_fin
  have hq_eq : q = ∑ i, w i • p (x i) := by
    have hmom := Set.mem_singleton_iff.mp hs_q
    rw [momentMap_sum_diracSignedMeasure (fun i ↦ (hw_pos i).le) p] at hmom
    exact hmom.symm
  rw [hq_eq, erealIntegral_sum_diracSignedMeasure (fun i ↦ (hw_pos i).le) hf_ne]
  calc
    h (∑ i, w i • p (x i)) ≤ ∑ i, (w i : EReal) * h (p (x i)) :=
      hh_conv.map_sum_le hh_ne (fun i ↦ p (x i)) (fun i ↦ (hw_pos i).le) hw_sum
    _ ≤ ∑ i, (w i : EReal) * f (x i) :=
      Finset.sum_le_sum fun i _ ↦ ereal_coe_mul_mono_left (hw_pos i).le (hhf (x i))

/-- Evaluating `optValFin p f {p x}` at a point `x : X` never exceeds `f x`, since the Dirac measure
at `x` belongs to `finMomentSet p {p x}`. -/
theorem optValFin_singleton_comp_le {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {d : ℕ} (p : X → Fin d → ℝ) (f : X → EReal) (x : X) :
    optValFin p f {p x} ≤ f x := by
  rw [optValFin_def]
  have hmem : diracSignedMeasure x ∈ finMomentSet p {p x} :=
    mem_finMomentSet_iff.mpr
      ⟨pointMeasures_subset_finAtomicProbSet (diracSignedMeasure_mem_pointMeasures x),
        by simp⟩
  exact le_trans (sInf_le (Set.mem_image_of_mem _ hmem))
    (erealIntegral_diracSignedMeasure f x).le

/-- If `f : X → EReal` is bounded below by a `p`-convex function, then `optValFin p f {q} ≠ ⊥`
for every `q : Fin d → ℝ`. -/
theorem optValFin_singleton_ne_bot_of_bddBelow {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} {p : X → Fin d → ℝ} {f : X → EReal}
    (hbdd : ∃ g : X → EReal, IsPConvex p g ∧ g ≤ f) (q : Fin d → ℝ) :
    optValFin p f {q} ≠ ⊥ := by
  rcases hbdd with ⟨_, hg₀_p, hh₀_le⟩
  obtain ⟨h₀, hh₀_ne, hh₀_conv, rfl⟩ := isPConvex_iff.mp hg₀_p
  exact ne_bot_of_le_ne_bot (hh₀_ne q)
    (le_optValFin_singleton_of_comp_le hh₀_ne hh₀_conv hh₀_le q)

/-- Generalized Dacorogna theorem: if `f : X → EReal` is bounded below by a `p`-convex function,
then its `p`-convex envelope coincides with `(fun q ↦ optValFin p f {q}) ∘ p`. -/
theorem pConvexEnvelope_eq_optValFin_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} {p : X → Fin d → ℝ} {f : X → EReal}
    (hbdd : ∃ g : X → EReal, IsPConvex p g ∧ g ≤ f) :
    pConvexEnvelope p f = fun x ↦ optValFin p f {p x} := by
  have hf_ne : ∀ x, f x ≠ ⊥ := by
    rcases hbdd with ⟨g₀, hg₀_p, hg₀_le⟩
    exact fun x ↦ ne_bot_of_le_ne_bot (hg₀_p.ne_bot x) (hg₀_le x)
  have hg_conv : IsExtendedConvex (fun q ↦ optValFin p f {q}) :=
    isExtendedConvex_optValFin_singleton p hf_ne
  have hg_ne : ∀ q, optValFin p f {q} ≠ ⊥ :=
    optValFin_singleton_ne_bot_of_bddBelow hbdd
  have hg_pconv : IsPConvex p (fun x ↦ optValFin p f {p x}) :=
    isPConvex_iff.mpr ⟨fun q ↦ optValFin p f {q}, hg_ne, hg_conv, rfl⟩
  refine le_antisymm ?_
    (le_pConvexEnvelope_of_isPConvex hg_pconv (optValFin_singleton_comp_le p f))
  intro x
  rw [pConvexEnvelope_def]
  refine sSup_le ?_
  rintro _ ⟨g, hgf, hg_p, rfl⟩
  obtain ⟨h, hh_ne, hh_conv, rfl⟩ := isPConvex_iff.mp hg_p
  exact le_optValFin_singleton_of_comp_le hh_ne hh_conv hgf (p x)

/-- Affinely independent finitely atomic representation of the `p`-convex envelope when `f` is
bounded below by a `p`-convex function: `pConvexEnvelope p f x = optValAffIndep p f {p x}`. -/
theorem pConvexEnvelope_eq_optValAffIndep_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} {p : X → Fin d → ℝ} {f : X → EReal}
    (hbdd : ∃ g : X → EReal, IsPConvex p g ∧ g ≤ f) :
    pConvexEnvelope p f = fun x ↦ optValAffIndep p f {p x} := by
  have hf_ne : ∀ x, f x ≠ ⊥ := by
    rcases hbdd with ⟨g₀, hg₀_p, hg₀_le⟩
    exact fun x ↦ ne_bot_of_le_ne_bot (hg₀_p.ne_bot x) (hg₀_le x)
  rw [pConvexEnvelope_eq_optValFin_singleton hbdd]
  ext x
  exact congr_fun (optValFin_singleton_eq_optValAffIndep_singleton p hf_ne) (p x)

end DacorognaProposition

/-! ### 2. `k`-atomic optimal values and Rockafellar's `(d + 1)`-point convex-hull formula -/

section KAtomicAndConvexHull

/-- Optimal value `g_m(C)` of a generalized moment problem restricted to finitely atomic probability
measures in `finMomentSet p C` that are `k`-atomic for some `k ≤ m`. -/
@[expose] noncomputable def optValKAtomic {X : Type*} [MeasurableSpace X] (m : ℕ) {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (C : Set (Fin d → ℝ)) : EReal :=
  sInf (erealIntegral f '' {s ∈ finMomentSet p C | ∃ k ≤ m, IsKAtomic k s})

/-- Definitional unfolding of `optValKAtomic`. -/
theorem optValKAtomic_def {X : Type*} [MeasurableSpace X] (m : ℕ) {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (C : Set (Fin d → ℝ)) :
    optValKAtomic m p f C =
      sInf (erealIntegral f '' {s ∈ finMomentSet p C | ∃ k ≤ m, IsKAtomic k s}) := by
  rfl

/-- Unconditional lower bound `optValFin p f C ≤ optValKAtomic m p f C`. -/
theorem optValFin_le_optValKAtomic {X : Type*} [MeasurableSpace X] (m : ℕ) {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (C : Set (Fin d → ℝ)) :
    optValFin p f C ≤ optValKAtomic m p f C :=
  sInf_le_sInf (Set.image_mono fun _ hs ↦ hs.1)

/-- For `m = d + 1` and measurable singletons, every measure in `affIndepMomentSet p C` is
`k`-atomic for some `k ≤ d + 1`, yielding `optValKAtomic (d + 1) p f C ≤ optValAffIndep p f C`. -/
theorem optValKAtomic_succ_le_optValAffIndep {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ) (f : X → EReal)
    (C : Set (Fin d → ℝ)) :
    optValKAtomic (d + 1) p f C ≤ optValAffIndep p f C := by
  refine sInf_le_sInf (Set.image_mono fun s hs ↦ ⟨affIndepMomentSet_subset_finMomentSet p C hs, ?_⟩)
  obtain ⟨k, x, w, hk_le, hx_inj, hw_pos, -, hs_eq, -⟩ :=
    mem_affIndepProbSet_iff_exists_pos_atoms.mp (mem_affIndepMomentSet_iff.mp hs).1
  exact ⟨k, hk_le, isKAtomic_def.mpr ⟨x, w, hx_inj, hw_pos, hs_eq⟩⟩

/-- On closed convex targets `C ⊆ Fin d → ℝ` and for any `f : X → EReal` avoiding `⊥`, the
`(d + 1)`-atomic optimal value coincides with both `optValFin` and `optValAffIndep`. -/
theorem optValKAtomic_succ_eq_optValFin {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ)
    {f : X → EReal} (hf : ∀ x, f x ≠ ⊥)
    {C : Set (Fin d → ℝ)} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) :
    optValKAtomic (d + 1) p f C = optValFin p f C ∧
      optValKAtomic (d + 1) p f C = optValAffIndep p f C := by
  have hfin_ai := optValFin_eq_optValAffIndep p hf hC_conv hC_closed
  have heq : optValKAtomic (d + 1) p f C = optValFin p f C :=
    le_antisymm
      ((optValKAtomic_succ_le_optValAffIndep p f C).trans_eq hfin_ai.symm)
      (optValFin_le_optValKAtomic (d + 1) p f C)
  exact ⟨heq, heq.trans hfin_ai⟩

private lemma sum_fin_pad {M : Type*} [AddCommMonoid M] {k m : ℕ} (hk_le : k ≤ m)
    (F : Fin m → M) (G : Fin k → M)
    (hFG : ∀ i : Fin k, F ⟨i.1, i.2.trans_le hk_le⟩ = G i)
    (h0 : ∀ j : Fin m, ¬ j.1 < k → F j = 0) :
    ∑ j : Fin m, F j = ∑ i : Fin k, G i := by
  let emb : Fin k ↪ Fin m :=
    ⟨fun i ↦ ⟨i.1, i.2.trans_le hk_le⟩,
      fun a b hab ↦ Fin.ext (by simpa using congr_arg Fin.val hab)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
  · exact Finset.sum_congr rfl fun i _ ↦ hFG i
  · intro j _ hj_not
    refine h0 j fun hj_lt ↦ hj_not ?_
    exact Finset.mem_map.mpr ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Equivalence between `optValKAtomic (d + 1) p f {q}` and the `(d + 1)`-point convex-combination
infimum over arbitrary `(d + 1)`-tuples in `X` and nonnegative weights summing to `1`. -/
theorem optValKAtomic_succ_singleton_eq_sInf_fin_comb {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ)
    {f : X → EReal} (hf : ∀ x, f x ≠ ⊥) (q : Fin d → ℝ) :
    optValKAtomic (d + 1) p f {q} =
      sInf {v : EReal | ∃ (x_seq : Fin (d + 1) → X) (w : Fin (d + 1) → ℝ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        q = ∑ i, w i • p (x_seq i) ∧ v = ∑ i, (w i : EReal) * f (x_seq i)} := by
  have hk_eq := (optValKAtomic_succ_eq_optValFin p hf (convex_singleton q) isClosed_singleton).1
  refine le_antisymm ?_ ?_
  · rw [hk_eq]
    refine le_sInf ?_
    rintro _ ⟨x_seq, w, hw_nn, hw_sum, hq_eq, rfl⟩
    let s : SignedMeasure X := ∑ i, w i • diracSignedMeasure (x_seq i)
    have hs_fin : s ∈ finMomentSet p {q} := by
      refine mem_finMomentSet_iff.mpr ⟨?_, ?_⟩
      · exact isConvexFace_probSimplex_finAtomicProbSet.convex.sum_mem
          (fun i _ ↦ hw_nn i) hw_sum fun i _ ↦
            pointMeasures_subset_finAtomicProbSet (diracSignedMeasure_mem_pointMeasures (x_seq i))
      · rw [momentMap_sum_diracSignedMeasure hw_nn p, Set.mem_singleton_iff, hq_eq]
    rw [← erealIntegral_sum_diracSignedMeasure hw_nn hf, optValFin_def]
    exact sInf_le (Set.mem_image_of_mem _ hs_fin)
  · rw [optValKAtomic_def, le_sInf_iff]
    rintro _ ⟨s, ⟨hs_mem, k, hk_le, hk_atom⟩, rfl⟩
    obtain ⟨x, w, -, hw_pos, hs_eq⟩ := isKAtomic_def.mp hk_atom
    obtain ⟨hs_fin, hs_q⟩ := mem_finMomentSet_iff.mp hs_mem
    have hw_sum : ∑ i, w i = 1 := by
      have hmom := momentMap_sum_diracSignedMeasure (x := x) (fun i ↦ (hw_pos i).le)
        (fun _ : X ↦ (fun _ : Fin 1 ↦ (1 : ℝ)))
      have h1 : momentMap (fun _ : X ↦ (fun _ : Fin 1 ↦ (1 : ℝ))) s 0 = 1 := by
        have hs_prob := finAtomicProbSet_subset_probSimplex hs_fin
        let _ : IsProbabilityMeasure (toMeasureOfNonneg s hs_prob.1) :=
          isProbabilityMeasure_toMeasureOfNonneg hs_prob
        rw [momentMap_eq_integral_toMeasureOfNonneg hs_prob.1]
        simp
      rw [hs_eq, hmom] at h1
      simpa using h1
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hw_sum
      · exact hpos
    let x_pad : Fin (d + 1) → X := fun j ↦ if h : j.1 < k then x ⟨j.1, h⟩ else x ⟨0, hk_pos⟩
    let w_pad : Fin (d + 1) → ℝ := fun j ↦ if h : j.1 < k then w ⟨j.1, h⟩ else 0
    have hw_pad_nn : ∀ j, 0 ≤ w_pad j := by
      intro j
      dsimp only [w_pad]
      split_ifs with h
      · exact (hw_pos ⟨j.1, h⟩).le
      · exact le_rfl
    have hw_pad_sum : ∑ j, w_pad j = 1 := by
      rw [sum_fin_pad hk_le w_pad w
        (fun i ↦ by simp [w_pad, i.2])
        (fun j hj ↦ by simp [w_pad, hj])]
      exact hw_sum
    have hq_pad : q = ∑ j, w_pad j • p (x_pad j) := by
      rw [sum_fin_pad hk_le (fun j ↦ w_pad j • p (x_pad j)) (fun i ↦ w i • p (x i))
        (fun i ↦ by simp [w_pad, x_pad, i.2])
        (fun j hj ↦ by simp [w_pad, hj])]
      have hmom := Set.mem_singleton_iff.mp hs_q
      rw [hs_eq, momentMap_sum_diracSignedMeasure (fun i ↦ (hw_pos i).le) p] at hmom
      exact hmom.symm
    have hint_pad : erealIntegral f s = ∑ j, (w_pad j : EReal) * f (x_pad j) := by
      rw [hs_eq, erealIntegral_sum_diracSignedMeasure (fun i ↦ (hw_pos i).le) hf,
        sum_fin_pad hk_le (fun j ↦ (w_pad j : EReal) * f (x_pad j))
          (fun i ↦ (w i : EReal) * f (x i))
          (fun i ↦ by simp [w_pad, x_pad, i.2])
          (fun j hj ↦ by simp [w_pad, hj])]
    exact sInf_le ⟨x_pad, w_pad, hw_pad_nn, hw_pad_sum, hq_pad, hint_pad⟩

/-- Rockafellar's `(d + 1)`-point formula for the convex hull of a function on `Fin d → ℝ` bounded
below by an extended-real convex function avoiding `⊥`, deduced directly from the generalized moment
envelope theorem. -/
theorem convexHullFun_eq_sInf_fin_comb {d : ℕ} {f : (Fin d → ℝ) → EReal}
    (hbdd : ∃ h₀ : (Fin d → ℝ) → EReal, (∀ x, h₀ x ≠ ⊥) ∧ IsExtendedConvex h₀ ∧ h₀ ≤ f)
    (x : Fin d → ℝ) :
    convexHullFun f x =
      sInf {v : EReal | ∃ (x_seq : Fin (d + 1) → Fin d → ℝ) (w : Fin (d + 1) → ℝ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        x = ∑ i, w i • x_seq i ∧ v = ∑ i, (w i : EReal) * f (x_seq i)} := by
  rcases hbdd with ⟨h₀, hh₀_ne, hh₀_conv, hh₀_le⟩
  have hf_ne : ∀ y, f y ≠ ⊥ := fun y ↦ ne_bot_of_le_ne_bot (hh₀_ne y) (hh₀_le y)
  have hp_bdd : ∃ g : (Fin d → ℝ) → EReal, IsPConvex id g ∧ g ≤ f :=
    ⟨h₀, isPConvex_id_iff.mpr ⟨hh₀_ne, hh₀_conv⟩, hh₀_le⟩
  have h1 := (congr_fun
    (pConvexEnvelope_id_eq_convexHullFun_of_bddBelow ⟨h₀, hh₀_ne, hh₀_conv, hh₀_le⟩) x).symm
  have h2 := congr_fun (pConvexEnvelope_eq_optValFin_singleton hp_bdd) x
  dsimp only [id] at h2
  rw [h1, h2,
    ← (optValKAtomic_succ_eq_optValFin id hf_ne (convex_singleton x) isClosed_singleton).1,
    optValKAtomic_succ_singleton_eq_sInf_fin_comb id hf_ne x]
  rfl

/-- Affinely-independent-support refinement of Rockafellar's `(d + 1)`-point convex-hull formula on
`Fin d → ℝ`: the infimum may be restricted to convex combinations whose positive-weight points are
affinely independent. -/
theorem convexHullFun_eq_sInf_affIndep_comb {d : ℕ} {f : (Fin d → ℝ) → EReal}
    (hbdd : ∃ h₀ : (Fin d → ℝ) → EReal, (∀ x, h₀ x ≠ ⊥) ∧ IsExtendedConvex h₀ ∧ h₀ ≤ f)
    (x : Fin d → ℝ) :
    convexHullFun f x =
      sInf {v : EReal | ∃ (x_seq : Fin (d + 1) → Fin d → ℝ) (w : Fin (d + 1) → ℝ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        AffineIndependent ℝ (fun i : {i : Fin (d + 1) // 0 < w i} ↦ x_seq i.1) ∧
        x = ∑ i, w i • x_seq i ∧ v = ∑ i, (w i : EReal) * f (x_seq i)} := by
  rcases hbdd with ⟨h₀, hh₀_ne, hh₀_conv, hh₀_le⟩
  have hf_ne : ∀ y, f y ≠ ⊥ := fun y ↦ ne_bot_of_le_ne_bot (hh₀_ne y) (hh₀_le y)
  have hp_bdd : ∃ g : (Fin d → ℝ) → EReal, IsPConvex id g ∧ g ≤ f :=
    ⟨h₀, isPConvex_id_iff.mpr ⟨hh₀_ne, hh₀_conv⟩, hh₀_le⟩
  refine le_antisymm ?_ ?_
  · rw [convexHullFun_eq_sInf_fin_comb ⟨h₀, hh₀_ne, hh₀_conv, hh₀_le⟩ x]
    exact sInf_le_sInf fun _ ⟨x_seq, w, hw_nn, hw_sum, _, hx, hv⟩ ↦
      ⟨x_seq, w, hw_nn, hw_sum, hx, hv⟩
  · have h1 := (congr_fun
      (pConvexEnvelope_id_eq_convexHullFun_of_bddBelow ⟨h₀, hh₀_ne, hh₀_conv, hh₀_le⟩) x).symm
    have h2 := congr_fun (pConvexEnvelope_eq_optValAffIndep_singleton hp_bdd) x
    dsimp only [id] at h2
    rw [h1, h2, optValAffIndep_def, le_sInf_iff]
    rintro _ ⟨s, hs_mem, rfl⟩
    obtain ⟨hs_ai, hs_x⟩ := mem_affIndepMomentSet_iff.mp hs_mem
    obtain ⟨k, z, u, hk_le, -, hu_pos, hu_sum, hs_eq, haff⟩ :=
      mem_affIndepProbSet_iff_exists_pos_atoms.mp hs_ai
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hu_sum
      · exact hpos
    let x_seq : Fin (d + 1) → Fin d → ℝ :=
      fun j ↦ if h : j.1 < k then z ⟨j.1, h⟩ else z ⟨0, hk_pos⟩
    let w : Fin (d + 1) → ℝ := fun j ↦ if h : j.1 < k then u ⟨j.1, h⟩ else 0
    have hw_nn : ∀ j, 0 ≤ w j := by
      intro j
      dsimp only [w]
      split_ifs with h
      · exact (hu_pos ⟨j.1, h⟩).le
      · exact le_rfl
    have hw_sum : ∑ j, w j = 1 := by
      rw [sum_fin_pad hk_le w u
        (fun i ↦ by simp [w, i.2])
        (fun j hj ↦ by simp [w, hj])]
      exact hu_sum
    have hlt_of_pos : ∀ j : Fin (d + 1), 0 < w j → j.1 < k := by
      intro j hj
      by_contra hnot
      simp [w, hnot] at hj
    let emb : {j : Fin (d + 1) // 0 < w j} ↪ Fin k :=
      ⟨fun j ↦ ⟨j.1.1, hlt_of_pos j.1 j.2⟩,
        fun a b hab ↦ Subtype.ext (Fin.ext (by simpa using congr_arg Fin.val hab))⟩
    have haff_pos : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // 0 < w j} ↦ x_seq j.1) := by
      have hfun : (fun j : {j : Fin (d + 1) // 0 < w j} ↦ x_seq j.1) = z ∘ emb := by
        ext j c
        have hj_lt : j.1.1 < k := hlt_of_pos j.1 j.2
        dsimp only [Function.comp_apply, x_seq, emb]
        rw [dite_eq_left hj_lt]
        rfl
      rw [hfun]
      exact haff.comp_embedding emb
    have hx_eq : x = ∑ j, w j • x_seq j := by
      rw [sum_fin_pad hk_le (fun j ↦ w j • x_seq j) (fun i ↦ u i • z i)
        (fun i ↦ by simp [w, x_seq, i.2])
        (fun j hj ↦ by simp [w, hj])]
      have hmom := Set.mem_singleton_iff.mp hs_x
      rw [hs_eq, momentMap_sum_diracSignedMeasure (fun i ↦ (hu_pos i).le) id] at hmom
      exact hmom.symm
    have hint_eq : erealIntegral f s = ∑ j, (w j : EReal) * f (x_seq j) := by
      rw [hs_eq, erealIntegral_sum_diracSignedMeasure (fun i ↦ (hu_pos i).le) hf_ne,
        sum_fin_pad hk_le (fun j ↦ (w j : EReal) * f (x_seq j))
          (fun i ↦ (u i : EReal) * f (z i))
          (fun i ↦ by simp [w, x_seq, i.2])
          (fun j hj ↦ by simp [w, hj])]
    exact sInf_le ⟨x_seq, w, hw_nn, hw_sum, haff_pos, hx_eq, hint_eq⟩

end KAtomicAndConvexHull

/-! ### 3. Measurable real-bounded-below corollary for `p`-convex envelopes -/

section DacorognaCorollary

/-- When singletons in `X` are measurable, `Q ⊆ probSimplex X` is convex and contains all point
measures `pointMeasures X`, and `f : X → EReal` is measurable and bounded below by a real constant,
all four singleton optimal value functions `optVal`, `optValFin`, `optValAffIndep`, and `optValExt`
coincide and `pConvexEnvelope p f = (fun q ↦ optValFin p f {q}) ∘ p`. -/
theorem optVal_singleton_and_pConvexEnvelope_eq {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (hP1 : pointMeasures X ⊆ Q) (p : X → Fin d → ℝ) {f : X → EReal}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, (M : EReal) ≤ f x) :
    (fun q ↦ optVal Q p f {q}) = (fun q ↦ optValFin p f {q}) ∧
      (fun q ↦ optValFin p f {q}) = (fun q ↦ optValAffIndep p f {q}) ∧
      (fun q ↦ optValAffIndep p f {q}) = (fun q ↦ optValExt Q p f {q}) ∧
      pConvexEnvelope p f = (fun x ↦ optValFin p f {p x}) := by
  have hpoint : ∀ q : Fin d → ℝ,
      optVal Q p f {q} = optValFin p f {q} ∧
        optValFin p f {q} = optValAffIndep p f {q} ∧
        optValAffIndep p f {q} = optValExt Q p f {q} :=
    fun q ↦ optVal_eq_optValFin_eq_optValAffIndep_eq_optValExt
      hQ_sub hQ_conv hP1 p hf_meas hf_bdd (convex_singleton q) isClosed_singleton
  obtain ⟨M, hM⟩ := hf_bdd
  have hp_bdd : ∃ g : X → EReal, IsPConvex p g ∧ g ≤ f :=
    ⟨fun _ ↦ (M : EReal), isPConvex_const p (EReal.coe_ne_bot M), hM⟩
  exact ⟨funext fun q ↦ (hpoint q).1, funext fun q ↦ (hpoint q).2.1,
    funext fun q ↦ (hpoint q).2.2, pConvexEnvelope_eq_optValFin_singleton hp_bdd⟩

/-- Representation of `pConvexEnvelope p f` via the full moment LP optimal value `optVal Q p f`
for measurable `f` bounded below by a real constant. -/
theorem pConvexEnvelope_eq_optVal_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (hP1 : pointMeasures X ⊆ Q) (p : X → Fin d → ℝ) {f : X → EReal}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, (M : EReal) ≤ f x) :
    pConvexEnvelope p f = fun x ↦ optVal Q p f {p x} := by
  obtain ⟨h1, -, -, h4⟩ :=
    optVal_singleton_and_pConvexEnvelope_eq hQ_sub hQ_conv hP1 p hf_meas hf_bdd
  rw [h4]
  ext x
  exact (congr_fun h1 (p x)).symm

/-- Representation of `pConvexEnvelope p f` via the extreme-point moment LP optimal value
`optValExt Q p f` for measurable `f` bounded below by a real constant. -/
theorem pConvexEnvelope_eq_optValExt_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (hP1 : pointMeasures X ⊆ Q) (p : X → Fin d → ℝ) {f : X → EReal}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, (M : EReal) ≤ f x) :
    pConvexEnvelope p f = fun x ↦ optValExt Q p f {p x} := by
  obtain ⟨-, h2, h3, h4⟩ :=
    optVal_singleton_and_pConvexEnvelope_eq hQ_sub hQ_conv hP1 p hf_meas hf_bdd
  rw [h4]
  ext x
  exact (congr_fun h2 (p x)).trans (congr_fun h3 (p x))

end DacorognaCorollary

/-! ### 4. Old and new representations of Dacorogna's polyconvex envelope -/

section PolyconvexRepresentations

/-- If `f : Matrix (Fin m) (Fin n) ℝ → EReal` is bounded below by a polyconvex function, then its
polyconvex envelope equals `M ↦ optValFin matrixMinors f {matrixMinors M}`. -/
theorem polyconvexEnvelope_eq_optValFin {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → EReal}
    (hbdd : ∃ g : Matrix (Fin m) (Fin n) ℝ → EReal, IsPolyconvex g ∧ g ≤ f) :
    polyconvexEnvelope f = fun M ↦ optValFin matrixMinors f {matrixMinors M} := by
  simp_rw [isPolyconvex_iff] at hbdd
  rw [polyconvexEnvelope_def]
  exact pConvexEnvelope_eq_optValFin_singleton hbdd

/-- If `f : Matrix (Fin m) (Fin n) ℝ → EReal` is bounded below by a polyconvex function, then its
polyconvex envelope equals `M ↦ optValAffIndep matrixMinors f {matrixMinors M}`. -/
theorem polyconvexEnvelope_eq_optValAffIndep {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → EReal}
    (hbdd : ∃ g : Matrix (Fin m) (Fin n) ℝ → EReal, IsPolyconvex g ∧ g ≤ f) :
    polyconvexEnvelope f = fun M ↦ optValAffIndep matrixMinors f {matrixMinors M} := by
  simp_rw [isPolyconvex_iff] at hbdd
  rw [polyconvexEnvelope_def]
  exact pConvexEnvelope_eq_optValAffIndep_singleton hbdd

/-- Representation of `polyconvexEnvelope f M` as `optValKAtomic (minorDim m n + 1)` evaluated at
`{matrixMinors M}` when `f` has a polyconvex lower bound. -/
theorem polyconvexEnvelope_eq_optValKAtomic {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → EReal}
    (hbdd : ∃ g : Matrix (Fin m) (Fin n) ℝ → EReal, IsPolyconvex g ∧ g ≤ f)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    polyconvexEnvelope f M =
      optValKAtomic (minorDim m n + 1) matrixMinors f {matrixMinors M} := by
  have hf_ne : ∀ A, f A ≠ ⊥ := by
    rcases hbdd with ⟨g₀, hg₀_p, hg₀_le⟩
    exact fun A ↦ ne_bot_of_le_ne_bot ((isPolyconvex_iff.mp hg₀_p).ne_bot A) (hg₀_le A)
  rw [congr_fun (polyconvexEnvelope_eq_optValFin hbdd) M,
    ← (optValKAtomic_succ_eq_optValFin matrixMinors hf_ne
        (convex_singleton (matrixMinors M)) isClosed_singleton).1]

/-- Dacorogna's `(d + 1)`-matrix representation of the polyconvex envelope (`d = minorDim m n`)
for any matrix energy density `f` bounded below by a polyconvex function. -/
theorem polyconvexEnvelope_eq_sInf_fin_comb {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → EReal}
    (hbdd : ∃ g : Matrix (Fin m) (Fin n) ℝ → EReal, IsPolyconvex g ∧ g ≤ f)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    polyconvexEnvelope f M =
      sInf {v : EReal |
        ∃ (M_seq : Fin (minorDim m n + 1) → Matrix (Fin m) (Fin n) ℝ)
          (w : Fin (minorDim m n + 1) → ℝ),
          (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
          matrixMinors M = ∑ i, w i • matrixMinors (M_seq i) ∧
          v = ∑ i, (w i : EReal) * f (M_seq i)} := by
  have hf_ne : ∀ A, f A ≠ ⊥ := by
    rcases hbdd with ⟨g₀, hg₀_p, hg₀_le⟩
    exact fun A ↦ ne_bot_of_le_ne_bot ((isPolyconvex_iff.mp hg₀_p).ne_bot A) (hg₀_le A)
  rw [polyconvexEnvelope_eq_optValKAtomic hbdd M,
    optValKAtomic_succ_singleton_eq_sInf_fin_comb matrixMinors hf_ne (matrixMinors M)]

/-- On the Polish Borel space `Matrix (Fin m) (Fin n) ℝ`, every Borel probability measure is Radon:
`radonProbSet (Matrix (Fin m) (Fin n) ℝ) = probSimplex (Matrix (Fin m) (Fin n) ℝ)`. -/
theorem radonProbSet_matrix_eq_probSimplex (m n : ℕ) :
    radonProbSet (Matrix (Fin m) (Fin n) ℝ) = probSimplex (Matrix (Fin m) (Fin n) ℝ) := by
  let _ : SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin n → ℝ))
  let _ : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Matrix (Fin m) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Fin m → Fin n → ℝ))
  exact radonProbSet_eq_probSimplex_of_polish

/-- For every target minor vector `q : Fin (minorDim m n) → ℝ`, the extreme points of the Borel
probability moment constraint set on `Matrix (Fin m) (Fin n) ℝ` coincide with the affinely
independent finitely atomic moment set: `ext G(q) = G_ai(q)`. -/
theorem extremePoints_momentConstraintSet_probSimplex_matrixMinors_eq {m n : ℕ}
    (q : Fin (minorDim m n) → ℝ) :
    (momentConstraintSet (probSimplex (Matrix (Fin m) (Fin n) ℝ))
      matrixMinors {q}).extremePoints ℝ = affIndepMomentSet matrixMinors {q} := by
  let _ : SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin n → ℝ))
  exact Subset.antisymm
    (extremePoints_momentConstraintSet_subset_of_isConvexFace_probSimplex
      (Set.isConvexFace_self convex_probSimplex)
      (Or.inr extremePoints_probSimplex_eq_pointMeasures_of_secondCountable) matrixMinors {q})
    (affIndepMomentSet_subset_extremePoints_momentConstraintSet
      Subset.rfl convex_probSimplex pointMeasures_subset_probSimplex matrixMinors ⟨q, rfl⟩)

/-- Full Borel, finitely atomic, affinely independent atomic, and extreme-point moment LP
characterizations of `polyconvexEnvelope f` for Borel measurable
`f : Matrix (Fin m) (Fin n) ℝ → EReal` bounded below by a real constant. -/
theorem polyconvexEnvelope_eq_optVal_and_optValExt {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → EReal} (hf_meas : Measurable f)
    (hf_bdd : ∃ c : ℝ, ∀ M, (c : EReal) ≤ f M) :
    (fun q ↦ optVal (probSimplex (Matrix (Fin m) (Fin n) ℝ)) matrixMinors f {q}) =
        (fun q ↦ optValFin matrixMinors f {q}) ∧
      (fun q ↦ optValFin matrixMinors f {q}) =
        (fun q ↦ optValAffIndep matrixMinors f {q}) ∧
      (fun q ↦ optValAffIndep matrixMinors f {q}) =
        (fun q ↦ optValExt (probSimplex (Matrix (Fin m) (Fin n) ℝ)) matrixMinors f {q}) ∧
      polyconvexEnvelope f =
        (fun M ↦
          optVal (probSimplex (Matrix (Fin m) (Fin n) ℝ)) matrixMinors f {matrixMinors M}) ∧
      polyconvexEnvelope f =
        (fun M ↦
          optValExt (probSimplex (Matrix (Fin m) (Fin n) ℝ)) matrixMinors f {matrixMinors M}) ∧
      polyconvexEnvelope f =
        (fun M ↦ optValAffIndep matrixMinors f {matrixMinors M}) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    optVal_singleton_and_pConvexEnvelope_eq
      (Q := probSimplex (Matrix (Fin m) (Fin n) ℝ))
      Subset.rfl convex_probSimplex pointMeasures_subset_probSimplex matrixMinors hf_meas hf_bdd
  have hp_opt : polyconvexEnvelope f =
      fun M ↦ optVal (probSimplex (Matrix (Fin m) (Fin n) ℝ)) matrixMinors f {matrixMinors M} := by
    rw [polyconvexEnvelope_def]
    exact pConvexEnvelope_eq_optVal_singleton
      Subset.rfl convex_probSimplex pointMeasures_subset_probSimplex matrixMinors hf_meas hf_bdd
  have hp_ext : polyconvexEnvelope f =
      fun M ↦ optValExt (probSimplex (Matrix (Fin m) (Fin n) ℝ))
        matrixMinors f {matrixMinors M} := by
    rw [polyconvexEnvelope_def]
    exact pConvexEnvelope_eq_optValExt_singleton
      Subset.rfl convex_probSimplex pointMeasures_subset_probSimplex matrixMinors hf_meas hf_bdd
  have hp_ai : polyconvexEnvelope f =
      fun M ↦ optValAffIndep matrixMinors f {matrixMinors M} := by
    rw [polyconvexEnvelope_def, h4]
    ext M
    exact congr_fun h2 (matrixMinors M)
  exact ⟨h1, h2, h3, hp_opt, hp_ext, hp_ai⟩

/-- Concrete non-vacuity and multi-well benchmark on `2 × 2` real matrices: the determinant-well
energy density `f(M) = (det M - 1)^2` is Borel measurable, nonnegative, polyconvex, and non-convex
(vanishing at both `I` and `-I` while taking value `1` at `0`), so its classical convex envelope at
`0` collapses to `0` (`Cf(0) = 0 < 1 = Pf(0)`) while `polyconvexEnvelope f = f` agrees
simultaneously with all four Borel, finitely atomic, affinely independent, and extreme-point moment
LP optimal values. -/
theorem example_det_well_polyconvexEnvelope :
    let f : Matrix (Fin 2) (Fin 2) ℝ → EReal := fun M ↦ (((M.det - 1) ^ 2 : ℝ) : EReal)
    Measurable f ∧
      (∀ M, ((0 : ℝ) : EReal) ≤ f M) ∧
      IsPolyconvex f ∧
      ¬ IsExtendedConvex f ∧
      pConvexEnvelope (matrixEntryLinearEquiv 2 2) f 0 = 0 ∧
      polyconvexEnvelope f 0 = 1 ∧
      polyconvexEnvelope f =
        (fun M ↦
          optVal (probSimplex (Matrix (Fin 2) (Fin 2) ℝ)) matrixMinors f {matrixMinors M}) ∧
      polyconvexEnvelope f =
        (fun M ↦
          optValExt (probSimplex (Matrix (Fin 2) (Fin 2) ℝ)) matrixMinors f {matrixMinors M}) ∧
      polyconvexEnvelope f =
        (fun M ↦ optValAffIndep matrixMinors f {matrixMinors M}) := by
  intro f
  have hf_cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M.det - 1) ^ 2) :=
    ((continuous_id.matrix_det).sub continuous_const).pow 2
  have hf_meas : Measurable f := hf_cont.measurable.coe_real_ereal
  have hf_nn : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ((0 : ℝ) : EReal) ≤ f M :=
    fun M ↦ EReal.coe_le_coe_iff.mpr (sq_nonneg (M.det - 1))
  have hf_poly : IsPolyconvex f := by
    obtain ⟨k, hk⟩ := exists_coord_matrixMinors_eq_det (n := 2) (by decide)
    rw [isPolyconvex_iff, isPConvex_iff]
    refine ⟨fun y ↦ (((y k - 1) ^ 2 : ℝ) : EReal), fun y ↦ EReal.coe_ne_bot _, ?_, ?_⟩
    · rw [isExtendedConvex_coe_iff_convexOn]
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      change (a * x k + b * y k - 1) ^ 2 ≤ a * (x k - 1) ^ 2 + b * (y k - 1) ^ 2
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg ha hb, sq_nonneg (x k - y k)]
    · ext M
      simp only [f, Function.comp_apply, hk M]
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
  have hM₁_det : M₁.det = 1 := by simp [M₁, Matrix.det_fin_two]
  have hM₂_det : M₂.det = 1 := by simp [M₂, Matrix.det_fin_two]
  have hmid_zero : (1 / 2 : ℝ) • M₁ + (1 / 2 : ℝ) • M₂ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₁, M₂]
  have hf_not_conv : ¬ IsExtendedConvex f := by
    rw [isExtendedConvex_coe_iff_convexOn]
    intro hconv
    have hmid : (((1 / 2 : ℝ) • M₁ + (1 / 2 : ℝ) • M₂).det - 1) ^ 2 ≤
        (1 / 2 : ℝ) * (M₁.det - 1) ^ 2 + (1 / 2 : ℝ) * (M₂.det - 1) ^ 2 :=
      hconv.2 (Set.mem_univ M₁) (Set.mem_univ M₂) (by positivity) (by positivity) (by ring)
    rw [hmid_zero, Matrix.det_zero, hM₁_det, hM₂_det] at hmid
    norm_num at hmid
  have hCf_zero : pConvexEnvelope (matrixEntryLinearEquiv 2 2) f 0 = 0 := by
    refine le_antisymm ?_ ?_
    · rw [pConvexEnvelope_def]
      refine sSup_le ?_
      rintro _ ⟨g, hg_le, hg_pconv, rfl⟩
      obtain ⟨hg_ne, hg_conv⟩ := isPConvex_matrixEntryLinearEquiv_iff.mp hg_pconv
      have hcomb := (isExtendedConvex_iff_convex_comb_of_ne_bot hg_ne).mp hg_conv
      have hf₁ : f M₁ = 0 := by dsimp only [f]; rw [hM₁_det]; norm_num
      have hf₂ : f M₂ = 0 := by dsimp only [f]; rw [hM₂_det]; norm_num
      calc
        g 0 = g ((1 / 2 : ℝ) • M₁ + (1 / 2 : ℝ) • M₂) := by rw [hmid_zero]
        _ ≤ ((1 / 2 : ℝ) : EReal) * g M₁ + ((1 / 2 : ℝ) : EReal) * g M₂ :=
          hcomb M₁ M₂ (1 / 2) (1 / 2) (by positivity) (by positivity) (by ring)
        _ ≤ ((1 / 2 : ℝ) : EReal) * f M₁ + ((1 / 2 : ℝ) : EReal) * f M₂ :=
          add_le_add (ereal_coe_mul_mono_left (by positivity) (hg_le M₁))
            (ereal_coe_mul_mono_left (by positivity) (hg_le M₂))
        _ = 0 := by simp [hf₁, hf₂]
    · have hc_p : IsPConvex (matrixEntryLinearEquiv 2 2) (fun _ ↦ (0 : EReal)) :=
        isPConvex_const (matrixEntryLinearEquiv 2 2) (EReal.coe_ne_bot 0)
      exact le_pConvexEnvelope_of_isPConvex hc_p hf_nn 0
  have hPf_zero : polyconvexEnvelope f 0 = 1 := by
    rw [polyconvexEnvelope_eq_self_of_isPolyconvex hf_poly]
    simp [f, Matrix.det_zero]
  obtain ⟨-, -, -, hp_opt, hp_ext, hp_ai⟩ :=
    polyconvexEnvelope_eq_optVal_and_optValExt hf_meas ⟨0, hf_nn⟩
  exact ⟨hf_meas, hf_nn, hf_poly, hf_not_conv, hCf_zero, hPf_zero, hp_opt, hp_ext, hp_ai⟩

end PolyconvexRepresentations

end Papers.arxiv_2606_21391
