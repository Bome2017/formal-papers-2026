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

public import Papers.arxiv_2606_21391.MomentExtremePoints
public import Papers.arxiv_2606_21391.RichterTchakaloff

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Data.EReal.Operations

/-!
# Linear Programs on Probability Measures Under Moment Constraints

This module formalizes under standard Lean axioms the theory of generalized moment linear programs
over sets of probability measures subject to finitely many moment constraints.

Given a measurable space $(X, \mathcal{F})$, a moment map $p : X \to \mathbb{R}^d$, an extended-real
objective $f : X \to [-\infty, +\infty]$, a target set $C \subseteq \mathbb{R}^d$, and an ambient
set $Q \subseteq P$ of probability measures:
1. **Extended-real signed-measure integration and optimal values**: we define `erealIntegral f s`
   via the Jordan decomposition $s = s^+ - s^-$ and establish its agreement with
   `erealMeasureIntegral` on nonnegative signed measures, Dirac evaluation, linearity on finite
   Dirac sums, and convex-combination linearity on `probSimplex X`, followed by the four optimal
   value functions `optValFin` ($g_{\mathrm{fin}}(C)$), `optValAffIndep` ($g_{\mathrm{ai}}(C)$),
   `optVal` ($g(C)$), and `optValExt` ($g_{\mathrm{ext}}(C)$).
2. **Bauer's inequality on finitely atomic moment sets**: for closed convex $C \subseteq
   \mathbb{R}^d$ and any $f : X \to (-\infty, +\infty]$, finite-dimensional Minkowski–Carathéodory
   reduction on each constrained finite-support simplex yields
   $\inf_{\nu \in \mathrm{ext}\,G_{\mathrm{fin}}(C)} \int f \, \mathrm{d}\nu \le
   g_{\mathrm{fin}}(C)$ and hence $g_{\mathrm{fin}}(C) = g_{\mathrm{ai}}(C)$ without measurability
   assumptions on $p$ or $f$.
3. **Richter–Tchakaloff and Weizsäcker–Winkler optimal-value equalities**: for measurable $f$
   bounded below by a real constant, $g_{\mathrm{fin}}(C) \le g(C)$ holds for every $Q \subseteq P$
   (without requiring $P_1 \subseteq Q$); when $Q \subseteq P$ is convex and contains all point
   measures $P_1$ and $C$ is closed and convex, all four optimal values coincide:
   $g(C) = g_{\mathrm{fin}}(C) = g_{\mathrm{ai}}(C) = g_{\mathrm{ext}}(C)$, specializing in
   particular to Radon and $\tau$-smooth Borel probability measures on Hausdorff spaces.
4. **Sharpness counterexamples**: open-segment Bernoulli distributions lacking extreme points
   ($g_{\mathrm{ai}}(C) = g(C) < g_{\mathrm{ext}}(C) = +\infty$) and Lebesgue-absolutely-continuous
   probability measures on $[0, 1]$ lacking point measures
   ($g_{\mathrm{ai}}(C) < g(C) < g_{\mathrm{ext}}(C) = +\infty$).

## Main declarations

* `Papers.arxiv_2606_21391.erealIntegral`,
  `Papers.arxiv_2606_21391.erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg`,
  `Papers.arxiv_2606_21391.erealIntegral_diracSignedMeasure`,
  `Papers.arxiv_2606_21391.erealIntegral_sum_diracSignedMeasure`,
  `Papers.arxiv_2606_21391.erealIntegral_smul_add`
* `Papers.arxiv_2606_21391.optValFin`, `Papers.arxiv_2606_21391.optValAffIndep`,
  `Papers.arxiv_2606_21391.optVal`, `Papers.arxiv_2606_21391.optValExt`
* `Papers.arxiv_2606_21391.sInf_erealIntegral_extremePoints_finMomentSet_le_optValFin`,
  `Papers.arxiv_2606_21391.optValFin_eq_optValAffIndep`,
  `Papers.arxiv_2606_21391.optValFin_le_optVal`,
  `Papers.arxiv_2606_21391.optValAffIndep_le_optVal`,
  `Papers.arxiv_2606_21391.optVal_eq_optValFin_eq_optValAffIndep_eq_optValExt`,
  `Papers.arxiv_2606_21391.optVal_radonProbSet_eq`,
  `Papers.arxiv_2606_21391.optVal_tauSmoothProbSet_eq`
* `Papers.arxiv_2606_21391.example_bernoulli_open_segment`,
  `Papers.arxiv_2606_21391.example_absCont_unitInterval`

## Source correspondence

Read against Section 4.2 (`\label{sec:measure-lp}`, lines 1139–1484) of
`2026-06-19T15-Extreme-points-and-faces-in-the-moment-problem.tex`:
* Definition `\label{def:moment-problems}` and `\label{eq:PM-atomic}`–`\label{eq:PM-ext}`
  (lines 1153–1188): `erealIntegral`, `optValFin`, `optValAffIndep`, `optVal`, `optValExt`,
  `optVal_le_optValExt`, `optValFin_le_optValAffIndep`, `optVal_le_optValFin`,
  `optValFin_le_optVal`, `optValAffIndep_le_optVal`.
* Unlabeled examples on lines 1191–1210: `example_bernoulli_open_segment` ("No extreme points") and
  `example_absCont_unitInterval` ("No finitely atomic measures").
* Theorem `\label{thm:WW-integral}` (lines 1255–1259): `optVal_radonProbSet_eq` (and companion
  `optVal_tauSmoothProbSet_eq`).
* Theorem `\label{thm:RTR}` and `\label{eq:bauer}` (lines 1395–1454):
  `sInf_erealIntegral_extremePoints_finMomentSet_le_optValFin`, `optValFin_eq_optValAffIndep`,
  `optVal_eq_optValFin_eq_optValAffIndep_eq_optValExt`.

## Formalization Notes

None.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_21391

universe u

/-! ### Section 1: Extended-Real Signed-Measure Integration and Optimal Value Functions -/

section OptimalValueDefs

/-- Extended-real integral $\int f \, \mathrm{d}s \in [-\infty, +\infty]$ of a map
$f : X \to \mathrm{EReal}$ against a signed measure $s$, defined via its Jordan decomposition
$s = s^+ - s^-$. -/
@[expose] noncomputable def erealIntegral {X : Type*} [MeasurableSpace X]
    (f : X → EReal) (s : SignedMeasure X) : EReal :=
  erealMeasureIntegral f s.toJordanDecomposition.posPart -
    erealMeasureIntegral f s.toJordanDecomposition.negPart

theorem erealIntegral_def {X : Type*} [MeasurableSpace X]
    (f : X → EReal) (s : SignedMeasure X) :
    erealIntegral f s =
      erealMeasureIntegral f s.toJordanDecomposition.posPart -
        erealMeasureIntegral f s.toJordanDecomposition.negPart :=
  rfl

/-- For any nonnegative signed measure $s \ge 0$, `erealIntegral f s` agrees with
`erealMeasureIntegral f (toMeasureOfNonneg s hs)`. -/
theorem erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg {X : Type*} [MeasurableSpace X]
    (f : X → EReal) {s : SignedMeasure X} (hs : 0 ≤ s) :
    erealIntegral f s = erealMeasureIntegral f (toMeasureOfNonneg s hs) := by
  let j : JordanDecomposition X := ⟨toMeasureOfNonneg s hs, 0, Measure.MutuallySingular.zero_right⟩
  have hj_toSigned : j.toSignedMeasure = s := by
    have h0 : (0 : Measure X).toSignedMeasure = 0 := by ext A hA; simp
    rw [JordanDecomposition.toSignedMeasure, h0, sub_zero, toSignedMeasure_toMeasureOfNonneg hs]
  have hj : s.toJordanDecomposition = j := by
    rw [← hj_toSigned, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  rw [erealIntegral_def, hj]
  simp [j]

/-- Evaluating `erealIntegral f` at a point measure `diracSignedMeasure x` returns `f x` without
any measurability assumption on `f`. -/
@[simp]
theorem erealIntegral_diracSignedMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : X → EReal) (x : X) :
    erealIntegral f (diracSignedMeasure x) = f x := by
  rw [erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg f (diracSignedMeasure_nonneg x),
    toMeasureOfNonneg_diracSignedMeasure]
  rcases eq_or_ne (f x) ⊥ with hbot | hne
  · rw [erealMeasureIntegral_def, lintegral_dirac, lintegral_dirac, hbot]
    simp
  · exact erealMeasureIntegral_dirac hne

/-- On a measurable space with measurable singletons, `erealIntegral f` on a nonnegative finite
linear combination of Dirac signed measures equals $\sum_j w_j f(x_j)$ for any $f$ avoiding $\bot$.
-/
theorem erealIntegral_sum_diracSignedMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {k : ℕ} {x : Fin k → X} {w : Fin k → ℝ}
    (hw : ∀ j, 0 ≤ w j) {f : X → EReal} (hf : ∀ y, f y ≠ ⊥) :
    erealIntegral f (∑ j, w j • diracSignedMeasure (x j)) =
      ∑ j, (w j : EReal) * f (x j) := by
  have hs : 0 ≤ ∑ j, w j • diracSignedMeasure (x j) :=
    Finset.sum_nonneg fun j _ ↦ signedMeasure_smul_nonneg (hw j) (diracSignedMeasure_nonneg (x j))
  rw [erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg f hs,
    toMeasureOfNonneg_sum_diracSignedMeasure x hw hs]
  exact erealMeasureIntegral_sum_dirac hw hf

/-- Convex-combination linearity of `erealIntegral` on `probSimplex X` for measurable $f$ bounded
below by a real constant $M$. -/
theorem erealIntegral_smul_add {X : Type*} [MeasurableSpace X]
    {s₁ s₂ : SignedMeasure X} (hs₁ : s₁ ∈ probSimplex X) (hs₂ : s₂ ∈ probSimplex X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {f : X → EReal} (hf_meas : Measurable f) {M : ℝ} (hM : ∀ x, (M : EReal) ≤ f x) :
    erealIntegral f (a • s₁ + b • s₂) =
      (a : EReal) * erealIntegral f s₁ + (b : EReal) * erealIntegral f s₂ := by
  have hs_nn : 0 ≤ a • s₁ + b • s₂ := (convex_probSimplex hs₁ hs₂ ha hb hab).1
  let _ : IsProbabilityMeasure (toMeasureOfNonneg s₁ hs₁.1) :=
    isProbabilityMeasure_toMeasureOfNonneg hs₁
  let _ : IsProbabilityMeasure (toMeasureOfNonneg s₂ hs₂.1) :=
    isProbabilityMeasure_toMeasureOfNonneg hs₂
  rw [erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg f hs_nn,
    erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg f hs₁.1,
    erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg f hs₂.1,
    toMeasureOfNonneg_add (signedMeasure_smul_nonneg ha hs₁.1)
      (signedMeasure_smul_nonneg hb hs₂.1),
    toMeasureOfNonneg_smul ha hs₁.1, toMeasureOfNonneg_smul hb hs₂.1]
  exact erealMeasureIntegral_smul_add _ _ ha hb hab hf_meas hM

/-- Optimal value $g_{\mathrm{fin}}(C) = \inf \{\int f \, \mathrm{d}\mu \mid \mu \in
G_{\mathrm{fin}}(C)\}$ over finitely atomic moment-constrained probability measures. -/
@[expose] noncomputable def optValFin {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (C : Set (Fin d → ℝ)) : EReal :=
  sInf (erealIntegral f '' finMomentSet p C)

theorem optValFin_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (C : Set (Fin d → ℝ)) :
    optValFin p f C = sInf (erealIntegral f '' finMomentSet p C) :=
  rfl

/-- Optimal value $g_{\mathrm{ai}}(C) = \inf \{\int f \, \mathrm{d}\mu \mid \mu \in
G_{\mathrm{ai}}(C)\}$ over affinely independent finitely atomic moment-constrained probability
measures. -/
@[expose] noncomputable def optValAffIndep {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (C : Set (Fin d → ℝ)) : EReal :=
  sInf (erealIntegral f '' affIndepMomentSet p C)

theorem optValAffIndep_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (C : Set (Fin d → ℝ)) :
    optValAffIndep p f C = sInf (erealIntegral f '' affIndepMomentSet p C) :=
  rfl

/-- Optimal value $g(C) = \inf \{\int f \, \mathrm{d}\mu \mid \mu \in G(C)\}$ over the moment
constraint set `momentConstraintSet Q p C`. -/
@[expose] noncomputable def optVal {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) (f : X → EReal)
    (C : Set (Fin d → ℝ)) : EReal :=
  sInf (erealIntegral f '' momentConstraintSet Q p C)

theorem optVal_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) (f : X → EReal)
    (C : Set (Fin d → ℝ)) :
    optVal Q p f C = sInf (erealIntegral f '' momentConstraintSet Q p C) :=
  rfl

/-- Optimal value $g_{\mathrm{ext}}(C) = \inf \{\int f \, \mathrm{d}\mu \mid \mu \in
\mathrm{ext}\,G(C)\}$ over the extreme points of `momentConstraintSet Q p C`. -/
@[expose] noncomputable def optValExt {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) (f : X → EReal)
    (C : Set (Fin d → ℝ)) : EReal :=
  sInf (erealIntegral f '' (momentConstraintSet Q p C).extremePoints ℝ)

theorem optValExt_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) (f : X → EReal)
    (C : Set (Fin d → ℝ)) :
    optValExt Q p f C = sInf (erealIntegral f '' (momentConstraintSet Q p C).extremePoints ℝ) :=
  rfl

/-- Unconditional inequality $g(C) \le g_{\mathrm{ext}}(C)$ from $\mathrm{ext}\,G(C) \subseteq
G(C)$. -/
theorem optVal_le_optValExt {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) (f : X → EReal)
    (C : Set (Fin d → ℝ)) :
    optVal Q p f C ≤ optValExt Q p f C :=
  sInf_le_sInf (Set.image_mono extremePoints_subset)

/-- Unconditional inequality $g_{\mathrm{fin}}(C) \le g_{\mathrm{ai}}(C)$ from
$G_{\mathrm{ai}}(C) \subseteq G_{\mathrm{fin}}(C)$. -/
theorem optValFin_le_optValAffIndep {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (f : X → EReal) (C : Set (Fin d → ℝ)) :
    optValFin p f C ≤ optValAffIndep p f C :=
  sInf_le_sInf (Set.image_mono (affIndepMomentSet_subset_finMomentSet p C))

/-- When $Q$ is convex and contains all point measures $P_1$, $G_{\mathrm{fin}}(C) \subseteq G(C)$
yields $g(C) \le g_{\mathrm{fin}}(C)$. -/
theorem optVal_le_optValFin {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_conv : Convex ℝ Q) (hP1 : pointMeasures X ⊆ Q)
    (p : X → Fin d → ℝ) (f : X → EReal) (C : Set (Fin d → ℝ)) :
    optVal Q p f C ≤ optValFin p f C :=
  sInf_le_sInf (Set.image_mono (finMomentSet_subset_momentConstraintSet hQ_conv hP1 p C))

end OptimalValueDefs

/-! ### Section 2: Bauer Inequality, Richter–Tchakaloff Equality, and Radon Specialization -/

section MainOptimizationTheorems

private lemma signedMeasure_sum_apply {X ι : Type*} [MeasurableSpace X] (F : Finset ι)
    (f : ι → SignedMeasure X) (A : Set X) :
    (∑ i ∈ F, f i) A = ∑ i ∈ F, f i A := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a G haG ih => simp [Finset.sum_insert haG, ih]

private lemma signedMeasure_apply_nonneg {X : Type*} [MeasurableSpace X] {s : SignedMeasure X}
    (hs : 0 ≤ s) (A : Set X) : 0 ≤ s A := by
  simpa only [zero_apply] using (VectorMeasure.le_iff'.mp hs) A

private lemma signedMeasure_apply_mono {X : Type*} [MeasurableSpace X] {s : SignedMeasure X}
    (hs : 0 ≤ s) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    s A ≤ s B := by
  linarith [s.of_add_of_sdiff hA hB hAB, signedMeasure_apply_nonneg hs (B \ A)]

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, EReal.coe_add, ih, Finset.sum_insert hat]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact EReal.add_ne_bot_iff.mpr ⟨hg a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_coe_nonneg_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {z : EReal} (hz : z ≠ ⊥) :
    (c : EReal) * z ≠ ⊥ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · induction z using EReal.rec with
    | bot => exact absurd rfl hz
    | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos hc_pos]; exact top_ne_bot

/-- Decomposition of any nonnegative signed measure concentrated on the range of an injective tuple
`x : Fin k → X` into its singleton weights `j ↦ μ {x j}`. -/
private lemma eq_sum_apply_singleton_smul_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {k : ℕ} {x : Fin k → X} (hx_inj : Function.Injective x)
    {μ : SignedMeasure X} (hμ_nn : 0 ≤ μ) (hμ_compl : μ (Set.range x)ᶜ = 0) :
    μ = ∑ j, (μ {x j}) • diracSignedMeasure (x j) := by
  have hbiUnion : ∀ S : Finset (Fin k),
      μ (⋃ j ∈ S, ({x j} : Set X)) = ∑ j ∈ S, μ {x j} := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j₀ T hj₀ ih =>
      have hT_meas : MeasurableSet (⋃ j ∈ T, ({x j} : Set X)) :=
        (T.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).measurableSet
      have hdisj : Disjoint ({x j₀} : Set X) (⋃ j ∈ T, ({x j} : Set X)) := by
        rw [Set.disjoint_singleton_left]
        rintro ⟨_, ⟨j, rfl⟩, _, ⟨hjT, rfl⟩, heq⟩
        exact hj₀ (hx_inj (Set.mem_singleton_iff.mp heq).symm ▸ hjT)
      rw [Finset.set_biUnion_insert, μ.of_union hdisj (measurableSet_singleton _) hT_meas,
        ih, Finset.sum_insert hj₀]
  have hA_meas : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
  ext E hE
  have hE_compl : μ (E ∩ (Set.range x)ᶜ) = 0 :=
    le_antisymm
      ((signedMeasure_apply_mono hμ_nn (hE.inter hA_meas.compl) hA_meas.compl
        inter_subset_right).trans_eq hμ_compl)
      (signedMeasure_apply_nonneg hμ_nn _)
  have hE_split : μ E = μ (E ∩ Set.range x) := by
    calc μ E = μ ((E ∩ Set.range x) ∪ (E ∩ (Set.range x)ᶜ)) :=
          congr_arg μ (Set.inter_union_compl E (Set.range x)).symm
      _ = μ (E ∩ Set.range x) + μ (E ∩ (Set.range x)ᶜ) :=
          μ.of_union (disjoint_compl_right.mono inf_le_right inf_le_right)
            (hE.inter hA_meas) (hE.inter hA_meas.compl)
      _ = μ (E ∩ Set.range x) := by rw [hE_compl, add_zero]
  classical
  let J : Finset (Fin k) := Finset.univ.filter fun j ↦ x j ∈ E
  have hEA : E ∩ Set.range x = ⋃ j ∈ J, ({x j} : Set X) := by
    ext y
    simp only [mem_inter_iff, mem_range, mem_iUnion, mem_singleton_iff, J, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hyE, j, hj⟩ ↦ ⟨j, hj ▸ hyE, hj.symm⟩,
      fun ⟨j, hjE, hy⟩ ↦ ⟨hy ▸ hjE, j, hy.symm⟩⟩
  rw [hE_split, hEA, hbiUnion J, signedMeasure_sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : x j ∈ E
  · rw [ite_eq_left hj, smul_apply, diracSignedMeasure_apply_of_mem hE hj, smul_eq_mul, mul_one]
  · rw [ite_eq_right hj, smul_apply, diracSignedMeasure_apply_of_notMem hE hj, smul_zero]

/-- **Bauer inequality on `finMomentSet`**: for any measurable space with measurable singletons,
arbitrary maps $p : X \to \mathbb{R}^d$ and $f : X \to (-\infty, +\infty]$, and any closed convex
target set $C \subseteq \mathbb{R}^d$,
$\inf \{\int f \, \mathrm{d}\nu \mid \nu \in \mathrm{ext}\,G_{\mathrm{fin}}(C)\} \le
g_{\mathrm{fin}}(C)$. -/
theorem sInf_erealIntegral_extremePoints_finMomentSet_le_optValFin
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    (p : X → Fin d → ℝ) {f : X → EReal} (hf : ∀ x, f x ≠ ⊥)
    {C : Set (Fin d → ℝ)} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) :
    sInf (erealIntegral f '' (finMomentSet p C).extremePoints ℝ) ≤ optValFin p f C := by
  rw [optValFin_def, le_sInf_iff]
  rintro _ ⟨s, hs_mem, rfl⟩
  rcases eq_or_ne (erealIntegral f s) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  obtain ⟨hs_fin, hs_C⟩ := mem_finMomentSet_iff.mp hs_mem
  obtain ⟨k, x, w₀, hx_inj, hw₀_pos, hw₀_sum, hs_eq⟩ :=
    mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs_fin
  have hs_int : erealIntegral f s = ∑ j, (w₀ j : EReal) * f (x j) := by
    rw [hs_eq]
    exact erealIntegral_sum_diracSignedMeasure (fun j ↦ (hw₀_pos j).le) hf
  have hfx_ne_top : ∀ j : Fin k, f (x j) ≠ ⊤ := fun j₀ hj₀_top ↦ hne_top <| by
    rw [hs_int, ← Finset.insert_erase (Finset.mem_univ j₀),
      Finset.sum_insert (Finset.notMem_erase j₀ _), hj₀_top,
      EReal.coe_mul_top_of_pos (hw₀_pos j₀), add_comm]
    exact EReal.add_top_of_ne_bot (ereal_sum_ne_bot _ fun j _ ↦
      ereal_coe_nonneg_mul_ne_bot (hw₀_pos j).le (hf (x j)))
  let c : Fin k → ℝ := fun j ↦ (f (x j)).toReal
  have hfx_coe : ∀ j : Fin k, f (x j) = (c j : EReal) := fun j ↦
    (EReal.coe_toReal (hfx_ne_top j) (hf (x j))).symm
  let Δ : Set (Fin k → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}
  let M_map : (Fin k → ℝ) → Fin d → ℝ := fun w ↦ ∑ j, w j • p (x j)
  let W : Set (Fin k → ℝ) := Δ ∩ M_map ⁻¹' C
  have hsum_cont : Continuous (fun w : Fin k → ℝ ↦ ∑ j, w j) := by fun_prop
  have hΔ_eq : Δ = (⋂ j, {w : Fin k → ℝ | 0 ≤ w j}) ∩ {w : Fin k → ℝ | ∑ j, w j = 1} := by
    ext w; simp [Δ]
  have hΔ_closed : IsClosed Δ := hΔ_eq ▸
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq hsum_cont continuous_const)
  have hΔ_sub : Δ ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := fun w hw j _ ↦
    ⟨hw.1 j, (Finset.single_le_sum (fun i _ ↦ hw.1 i) (Finset.mem_univ j)).trans_eq hw.2⟩
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_conv : Convex ℝ Δ := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦
    ⟨fun j ↦ add_nonneg (mul_nonneg ha (hw₁.1 j)) (mul_nonneg hb (hw₂.1 j)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2, hw₂.2, mul_one, hab]⟩
  have hM_cont : Continuous M_map := by fun_prop
  have hW_comp : IsCompact W := hΔ_comp.inter_right (hC_closed.preimage hM_cont)
  have hW_conv : Convex ℝ W := hΔ_conv.inter <| fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    have hlin : M_map (a • w₁ + b • w₂) = a • M_map w₁ + b • M_map w₂ := by
      dsimp only [M_map]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
    change M_map (a • w₁ + b • w₂) ∈ C
    rw [hlin]
    exact hC_conv hw₁ hw₂ ha hb hab
  have hw₀_W : w₀ ∈ W := by
    refine ⟨⟨fun j ↦ (hw₀_pos j).le, hw₀_sum⟩, ?_⟩
    change ∑ j, w₀ j • p (x j) ∈ C
    rwa [← momentMap_sum_diracSignedMeasure (fun j ↦ (hw₀_pos j).le) p, ← hs_eq]
  have hw₀_hull : w₀ ∈ convexHull ℝ (W.extremePoints ℝ) := by
    rwa [hW_comp.convexHull_extremePoints hW_conv]
  obtain ⟨ι, _, α, u, hα_nn, hα_sum, hu_ext, hu_comb⟩ :=
    mem_convexHull_iff_exists_fintype.mp hw₀_hull
  let L : (Fin k → ℝ) → ℝ := fun w ↦ ∑ j, w j * c j
  have hL_comb : ∑ i, α i * L (u i) = L w₀ := by
    rw [← hu_comb]
    simp only [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i, α i * ∑ j, u i j * c j
        = ∑ i, ∑ j, α i * u i j * c j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j, ∑ i, α i * u i j * c j := Finset.sum_comm
      _ = ∑ j, (∑ i, α i * u i j) * c j :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  obtain ⟨i₀, hi₀_le⟩ : ∃ i : ι, L (u i) ≤ L w₀ := by
    by_contra h_all
    push Not at h_all
    have hex_pos : ∃ i : ι, 0 < α i := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall0 i) (hα_nn i)
      linarith
    obtain ⟨i₁, hi₁_pos⟩ := hex_pos
    have hstrict : ∑ i, α i * L w₀ < ∑ i, α i * L (u i) :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h_all i).le (hα_nn i))
        ⟨i₁, Finset.mem_univ i₁, mul_lt_mul_of_pos_left (h_all i₁) hi₁_pos⟩
    have hlhs : ∑ i, α i * L w₀ = L w₀ := by rw [← Finset.sum_mul, hα_sum, one_mul]
    linarith
  let w_star : Fin k → ℝ := u i₀
  have hw_star_ext : w_star ∈ W.extremePoints ℝ := hu_ext i₀
  have hw_star_W : w_star ∈ W := hw_star_ext.1
  let ν_star : SignedMeasure X := ∑ j, w_star j • diracSignedMeasure (x j)
  have hν_fin : ν_star ∈ finMomentSet p C := by
    refine mem_finMomentSet_iff.mpr ⟨?_, ?_⟩
    · exact isConvexFace_probSimplex_finAtomicProbSet.convex.sum_mem
        (fun j _ ↦ hw_star_W.1.1 j) hw_star_W.1.2
        fun j _ ↦ pointMeasures_subset_finAtomicProbSet (diracSignedMeasure_mem_pointMeasures _)
    · rw [momentMap_sum_diracSignedMeasure hw_star_W.1.1 p]
      exact hw_star_W.2
  have hν_ext : ν_star ∈ (finMomentSet p C).extremePoints ℝ := by
    refine ⟨hν_fin, fun μ₁ hμ₁ μ₂ hμ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hμ₁_prob : μ₁ ∈ probSimplex X :=
      finAtomicProbSet_subset_probSimplex (mem_finMomentSet_iff.mp hμ₁).1
    have hμ₂_prob : μ₂ ∈ probSimplex X :=
      finAtomicProbSet_subset_probSimplex (mem_finMomentSet_iff.mp hμ₂).1
    have hA_meas : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
    have hν_compl : ν_star (Set.range x)ᶜ = 0 := by
      rw [signedMeasure_sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_apply, diracSignedMeasure_apply_of_notMem hA_meas.compl (not_not.mpr ⟨j, rfl⟩),
        smul_zero]
    have hcomb_compl : a * μ₁ (Set.range x)ᶜ + b * μ₂ (Set.range x)ᶜ = 0 := by
      have h := congr_arg (fun m ↦ m (Set.range x)ᶜ) hcomb
      simpa only [add_apply, smul_apply, smul_eq_mul, hν_compl] using h
    have hμ₁_compl : μ₁ (Set.range x)ᶜ = 0 := by
      nlinarith [signedMeasure_apply_nonneg hμ₁_prob.1 (Set.range x)ᶜ,
        signedMeasure_apply_nonneg hμ₂_prob.1 (Set.range x)ᶜ]
    have hμ₂_compl : μ₂ (Set.range x)ᶜ = 0 := by
      nlinarith [signedMeasure_apply_nonneg hμ₁_prob.1 (Set.range x)ᶜ,
        signedMeasure_apply_nonneg hμ₂_prob.1 (Set.range x)ᶜ]
    let u₁ : Fin k → ℝ := fun j ↦ μ₁ {x j}
    let u₂ : Fin k → ℝ := fun j ↦ μ₂ {x j}
    have hμ₁_eq : μ₁ = ∑ j, u₁ j • diracSignedMeasure (x j) :=
      eq_sum_apply_singleton_smul_dirac hx_inj hμ₁_prob.1 hμ₁_compl
    have hμ₂_eq : μ₂ = ∑ j, u₂ j • diracSignedMeasure (x j) :=
      eq_sum_apply_singleton_smul_dirac hx_inj hμ₂_prob.1 hμ₂_compl
    have hu₁_nn : ∀ j, 0 ≤ u₁ j := fun j ↦ signedMeasure_apply_nonneg hμ₁_prob.1 {x j}
    have hu₂_nn : ∀ j, 0 ≤ u₂ j := fun j ↦ signedMeasure_apply_nonneg hμ₂_prob.1 {x j}
    have hu₁_W : u₁ ∈ W := by
      refine ⟨⟨hu₁_nn, ?_⟩, ?_⟩
      · have huniv := hμ₁_prob.2
        rw [hμ₁_eq, signedMeasure_sum_apply] at huniv
        simpa only [smul_apply, diracSignedMeasure_univ, smul_eq_mul, mul_one] using huniv
      · have hC₁ := (mem_finMomentSet_iff.mp hμ₁).2
        rwa [hμ₁_eq, momentMap_sum_diracSignedMeasure hu₁_nn p] at hC₁
    have hu₂_W : u₂ ∈ W := by
      refine ⟨⟨hu₂_nn, ?_⟩, ?_⟩
      · have huniv := hμ₂_prob.2
        rw [hμ₂_eq, signedMeasure_sum_apply] at huniv
        simpa only [smul_apply, diracSignedMeasure_univ, smul_eq_mul, mul_one] using huniv
      · have hC₂ := (mem_finMomentSet_iff.mp hμ₂).2
        rwa [hμ₂_eq, momentMap_sum_diracSignedMeasure hu₂_nn p] at hC₂
    have hν_at : ∀ j : Fin k, ν_star {x j} = w_star j := fun j ↦ by
      have hm := measurableSet_singleton (x j)
      rw [signedMeasure_sum_apply, Finset.sum_eq_single j]
      · rw [smul_apply, diracSignedMeasure_apply_of_mem hm (mem_singleton _), smul_eq_mul, mul_one]
      · intro l _ hlj
        rw [smul_apply, diracSignedMeasure_apply_of_notMem hm
          (fun h ↦ hlj (hx_inj (mem_singleton_iff.mp h))), smul_zero]
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    have hu_seg : w_star ∈ openSegment ℝ u₁ u₂ := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext j
      have hj := congr_arg (fun m ↦ m {x j}) hcomb
      simpa only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, hν_at j]
        using hj
    have hu₁_eq : u₁ = w_star := hw_star_ext.2 hu₁_W hu₂_W hu_seg
    rw [hμ₁_eq, hu₁_eq]
  have h_val_le : erealIntegral f ν_star ≤ erealIntegral f s := by
    rw [hs_int, erealIntegral_sum_diracSignedMeasure hw_star_W.1.1 hf]
    have h1 : ∑ j, (w_star j : EReal) * f (x j) = ((L w_star : ℝ) : EReal) := by
      simp_rw [hfx_coe, ← EReal.coe_mul, ← ereal_coe_finset_sum]; rfl
    have h2 : ∑ j, (w₀ j : EReal) * f (x j) = ((L w₀ : ℝ) : EReal) := by
      simp_rw [hfx_coe, ← EReal.coe_mul, ← ereal_coe_finset_sum]; rfl
    rw [h1, h2]
    exact EReal.coe_le_coe_iff.mpr hi₀_le
  exact (sInf_le (Set.mem_image_of_mem _ hν_ext)).trans h_val_le

/-- **Finitely atomic moment LP reduction**: for any measurable space with measurable singletons,
arbitrary maps $p : X \to \mathbb{R}^d$ and $f : X \to (-\infty, +\infty]$, and any closed convex
set $C \subseteq \mathbb{R}^d$, $g_{\mathrm{fin}}(C) = g_{\mathrm{ai}}(C)$. -/
theorem optValFin_eq_optValAffIndep {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {d : ℕ} (p : X → Fin d → ℝ) {f : X → EReal} (hf : ∀ x, f x ≠ ⊥)
    {C : Set (Fin d → ℝ)} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) :
    optValFin p f C = optValAffIndep p f C := by
  refine le_antisymm (optValFin_le_optValAffIndep p f C) ?_
  calc optValAffIndep p f C
      ≤ sInf (erealIntegral f '' (finMomentSet p C).extremePoints ℝ) :=
        sInf_le_sInf (Set.image_mono (extremePoints_finMomentSet_subset_affIndepMomentSet p C))
    _ ≤ optValFin p f C :=
        sInf_erealIntegral_extremePoints_finMomentSet_le_optValFin p hf hC_conv hC_closed

/-- **Richter–Tchakaloff optimal-value inequality**: for any $Q \subseteq P$ (without requiring
$Q$ to be convex or to contain $P_1$), any map $p : X \to \mathbb{R}^d$, and any measurable
$f : X \to (-\infty, +\infty]$ bounded below by a real constant, $g_{\mathrm{fin}}(C) \le g(C)$. -/
theorem optValFin_le_optVal {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X)
    (p : X → Fin d → ℝ) {f : X → EReal} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, (M : EReal) ≤ f x) (C : Set (Fin d → ℝ)) :
    optValFin p f C ≤ optVal Q p f C := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hf_ne_bot : ∀ x, f x ≠ ⊥ := fun x hx ↦
    not_le_of_gt (EReal.bot_lt_coe M) (hx ▸ hM x)
  rw [optVal_def, le_sInf_iff]
  rintro _ ⟨s, hs_mem, rfl⟩
  rcases eq_or_ne (erealIntegral f s) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  obtain ⟨⟨hsQ, hs_nn, hp_int⟩, hs_C⟩ := mem_momentConstraintSet_iff.mp hs_mem
  let μ : Measure X := toMeasureOfNonneg s hs_nn
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_toMeasureOfNonneg (hQ_sub hsQ)
  have hfin : erealMeasureIntegral f μ < ⊤ := by
    rw [← erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg f hs_nn]
    exact lt_top_iff_ne_top.mpr hne_top
  obtain ⟨k, x, w, _, _, hx_inj, hw_pos, hw_sum, _, hmom, hint⟩ :=
    exists_finAtomic_moment_and_erealMeasureIntegral_eq μ hp_int hf_meas hM hfin
  let ν : SignedMeasure X := ∑ j, w j • diracSignedMeasure (x j)
  have hν_fin : ν ∈ finMomentSet p C := by
    refine mem_finMomentSet_iff.mpr
      ⟨mem_finAtomicProbSet_iff_exists_pos_atoms.mpr ⟨k, x, w, hx_inj, hw_pos, hw_sum, rfl⟩, ?_⟩
    rw [momentMap_sum_diracSignedMeasure (fun j ↦ (hw_pos j).le) p, hmom,
      ← momentMap_eq_integral_toMeasureOfNonneg hs_nn]
    exact hs_C
  have hν_int : erealIntegral f ν = erealIntegral f s := by
    rw [erealIntegral_sum_diracSignedMeasure (fun j ↦ (hw_pos j).le) hf_ne_bot, hint,
      erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg f hs_nn]
  rw [← hν_int, optValFin_def]
  exact sInf_le (Set.mem_image_of_mem _ hν_fin)

/-- **Affinely independent Richter–Tchakaloff inequality**: for any $Q \subseteq P$ (without
requiring $P_1 \subseteq Q$), closed convex $C \subseteq \mathbb{R}^d$, and measurable $f$ bounded
below by a real constant, $g_{\mathrm{ai}}(C) \le g(C)$. -/
theorem optValAffIndep_le_optVal {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {d : ℕ} {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X)
    (p : X → Fin d → ℝ) {f : X → EReal} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, (M : EReal) ≤ f x)
    {C : Set (Fin d → ℝ)} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) :
    optValAffIndep p f C ≤ optVal Q p f C := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hf_ne_bot : ∀ x, f x ≠ ⊥ := fun x hx ↦
    not_le_of_gt (EReal.bot_lt_coe M) (hx ▸ hM x)
  rw [← optValFin_eq_optValAffIndep p hf_ne_bot hC_conv hC_closed]
  exact optValFin_le_optVal hQ_sub p hf_meas ⟨M, hM⟩ C

/-- **Generalized Moment Linear Programming Theorem**: if singletons in $X$ are measurable,
$Q \subseteq P$ is convex and contains all point measures $P_1$, $f : X \to (-\infty, +\infty]$ is
measurable and bounded below by a real constant, and $C \subseteq \mathbb{R}^d$ is closed and
convex, then all four optimal values coincide:
$g(C) = g_{\mathrm{fin}}(C) = g_{\mathrm{ai}}(C) = g_{\mathrm{ext}}(C)$. -/
theorem optVal_eq_optValFin_eq_optValAffIndep_eq_optValExt
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (hP1 : pointMeasures X ⊆ Q) (p : X → Fin d → ℝ) {f : X → EReal}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, (M : EReal) ≤ f x)
    {C : Set (Fin d → ℝ)} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) :
    optVal Q p f C = optValFin p f C ∧
      optValFin p f C = optValAffIndep p f C ∧
      optValAffIndep p f C = optValExt Q p f C := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hf_ne_bot : ∀ x, f x ≠ ⊥ := fun x hx ↦
    not_le_of_gt (EReal.bot_lt_coe M) (hx ▸ hM x)
  have h1 : optVal Q p f C = optValFin p f C :=
    le_antisymm (optVal_le_optValFin hQ_conv hP1 p f C)
      (optValFin_le_optVal hQ_sub p hf_meas ⟨M, hM⟩ C)
  have h2 : optValFin p f C = optValAffIndep p f C :=
    optValFin_eq_optValAffIndep p hf_ne_bot hC_conv hC_closed
  have hext_le : optValExt Q p f C ≤ optValFin p f C := by
    calc optValExt Q p f C
        ≤ sInf (erealIntegral f '' (finMomentSet p C).extremePoints ℝ) :=
          sInf_le_sInf (Set.image_mono
            ((isExtreme_momentConstraintSet_finMomentSet hQ_sub hQ_conv hP1 p C)
              |>.extremePoints_subset_extremePoints))
      _ ≤ optValFin p f C :=
          sInf_erealIntegral_extremePoints_finMomentSet_le_optValFin p hf_ne_bot hC_conv hC_closed
  have h_ext_eq : optVal Q p f C = optValExt Q p f C :=
    le_antisymm (optVal_le_optValExt Q p f C) (hext_le.trans_eq h1.symm)
  exact ⟨h1, h2, h2.symm.trans (h1.symm.trans h_ext_eq)⟩

/-- **Weizsäcker–Winkler Moment Optimization Theorem**: on any Hausdorff Borel space $X$, for
$Q = R$ (`radonProbSet X`), closed convex $C \subseteq \mathbb{R}^d$, and Borel measurable
$f : X \to (-\infty, +\infty]$ bounded below by a real constant,
$g(C) = g_{\mathrm{fin}}(C) = g_{\mathrm{ai}}(C) = g_{\mathrm{ext}}(C)$. -/
theorem optVal_radonProbSet_eq {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} (p : X → Fin d → ℝ) {f : X → EReal}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, (M : EReal) ≤ f x)
    {C : Set (Fin d → ℝ)} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) :
    optVal (radonProbSet X) p f C = optValFin p f C ∧
      optValFin p f C = optValAffIndep p f C ∧
      optValAffIndep p f C = optValExt (radonProbSet X) p f C :=
  optVal_eq_optValFin_eq_optValAffIndep_eq_optValExt
    radonProbSet_subset_probSimplex isConvexFace_probSimplex_radonProbSet.convex
    pointMeasures_subset_radonProbSet p hf_meas hf_bdd hC_conv hC_closed

/-- Companion optimal-value equality for $\tau$-smooth Borel probability measures $Q = P_\tau$
(`tauSmoothProbSet X`) on any Hausdorff Borel space $X$. -/
theorem optVal_tauSmoothProbSet_eq {X : Type u} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} (p : X → Fin d → ℝ) {f : X → EReal}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, (M : EReal) ≤ f x)
    {C : Set (Fin d → ℝ)} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) :
    optVal (tauSmoothProbSet X) p f C = optValFin p f C ∧
      optValFin p f C = optValAffIndep p f C ∧
      optValAffIndep p f C = optValExt (tauSmoothProbSet X) p f C :=
  optVal_eq_optValFin_eq_optValAffIndep_eq_optValExt
    tauSmoothProbSet_subset_probSimplex isConvexFace_probSimplex_tauSmoothProbSet.convex
    pointMeasures_subset_tauSmoothProbSet p hf_meas hf_bdd hC_conv hC_closed

end MainOptimizationTheorems

/-! ### Section 3: Sharpness Counterexamples -/

section SharpnessExamples

/-- **No extreme points (Bernoulli open segment)**: on `Bool`, the open segment
$Q = \{(1 - t)\delta_{\mathrm{false}} + t\delta_{\mathrm{true}} \mid 0 < t < 1\}$ omits point
measures and has empty extreme-point set under vacuous constraints ($d = 0$, $C = \mathrm{univ}$),
so $g_{\mathrm{ext}}(C) = \top$ while $g(C) = g_{\mathrm{ai}}(C) = \min(f_0(\mathrm{false}),
f_0(\mathrm{true}))$ for any real-valued objective $f_0 : \mathrm{Bool} \to \mathbb{R}$. -/
theorem example_bernoulli_open_segment (f₀ : Bool → ℝ) :
    let Q : Set (SignedMeasure Bool) :=
      {(1 - t) • diracSignedMeasure false + t • diracSignedMeasure true | t ∈ Set.Ioo (0 : ℝ) 1}
    let p : Bool → Fin 0 → ℝ := fun _ ↦ ![]
    let C : Set (Fin 0 → ℝ) := Set.univ
    let f : Bool → EReal := fun b ↦ (f₀ b : EReal)
    ¬ (pointMeasures Bool ⊆ Q) ∧
      (momentConstraintSet Q p C).extremePoints ℝ = ∅ ∧
      optValExt Q p f C = ⊤ ∧
      optVal Q p f C = ((min (f₀ false) (f₀ true) : ℝ) : EReal) ∧
      optValAffIndep p f C = optVal Q p f C := by
  intro Q p C f
  have hm_true : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
  have h_eval_true : ∀ t : ℝ,
      ((1 - t) • diracSignedMeasure false + t • diracSignedMeasure true) {true} = t := fun t ↦ by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      diracSignedMeasure_apply_of_notMem (x := false) hm_true (by simp),
      diracSignedMeasure_apply_of_mem hm_true (mem_singleton true)]
    ring
  have hQ_sub : Q ⊆ probSimplex Bool := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact convex_probSimplex (diracSignedMeasure_mem_probSimplex false)
      (diracSignedMeasure_mem_probSimplex true) (by linarith) ht0.le (by ring)
  have hG_eq : momentConstraintSet Q p C = Q := by
    ext s
    simp only [mem_momentConstraintSet_iff, mem_integrableProbSet_iff, C, mem_univ, and_true]
    exact ⟨fun h ↦ h.1, fun hsQ ↦ ⟨hsQ, (hQ_sub hsQ).1, fun i ↦ Fin.elim0 i⟩⟩
  have hnot_P1 : ¬ (pointMeasures Bool ⊆ Q) := by
    intro hsub
    obtain ⟨t, ⟨_, ht1⟩, heq⟩ := hsub (diracSignedMeasure_mem_pointMeasures true)
    have h1 := congr_arg (fun m ↦ m {true}) heq
    rw [h_eval_true t, diracSignedMeasure_apply_of_mem hm_true (mem_singleton true)] at h1
    linarith
  have hext_emp : (momentConstraintSet Q p C).extremePoints ℝ = ∅ := by
    rw [hG_eq]
    refine eq_empty_of_forall_notMem fun s hs_ext ↦ ?_
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hs_ext.1
    let ε : ℝ := min t (1 - t) / 2
    have hε_pos : 0 < ε := half_pos (lt_min ht0 (sub_pos.mpr ht1))
    have hε_t : ε ≤ t / 2 := by dsimp only [ε]; linarith [min_le_left t (1 - t)]
    have hε_1t : ε ≤ (1 - t) / 2 := by dsimp only [ε]; linarith [min_le_right t (1 - t)]
    let s₁ := (1 - (t - ε)) • diracSignedMeasure false + (t - ε) • diracSignedMeasure true
    let s₂ := (1 - (t + ε)) • diracSignedMeasure false + (t + ε) • diracSignedMeasure true
    have hs₁Q : s₁ ∈ Q := ⟨t - ε, ⟨by linarith, by linarith⟩, rfl⟩
    have hs₂Q : s₂ ∈ Q := ⟨t + ε, ⟨by linarith, by linarith⟩, rfl⟩
    have hseg : (1 - t) • diracSignedMeasure false + t • diracSignedMeasure true ∈
        openSegment ℝ s₁ s₂ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      dsimp only [s₁, s₂]
      module
    have heq := congr_arg (fun m ↦ m {true}) (hs_ext.2 hs₁Q hs₂Q hseg)
    dsimp only [s₁] at heq
    rw [h_eval_true (t - ε), h_eval_true t] at heq
    linarith
  have hoptExt : optValExt Q p f C = ⊤ := by
    simp [optValExt_def, hext_emp]
  let m : ℝ := min (f₀ false) (f₀ true)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hf_lb : ∀ b : Bool, (m : EReal) ≤ f b := by
    rintro (_ | _)
    · exact EReal.coe_le_coe_iff.mpr (min_le_left _ _)
    · exact EReal.coe_le_coe_iff.mpr (min_le_right _ _)
  have hf_ne_bot : ∀ b : Bool, f b ≠ ⊥ := fun b ↦ EReal.coe_ne_bot (f₀ b)
  have h_int_seg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      erealIntegral f ((1 - t) • diracSignedMeasure false + t • diracSignedMeasure true) =
        (((1 - t) * f₀ false + t * f₀ true : ℝ) : EReal) := by
    rintro t ⟨ht0, ht1⟩
    let x : Fin 2 → Bool := ![false, true]
    let w : Fin 2 → ℝ := ![1 - t, t]
    have hsum : (1 - t) • diracSignedMeasure false + t • diracSignedMeasure true =
        ∑ j, w j • diracSignedMeasure (x j) := by simp [x, w, Fin.sum_univ_two]
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by fin_cases j <;> dsimp [w] <;> linarith
    rw [hsum, erealIntegral_sum_diracSignedMeasure hw_nn hf_ne_bot, Fin.sum_univ_two]
    simp only [x, w, f, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  have hopt_ge : (m : EReal) ≤ optVal Q p f C := by
    rw [optVal_def, hG_eq, le_sInf_iff]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [h_int_seg t ht, EReal.coe_le_coe_iff]
    have hm0 : m ≤ f₀ false := min_le_left _ _
    have hm1 : m ≤ f₀ true := min_le_right _ _
    nlinarith [ht.1, ht.2]
  have hopt_le : optVal Q p f C ≤ (m : EReal) := by
    have h_le_seg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        optVal Q p f C ≤ (((1 - t) * f₀ false + t * f₀ true : ℝ) : EReal) := fun t ht ↦ by
      rw [optVal_def, hG_eq, ← h_int_seg t ht]
      exact sInf_le (Set.mem_image_of_mem _ ⟨t, ht, rfl⟩)
    have h_lt_top : optVal Q p f C < ⊤ :=
      (h_le_seg (1 / 2) ⟨by norm_num, by norm_num⟩).trans_lt (EReal.coe_lt_top _)
    have h_ne_bot : optVal Q p f C ≠ ⊥ := fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe m) (hb ▸ hopt_ge)
    set r : ℝ := (optVal Q p f C).toReal
    have hr_coe : optVal Q p f C = (r : EReal) := (EReal.coe_toReal h_lt_top.ne h_ne_bot).symm
    rw [hr_coe, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rcases le_total (f₀ false) (f₀ true) with h01 | h10
    · have hm_eq : m = f₀ false := min_eq_left h01
      let D : ℝ := (f₀ true - f₀ false) + 1
      have hD_pos : 0 < D := by dsimp only [D]; linarith
      let t : ℝ := min (1 / 2) (δ / D)
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_min (by norm_num) (div_pos hδ hD_pos),
          (min_le_left _ _).trans_lt (by norm_num)⟩
      have hr_le : r ≤ (1 - t) * f₀ false + t * f₀ true :=
        EReal.coe_le_coe_iff.mp (hr_coe ▸ h_le_seg t ht_mem)
      have ht_bound : t * (f₀ true - f₀ false) ≤ δ := by
        have ht_le : t ≤ δ / D := min_le_right _ _
        calc t * (f₀ true - f₀ false) ≤ (δ / D) * (f₀ true - f₀ false) :=
              mul_le_mul_of_nonneg_right ht_le (by linarith)
          _ ≤ (δ / D) * D := mul_le_mul_of_nonneg_left (by dsimp [D]; linarith)
              (div_pos hδ hD_pos).le
          _ = δ := div_mul_cancel₀ δ hD_pos.ne'
      linarith
    · have hm_eq : m = f₀ true := min_eq_right h10
      let D : ℝ := (f₀ false - f₀ true) + 1
      have hD_pos : 0 < D := by dsimp only [D]; linarith
      let s_par : ℝ := min (1 / 2) (δ / D)
      let t : ℝ := 1 - s_par
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by dsimp only [t]; linarith [min_le_left (1 / 2) (δ / D)],
          sub_lt_self 1 (lt_min (by norm_num) (div_pos hδ hD_pos))⟩
      have hr_le : r ≤ (1 - t) * f₀ false + t * f₀ true :=
        EReal.coe_le_coe_iff.mp (hr_coe ▸ h_le_seg t ht_mem)
      have hs_bound : s_par * (f₀ false - f₀ true) ≤ δ := by
        have hs_le : s_par ≤ δ / D := min_le_right _ _
        calc s_par * (f₀ false - f₀ true) ≤ (δ / D) * (f₀ false - f₀ true) :=
              mul_le_mul_of_nonneg_right hs_le (by linarith)
          _ ≤ (δ / D) * D := mul_le_mul_of_nonneg_left (by dsimp [D]; linarith)
              (div_pos hδ hD_pos).le
          _ = δ := div_mul_cancel₀ δ hD_pos.ne'
      have h1t : 1 - t = s_par := by dsimp only [t]; ring
      rw [h1t] at hr_le
      linarith
  have hopt_eq : optVal Q p f C = (m : EReal) := le_antisymm hopt_le hopt_ge
  have hAff_ge : (m : EReal) ≤ optValAffIndep p f C := by
    rw [optValAffIndep_def, le_sInf_iff]
    rintro _ ⟨s, hs, rfl⟩
    have hs_fin := affIndepProbSet_subset_finAtomicProbSet p (mem_affIndepMomentSet_iff.mp hs).1
    obtain ⟨k, x, w, _, hw_pos, hw_sum, rfl⟩ := mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs_fin
    rw [erealIntegral_sum_diracSignedMeasure (fun j ↦ (hw_pos j).le) hf_ne_bot]
    have hsum_m : (m : EReal) = ∑ j : Fin k, (w j : EReal) * (m : EReal) := by
      simp_rw [← EReal.coe_mul, ← ereal_coe_finset_sum, ← Finset.sum_mul, hw_sum, one_mul]
    rw [hsum_m]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hf_lb (x j)) (EReal.coe_nonneg.mpr (hw_pos j).le)
  have hAff_eq : optValAffIndep p f C = optVal Q p f C :=
    le_antisymm
      (optValAffIndep_le_optVal hQ_sub p hf_meas ⟨m, hf_lb⟩ convex_univ isClosed_univ)
      (hopt_eq ▸ hAff_ge)
  exact ⟨hnot_P1, hext_emp, hoptExt, hopt_eq, hAff_eq⟩

/-- **No finitely atomic measures (Lebesgue-absolutely-continuous face on $[0, 1]$)**: the set $Q$
of Borel probability measures on $I = [0, 1]$ absolutely continuous with respect to Lebesgue measure
is a nonempty convex face of `probSimplex I` with $\mathrm{ext}\,Q = \emptyset$; for $d = 0$,
$C = \mathrm{univ}$, and $f(x) = -1$ at $x = 0$ and $0$ otherwise,
$g_{\mathrm{ai}}(C) = -1 < g(C) = 0 < g_{\mathrm{ext}}(C) = \top$. -/
theorem example_absCont_unitInterval :
    let I := Set.Icc (0 : ℝ) 1
    let ν : Measure I := Measure.comap Subtype.val MeasureTheory.volume
    let Q : Set (SignedMeasure I) :=
      {s ∈ probSimplex I | ∃ hs : 0 ≤ s, Measure.AbsolutelyContinuous (toMeasureOfNonneg s hs) ν}
    let p : I → Fin 0 → ℝ := fun _ ↦ ![]
    let C : Set (Fin 0 → ℝ) := Set.univ
    let f : I → EReal := fun x ↦ if x.1 = 0 then ((-1 : ℝ) : EReal) else 0
    Set.IsConvexFace (probSimplex I) Q ∧
      Q.Nonempty ∧
      Q.extremePoints ℝ = ∅ ∧
      optValAffIndep p f C = ((-1 : ℝ) : EReal) ∧
      optVal Q p f C = 0 ∧
      optValExt Q p f C = ⊤ ∧
      optValAffIndep p f C < optVal Q p f C ∧
      optVal Q p f C < optValExt Q p f C := by
  intro I ν Q p C f
  have hI_meas : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hν_apply : ∀ A : Set I, MeasurableSet A →
      ν A = MeasureTheory.volume (Subtype.val '' A) := fun A hA ↦
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hI_meas.subtype_image ht) MeasureTheory.volume hA
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν_apply Set.univ MeasurableSet.univ, Subtype.coe_image_univ, Real.volume_Icc]
    norm_num
  let _ : IsProbabilityMeasure ν := hν_prob
  have hν_atomless : ∀ x : I, ν {x} = 0 := fun x ↦ by
    rw [hν_apply {x} (measurableSet_singleton x), Set.image_singleton, Real.volume_singleton]
  have hQ_face : Set.IsConvexFace (probSimplex I) Q := by
    rw [Set.isConvexFace_iff]
    refine ⟨?_, fun _ hs ↦ hs.1, ?_⟩
    · rintro s₁ ⟨hs₁_prob, _, h₁⟩ s₂ ⟨hs₂_prob, _, h₂⟩ a b ha hb hab
      have hs_prob := convex_probSimplex hs₁_prob hs₂_prob ha hb hab
      refine ⟨hs_prob, hs_prob.1, ?_⟩
      rw [toMeasureOfNonneg_add (signedMeasure_smul_nonneg ha hs₁_prob.1)
          (signedMeasure_smul_nonneg hb hs₂_prob.1),
        toMeasureOfNonneg_smul ha hs₁_prob.1, toMeasureOfNonneg_smul hb hs₂_prob.1]
      exact (h₁.smul_left (ENNReal.ofReal a)).add_left (h₂.smul_left (ENNReal.ofReal b))
    · rintro s₁ hs₁_prob s₂ hs₂_prob s ⟨_, _, hac⟩ ⟨a, b, ha, hb, _, hcomb⟩
      refine ⟨hs₁_prob, hs₁_prob.1, fun E hνE ↦ ?_⟩
      have hs_nn : 0 ≤ a • s₁ + b • s₂ :=
        add_nonneg (signedMeasure_smul_nonneg ha.le hs₁_prob.1)
          (signedMeasure_smul_nonneg hb.le hs₂_prob.1)
      have hcomb_zero : toMeasureOfNonneg (a • s₁ + b • s₂) hs_nn E = 0 := by
        cases hcomb; exact hac hνE
      rw [toMeasureOfNonneg_add (signedMeasure_smul_nonneg ha.le hs₁_prob.1)
          (signedMeasure_smul_nonneg hb.le hs₂_prob.1),
        toMeasureOfNonneg_smul ha.le hs₁_prob.1] at hcomb_zero
      simp only [add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at hcomb_zero
      exact hcomb_zero.1.resolve_left (ENNReal.ofReal_pos.mpr ha).ne'
  have hν_mem : ν.toSignedMeasure ∈ Q := by
    refine ⟨toSignedMeasure_mem_probSimplex ν, Measure.zero_le_toSignedMeasure ν, ?_⟩
    rw [toMeasureOfNonneg_toSignedMeasure ν]
  have hQ_ne : Q.Nonempty := ⟨ν.toSignedMeasure, hν_mem⟩
  have hQ_ext_emp : Q.extremePoints ℝ = ∅ := by
    refine eq_empty_of_forall_notMem fun s hs_ext ↦ ?_
    have hs_pt : s ∈ pointMeasures I := by
      rw [← extremePoints_probSimplex_eq_pointMeasures_of_secondCountable]
      exact hQ_face.isExtreme.extremePoints_subset_extremePoints hs_ext
    obtain ⟨x, rfl⟩ := hs_pt
    obtain ⟨_, _, hac⟩ := hs_ext.1
    rw [toMeasureOfNonneg_diracSignedMeasure x] at hac
    have h0 : Measure.dirac x {x} = 0 := hac (hν_atomless x)
    rw [Measure.dirac_apply_of_mem (mem_singleton x)] at h0
    exact one_ne_zero h0
  have hG_eq : momentConstraintSet Q p C = Q := by
    ext s
    simp only [mem_momentConstraintSet_iff, mem_integrableProbSet_iff, C, mem_univ, and_true]
    exact ⟨fun h ↦ h.1, fun hsQ ↦ ⟨hsQ, hsQ.1.1, fun i ↦ Fin.elim0 i⟩⟩
  let x₀ : I := ⟨0, le_rfl, zero_le_one⟩
  have hf_lb : ∀ x : I, ((-1 : ℝ) : EReal) ≤ f x := fun x ↦ by
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
  have hf_ne_bot : ∀ x : I, f x ≠ ⊥ := fun x hx ↦
    not_le_of_gt (EReal.bot_lt_coe (-1)) (hx ▸ hf_lb x)
  have hAff_eq : optValAffIndep p f C = ((-1 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · have hx₀_mem : diracSignedMeasure x₀ ∈ affIndepMomentSet p C :=
        mem_affIndepMomentSet_iff.mpr
          ⟨pointMeasures_subset_affIndepProbSet p (diracSignedMeasure_mem_pointMeasures x₀),
            mem_univ _⟩
      have hval : erealIntegral f (diracSignedMeasure x₀) = ((-1 : ℝ) : EReal) := by
        rw [erealIntegral_diracSignedMeasure]
        dsimp only [f, x₀]
        rw [ite_eq_left rfl]
      rw [← hval, optValAffIndep_def]
      exact sInf_le (Set.mem_image_of_mem _ hx₀_mem)
    · rw [optValAffIndep_def, le_sInf_iff]
      rintro _ ⟨s, hs, rfl⟩
      have hs_fin := affIndepProbSet_subset_finAtomicProbSet p (mem_affIndepMomentSet_iff.mp hs).1
      obtain ⟨k, y, w, _, hw_pos, hw_sum, rfl⟩ :=
        mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs_fin
      rw [erealIntegral_sum_diracSignedMeasure (fun j ↦ (hw_pos j).le) hf_ne_bot]
      have h1 : ((-1 : ℝ) : EReal) = ∑ j : Fin k, (w j : EReal) * ((-1 : ℝ) : EReal) := by
        simp_rw [← EReal.coe_mul, ← ereal_coe_finset_sum, ← Finset.sum_mul, hw_sum, one_mul]
      rw [h1]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hf_lb (y j)) (EReal.coe_nonneg.mpr (hw_pos j).le)
  have hint_Q_zero : ∀ s ∈ Q, erealIntegral f s = 0 := by
    rintro s ⟨hs_prob, _, hac⟩
    rw [erealIntegral_eq_erealMeasureIntegral_toMeasureOfNonneg f hs_prob.1,
      erealMeasureIntegral_def]
    let μ := toMeasureOfNonneg s hs_prob.1
    have hpos_zero : (∫⁻ x, (f x).toENNReal ∂μ) = 0 := by
      have h0 : ∀ x : I, (f x).toENNReal = 0 := fun x ↦ by
        refine EReal.toENNReal_of_nonpos ?_
        dsimp only [f]
        split_ifs
        · exact EReal.coe_le_coe_iff.mpr (by norm_num)
        · exact le_rfl
      simp [h0]
    have hneg_zero : (∫⁻ x, (-f x).toENNReal ∂μ) = 0 := by
      have hμx₀ : μ {x₀} = 0 := hac (hν_atomless x₀)
      have hae : (fun x : I ↦ (-f x).toENNReal) =ᵐ[μ] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hμx₀
        rw [mem_singleton_iff]
        by_contra hne
        apply hx
        have hx1 : x.1 ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
        change (-f x).toENNReal = 0
        dsimp only [f]
        rw [ite_eq_right hx1]
        simp
      rw [lintegral_congr_ae hae]
      simp
    rw [hpos_zero, hneg_zero]
    simp
  have hopt_eq : optVal Q p f C = 0 := by
    rw [optVal_def, hG_eq]
    have himg : erealIntegral f '' Q = {0} :=
      Subset.antisymm
        (by rintro _ ⟨s, hs, rfl⟩; exact mem_singleton_iff.mpr (hint_Q_zero s hs))
        (singleton_subset_iff.mpr ⟨ν.toSignedMeasure, hν_mem, hint_Q_zero _ hν_mem⟩)
    rw [himg, sInf_singleton]
  have hoptExt_eq : optValExt Q p f C = ⊤ := by
    simp [optValExt_def, hG_eq, hQ_ext_emp]
  have hlt1 : optValAffIndep p f C < optVal Q p f C := by
    rw [hAff_eq, hopt_eq]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hlt2 : optVal Q p f C < optValExt Q p f C := by
    rw [hopt_eq, hoptExt_eq]
    exact EReal.zero_lt_top
  exact ⟨hQ_face, hQ_ne, hQ_ext_emp, hAff_eq, hopt_eq, hoptExt_eq, hlt1, hlt2⟩

end SharpnessExamples

end Papers.arxiv_2606_21391

end
