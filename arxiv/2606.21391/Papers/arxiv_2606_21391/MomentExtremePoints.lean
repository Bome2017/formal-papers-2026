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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2606_21391.FiniteConstraints
public import Papers.arxiv_2606_21391.ProbabilitySimplex

/-!
# Extreme Points and Faces Under Moment Constraints

This module formalizes under standard Lean axioms the characterization of extreme points and
finitely atomic faces of moment-constrained probability measure sets on a measurable space
$(X, \mathcal{F})$.

Given a moment map $p : X \to \mathbb{R}^d$, a target set $C \subseteq \mathbb{R}^d$, and a subset
$Q \subseteq P$ of the probability simplex `probSimplex X`, we define:
1. `affIndepProbSet p` ($P_{\mathrm{ai}}$), the finitely atomic probability measures concentrated on
   a finite subset whose $p$-images are affinely independent in $\mathbb{R}^d$, together with the
   moment-constrained atomic sets `finMomentSet p C` ($G_{\mathrm{fin}}(C)$) and
   `affIndepMomentSet p C` ($G_{\mathrm{ai}}(C)$);
2. `momentMap p` ($\mu \mapsto \int p \, \mathrm{d}\mu$), `integrableProbSet Q p` ($Q^p$), and
   `momentConstraintSet Q p C` ($G(C)$), proving that $P^p$ is a convex face of $P$, $Q^p$ is a
   convex face of convex $Q \subseteq P$, `momentMap p` is affine on $Q^p$, and
   `affIndepMomentSet p C` coincides with
   `affIndepConstraintSet (finAtomicProbSet X) (momentMap p) C`;
3. **Necessary condition** for $\mathrm{ext}\,G(C) \subseteq G_{\mathrm{ai}}(C)$ across the
   implication chain: faciality in $P$ with point-measure extreme points $\implies$ Choquet simplex
   with point-measure extreme points $\implies$ linear compactness with point-measure extreme points
   $\implies \mathrm{ext}\,G(C) \subseteq G_{\mathrm{ai}}(C)$;
4. **Sufficient condition** for singleton moment targets $C = \{q\}$ without requiring $Q$ to be a
   simplex: $G_{\mathrm{ai}}(C) \cap Q \subseteq \mathrm{ext}\,G(C)$, and
   $G_{\mathrm{ai}}(C) \subseteq \mathrm{ext}\,G(C)$ whenever $Q$ is convex and $P_1 \subseteq Q$;
5. **Consequences for finitely atomic, Radon, and $\tau$-smooth Borel measures**, **Karr's theorem**
   on compact metric spaces, and a concrete non-vacuity and sharpness witness on $[0, 1]$.

## Main declarations

* `Papers.arxiv_2606_21391.affIndepProbSet`,
  `Papers.arxiv_2606_21391.mem_affIndepProbSet_iff_exists_pos_atoms`
* `Papers.arxiv_2606_21391.momentMap`, `Papers.arxiv_2606_21391.finMomentSet`,
  `Papers.arxiv_2606_21391.affIndepMomentSet`,
  `Papers.arxiv_2606_21391.affIndepMomentSet_eq_affIndepConstraintSet`
* `Papers.arxiv_2606_21391.integrableProbSet`,
  `Papers.arxiv_2606_21391.isConvexFace_probSimplex_integrableProbSet`,
  `Papers.arxiv_2606_21391.isConvexFace_integrableProbSet`,
  `Papers.arxiv_2606_21391.isAffineOn_integrableProbSet_momentMap`,
  `Papers.arxiv_2606_21391.momentConstraintSet`
* `Papers.arxiv_2606_21391.isChoquetSimplex_and_extremePoints_subset_of_isConvexFace_probSimplex`,
  `Papers.arxiv_2606_21391.isLinearlyCompact_and_extremePoints_subset_of_isChoquetSimplex`,
  `Papers.arxiv_2606_21391.extremePoints_momentConstraintSet_subset_affIndepMomentSet`,
  `Papers.arxiv_2606_21391.extremePoints_momentConstraintSet_subset_of_isChoquetSimplex`,
  `Papers.arxiv_2606_21391.extremePoints_momentConstraintSet_subset_of_isConvexFace_probSimplex`
* `Papers.arxiv_2606_21391.affIndepMomentSet_inter_subset_extremePoints_momentConstraintSet`,
  `Papers.arxiv_2606_21391.affIndepMomentSet_subset_extremePoints_momentConstraintSet`
* `Papers.arxiv_2606_21391.isExtreme_momentConstraintSet_finMomentSet`,
  `Papers.arxiv_2606_21391.isConvexFace_momentConstraintSet_finMomentSet`,
  `Papers.arxiv_2606_21391.extremePoints_finMomentSet_subset_affIndepMomentSet`,
  `Papers.arxiv_2606_21391.extremePoints_finMomentSet_eq_affIndepMomentSet`
* `Papers.arxiv_2606_21391.extremePoints_momentConstraintSet_radonProbSet_subset`,
  `Papers.arxiv_2606_21391.extremePoints_momentConstraintSet_radonProbSet_eq`,
  `Papers.arxiv_2606_21391.isConvexFace_momentConstraintSet_radonProbSet_finMomentSet`,
  `Papers.arxiv_2606_21391.extremePoints_momentConstraintSet_tauSmoothProbSet_subset`,
  `Papers.arxiv_2606_21391.extremePoints_momentConstraintSet_tauSmoothProbSet_eq`,
  `Papers.arxiv_2606_21391.isConvexFace_momentConstraintSet_tauSmoothProbSet_finMomentSet`
* `Papers.arxiv_2606_21391.extremePoints_momentConstraintSet_probSimplex_eq_of_compact_metric`,
  `Papers.arxiv_2606_21391.example_unitInterval_momentExtremePoints`

## Source correspondence

Read against Section 4.1 (`\label{sec:ex-moment}`, lines 817–950 and 1062–1136) of
`2026-06-19T15-Extreme-points-and-faces-in-the-moment-problem.tex`:
* Definition `\label{def:moment-constraints}` (lines 817–846): `affIndepProbSet`,
  `mem_affIndepProbSet_iff_exists_pos_atoms`, `momentMap`, `finMomentSet`, `affIndepMomentSet`,
  `affIndepMomentSet_eq_affIndepConstraintSet`, `integrableProbSet`, `momentConstraintSet`.
* Theorem `\label{thm:moment-char-ext}` (lines 853–887):
  (1)$\Rightarrow$(2) `isChoquetSimplex_and_extremePoints_subset_of_isConvexFace_probSimplex`;
  (2)$\Rightarrow$(3) `isLinearlyCompact_and_extremePoints_subset_of_isChoquetSimplex`;
  (3)$\Rightarrow$(4) `extremePoints_momentConstraintSet_subset_affIndepMomentSet`;
  (2)$\Rightarrow$(4) `extremePoints_momentConstraintSet_subset_of_isChoquetSimplex`;
  (1)$\Rightarrow$(4) `extremePoints_momentConstraintSet_subset_of_isConvexFace_probSimplex`.
* Theorem `\label{thm:moment-char-fin}` (lines 895–928):
  (1) `affIndepMomentSet_inter_subset_extremePoints_momentConstraintSet`;
  (2) `affIndepMomentSet_subset_extremePoints_momentConstraintSet`.
* Corollary `\label{cor:fin-atomic-ext}` (lines 930–946):
  (1) `isExtreme_momentConstraintSet_finMomentSet`, `isConvexFace_momentConstraintSet_finMomentSet`;
  (2) `extremePoints_finMomentSet_subset_affIndepMomentSet`;
  (3) `extremePoints_finMomentSet_eq_affIndepMomentSet`.
* Corollary `\label{cor:Borel-faces}` (3)–(5) (lines 1062–1096):
  `extremePoints_momentConstraintSet_radonProbSet_subset`,
  `extremePoints_momentConstraintSet_radonProbSet_eq`,
  `isConvexFace_momentConstraintSet_radonProbSet_finMomentSet`,
  `extremePoints_momentConstraintSet_tauSmoothProbSet_subset`,
  `extremePoints_momentConstraintSet_tauSmoothProbSet_eq`,
  `isConvexFace_momentConstraintSet_tauSmoothProbSet_finMomentSet`.
* Remark `\label{rem:Karr}` (lines 1128–1136):
  `extremePoints_momentConstraintSet_probSimplex_eq_of_compact_metric`.

## Formalization Notes

None.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_21391

universe u

/-! ### Section 1: Moment Constraints and Affinely Independent Atomic Measures -/

section MomentConstraints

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

/-- The set $P_{\mathrm{ai}}$ of finitely atomic probability measures concentrated on a finite
subset $S \subseteq X$ whose moment images $p(x)$ ($x \in S$) are affinely independent in
$\mathbb{R}^d$. -/
@[expose] def affIndepProbSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) : Set (SignedMeasure X) :=
  {s ∈ finAtomicProbSet X |
    ∃ S : Finset X, IsConcentratedOn s (S : Set X) ∧ AffineIndependent ℝ (fun x : S ↦ p x.1)}

theorem affIndepProbSet_def {X : Type*} [MeasurableSpace X] {d : ℕ} (p : X → Fin d → ℝ) :
    affIndepProbSet p =
      {s ∈ finAtomicProbSet X |
        ∃ S : Finset X, IsConcentratedOn s (S : Set X) ∧ AffineIndependent ℝ (fun x : S ↦ p x.1)} :=
  rfl

@[simp, grind =]
theorem mem_affIndepProbSet_iff {X : Type*} [MeasurableSpace X] {d : ℕ}
    {p : X → Fin d → ℝ} {s : SignedMeasure X} :
    s ∈ affIndepProbSet p ↔
      s ∈ finAtomicProbSet X ∧
        ∃ S : Finset X, IsConcentratedOn s (S : Set X) ∧ AffineIndependent ℝ (fun x : S ↦ p x.1) :=
  Iff.rfl

/-- Inclusion $P_{\mathrm{ai}} \subseteq P_{\mathrm{fin}}$. -/
theorem affIndepProbSet_subset_finAtomicProbSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) :
    affIndepProbSet p ⊆ finAtomicProbSet X :=
  fun _ hs ↦ hs.1

/-- Inclusion $P_{\mathrm{ai}} \subseteq P$. -/
theorem affIndepProbSet_subset_probSimplex {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) :
    affIndepProbSet p ⊆ probSimplex X :=
  (affIndepProbSet_subset_finAtomicProbSet p).trans finAtomicProbSet_subset_probSimplex

/-- When singletons in $X$ are measurable, every point measure belongs to $P_{\mathrm{ai}}$:
$P_1 \subseteq P_{\mathrm{ai}}$. -/
theorem pointMeasures_subset_affIndepProbSet {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ) :
    pointMeasures X ⊆ affIndepProbSet p := by
  rintro _ ⟨x₀, rfl⟩
  refine ⟨pointMeasures_subset_finAtomicProbSet (diracSignedMeasure_mem_pointMeasures x₀),
    {x₀}, ?_, affineIndependent_of_subsingleton ℝ _⟩
  rw [Finset.coe_singleton, isConcentratedOn_iff]
  exact ⟨measurableSet_singleton x₀, diracSignedMeasure_nonneg x₀,
    diracSignedMeasure_apply_of_notMem (measurableSet_singleton x₀).compl
      (not_not.mpr (mem_singleton x₀))⟩

/-- Positive-weight atomic characterization of $P_{\mathrm{ai}}$: when singletons in $X$ are
measurable, $s \in P_{\mathrm{ai}}$ if and only if $s = \sum_{i=1}^k w_i \delta_{x_i}$ with
$k \le d + 1$, distinct atoms $x_i$, strictly positive weights $w_i > 0$ summing to $1$, and
affinely independent moment images $p(x_1), \dots, p(x_k) \in \mathbb{R}^d$. -/
theorem mem_affIndepProbSet_iff_exists_pos_atoms {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} {p : X → Fin d → ℝ} {s : SignedMeasure X} :
    s ∈ affIndepProbSet p ↔
      ∃ (k : ℕ) (x : Fin k → X) (w : Fin k → ℝ),
        k ≤ d + 1 ∧ Function.Injective x ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        s = ∑ i, w i • diracSignedMeasure (x i) ∧ AffineIndependent ℝ (fun i ↦ p (x i)) := by
  constructor
  · rintro ⟨hs_fin, S, ⟨hS_meas, _, hs_compl⟩, hS_aff⟩
    obtain ⟨k, x, w, hx_inj, hw_pos, hw_sum, hs_eq⟩ :=
      mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs_fin
    have hx_mem : ∀ i : Fin k, x i ∈ S := fun i ↦ by
      by_contra hnot
      have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          0 ≤ (w j • diracSignedMeasure (x j)) (S : Set X)ᶜ := fun j _ ↦ by
        rw [smul_apply, smul_eq_mul]
        exact mul_nonneg (hw_pos j).le
          (signedMeasure_apply_nonneg (diracSignedMeasure_nonneg (x j)) _)
      have hterm_i : (w i • diracSignedMeasure (x i)) (S : Set X)ᶜ = w i := by
        rw [smul_apply, diracSignedMeasure_apply_of_mem hS_meas.compl (by simpa using hnot),
          smul_eq_mul, mul_one]
      have hle : w i ≤ s (S : Set X)ᶜ := by
        rw [hs_eq, signedMeasure_sum_apply, ← hterm_i]
        exact Finset.single_le_sum hterm_nn (Finset.mem_univ i)
      linarith [hw_pos i]
    let emb : Fin k ↪ S :=
      ⟨fun i ↦ ⟨x i, hx_mem i⟩, fun i j hij ↦ hx_inj (congr_arg Subtype.val hij)⟩
    have haff : AffineIndependent ℝ (fun i ↦ p (x i)) := hS_aff.comp_embedding emb
    have hk : k ≤ d + 1 := by
      have h1 := haff.card_le_finrank_succ
      rw [Fintype.card_fin] at h1
      exact h1.trans ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans_eq
        (by rw [Module.finrank_fin_fun]))
    exact ⟨k, x, w, hk, hx_inj, hw_pos, hw_sum, hs_eq, haff⟩
  · rintro ⟨k, x, w, _, hx_inj, hw_pos, hw_sum, hs_eq, haff⟩
    have hs_fin : s ∈ finAtomicProbSet X :=
      mem_finAtomicProbSet_iff_exists_pos_atoms.mpr ⟨k, x, w, hx_inj, hw_pos, hw_sum, hs_eq⟩
    classical
    let S : Finset X := Finset.univ.image x
    have hS_meas : MeasurableSet (S : Set X) := S.finite_toSet.measurableSet
    have hs_conc : IsConcentratedOn s (S : Set X) := by
      refine ⟨hS_meas, hs_fin.1.1, ?_⟩
      rw [hs_eq, signedMeasure_sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmem : x i ∈ (S : Set X) := by simp [S]
      rw [smul_apply, diracSignedMeasure_apply_of_notMem hS_meas.compl (not_not.mpr hmem),
        smul_zero]
    let e : Fin k ≃ S := Equiv.ofBijective
      (fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
      ⟨fun i j hij ↦ hx_inj (congr_arg Subtype.val hij), fun ⟨y, hy⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨i, rfl⟩⟩
    have hfun : (fun y : S ↦ p y.1) = (fun i ↦ p (x i)) ∘ e.symm := by
      funext y
      have hy : (e (e.symm y)).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
      exact congr_arg p hy.symm
    exact ⟨hs_fin, S, hs_conc, hfun ▸ haff.comp_embedding e.symm.toEmbedding⟩

/-- The moment map $\mu \mapsto \int p \, \mathrm{d}\mu \in \mathbb{R}^d$ on signed measures,
defined coordinatewise via the Jordan decomposition $\mu = \mu^+ - \mu^-$. -/
@[expose] noncomputable def momentMap {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (s : SignedMeasure X) : Fin d → ℝ :=
  fun i ↦ (∫ x, p x i ∂s.toJordanDecomposition.posPart) -
    (∫ x, p x i ∂s.toJordanDecomposition.negPart)

theorem momentMap_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (s : SignedMeasure X) :
    momentMap p s =
      fun i ↦ (∫ x, p x i ∂s.toJordanDecomposition.posPart) -
        (∫ x, p x i ∂s.toJordanDecomposition.negPart) :=
  rfl

/-- For any nonnegative signed measure $s \ge 0$, `momentMap p s` coincides coordinatewise with the
Bochner integral against `toMeasureOfNonneg s hs`. -/
theorem momentMap_eq_integral_toMeasureOfNonneg {X : Type*} [MeasurableSpace X] {d : ℕ}
    {p : X → Fin d → ℝ} {s : SignedMeasure X} (hs : 0 ≤ s) :
    momentMap p s = fun i ↦ ∫ x, p x i ∂(toMeasureOfNonneg s hs) := by
  let j : JordanDecomposition X := ⟨toMeasureOfNonneg s hs, 0, Measure.MutuallySingular.zero_right⟩
  have hj_toSigned : j.toSignedMeasure = s := by
    have h0 : (0 : Measure X).toSignedMeasure = 0 := by ext A hA; simp
    rw [JordanDecomposition.toSignedMeasure, h0, sub_zero, toSignedMeasure_toMeasureOfNonneg hs]
  have hj : s.toJordanDecomposition = j := by
    rw [← hj_toSigned, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  ext i
  rw [momentMap_def, hj]
  simp [j]

/-- Evaluating `momentMap p` at a Dirac signed measure `diracSignedMeasure x` returns `p x`. -/
@[simp]
theorem momentMap_diracSignedMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {d : ℕ} (p : X → Fin d → ℝ) (x : X) :
    momentMap p (diracSignedMeasure x) = p x := by
  rw [momentMap_eq_integral_toMeasureOfNonneg (diracSignedMeasure_nonneg x),
    toMeasureOfNonneg_diracSignedMeasure]
  ext i
  exact integral_dirac (fun y ↦ p y i) x

/-- Linearity of `momentMap p` on nonnegative finite linear combinations of Dirac measures. -/
theorem momentMap_sum_diracSignedMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d k : ℕ} {x : Fin k → X} {w : Fin k → ℝ}
    (hw : ∀ j, 0 ≤ w j) (p : X → Fin d → ℝ) :
    momentMap p (∑ j, w j • diracSignedMeasure (x j)) = ∑ j, w j • p (x j) := by
  have hs : 0 ≤ ∑ j, w j • diracSignedMeasure (x j) :=
    Finset.sum_nonneg fun j _ ↦ signedMeasure_smul_nonneg (hw j) (diracSignedMeasure_nonneg (x j))
  rw [momentMap_eq_integral_toMeasureOfNonneg hs, toMeasureOfNonneg_sum_diracSignedMeasure x hw hs]
  ext i
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun y ↦ p y i) (ENNReal.ofReal (w j) • Measure.dirac (x j)) := fun j _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j), integral_dirac, Pi.smul_apply]

private lemma momentMap_add_smul_of_integrable {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) {s₁ s₂ : SignedMeasure X} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h₁ : ∀ i : Fin d, Integrable (fun x ↦ p x i) (toMeasureOfNonneg s₁ hs₁))
    (h₂ : ∀ i : Fin d, Integrable (fun x ↦ p x i) (toMeasureOfNonneg s₂ hs₂))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    momentMap p (a • s₁ + b • s₂) = a • momentMap p s₁ + b • momentMap p s₂ := by
  have hs : 0 ≤ a • s₁ + b • s₂ :=
    add_nonneg (signedMeasure_smul_nonneg ha hs₁) (signedMeasure_smul_nonneg hb hs₂)
  rw [momentMap_eq_integral_toMeasureOfNonneg hs, momentMap_eq_integral_toMeasureOfNonneg hs₁,
    momentMap_eq_integral_toMeasureOfNonneg hs₂,
    toMeasureOfNonneg_add (signedMeasure_smul_nonneg ha hs₁) (signedMeasure_smul_nonneg hb hs₂),
    toMeasureOfNonneg_smul ha hs₁, toMeasureOfNonneg_smul hb hs₂]
  ext i
  rw [integral_add_measure ((h₁ i).smul_measure ENNReal.ofReal_ne_top)
      ((h₂ i).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb]
  rfl

private lemma integrable_of_mem_finAtomicProbSet {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ) {s : SignedMeasure X}
    (hs : s ∈ finAtomicProbSet X) (hs_nn : 0 ≤ s) (i : Fin d) :
    Integrable (fun x ↦ p x i) (toMeasureOfNonneg s hs_nn) := by
  obtain ⟨k, x, w, _, hw_pos, _, rfl⟩ := mem_finAtomicProbSet_iff_exists_pos_atoms.mp hs
  rw [toMeasureOfNonneg_sum_diracSignedMeasure x (fun j ↦ (hw_pos j).le) hs_nn]
  exact integrable_finsetSum_measure.mpr fun j _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- When singletons in $X$ are measurable, `momentMap p` is affine on `finAtomicProbSet X`. -/
theorem isAffineOn_finAtomicProbSet_momentMap {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ) :
    IsAffineOn (finAtomicProbSet X) (momentMap p) :=
  isAffineOn_iff.mpr ⟨isConvexFace_probSimplex_finAtomicProbSet.convex,
    fun _ hs₁ _ hs₂ _ _ ha hb _ ↦ momentMap_add_smul_of_integrable p hs₁.1.1 hs₂.1.1
      (integrable_of_mem_finAtomicProbSet p hs₁ hs₁.1.1)
      (integrable_of_mem_finAtomicProbSet p hs₂ hs₂.1.1) ha hb⟩

/-- The moment-constrained finitely atomic set
$G_{\mathrm{fin}}(C) = \{\mu \in P_{\mathrm{fin}} \mid \int p \, \mathrm{d}\mu \in C\}$. -/
@[expose] noncomputable def finMomentSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) : Set (SignedMeasure X) :=
  constraintSet (finAtomicProbSet X) (momentMap p) C

theorem finMomentSet_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    finMomentSet p C = constraintSet (finAtomicProbSet X) (momentMap p) C :=
  rfl

@[simp, grind =]
theorem mem_finMomentSet_iff {X : Type*} [MeasurableSpace X] {d : ℕ}
    {p : X → Fin d → ℝ} {C : Set (Fin d → ℝ)} {s : SignedMeasure X} :
    s ∈ finMomentSet p C ↔ s ∈ finAtomicProbSet X ∧ momentMap p s ∈ C := by
  rw [finMomentSet_def, mem_constraintSet_iff]

/-- Inclusion $G_{\mathrm{fin}}(C) \subseteq P_{\mathrm{fin}}$. -/
theorem finMomentSet_subset_finAtomicProbSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    finMomentSet p C ⊆ finAtomicProbSet X :=
  constraintSet_subset (finAtomicProbSet X) (momentMap p) C

/-- The moment-constrained affinely independent atomic set
$G_{\mathrm{ai}}(C) = \{\mu \in P_{\mathrm{ai}} \mid \int p \, \mathrm{d}\mu \in C\}$. -/
@[expose] noncomputable def affIndepMomentSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) : Set (SignedMeasure X) :=
  constraintSet (affIndepProbSet p) (momentMap p) C

theorem affIndepMomentSet_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    affIndepMomentSet p C = constraintSet (affIndepProbSet p) (momentMap p) C :=
  rfl

@[simp, grind =]
theorem mem_affIndepMomentSet_iff {X : Type*} [MeasurableSpace X] {d : ℕ}
    {p : X → Fin d → ℝ} {C : Set (Fin d → ℝ)} {s : SignedMeasure X} :
    s ∈ affIndepMomentSet p C ↔ s ∈ affIndepProbSet p ∧ momentMap p s ∈ C := by
  rw [affIndepMomentSet_def, mem_constraintSet_iff]

/-- Inclusion $G_{\mathrm{ai}}(C) \subseteq G_{\mathrm{fin}}(C)$. -/
theorem affIndepMomentSet_subset_finMomentSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    affIndepMomentSet p C ⊆ finMomentSet p C := by
  intro s hs
  obtain ⟨hs_ai, hs_C⟩ := mem_affIndepMomentSet_iff.mp hs
  exact mem_finMomentSet_iff.mpr ⟨affIndepProbSet_subset_finAtomicProbSet p hs_ai, hs_C⟩

/-- Bridge identity equating the measure-theoretic set `affIndepMomentSet p C`
($G_{\mathrm{ai}}(C)$) with the abstract Weizsäcker–Winkler set
`affIndepConstraintSet (finAtomicProbSet X) (momentMap p) C` on $K = P_{\mathrm{fin}}$. -/
theorem affIndepMomentSet_eq_affIndepConstraintSet {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    affIndepMomentSet p C =
      affIndepConstraintSet (finAtomicProbSet X) (momentMap p) C := by
  ext s
  constructor
  · intro hs
    obtain ⟨hs_ai, hs_C⟩ := mem_affIndepMomentSet_iff.mp hs
    have hs_fin : s ∈ finAtomicProbSet X := affIndepProbSet_subset_finAtomicProbSet p hs_ai
    obtain ⟨k, x, w, _, _, hw_pos, hw_sum, hs_eq, haff⟩ :=
      mem_affIndepProbSet_iff_exists_pos_atoms.mp hs_ai
    refine mem_affIndepConstraintSet_iff.mpr
      ⟨hs_fin, hs_C, k, fun i ↦ diracSignedMeasure (x i), w, ?_, fun i ↦ (hw_pos i).le,
        hw_sum, hs_eq.symm, ?_⟩
    · intro i
      rw [extremePoints_finAtomicProbSet_eq_pointMeasures]
      exact diracSignedMeasure_mem_pointMeasures (x i)
    · simpa only [momentMap_diracSignedMeasure] using haff
  · intro hs
    rw [mem_affIndepConstraintSet_iff_pos_injective_le_finrank] at hs
    obtain ⟨hs_con, k, z, w, hk, hz_inj, hz_ext, hw_pos, hw_sum, hs_sum, haff⟩ := hs
    have hs_C : momentMap p s ∈ C := (mem_constraintSet_iff.mp hs_con).2
    have hz_pt : ∀ i, ∃ y : X, diracSignedMeasure y = z i := fun i ↦ by
      have hi := hz_ext i
      rwa [extremePoints_finAtomicProbSet_eq_pointMeasures, mem_pointMeasures_iff] at hi
    classical
    choose x hx using hz_pt
    have hx_inj : Function.Injective x := fun i j hij ↦
      hz_inj (by rw [← hx i, ← hx j, hij])
    have hk' : k ≤ d + 1 := by rwa [Module.finrank_fin_fun] at hk
    have hs_eq : s = ∑ i, w i • diracSignedMeasure (x i) := by
      rw [← hs_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
    have haff' : AffineIndependent ℝ (fun i ↦ p (x i)) := by
      have hfun : (fun i ↦ p (x i)) = fun i ↦ momentMap p (z i) := by
        ext i j; rw [← hx i, momentMap_diracSignedMeasure]
      exact hfun ▸ haff
    exact mem_affIndepMomentSet_iff.mpr ⟨mem_affIndepProbSet_iff_exists_pos_atoms.mpr
      ⟨k, x, w, hk', hx_inj, hw_pos, hw_sum, hs_eq, haff'⟩, hs_C⟩

/-- The integrable subset
$Q^p = \{\mu \in Q \mid p_i \text{ is } \mu\text{-integrable } \forall i\}$
of a measure set $Q \subseteq \mathrm{SignedMeasure}(X)$. -/
@[expose] def integrableProbSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) : Set (SignedMeasure X) :=
  {s ∈ Q | ∃ hs : 0 ≤ s, ∀ i : Fin d, Integrable (fun x ↦ p x i) (toMeasureOfNonneg s hs)}

theorem integrableProbSet_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) :
    integrableProbSet Q p =
      {s ∈ Q | ∃ hs : 0 ≤ s, ∀ i : Fin d, Integrable (fun x ↦ p x i) (toMeasureOfNonneg s hs)} :=
  rfl

@[simp, grind =]
theorem mem_integrableProbSet_iff {X : Type*} [MeasurableSpace X] {d : ℕ}
    {Q : Set (SignedMeasure X)} {p : X → Fin d → ℝ} {s : SignedMeasure X} :
    s ∈ integrableProbSet Q p ↔
      s ∈ Q ∧ ∃ hs : 0 ≤ s, ∀ i : Fin d, Integrable (fun x ↦ p x i) (toMeasureOfNonneg s hs) :=
  Iff.rfl

/-- Inclusion $Q^p \subseteq Q$. -/
theorem integrableProbSet_subset {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) :
    integrableProbSet Q p ⊆ Q :=
  fun _ hs ↦ hs.1

/-- For any $Q \subseteq P$, $Q^p = Q \cap P^p$. -/
theorem integrableProbSet_eq_inter {X : Type*} [MeasurableSpace X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (p : X → Fin d → ℝ) :
    integrableProbSet Q p = Q ∩ integrableProbSet (probSimplex X) p := by
  ext s
  simp only [mem_integrableProbSet_iff, mem_inter_iff]
  exact ⟨fun ⟨hsQ, h⟩ ↦ ⟨hsQ, hQ_sub hsQ, h⟩, fun ⟨hsQ, _, h⟩ ↦ ⟨hsQ, h⟩⟩

/-- The integrable probability set $P^p$ is a convex face of the probability simplex $P$. -/
theorem isConvexFace_probSimplex_integrableProbSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : X → Fin d → ℝ) :
    Set.IsConvexFace (probSimplex X) (integrableProbSet (probSimplex X) p) := by
  rw [Set.isConvexFace_iff]
  refine ⟨?_, integrableProbSet_subset (probSimplex X) p, ?_⟩
  · rintro s₁ ⟨hs₁_prob, _, hint₁⟩ s₂ ⟨hs₂_prob, _, hint₂⟩ a b ha hb hab
    have hs_prob : a • s₁ + b • s₂ ∈ probSimplex X := convex_probSimplex hs₁_prob hs₂_prob ha hb hab
    refine ⟨hs_prob, hs_prob.1, fun i ↦ ?_⟩
    rw [toMeasureOfNonneg_add (signedMeasure_smul_nonneg ha hs₁_prob.1)
        (signedMeasure_smul_nonneg hb hs₂_prob.1),
      toMeasureOfNonneg_smul ha hs₁_prob.1, toMeasureOfNonneg_smul hb hs₂_prob.1]
    exact integrable_add_measure.mpr
      ⟨(hint₁ i).smul_measure ENNReal.ofReal_ne_top, (hint₂ i).smul_measure ENNReal.ofReal_ne_top⟩
  · rintro s₁ hs₁_prob s₂ hs₂_prob s ⟨_, _, hint⟩ ⟨a, b, ha, hb, _, hcomb⟩
    refine ⟨hs₁_prob, hs₁_prob.1, fun i ↦ ?_⟩
    have h_int_comb : Integrable (fun x ↦ p x i)
        (ENNReal.ofReal a • toMeasureOfNonneg s₁ hs₁_prob.1 +
          ENNReal.ofReal b • toMeasureOfNonneg s₂ hs₂_prob.1) := by
      have hs_nn : 0 ≤ a • s₁ + b • s₂ :=
        add_nonneg (signedMeasure_smul_nonneg ha.le hs₁_prob.1)
          (signedMeasure_smul_nonneg hb.le hs₂_prob.1)
      have h_eq : toMeasureOfNonneg (a • s₁ + b • s₂) hs_nn =
          ENNReal.ofReal a • toMeasureOfNonneg s₁ hs₁_prob.1 +
            ENNReal.ofReal b • toMeasureOfNonneg s₂ hs₂_prob.1 := by
        rw [toMeasureOfNonneg_add (signedMeasure_smul_nonneg ha.le hs₁_prob.1)
            (signedMeasure_smul_nonneg hb.le hs₂_prob.1),
          toMeasureOfNonneg_smul ha.le hs₁_prob.1, toMeasureOfNonneg_smul hb.le hs₂_prob.1]
      rw [← h_eq]
      cases hcomb
      exact hint i
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mp
      h_int_comb.left_of_add_measure

/-- For any convex subset $Q \subseteq P$, the integrable subset $Q^p$ is a convex face of $Q$. -/
theorem isConvexFace_integrableProbSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (p : X → Fin d → ℝ) :
    Set.IsConvexFace Q (integrableProbSet Q p) := by
  have hP_face := isConvexFace_probSimplex_integrableProbSet p
  rw [integrableProbSet_eq_inter hQ_sub p, Set.isConvexFace_iff]
  refine ⟨hQ_conv.inter hP_face.convex, inter_subset_left,
    fun s₁ hs₁ s₂ hs₂ s hs hseg ↦ ⟨hs₁,
      hP_face.isExtreme.left_mem_of_mem_openSegment (hQ_sub hs₁) (hQ_sub hs₂) hs.2 hseg⟩⟩

/-- For any convex subset $Q \subseteq P$, `momentMap p` is affine on $Q^p$. -/
theorem isAffineOn_integrableProbSet_momentMap {X : Type*} [MeasurableSpace X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (p : X → Fin d → ℝ) :
    IsAffineOn (integrableProbSet Q p) (momentMap p) :=
  isAffineOn_iff.mpr ⟨(isConvexFace_integrableProbSet hQ_sub hQ_conv p).convex,
    fun _ ⟨_, hs₁, hint₁⟩ _ ⟨_, hs₂, hint₂⟩ _ _ ha hb _ ↦
      momentMap_add_smul_of_integrable p hs₁ hs₂ hint₁ hint₂ ha hb⟩

/-- Every finitely atomic probability measure belongs to $P^p$:
$P_{\mathrm{fin}} \subseteq P^p$. -/
theorem finAtomicProbSet_subset_integrableProbSet_probSimplex {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ) :
    finAtomicProbSet X ⊆ integrableProbSet (probSimplex X) p :=
  fun _ hs ↦ ⟨hs.1, hs.1.1, integrable_of_mem_finAtomicProbSet p hs hs.1.1⟩

/-- Every finitely atomic measure in $Q \subseteq P$ automatically has integrable moment functions:
$P_{\mathrm{fin}} \cap Q = P_{\mathrm{fin}} \cap Q^p$. -/
theorem finAtomicProbSet_inter_eq_inter_integrableProbSet {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} {Q : Set (SignedMeasure X)}
    (hQ_sub : Q ⊆ probSimplex X) (p : X → Fin d → ℝ) :
    finAtomicProbSet X ∩ Q = finAtomicProbSet X ∩ integrableProbSet Q p := by
  rw [integrableProbSet_eq_inter hQ_sub p, ← Set.inter_assoc,
    Set.inter_comm (finAtomicProbSet X) Q, Set.inter_assoc,
    Set.inter_eq_self_of_subset_left (finAtomicProbSet_subset_integrableProbSet_probSimplex p)]

/-- All moment functions are integrable with respect to every finitely atomic probability measure:
$(P_{\mathrm{fin}})^p = P_{\mathrm{fin}}$. -/
theorem integrableProbSet_finAtomicProbSet_eq {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ) :
    integrableProbSet (finAtomicProbSet X) p = finAtomicProbSet X := by
  rw [integrableProbSet_eq_inter finAtomicProbSet_subset_probSimplex p]
  exact Set.inter_eq_self_of_subset_left (finAtomicProbSet_subset_integrableProbSet_probSimplex p)

/-- The moment-constrained set
$G(C) = \{\mu \in Q^p \mid \int p \, \mathrm{d}\mu \in C\}$. -/
@[expose] noncomputable def momentConstraintSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    Set (SignedMeasure X) :=
  constraintSet (integrableProbSet Q p) (momentMap p) C

theorem momentConstraintSet_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    momentConstraintSet Q p C = constraintSet (integrableProbSet Q p) (momentMap p) C :=
  rfl

@[simp, grind =]
theorem mem_momentConstraintSet_iff {X : Type*} [MeasurableSpace X] {d : ℕ}
    {Q : Set (SignedMeasure X)} {p : X → Fin d → ℝ} {C : Set (Fin d → ℝ)}
    {s : SignedMeasure X} :
    s ∈ momentConstraintSet Q p C ↔ s ∈ integrableProbSet Q p ∧ momentMap p s ∈ C := by
  rw [momentConstraintSet_def, mem_constraintSet_iff]

/-- Inclusion $G(C) \subseteq Q^p$. -/
theorem momentConstraintSet_subset_integrableProbSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    momentConstraintSet Q p C ⊆ integrableProbSet Q p :=
  constraintSet_subset (integrableProbSet Q p) (momentMap p) C

/-- Inclusion $G(C) \subseteq Q$. -/
theorem momentConstraintSet_subset {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Q : Set (SignedMeasure X)) (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    momentConstraintSet Q p C ⊆ Q :=
  (momentConstraintSet_subset_integrableProbSet Q p C).trans (integrableProbSet_subset Q p)

/-- Convexity of `momentConstraintSet Q p C` for convex $Q \subseteq P$ and convex $C$. -/
theorem convex_momentConstraintSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (p : X → Fin d → ℝ) {C : Set (Fin d → ℝ)} (hC_conv : Convex ℝ C) :
    Convex ℝ (momentConstraintSet Q p C) :=
  Convex.constraintSet (isAffineOn_integrableProbSet_momentMap hQ_sub hQ_conv p) hC_conv

/-- When $Q = P_{\mathrm{fin}}$ and singletons in $X$ are measurable, `momentConstraintSet`
coincides with `finMomentSet`: $G(C) = G_{\mathrm{fin}}(C)$. -/
theorem momentConstraintSet_finAtomicProbSet_eq_finMomentSet {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {d : ℕ} (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    momentConstraintSet (finAtomicProbSet X) p C = finMomentSet p C := by
  rw [momentConstraintSet_def, integrableProbSet_finAtomicProbSet_eq, finMomentSet_def]

end MomentConstraints

/-! ### Section 2: Necessary Condition for Extreme Points Under Moment Constraints -/

section NecessaryCondition

/-- First implication of the necessary-condition hierarchy: if $Q$ is a convex face of the
probability simplex $P$ and either $\mathrm{ext}\,Q \subseteq P_1$ or $\mathrm{ext}\,P = P_1$, then
$Q$ is a Choquet simplex with $\mathrm{ext}\,Q \subseteq P_1$. -/
theorem isChoquetSimplex_and_extremePoints_subset_of_isConvexFace_probSimplex
    {X : Type*} [MeasurableSpace X] {Q : Set (SignedMeasure X)}
    (hQ_face : Set.IsConvexFace (probSimplex X) Q)
    (hQ_ext : Q.extremePoints ℝ ⊆ pointMeasures X ∨
      (probSimplex X).extremePoints ℝ = pointMeasures X) :
    IsChoquetSimplex Q ∧ Q.extremePoints ℝ ⊆ pointMeasures X := by
  refine ⟨isChoquetSimplex_probSimplex.of_isConvexFace hQ_face, ?_⟩
  rcases hQ_ext with hsub | heq
  · exact hsub
  · exact heq ▸ hQ_face.isExtreme.extremePoints_subset_extremePoints

/-- Second implication of the necessary-condition hierarchy: every Choquet simplex $Q$ with
$\mathrm{ext}\,Q \subseteq P_1$ is linearly compact with $\mathrm{ext}\,Q \subseteq P_1$. -/
theorem isLinearlyCompact_and_extremePoints_subset_of_isChoquetSimplex
    {X : Type*} [MeasurableSpace X] {Q : Set (SignedMeasure X)}
    (hQ_simp : IsChoquetSimplex Q) (hQ_ext : Q.extremePoints ℝ ⊆ pointMeasures X) :
    IsLinearlyCompact Q ∧ Q.extremePoints ℝ ⊆ pointMeasures X :=
  ⟨hQ_simp.isLinearlyCompact, hQ_ext⟩

/-- **Necessary condition** (linearly compact stage): if singletons in $X$ are measurable and
$Q \subseteq P$ is linearly compact with $\mathrm{ext}\,Q \subseteq P_1$, then every extreme point
of `momentConstraintSet Q p C` belongs to `affIndepMomentSet p C`:
$\mathrm{ext}\,G(C) \subseteq G_{\mathrm{ai}}(C)$. -/
theorem extremePoints_momentConstraintSet_subset_affIndepMomentSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X)
    (hQ_lc : IsLinearlyCompact Q) (hQ_ext : Q.extremePoints ℝ ⊆ pointMeasures X)
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    (momentConstraintSet Q p C).extremePoints ℝ ⊆ affIndepMomentSet p C := by
  have hQp_face : Set.IsConvexFace Q (integrableProbSet Q p) :=
    isConvexFace_integrableProbSet hQ_sub hQ_lc.convex p
  have hQp_lc : IsLinearlyCompact (integrableProbSet Q p) := hQ_lc.of_isConvexFace hQp_face
  have hQp_ext : (integrableProbSet Q p).extremePoints ℝ ⊆ pointMeasures X :=
    hQp_face.isExtreme.extremePoints_subset_extremePoints.trans hQ_ext
  have hα : IsAffineOn (integrableProbSet Q p) (momentMap p) :=
    isAffineOn_integrableProbSet_momentMap hQ_sub hQ_lc.convex p
  intro s hs
  have hs_aff := extremePoints_constraintSet_subset_affIndepConstraintSet hQp_lc hα hs
  rw [affIndepMomentSet_eq_affIndepConstraintSet]
  obtain ⟨_, hsC, k, z, w, hz_ext, hw0, hw1, hs_sum, haff⟩ :=
    mem_affIndepConstraintSet_iff.mp hs_aff
  have hz_ext_fin : ∀ i, z i ∈ (finAtomicProbSet X).extremePoints ℝ := fun i ↦ by
    rw [extremePoints_finAtomicProbSet_eq_pointMeasures]
    exact hQp_ext (hz_ext i)
  have hs_fin : s ∈ finAtomicProbSet X := by
    rw [← hs_sum]
    exact isConvexFace_probSimplex_finAtomicProbSet.convex.sum_mem (fun i _ ↦ hw0 i) hw1
      fun i _ ↦ extremePoints_subset (hz_ext_fin i)
  exact mem_affIndepConstraintSet_iff.mpr ⟨hs_fin, hsC, k, z, w, hz_ext_fin, hw0, hw1, hs_sum, haff⟩

/-- **Necessary condition** for Choquet simplices: if $Q \subseteq P$ is a Choquet simplex with
$\mathrm{ext}\,Q \subseteq P_1$, then $\mathrm{ext}\,G(C) \subseteq G_{\mathrm{ai}}(C)$. -/
theorem extremePoints_momentConstraintSet_subset_of_isChoquetSimplex
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X)
    (hQ_simp : IsChoquetSimplex Q) (hQ_ext : Q.extremePoints ℝ ⊆ pointMeasures X)
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    (momentConstraintSet Q p C).extremePoints ℝ ⊆ affIndepMomentSet p C :=
  let ⟨hQ_lc, hQ_ext'⟩ :=
    isLinearlyCompact_and_extremePoints_subset_of_isChoquetSimplex hQ_simp hQ_ext
  extremePoints_momentConstraintSet_subset_affIndepMomentSet hQ_sub hQ_lc hQ_ext' p C

/-- **Necessary condition** for faces of the probability simplex: if $Q$ is a convex face of $P$
and either $\mathrm{ext}\,Q \subseteq P_1$ or $\mathrm{ext}\,P = P_1$, then
$\mathrm{ext}\,G(C) \subseteq G_{\mathrm{ai}}(C)$. -/
theorem extremePoints_momentConstraintSet_subset_of_isConvexFace_probSimplex
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_face : Set.IsConvexFace (probSimplex X) Q)
    (hQ_ext : Q.extremePoints ℝ ⊆ pointMeasures X ∨
      (probSimplex X).extremePoints ℝ = pointMeasures X)
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    (momentConstraintSet Q p C).extremePoints ℝ ⊆ affIndepMomentSet p C :=
  let ⟨hQ_simp, hQ_ext'⟩ :=
    isChoquetSimplex_and_extremePoints_subset_of_isConvexFace_probSimplex hQ_face hQ_ext
  extremePoints_momentConstraintSet_subset_of_isChoquetSimplex hQ_face.subset hQ_simp hQ_ext' p C

end NecessaryCondition

/-! ### Section 3: Sufficient Condition and Finitely Atomic Faces -/

section SufficientAndFinAtomic

/-- For a singleton moment target $C = \{q\}$, every measure in `affIndepMomentSet p C` is an
extreme point of `finMomentSet p C`:
$G_{\mathrm{ai}}(C) \subseteq \mathrm{ext}\,G_{\mathrm{fin}}(C)$. -/
theorem affIndepMomentSet_subset_extremePoints_finMomentSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    (p : X → Fin d → ℝ) {C : Set (Fin d → ℝ)} (hC : ∃ q : Fin d → ℝ, C = {q}) :
    affIndepMomentSet p C ⊆ (finMomentSet p C).extremePoints ℝ := by
  rw [affIndepMomentSet_eq_affIndepConstraintSet, finMomentSet_def]
  exact affIndepConstraintSet_subset_extremePoints_constraintSet
    (isNeighborly_finAtomicProbSet _) (isAffineOn_finAtomicProbSet_momentMap p) hC

private lemma isExtreme_momentConstraintSet_finMomentSet_inter
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X)
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    IsExtreme ℝ (momentConstraintSet Q p C) (finMomentSet p C ∩ Q) := by
  have hface_P := isConvexFace_probSimplex_finAtomicProbSet (X := X)
  have heq : finMomentSet p C ∩ Q =
      (finAtomicProbSet X ∩ integrableProbSet Q p) ∩ momentConstraintSet Q p C := by
    ext s
    have h_inter := Set.ext_iff.mp (finAtomicProbSet_inter_eq_inter_integrableProbSet hQ_sub p) s
    simp only [mem_inter_iff, mem_finMomentSet_iff, mem_momentConstraintSet_iff] at h_inter ⊢
    tauto
  rw [heq]
  refine isExtreme_inter_constraintSet ⟨inter_subset_right, fun s₁ hs₁ s₂ hs₂ s hs hseg ↦ ?_⟩
  exact ⟨hface_P.isExtreme.left_mem_of_mem_openSegment (hQ_sub hs₁.1) (hQ_sub hs₂.1) hs.1 hseg,
    hs₁⟩

/-- **Sufficient condition** (general $Q \subseteq P$): if singletons in $X$ are measurable,
$Q \subseteq P$, and $C$ is a singleton, then
$G_{\mathrm{ai}}(C) \cap Q \subseteq \mathrm{ext}\,G(C)$ without assuming $Q$ is a simplex or even
convex. -/
theorem affIndepMomentSet_inter_subset_extremePoints_momentConstraintSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X)
    (p : X → Fin d → ℝ) {C : Set (Fin d → ℝ)} (hC : ∃ q : Fin d → ℝ, C = {q}) :
    affIndepMomentSet p C ∩ Q ⊆ (momentConstraintSet Q p C).extremePoints ℝ := by
  rintro s ⟨hs_ai, hsQ⟩
  have hs_ext_fin : s ∈ (finMomentSet p C).extremePoints ℝ :=
    affIndepMomentSet_subset_extremePoints_finMomentSet p hC hs_ai
  have hs_ext_inter : s ∈ (finMomentSet p C ∩ Q).extremePoints ℝ :=
    ⟨⟨hs_ext_fin.1, hsQ⟩, fun x₁ hx₁ x₂ hx₂ hseg ↦ hs_ext_fin.2 hx₁.1 hx₂.1 hseg⟩
  exact (isExtreme_momentConstraintSet_finMomentSet_inter hQ_sub p C)
    |>.extremePoints_subset_extremePoints hs_ext_inter

/-- Every convex set $Q$ containing all point measures $P_1$ contains all finitely atomic
probability measures $P_{\mathrm{fin}}$. -/
theorem finAtomicProbSet_subset_of_pointMeasures_subset
    {X : Type*} [MeasurableSpace X] {Q : Set (SignedMeasure X)}
    (hQ_conv : Convex ℝ Q) (hP1 : pointMeasures X ⊆ Q) :
    finAtomicProbSet X ⊆ Q := by
  rw [finAtomicProbSet_eq_convexHull_pointMeasures]
  exact convexHull_min hP1 hQ_conv

/-- When $Q \subseteq P$ is convex and contains $P_1$, every moment-constrained finitely atomic
measure belongs to $G(C)$: $G_{\mathrm{fin}}(C) \subseteq G(C)$. -/
theorem finMomentSet_subset_momentConstraintSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_conv : Convex ℝ Q) (hP1 : pointMeasures X ⊆ Q)
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    finMomentSet p C ⊆ momentConstraintSet Q p C := by
  intro s hs
  obtain ⟨hs_fin, hsC⟩ := mem_finMomentSet_iff.mp hs
  exact mem_momentConstraintSet_iff.mpr
    ⟨⟨finAtomicProbSet_subset_of_pointMeasures_subset hQ_conv hP1 hs_fin,
      hs_fin.1.1, integrable_of_mem_finAtomicProbSet p hs_fin hs_fin.1.1⟩, hsC⟩

/-- When $Q \subseteq P$ is convex and contains $P_1$, $G_{\mathrm{ai}}(C) \subseteq G(C)$. -/
theorem affIndepMomentSet_subset_momentConstraintSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_conv : Convex ℝ Q) (hP1 : pointMeasures X ⊆ Q)
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    affIndepMomentSet p C ⊆ momentConstraintSet Q p C :=
  (affIndepMomentSet_subset_finMomentSet p C).trans
    (finMomentSet_subset_momentConstraintSet hQ_conv hP1 p C)

/-- **Sufficient condition** when $P_1 \subseteq Q$: if singletons in $X$ are measurable,
$Q \subseteq P$ is convex with $P_1 \subseteq Q$, and $C$ is a singleton, then
$G_{\mathrm{ai}}(C) \subseteq \mathrm{ext}\,G(C)$. -/
theorem affIndepMomentSet_subset_extremePoints_momentConstraintSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (hP1 : pointMeasures X ⊆ Q) (p : X → Fin d → ℝ) {C : Set (Fin d → ℝ)}
    (hC : ∃ q : Fin d → ℝ, C = {q}) :
    affIndepMomentSet p C ⊆ (momentConstraintSet Q p C).extremePoints ℝ := by
  intro s hs
  have hs_ai : s ∈ affIndepProbSet p := (mem_affIndepMomentSet_iff.mp hs).1
  have hsQ : s ∈ Q := finAtomicProbSet_subset_of_pointMeasures_subset hQ_conv hP1
    (affIndepProbSet_subset_finAtomicProbSet p hs_ai)
  exact affIndepMomentSet_inter_subset_extremePoints_momentConstraintSet hQ_sub p hC ⟨hs, hsQ⟩

/-- **Finitely atomic extremality**: for any convex subset $Q \subseteq P$ with $P_1 \subseteq Q$
and any (not necessarily convex) target set $C \subseteq \mathbb{R}^d$, `finMomentSet p C` is an
extreme subset of `momentConstraintSet Q p C`. -/
theorem isExtreme_momentConstraintSet_finMomentSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (hP1 : pointMeasures X ⊆ Q) (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    IsExtreme ℝ (momentConstraintSet Q p C) (finMomentSet p C) := by
  have heq : finMomentSet p C ∩ Q = finMomentSet p C :=
    Set.inter_eq_self_of_subset_left
      ((finMomentSet_subset_finAtomicProbSet p C).trans
        (finAtomicProbSet_subset_of_pointMeasures_subset hQ_conv hP1))
  exact heq ▸ isExtreme_momentConstraintSet_finMomentSet_inter hQ_sub p C

/-- **Finitely atomic convex face**: for any convex subset $Q \subseteq P$ with $P_1 \subseteq Q$
and any convex target set $C \subseteq \mathbb{R}^d$, $G_{\mathrm{fin}}(C)$ is a convex face of
$G(C)$. -/
theorem isConvexFace_momentConstraintSet_finMomentSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : Set (SignedMeasure X)} {C : Set (Fin d → ℝ)}
    (hQ_sub : Q ⊆ probSimplex X) (hQ_conv : Convex ℝ Q)
    (hC_conv : Convex ℝ C) (hP1 : pointMeasures X ⊆ Q) (p : X → Fin d → ℝ) :
    Set.IsConvexFace (momentConstraintSet Q p C) (finMomentSet p C) :=
  Set.isConvexFace_iff.mpr
    ⟨Convex.constraintSet (isAffineOn_finAtomicProbSet_momentMap p) hC_conv,
      isExtreme_momentConstraintSet_finMomentSet hQ_sub hQ_conv hP1 p C⟩

/-- Every extreme point of `finMomentSet p C` belongs to `affIndepMomentSet p C`:
$\mathrm{ext}\,G_{\mathrm{fin}}(C) \subseteq G_{\mathrm{ai}}(C)$. -/
theorem extremePoints_finMomentSet_subset_affIndepMomentSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    (finMomentSet p C).extremePoints ℝ ⊆ affIndepMomentSet p C := by
  rw [← momentConstraintSet_finAtomicProbSet_eq_finMomentSet]
  exact extremePoints_momentConstraintSet_subset_affIndepMomentSet
    finAtomicProbSet_subset_probSimplex isLinearlyCompact_finAtomicProbSet
    extremePoints_finAtomicProbSet_eq_pointMeasures.subset p C

/-- When $C$ is a singleton, the extreme points of `finMomentSet p C` coincide with
`affIndepMomentSet p C`: $\mathrm{ext}\,G_{\mathrm{fin}}(C) = G_{\mathrm{ai}}(C)$. -/
theorem extremePoints_finMomentSet_eq_affIndepMomentSet
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
    (p : X → Fin d → ℝ) {C : Set (Fin d → ℝ)} (hC : ∃ q : Fin d → ℝ, C = {q}) :
    (finMomentSet p C).extremePoints ℝ = affIndepMomentSet p C :=
  Subset.antisymm (extremePoints_finMomentSet_subset_affIndepMomentSet p C)
    (affIndepMomentSet_subset_extremePoints_finMomentSet p hC)

end SufficientAndFinAtomic

/-! ### Section 4: Moment Constraints on Radon and $\tau$-Smooth Borel Measures -/

section RadonAndTauSmoothMoments

variable {X : Type u} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- On any Hausdorff Borel space, extreme points of the Radon moment constraint set lie in
`affIndepMomentSet p C`: $\mathrm{ext}\,G(C) \subseteq G_{\mathrm{ai}}(C)$ for $Q = R$. -/
theorem extremePoints_momentConstraintSet_radonProbSet_subset {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    (momentConstraintSet (radonProbSet X) p C).extremePoints ℝ ⊆ affIndepMomentSet p C :=
  extremePoints_momentConstraintSet_subset_of_isConvexFace_probSimplex
    isConvexFace_probSimplex_radonProbSet
    (Or.inl extremePoints_radonProbSet_eq_pointMeasures.subset) p C

/-- On any Hausdorff Borel space and singleton moment target $C = \{q\}$, the extreme points of the
Radon moment constraint set equal `affIndepMomentSet p C`:
$\mathrm{ext}\,G(C) = G_{\mathrm{ai}}(C)$ for $Q = R$. -/
theorem extremePoints_momentConstraintSet_radonProbSet_eq {d : ℕ}
    (p : X → Fin d → ℝ) {C : Set (Fin d → ℝ)} (hC : ∃ q : Fin d → ℝ, C = {q}) :
    (momentConstraintSet (radonProbSet X) p C).extremePoints ℝ = affIndepMomentSet p C :=
  Subset.antisymm (extremePoints_momentConstraintSet_radonProbSet_subset p C)
    (affIndepMomentSet_subset_extremePoints_momentConstraintSet
      radonProbSet_subset_probSimplex isConvexFace_probSimplex_radonProbSet.convex
      pointMeasures_subset_radonProbSet p hC)

/-- On any Hausdorff Borel space, `finMomentSet p C` is an extreme subset of the Radon moment
constraint set `momentConstraintSet (radonProbSet X) p C`. -/
theorem isExtreme_momentConstraintSet_radonProbSet_finMomentSet {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    IsExtreme ℝ (momentConstraintSet (radonProbSet X) p C) (finMomentSet p C) :=
  isExtreme_momentConstraintSet_finMomentSet radonProbSet_subset_probSimplex
    isConvexFace_probSimplex_radonProbSet.convex pointMeasures_subset_radonProbSet p C

/-- On any Hausdorff Borel space and convex target $C \subseteq \mathbb{R}^d$, $G_{\mathrm{fin}}(C)$
is a convex face of the Radon moment constraint set $G(C)$ ($Q = R$). -/
theorem isConvexFace_momentConstraintSet_radonProbSet_finMomentSet {d : ℕ}
    (p : X → Fin d → ℝ) {C : Set (Fin d → ℝ)} (hC : Convex ℝ C) :
    Set.IsConvexFace (momentConstraintSet (radonProbSet X) p C) (finMomentSet p C) :=
  isConvexFace_momentConstraintSet_finMomentSet radonProbSet_subset_probSimplex
    isConvexFace_probSimplex_radonProbSet.convex hC pointMeasures_subset_radonProbSet p

/-- On any Hausdorff Borel space, extreme points of the $\tau$-smooth moment constraint set lie in
`affIndepMomentSet p C`: $\mathrm{ext}\,G(C) \subseteq G_{\mathrm{ai}}(C)$ for $Q = P_\tau$. -/
theorem extremePoints_momentConstraintSet_tauSmoothProbSet_subset {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    (momentConstraintSet (tauSmoothProbSet X) p C).extremePoints ℝ ⊆ affIndepMomentSet p C :=
  extremePoints_momentConstraintSet_subset_of_isConvexFace_probSimplex
    isConvexFace_probSimplex_tauSmoothProbSet
    (Or.inl extremePoints_tauSmoothProbSet_eq_pointMeasures.subset) p C

/-- On any Hausdorff Borel space and singleton moment target $C = \{q\}$, the extreme points of the
$\tau$-smooth moment constraint set equal `affIndepMomentSet p C`:
$\mathrm{ext}\,G(C) = G_{\mathrm{ai}}(C)$ for $Q = P_\tau$. -/
theorem extremePoints_momentConstraintSet_tauSmoothProbSet_eq {d : ℕ}
    (p : X → Fin d → ℝ) {C : Set (Fin d → ℝ)} (hC : ∃ q : Fin d → ℝ, C = {q}) :
    (momentConstraintSet (tauSmoothProbSet X) p C).extremePoints ℝ = affIndepMomentSet p C :=
  Subset.antisymm (extremePoints_momentConstraintSet_tauSmoothProbSet_subset p C)
    (affIndepMomentSet_subset_extremePoints_momentConstraintSet
      tauSmoothProbSet_subset_probSimplex isConvexFace_probSimplex_tauSmoothProbSet.convex
      pointMeasures_subset_tauSmoothProbSet p hC)

/-- On any Hausdorff Borel space, `finMomentSet p C` is an extreme subset of the $\tau$-smooth
moment constraint set `momentConstraintSet (tauSmoothProbSet X) p C`. -/
theorem isExtreme_momentConstraintSet_tauSmoothProbSet_finMomentSet {d : ℕ}
    (p : X → Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    IsExtreme ℝ (momentConstraintSet (tauSmoothProbSet X) p C) (finMomentSet p C) :=
  isExtreme_momentConstraintSet_finMomentSet tauSmoothProbSet_subset_probSimplex
    isConvexFace_probSimplex_tauSmoothProbSet.convex pointMeasures_subset_tauSmoothProbSet p C

/-- On any Hausdorff Borel space and convex target $C \subseteq \mathbb{R}^d$, $G_{\mathrm{fin}}(C)$
is a convex face of the $\tau$-smooth moment constraint set $G(C)$ ($Q = P_\tau$). -/
theorem isConvexFace_momentConstraintSet_tauSmoothProbSet_finMomentSet {d : ℕ}
    (p : X → Fin d → ℝ) {C : Set (Fin d → ℝ)} (hC : Convex ℝ C) :
    Set.IsConvexFace (momentConstraintSet (tauSmoothProbSet X) p C) (finMomentSet p C) :=
  isConvexFace_momentConstraintSet_finMomentSet tauSmoothProbSet_subset_probSimplex
    isConvexFace_probSimplex_tauSmoothProbSet.convex hC pointMeasures_subset_tauSmoothProbSet p

end RadonAndTauSmoothMoments

/-! ### Section 5: Karr's Theorem on Compact Metric Spaces and Non-Vacuity Witness -/

section KarrAndWitness

/-- **Karr's Theorem** (strengthened without continuity assumptions): on any compact metric space
$X$ equipped with its Borel $\sigma$-algebra, for any map $p : X \to \mathbb{R}^d$ and moment
vector $q \in \mathbb{R}^d$, the extreme points of the full Borel moment constraint set
`momentConstraintSet (probSimplex X) p {q}` coincide with `affIndepMomentSet p {q}`. -/
theorem extremePoints_momentConstraintSet_probSimplex_eq_of_compact_metric
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} (p : X → Fin d → ℝ) (q : Fin d → ℝ) :
    (momentConstraintSet (probSimplex X) p {q}).extremePoints ℝ = affIndepMomentSet p {q} :=
  Subset.antisymm
    (extremePoints_momentConstraintSet_subset_of_isConvexFace_probSimplex
      (Set.isConvexFace_self convex_probSimplex)
      (Or.inr extremePoints_probSimplex_eq_pointMeasures_of_secondCountable) p {q})
    (affIndepMomentSet_subset_extremePoints_momentConstraintSet
      Subset.rfl convex_probSimplex pointMeasures_subset_probSimplex p ⟨q, rfl⟩)

private lemma affineIndependent_fin_two_vec1 {f : Fin 2 → Fin 1 → ℝ} (hne : f 0 0 ≠ f 1 0) :
    AffineIndependent ℝ f := by
  rw [affineIndependent_iff]
  intro s w hw_sum hw_comb i hi
  classical
  let w' : Fin 2 → ℝ := fun j ↦ if j ∈ s then w j else 0
  have hw'_sum : w' 0 + w' 1 = 0 := by
    have hsum : ∑ j : Fin 2, w' j = 0 := by
      simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hw_sum
    simpa [Fin.sum_univ_two] using hsum
  have hw'_comb : w' 0 * f 0 0 + w' 1 * f 1 0 = 0 := by
    have hcomb : (∑ j : Fin 2, w' j • f j) 0 = 0 := by
      have h0 : ∑ j : Fin 2, w' j • f j = 0 := by
        simpa [w', ite_smul, Finset.sum_ite_mem, Finset.univ_inter] using hw_comb
      exact congr_fun h0 0
    simpa [Fin.sum_univ_two] using hcomb
  have hw'1 : w' 1 = 0 := by
    have h0 : w' 0 = -w' 1 := eq_neg_of_add_eq_zero_left hw'_sum
    rw [h0] at hw'_comb
    have hmul : w' 1 * (f 1 0 - f 0 0) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne.symm)
  have hw'0 : w' 0 = 0 := by linarith
  have hi_zero : w' i = 0 := by fin_cases i <;> assumption
  simpa [w', hi] using hi_zero

/-- Concrete non-vacuity and sharpness witness on the compact interval $I = [0, 1]$ with $d = 1$,
first-moment map $p(x) = (x)$, and target $q = (1 / 2)$:
1. the $2$-atomic measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ is a non-Dirac extreme point
   of `momentConstraintSet (radonProbSet I) p {q}`;
2. the $3$-atomic measure $\frac{1}{4}\delta_0 + \frac{1}{2}\delta_{1/2} + \frac{1}{4}\delta_1$
   belongs to `momentConstraintSet (radonProbSet I) p {q}` and `finMomentSet p {q}`, yet lies
   outside `affIndepMomentSet p {q}` (and hence is not an extreme point). -/
theorem example_unitInterval_momentExtremePoints :
    let I := Set.Icc (0 : ℝ) 1
    let x₀ : I := ⟨0, le_rfl, zero_le_one⟩
    let x_mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let x₁ : I := ⟨1, zero_le_one, le_rfl⟩
    let p : I → Fin 1 → ℝ := fun x ↦ ![x.1]
    let q : Fin 1 → ℝ := ![1 / 2]
    let μ₂ : SignedMeasure I :=
      (1 / 2 : ℝ) • diracSignedMeasure x₀ + (1 / 2 : ℝ) • diracSignedMeasure x₁
    let μ₃ : SignedMeasure I :=
      (1 / 4 : ℝ) • diracSignedMeasure x₀ + (1 / 2 : ℝ) • diracSignedMeasure x_mid +
        (1 / 4 : ℝ) • diracSignedMeasure x₁
    μ₂ ∈ (momentConstraintSet (radonProbSet I) p {q}).extremePoints ℝ ∧
      μ₂ ∉ pointMeasures I ∧
      μ₃ ∈ momentConstraintSet (radonProbSet I) p {q} ∧
      μ₃ ∉ affIndepMomentSet p {q} := by
  intro I x₀ x_mid x₁ p q μ₂ μ₃
  have hx0_1 : x₀ ≠ x₁ := fun h ↦ by
    have hv : (0 : ℝ) = 1 := congr_arg Subtype.val h
    norm_num at hv
  have hμ₂_ai : μ₂ ∈ affIndepMomentSet p {q} := by
    let x : Fin 2 → I := ![x₀, x₁]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hx_inj : Function.Injective x := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hx0_1 hij)
      · exact False.elim (hx0_1 hij.symm)
      · rfl
    have hμ₂_eq : μ₂ = ∑ i, w i • diracSignedMeasure (x i) := by
      simp [μ₂, x, w, Fin.sum_univ_two]
    refine mem_affIndepMomentSet_iff.mpr ⟨mem_affIndepProbSet_iff_exists_pos_atoms.mpr
      ⟨2, x, w, le_rfl, hx_inj, ?_, ?_, hμ₂_eq, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num [w]
    · simp [w, Fin.sum_univ_two]; norm_num
    · exact affineIndependent_fin_two_vec1 (by simp [x, p, x₀, x₁])
    · rw [Set.mem_singleton_iff, hμ₂_eq,
        momentMap_sum_diracSignedMeasure (fun j ↦ by fin_cases j <;> norm_num [w]) p]
      ext j
      rw [Subsingleton.elim j 0]
      simp [Fin.sum_univ_two, w, x, p, q, x₀, x₁]
  have hμ₂_ext : μ₂ ∈ (momentConstraintSet (radonProbSet I) p {q}).extremePoints ℝ := by
    rw [extremePoints_momentConstraintSet_radonProbSet_eq p ⟨q, rfl⟩]
    exact hμ₂_ai
  have hμ₂_not_pt : μ₂ ∉ pointMeasures I := by
    rintro ⟨y, hy⟩
    have hmeas : MeasurableSet ({x₀} : Set I) := measurableSet_singleton x₀
    have hμ₂_val : μ₂ {x₀} = 1 / 2 := by
      simp only [μ₂, add_apply, smul_apply, smul_eq_mul,
        diracSignedMeasure_apply_of_mem hmeas (mem_singleton x₀),
        diracSignedMeasure_apply_of_notMem hmeas (fun h ↦ hx0_1 (mem_singleton_iff.mp h).symm)]
      norm_num
    rcases eq_or_ne y x₀ with rfl | hy0
    · have h1 := diracSignedMeasure_apply_of_mem hmeas (mem_singleton x₀)
      rw [hy, hμ₂_val] at h1
      norm_num at h1
    · have h0 := diracSignedMeasure_apply_of_notMem hmeas (by simpa using hy0)
      rw [hy, hμ₂_val] at h0
      norm_num at h0
  let x' : Fin 3 → I := ![x₀, x_mid, x₁]
  let w' : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hx'_inj : Function.Injective x' := by
    intro i j hij
    have hval : (x' i).1 = (x' j).1 := congr_arg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [x', x₀, x_mid, x₁] at hval
  have hμ₃_eq : μ₃ = ∑ i, w' i • diracSignedMeasure (x' i) := by
    simp [μ₃, x', w', Fin.sum_univ_three, add_assoc]
  have hμ₃_fin : μ₃ ∈ finMomentSet p {q} := by
    refine mem_finMomentSet_iff.mpr
      ⟨mem_finAtomicProbSet_iff_exists_pos_atoms.mpr ⟨3, x', w', hx'_inj, ?_, ?_, hμ₃_eq⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num [w']
    · simp [w', Fin.sum_univ_three]; norm_num
    · rw [Set.mem_singleton_iff, hμ₃_eq,
        momentMap_sum_diracSignedMeasure (fun j ↦ by fin_cases j <;> norm_num [w']) p]
      ext j
      rw [Subsingleton.elim j 0]
      simp [Fin.sum_univ_three, w', x', p, q, x₀, x_mid, x₁]
      norm_num
  have hμ₃_mem : μ₃ ∈ momentConstraintSet (radonProbSet I) p {q} :=
    (isExtreme_momentConstraintSet_radonProbSet_finMomentSet p {q}).subset hμ₃_fin
  have hμ₃_not_ai : μ₃ ∉ affIndepMomentSet p {q} := by
    intro hμ₃_mem_ai
    have hμ₃_ai : μ₃ ∈ affIndepProbSet p := (mem_affIndepMomentSet_iff.mp hμ₃_mem_ai).1
    obtain ⟨k, z, _, hk, _, _, _, hμ₃_sum, _⟩ :=
      mem_affIndepProbSet_iff_exists_pos_atoms.mp hμ₃_ai
    have hex_atom : ∀ j : Fin 3, ∃ i : Fin k, z i = x' j := fun j ↦ by
      have hm := measurableSet_singleton (x' j)
      have hpos : 0 < μ₃ {x' j} := by
        rw [hμ₃_eq, signedMeasure_sum_apply, Finset.sum_eq_single j]
        · rw [smul_apply, diracSignedMeasure_apply_of_mem hm (mem_singleton _),
            smul_eq_mul, mul_one]
          fin_cases j <;> norm_num [w']
        · intro l _ hlj
          rw [smul_apply, diracSignedMeasure_apply_of_notMem hm
            (fun h ↦ hlj (hx'_inj (mem_singleton_iff.mp h))), smul_zero]
        · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
      by_contra hnone
      push Not at hnone
      have h0 : μ₃ {x' j} = 0 := by
        rw [hμ₃_sum, signedMeasure_sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [smul_apply, diracSignedMeasure_apply_of_notMem hm (by simpa using hnone i), smul_zero]
      linarith
    classical
    choose idx hidx using hex_atom
    have hidx_inj : Function.Injective idx := fun a b hab ↦
      hx'_inj (by rw [← hidx a, ← hidx b, hab])
    have hcard : 3 ≤ k := by
      simpa using Fintype.card_le_of_injective idx hidx_inj
    omega
  exact ⟨hμ₂_ext, hμ₂_not_pt, hμ₃_mem, hμ₃_not_ai⟩

end KarrAndWitness

end Papers.arxiv_2606_21391

end
