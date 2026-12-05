module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Bernoulli cylinder frame
   operators: filtration, Haar structure, and self-similarity", arXiv:2604.04257,
   https://arxiv.org/abs/2604.04257. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2604_04257.CantorMeasure

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Cylinder Filtration, Conditional Expectations, and Frame Operators (`arxiv-2604.04257`)

Formalization of Section 2.2 of `arXiv:2604.04257` on the Hilbert space
`CantorL2 p = Lp ℂ 2 (bernoulliCantorMeasure p)`: cylinder indicator vectors, the cylinder
$\sigma$-algebra filtration $\mathcal{G}_n$, orthogonal conditional expectations $E_n$, level-$n$
mass multiplication operators $D_n$, finite-dimensional cylinder subspaces $\mathcal{F}_m$,
synthesis and analysis operators $\Phi_m$ and $\Phi_m^*$, finite cylinder frame operators
$K_m = \Phi_m \Phi_m^*$, and density of cylinder indicators in $L^2(\mu_p)$.

## Main declarations

* `Papers.arxiv_2604_04257.CantorL2`: complex Hilbert space $L^2(\mathbb{R}, \mu_p)$.
* `Papers.arxiv_2604_04257.cantorIndicator`, `Papers.arxiv_2604_04257.rootVector`,
  `Papers.arxiv_2604_04257.rootProj`: cylinder indicators $1_{C_w}$, the root vector
  $\phi = 1_C$, and the rank-one projection $P_\phi$.
* `Papers.arxiv_2604_04257.cantorSigmaAlg`, `Papers.arxiv_2604_04257.cantorCondExp`:
  cylinder filtration $\mathcal{G}_n = \sigma(\{C_w : |w| = n\})$ and conditional expectation
  $E_n : L^2(\mu_p) \to L^2(\mu_p)$ (`\eqref{eq:2-2}`--`\eqref{eq:2-3}`).
* `Papers.arxiv_2604_04257.cantorIndicatorMul`, `Papers.arxiv_2604_04257.cantorMassOp`:
  set-indicator multiplication operators $M_{1_S}$ and level-$n$ mass operators $D_n$
  (`\eqref{eq:2-4}`).
* `Papers.arxiv_2604_04257.cantorFrameSubspace`,
  `Papers.arxiv_2604_04257.cantorSynthesisOp`,
  `Papers.arxiv_2604_04257.cantorAnalysisOp`, `Papers.arxiv_2604_04257.cantorFrameOp`:
  finite cylinder subspaces $\mathcal{F}_m$, synthesis/analysis operators $\Phi_m, \Phi_m^*$, and
  finite cylinder frame operators $K_m = \Phi_m \Phi_m^*$ (`\eqref{eq:2-5}`--`\eqref{eq:2-7}`).
* `Papers.arxiv_2604_04257.dense_span_cantorIndicators`: density of $\mathrm{span}\{1_{C_w}\}$
  in $L^2(\mu_p)$.

## Source correspondence

* Source: `cantor.tex` (`arXiv:2604.04257`), Section 2.2
  (equations `\eqref{eq:2-2}`, `\eqref{eq:2-3}`, `\eqref{eq:2-4}`, `\eqref{eq:2-5}`,
  `\eqref{eq:2-6}`, `\eqref{eq:2-7}`).

## Formalization Notes

None.
-/

public section

open MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2604_04257

section HilbertAndIndicators

/-- The complex Hilbert space `L²(ℝ, μ_p)` attached to the Bernoulli Cantor measure `μ_p`. -/
abbrev CantorL2 (p : ℝ) : Type :=
  MeasureTheory.Lp ℂ 2 (bernoulliCantorMeasure p)

/-- The indicator function `1_{C_w}` viewed in `CantorL2 p`. -/
noncomputable def cantorIndicator (p : ℝ) (w : List Bool) : CantorL2 p :=
  MeasureTheory.indicatorConstLp 2 (measurableSet_cantorCylinder w) (measure_ne_top _ _) (1 : ℂ)

/-- The root cylinder indicator `φ = 1_C` in `CantorL2 p`. -/
noncomputable def rootVector (p : ℝ) : CantorL2 p :=
  cantorIndicator p []

/-- The rank-one orthogonal projection `P_φ f = ⟪φ, f⟫ φ` onto `ℂ · φ` in `CantorL2 p`. -/
noncomputable def rootProj (p : ℝ) : CantorL2 p →L[ℂ] CantorL2 p :=
  InnerProductSpace.rankOne ℂ (rootVector p) (rootVector p)

lemma cantorIndicator_def (p : ℝ) (w : List Bool) :
    cantorIndicator p w =
      MeasureTheory.indicatorConstLp 2 (measurableSet_cantorCylinder w)
        (measure_ne_top _ _) (1 : ℂ) := by rfl

lemma rootVector_def (p : ℝ) : rootVector p = cantorIndicator p [] := by rfl

lemma rootProj_def (p : ℝ) :
    rootProj p = InnerProductSpace.rankOne ℂ (rootVector p) (rootVector p) := by rfl

@[simp]
lemma rootProj_apply (p : ℝ) (f : CantorL2 p) :
    rootProj p f = ⟪rootVector p, f⟫_ℂ • rootVector p := by
  rw [rootProj_def, InnerProductSpace.rankOne_apply]

@[simp]
lemma cantorIndicator_nil (p : ℝ) : cantorIndicator p [] = rootVector p := by rfl

lemma cantorIndicator_coeFn_ae (p : ℝ) (w : List Bool) :
    (cantorIndicator p w : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
      (cantorCylinder w).indicator (fun _ ↦ (1 : ℂ)) := by
  rw [cantorIndicator_def]
  exact MeasureTheory.indicatorConstLp_coeFn

/-- Splitting a cylinder indicator into the sum of its two child indicators in `CantorL2 p`. -/
theorem cantorIndicator_eq_add_children (p : ℝ) (w : List Bool) :
    cantorIndicator p w =
      cantorIndicator p (w ++ [false]) + cantorIndicator p (w ++ [true]) := by
  rw [cantorIndicator_def, cantorIndicator_def, cantorIndicator_def]
  have hdisj := disjoint_cantorCylinder_children w
  have heq := MeasureTheory.indicatorConstLp_disjoint_union (μ := bernoulliCantorMeasure p)
    (p := 2) (measurableSet_cantorCylinder (w ++ [false]))
    (measurableSet_cantorCylinder (w ++ [true]))
    (measure_ne_top _ _) (measure_ne_top _ _) hdisj (1 : ℂ)
  rw [← heq]
  apply MeasureTheory.Lp.ext
  have h1 : ⇑(MeasureTheory.indicatorConstLp 2 (measurableSet_cantorCylinder w)
      (measure_ne_top _ _) (1 : ℂ)) =ᵐ[bernoulliCantorMeasure p]
      (cantorCylinder w).indicator (fun _ ↦ (1 : ℂ)) :=
    MeasureTheory.indicatorConstLp_coeFn
  have h2 : ⇑(MeasureTheory.indicatorConstLp 2
      ((measurableSet_cantorCylinder (w ++ [false])).union
        (measurableSet_cantorCylinder (w ++ [true])))
      (measure_ne_top _ _) (1 : ℂ)) =ᵐ[bernoulliCantorMeasure p]
      (cantorCylinder (w ++ [false]) ∪ cantorCylinder (w ++ [true])).indicator (fun _ ↦ (1 : ℂ)) :=
    MeasureTheory.indicatorConstLp_coeFn
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, ← cantorCylinder_eq_union_children w]

/-- Every cylinder indicator expands as the sum of its `n`-step descendant indicators. -/
theorem cantorIndicator_eq_sum_descendants (p : ℝ) (z : List Bool) (n : ℕ) :
    cantorIndicator p z =
      ∑ t ∈ cantorWordsOfLen n, cantorIndicator p (z ++ t) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [sum_cantorWordsOfLen_succ]
    have hterm : ∀ t ∈ cantorWordsOfLen n,
        cantorIndicator p (z ++ (t ++ [false])) + cantorIndicator p (z ++ (t ++ [true])) =
          cantorIndicator p (z ++ t) := fun t _ ↦ by
      rw [← List.append_assoc, ← List.append_assoc, ← cantorIndicator_eq_add_children]
    rw [Finset.sum_congr rfl hterm, ih]

/-- Expressing a cylinder indicator as a sum over level `|z| + n` descendants of `z`. -/
theorem cantorIndicator_eq_sum_len_descendants (p : ℝ) (z : List Bool) (n : ℕ) :
    cantorIndicator p z =
      ∑ u ∈ (cantorWordsOfLen (z.length + n)).filter (fun u ↦ z <+: u),
        cantorIndicator p u := by
  rw [cantorWordsOfLen_filter_prefix,
    Finset.sum_image (fun _ _ _ _ hab ↦ List.append_cancel_left hab),
    ← cantorIndicator_eq_sum_descendants]

/-- Pairing `cantorIndicator p w` on the left with any `f : CantorL2 p` computes the set integral
on `C_w`. -/
theorem inner_cantorIndicator_left (p : ℝ) (w : List Bool) (f : CantorL2 p) :
    ⟪cantorIndicator p w, f⟫_ℂ = ∫ x in cantorCylinder w, f x ∂(bernoulliCantorMeasure p) := by
  rw [cantorIndicator_def]
  exact MeasureTheory.L2.inner_indicatorConstLp_one (measurableSet_cantorCylinder w)
    (measure_ne_top _ _) f

/-- Pairing `cantorIndicator p w` on the right computes the conjugate set integral on `C_w`. -/
theorem inner_cantorIndicator_right (p : ℝ) (w : List Bool) (f : CantorL2 p) :
    ⟪f, cantorIndicator p w⟫_ℂ =
      starRingEnd ℂ (∫ x in cantorCylinder w, f x ∂(bernoulliCantorMeasure p)) := by
  rw [← inner_conj_symm, inner_cantorIndicator_left]

/-- Pairing `rootVector p` on the left with `f : CantorL2 p` equals the total integral of `f`. -/
theorem inner_rootVector_left (p : ℝ) (f : CantorL2 p) :
    ⟪rootVector p, f⟫_ℂ = ∫ x, f x ∂(bernoulliCantorMeasure p) := by
  rw [rootVector_def, inner_cantorIndicator_left, cantorCylinder_nil]
  refine MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  have hC : ∀ᵐ x ∂(bernoulliCantorMeasure p), x ∈ cantorSet :=
    ae_iff.mpr (bernoulliCantorMeasure_compl_cantorSet p)
  filter_upwards [hC] with x hx hnot
  exact False.elim (hnot hx)

/-- `⟪1_{C_u}, 1_{C_v}⟫ = μ_p(C_u ∩ C_v)` for all finite words `u, v`. -/
theorem inner_cantorIndicator_cantorIndicator (p : ℝ) (u v : List Bool) :
    ⟪cantorIndicator p u, cantorIndicator p v⟫_ℂ =
      (((bernoulliCantorMeasure p).real (cantorCylinder u ∩ cantorCylinder v) : ℝ) : ℂ) := by
  rw [cantorIndicator_def, cantorIndicator_def,
    MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one
      (measurableSet_cantorCylinder u) (measurableSet_cantorCylinder v)]
  simp [measureReal_def]

/-- When `u` is a prefix of `v` and `0 ≤ p ≤ 1`, `⟪1_{C_u}, 1_{C_v}⟫ = μ_p(C_v)`. -/
theorem inner_cantorIndicator_of_prefix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : List Bool} (h : u <+: v) :
    ⟪cantorIndicator p u, cantorIndicator p v⟫_ℂ = (cantorWordWeight p v : ℂ) := by
  rw [inner_cantorIndicator_cantorIndicator, cantorCylinder_inter_of_prefix h,
    bernoulliCantorMeasure_real_cylinder hp0 hp1]

/-- When `v` is a prefix of `u` and `0 ≤ p ≤ 1`, `⟪1_{C_u}, 1_{C_v}⟫ = μ_p(C_u)`. -/
theorem inner_cantorIndicator_of_prefix_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : List Bool} (h : v <+: u) :
    ⟪cantorIndicator p u, cantorIndicator p v⟫_ℂ = (cantorWordWeight p u : ℂ) := by
  rw [inner_cantorIndicator_cantorIndicator, cantorCylinder_inter_of_prefix_symm h,
    bernoulliCantorMeasure_real_cylinder hp0 hp1]

/-- Incomparable words yield orthogonal cylinder indicators in `CantorL2 p`. -/
theorem inner_cantorIndicator_of_incomparable {u v : List Bool} (p : ℝ)
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    ⟪cantorIndicator p u, cantorIndicator p v⟫_ℂ = 0 := by
  rw [inner_cantorIndicator_cantorIndicator, cantorCylinder_inter_of_incomparable h1 h2]
  simp

/-- Squared norm of a cylinder indicator equals its Bernoulli Cantor measure. -/
theorem norm_cantorIndicator_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    ‖cantorIndicator p w‖ ^ 2 = cantorWordWeight p w := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_cantorIndicator_of_prefix hp0 hp1 (List.prefix_refl w)]
  simp

/-- Norm of `cantorIndicator p w` equals `√(cantorWordWeight p w)`. -/
theorem norm_cantorIndicator {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    ‖cantorIndicator p w‖ = Real.sqrt (cantorWordWeight p w) := by
  rw [← norm_cantorIndicator_sq hp0 hp1 w, Real.sqrt_sq (norm_nonneg _)]

/-- The root vector `φ = 1_C` is a unit vector in `CantorL2 p`. -/
@[simp]
theorem norm_rootVector (p : ℝ) : ‖rootVector p‖ = 1 := by
  have hsq : ‖rootVector p‖ ^ 2 = (1 : ℝ) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), rootVector_def, inner_cantorIndicator_cantorIndicator,
      cantorCylinder_nil, Set.inter_self, measureReal_def, bernoulliCantorMeasure_cantorSet]
    simp
  nlinarith [norm_nonneg (rootVector p)]

/-- Level-`n` cylinder indicators are pairwise orthogonal in `CantorL2 p`. -/
theorem pairwise_orthogonal_cantorIndicator_len (p : ℝ) (n : ℕ) :
    (cantorWordsOfLen n : Set (List Bool)).Pairwise
      fun u v ↦ ⟪cantorIndicator p u, cantorIndicator p v⟫_ℂ = 0 := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, mem_cantorWordsOfLen] at hu hv
  exact inner_cantorIndicator_of_incomparable p
    (fun h ↦ huv (h.eq_of_length (hu.trans hv.symm)))
    (fun h ↦ huv (h.eq_of_length (hv.trans hu.symm)).symm)

/-- For `0 < p < 1`, every cylinder indicator `1_{C_w}` is nonzero in `CantorL2 p`. -/
theorem cantorIndicator_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : List Bool) :
    cantorIndicator p w ≠ 0 := by
  intro h0
  have hsq := norm_cantorIndicator_sq hp0.le hp1.le w
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  exact (cantorWordWeight_pos hp0 hp1 w).ne hsq

/-- For `0 < p < 1`, the level-`n` cylinder indicators are linearly independent. -/
theorem linearIndependent_cantorIndicator_len {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    LinearIndependent ℂ (fun w : cantorWordsOfLen n ↦ cantorIndicator p w.1) := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun w ↦ cantorIndicator_ne_zero hp0 hp1 w.1) fun u v huv ↦ ?_
  exact pairwise_orthogonal_cantorIndicator_len p n u.2 v.2 (fun h ↦ huv (Subtype.ext h))

/-- `rootProj p` is a star projection on `CantorL2 p`. -/
theorem isStarProjection_rootProj (p : ℝ) : IsStarProjection (rootProj p) := by
  rw [rootProj_def]
  exact InnerProductSpace.isStarProjection_rankOne_self (norm_rootVector p)

end HilbertAndIndicators

section FiltrationAndConditionalExpectation

private lemma coeFn_finset_sum {ι : Type*} (p : ℝ) (s : Finset ι) (f : ι → CantorL2 p) :
    (⇑(∑ i ∈ s, f i) : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MeasureTheory.Lp.coeFn_zero ℂ 2 (bernoulliCantorMeasure p)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [MeasureTheory.Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert hi]

/-- The level-`n` cylinder `σ`-algebra `𝒢_n = σ({C_w : |w| = n})` on `ℝ`. -/
@[instance_reducible]
noncomputable def cantorSigmaAlg (n : ℕ) : MeasurableSpace ℝ :=
  MeasurableSpace.generateFrom (cantorCylinder '' (cantorWordsOfLen n : Set (List Bool)))

lemma cantorSigmaAlg_def (n : ℕ) :
    cantorSigmaAlg n =
      MeasurableSpace.generateFrom (cantorCylinder '' (cantorWordsOfLen n : Set (List Bool))) := by
  rfl

/-- Every level-`n` cylinder `σ`-algebra is coarser than the Borel `σ`-algebra on `ℝ`. -/
theorem cantorSigmaAlg_le_borel (n : ℕ) :
    cantorSigmaAlg n ≤ (inferInstance : MeasurableSpace ℝ) := by
  rw [cantorSigmaAlg_def]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨w, _, rfl⟩
  exact measurableSet_cantorCylinder w

/-- Every level-`n` cylinder set `C_w` (`|w| = n`) is `𝒢_n`-measurable. -/
lemma measurableSet_cantorCylinder_cantorSigmaAlg_self {n : ℕ} {w : List Bool}
    (hw : w.length = n) : MeasurableSet[cantorSigmaAlg n] (cantorCylinder w) := by
  rw [cantorSigmaAlg_def]
  exact MeasurableSpace.measurableSet_generateFrom ⟨w, by simp [hw], rfl⟩

/-- Any cylinder set `C_w` splits as the union of its level-`(|w| + k)` descendants. -/
theorem cantorCylinder_eq_biUnion_descendants (w : List Bool) (k : ℕ) :
    cantorCylinder w = ⋃ t ∈ cantorWordsOfLen k, cantorCylinder (w ++ t) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [cantorWordsOfLen_succ]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      exists_prop]
    constructor
    · intro hxw
      rw [ih w, Set.mem_iUnion₂] at hxw
      rcases hxw with ⟨t, ht, hxt⟩
      rw [cantorCylinder_eq_union_children] at hxt
      rcases hxt with h0 | h1
      · refine ⟨t ++ [false], ⟨t, ht, Or.inl rfl⟩, ?_⟩
        rwa [← List.append_assoc]
      · refine ⟨t ++ [true], ⟨t, ht, Or.inr rfl⟩, ?_⟩
        rwa [← List.append_assoc]
    · rintro ⟨_, ⟨t, _, rfl | rfl⟩, hxt⟩
      · exact (cantorCylinder_subset_of_prefix ⟨t ++ [false], rfl⟩) hxt
      · exact (cantorCylinder_subset_of_prefix ⟨t ++ [true], rfl⟩) hxt

/-- Every cylinder set `C_w` with `|w| ≤ n` is `𝒢_n`-measurable. -/
theorem measurableSet_cantorCylinder_cantorSigmaAlg {w : List Bool} {n : ℕ} (h : w.length ≤ n) :
    MeasurableSet[cantorSigmaAlg n] (cantorCylinder w) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [cantorCylinder_eq_biUnion_descendants w k]
  refine Finset.measurableSet_biUnion (cantorWordsOfLen k) fun t ht ↦ ?_
  apply measurableSet_cantorCylinder_cantorSigmaAlg_self
  rw [List.length_append, mem_cantorWordsOfLen.mp ht, ← hk]

/-- The cylinder `σ`-algebras form a monotone filtration: `𝒢_m ≤ 𝒢_n` for `m ≤ n`. -/
theorem cantorSigmaAlg_mono : Monotone cantorSigmaAlg := by
  intro m n hmn
  rw [cantorSigmaAlg_def]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨w, hw, rfl⟩
  exact measurableSet_cantorCylinder_cantorSigmaAlg
    ((mem_cantorWordsOfLen.mp (Finset.mem_coe.mp hw)).le.trans hmn)

/-- Every `𝒢_n`-measurable function `ℝ → ℂ` is constant on each level-`n` cylinder `C_w`. -/
theorem eqOn_cantorCylinder_of_measurable_cantorSigmaAlg {n : ℕ} {g : ℝ → ℂ}
    (hg : Measurable[cantorSigmaAlg n] g) {w : List Bool} (hw : w.length = n)
    {x y : ℝ} (hx : x ∈ cantorCylinder w) (hy : y ∈ cantorCylinder w) : g x = g y := by
  let 𝒜 : MeasurableSpace ℝ :=
    { MeasurableSet' := fun S ↦
        ∀ u : List Bool, u.length = n → cantorCylinder u ⊆ S ∨ Disjoint (cantorCylinder u) S
      measurableSet_empty := fun _ _ ↦ Or.inr disjoint_bot_right
      measurableSet_compl := fun S hS u hu ↦ by
        rcases hS u hu with hsub | hdisj
        · exact Or.inr (Set.disjoint_compl_right_iff_subset.mpr hsub)
        · exact Or.inl hdisj.subset_compl_right
      measurableSet_iUnion := fun f hf u hu ↦ by
        by_cases hex : ∃ i, cantorCylinder u ⊆ f i
        · obtain ⟨i, hi⟩ := hex
          exact Or.inl (hi.trans (Set.subset_iUnion f i))
        · refine Or.inr (Set.disjoint_iUnion_right.mpr fun i ↦ ?_)
          rcases hf i u hu with hsub | hdisj
          · exact False.elim (hex ⟨i, hsub⟩)
          · exact hdisj }
  have hle : cantorSigmaAlg n ≤ 𝒜 := by
    rw [cantorSigmaAlg_def]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨u, hu, rfl⟩ v hv
    have hu' : u.length = n := mem_cantorWordsOfLen.mp (Finset.mem_coe.mp hu)
    by_cases huv : u = v
    · subst huv; exact Or.inl Set.Subset.rfl
    · exact Or.inr ((pairwiseDisjoint_cantorCylinder_len n)
        (Finset.mem_coe.mpr (mem_cantorWordsOfLen.mpr hv))
        (Finset.mem_coe.mpr (mem_cantorWordsOfLen.mpr hu')) (Ne.symm huv))
  have hS : MeasurableSet[cantorSigmaAlg n] (g ⁻¹' {g x}) :=
    hg (measurableSet_singleton (g x))
  rcases hle _ hS w hw with hsub | hdisj
  · exact (hsub hy).symm
  · exact False.elim (hdisj.le_bot ⟨hx, rfl⟩)

/-- Every element of `lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p)` lies in
`span {1_{C_w} : |w| = n}` and conversely. -/
theorem mem_lpMeas_cantorSigmaAlg_iff (p : ℝ) (n : ℕ) (f : CantorL2 p) :
    f ∈ MeasureTheory.lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p) ↔
      f ∈ Submodule.span ℂ
        ((cantorWordsOfLen n : Set (List Bool)).image (cantorIndicator p)) := by
  constructor
  · intro hf
    rw [MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable] at hf
    let g : ℝ → ℂ := hf.mk f
    have hg_meas : Measurable[cantorSigmaAlg n] g := hf.stronglyMeasurable_mk.measurable
    have hfg : (f : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p] g := hf.ae_eq_mk
    let xw (w : List Bool) : ℝ := cantorWordMap w 0
    have hxw_mem (w : List Bool) : xw w ∈ cantorCylinder w := by
      rw [mem_cantorCylinder_iff]; exact ⟨0, zero_mem_cantorSet, rfl⟩
    let c (w : List Bool) : ℂ := g (xw w)
    have hsum_eq : f = ∑ w ∈ cantorWordsOfLen n, c w • cantorIndicator p w := by
      apply MeasureTheory.Lp.ext
      have hsum_fn : ∀ w : List Bool,
          (⇑(c w • cantorIndicator p w) : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
            fun x ↦ c w * (cantorCylinder w).indicator (fun _ ↦ (1 : ℂ)) x := fun w ↦ by
        filter_upwards [MeasureTheory.Lp.coeFn_smul (c w) (cantorIndicator p w),
          cantorIndicator_coeFn_ae p w] with x hsmul hind
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hind]
      have hfin := coeFn_finset_sum p (cantorWordsOfLen n)
        (fun w ↦ c w • cantorIndicator p w)
      have hC : ∀ᵐ x ∂bernoulliCantorMeasure p, x ∈ cantorSet :=
        ae_iff.mpr (bernoulliCantorMeasure_compl_cantorSet p)
      filter_upwards [hfg, hfin, ae_all_iff.mpr hsum_fn, hC] with x hxg hxfin hall hxC
      rw [hxg, hxfin]
      simp_rw [hall]
      rw [← biUnion_cantorCylinder_len n, Set.mem_iUnion] at hxC
      rcases hxC with ⟨w₀, hw₀⟩
      rw [Set.mem_iUnion] at hw₀
      rcases hw₀ with ⟨hw₀_mem, hxw₀⟩
      symm
      rw [Finset.sum_eq_single w₀]
      · rw [Set.indicator_of_mem hxw₀, mul_one]
        exact eqOn_cantorCylinder_of_measurable_cantorSigmaAlg hg_meas
          (mem_cantorWordsOfLen.mp hw₀_mem) (hxw_mem w₀) hxw₀
      · intro w hw hne
        have hdisj := pairwiseDisjoint_cantorCylinder_len n hw hw₀_mem hne
        rw [Set.indicator_of_notMem (fun hx ↦ hdisj.le_bot ⟨hx, hxw₀⟩), mul_zero]
      · intro hnot; exact False.elim (hnot hw₀_mem)
    rw [hsum_eq]
    exact Submodule.sum_mem _ fun w hw ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  · intro hf
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun a _ _ hx ↦ Submodule.smul_mem _ a hx) hf
    rintro _ ⟨w, hw, rfl⟩
    rw [cantorIndicator_def]
    exact MeasureTheory.mem_lpMeas_indicatorConstLp (cantorSigmaAlg_le_borel n)
      (measurableSet_cantorCylinder_cantorSigmaAlg (mem_cantorWordsOfLen.mp hw).le)
      (measure_ne_top _ _)

/-- Level-`n` conditional expectation `E_n : L²(μ_p) → L²(μ_p)` onto `𝒢_n`. -/
noncomputable def cantorCondExp (p : ℝ) (n : ℕ) : CantorL2 p →L[ℂ] CantorL2 p :=
  (MeasureTheory.lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p)).subtypeL.comp
    (MeasureTheory.condExpL2 ℂ ℂ (cantorSigmaAlg_le_borel n))

lemma cantorCondExp_def (p : ℝ) (n : ℕ) :
    cantorCondExp p n =
      (MeasureTheory.lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p)).subtypeL.comp
        (MeasureTheory.condExpL2 ℂ ℂ (cantorSigmaAlg_le_borel n)) := by rfl

lemma cantorCondExp_apply (p : ℝ) (n : ℕ) (f : CantorL2 p) :
    cantorCondExp p n f =
      (MeasureTheory.condExpL2 ℂ ℂ (cantorSigmaAlg_le_borel n) f : CantorL2 p) := by rfl

lemma cantorCondExp_mem_lpMeas (p : ℝ) (n : ℕ) (f : CantorL2 p) :
    cantorCondExp p n f ∈
      MeasureTheory.lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p) := by
  rw [cantorCondExp_apply]
  exact Submodule.coe_mem _

lemma cantorCondExp_of_mem_lpMeas {p : ℝ} {n : ℕ} {f : CantorL2 p}
    (hf : f ∈ MeasureTheory.lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p)) :
    cantorCondExp p n f = f := by
  have hadj : ∀ g : CantorL2 p,
      ⟪g, cantorCondExp p n f - f⟫_ℂ = 0 := by
    intro g
    rw [inner_sub_right, cantorCondExp_apply,
      ← MeasureTheory.inner_condExpL2_left_eq_right (cantorSigmaAlg_le_borel n),
      MeasureTheory.inner_condExpL2_eq_inner_fun (cantorSigmaAlg_le_borel n) g f
        (MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable.mp hf), sub_self]
  have h0 := hadj (cantorCondExp p n f - f)
  rw [inner_self_eq_zero] at h0
  exact sub_eq_zero.mp h0

/-- `E_n` has operator norm at most `1`. -/
theorem norm_cantorCondExp_le_one (p : ℝ) (n : ℕ) : ‖cantorCondExp p n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, cantorCondExp_apply]
  exact MeasureTheory.norm_condExpL2_coe_le (cantorSigmaAlg_le_borel n) f

/-- `E_n` is self-adjoint on `CantorL2 p`. -/
theorem isSelfAdjoint_cantorCondExp (p : ℝ) (n : ℕ) : IsSelfAdjoint (cantorCondExp p n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [cantorCondExp_apply, cantorCondExp_apply]
  exact MeasureTheory.inner_condExpL2_left_eq_right (cantorSigmaAlg_le_borel n)

/-- `E_n` is idempotent on `CantorL2 p`. -/
theorem isIdempotentElem_cantorCondExp (p : ℝ) (n : ℕ) :
    IsIdempotentElem (cantorCondExp p n) := by
  rw [IsIdempotentElem, ContinuousLinearMap.mul_def]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  exact cantorCondExp_of_mem_lpMeas (cantorCondExp_mem_lpMeas p n f)

/-- `E_n` is an orthogonal star projection on `CantorL2 p`. -/
theorem isStarProjection_cantorCondExp (p : ℝ) (n : ℕ) :
    IsStarProjection (cantorCondExp p n) :=
  ⟨isIdempotentElem_cantorCondExp p n, isSelfAdjoint_cantorCondExp p n⟩

/-- `E_n` is a positive operator on `CantorL2 p`. -/
theorem isPositive_cantorCondExp (p : ℝ) (n : ℕ) : (cantorCondExp p n).IsPositive :=
  ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_cantorCondExp p n)

/-- Range of `E_n` equals `lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p)`. -/
theorem range_cantorCondExp_eq_lpMeas (p : ℝ) (n : ℕ) :
    (cantorCondExp p n).range =
      MeasureTheory.lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p) := by
  ext f
  rw [LinearMap.mem_range]
  exact ⟨by rintro ⟨g, rfl⟩; exact cantorCondExp_mem_lpMeas p n g,
    fun hf ↦ ⟨f, cantorCondExp_of_mem_lpMeas hf⟩⟩

/-- Tower property `E_m E_n = E_m` for `m ≤ n`. -/
theorem cantorCondExp_comp_of_le (p : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    cantorCondExp p m ∘L cantorCondExp p n = cantorCondExp p m := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  refine ext_inner_right ℂ fun g ↦ ?_
  have hg : cantorCondExp p m g ∈
      MeasureTheory.lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p) := by
    rw [MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable]
    exact (MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable.mp
      (cantorCondExp_mem_lpMeas p m g)).mono (cantorSigmaAlg_mono hmn)
  calc ⟪cantorCondExp p m (cantorCondExp p n f), g⟫_ℂ
      = ⟪cantorCondExp p n f, cantorCondExp p m g⟫_ℂ := by
          rw [← ContinuousLinearMap.coe_coe (cantorCondExp p m),
            (isSelfAdjoint_cantorCondExp p m).isSymmetric]
    _ = ⟪f, cantorCondExp p m g⟫_ℂ := by
          rw [cantorCondExp_apply,
            MeasureTheory.inner_condExpL2_eq_inner_fun (cantorSigmaAlg_le_borel n) f _
              (MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable.mp hg)]
    _ = ⟪cantorCondExp p m f, g⟫_ℂ := by
          rw [← ContinuousLinearMap.coe_coe (cantorCondExp p m),
            (isSelfAdjoint_cantorCondExp p m).isSymmetric]

/-- Tower property `E_n E_m = E_m` for `m ≤ n`. -/
theorem cantorCondExp_comp_of_ge (p : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    cantorCondExp p n ∘L cantorCondExp p m = cantorCondExp p m := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  apply cantorCondExp_of_mem_lpMeas
  rw [MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable]
  exact (MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable.mp
    (cantorCondExp_mem_lpMeas p m f)).mono (cantorSigmaAlg_mono hmn)

/-- `E_n` fixes every cylinder indicator `1_{C_w}` of level `|w| ≤ n`. -/
theorem cantorCondExp_cantorIndicator_of_len_le (p : ℝ) {w : List Bool} {n : ℕ}
    (h : w.length ≤ n) : cantorCondExp p n (cantorIndicator p w) = cantorIndicator p w := by
  apply cantorCondExp_of_mem_lpMeas
  rw [cantorIndicator_def]
  exact MeasureTheory.mem_lpMeas_indicatorConstLp (cantorSigmaAlg_le_borel n)
    (measurableSet_cantorCylinder_cantorSigmaAlg h) (measure_ne_top _ _)

/-- `E_n φ = φ` for every `n`. -/
@[simp]
theorem cantorCondExp_rootVector (p : ℝ) (n : ℕ) :
    cantorCondExp p n (rootVector p) = rootVector p :=
  cantorCondExp_cantorIndicator_of_len_le p (Nat.zero_le n)

/-- `‖E_n‖ = 1` for every `p` and `n`. -/
@[simp]
theorem norm_cantorCondExp (p : ℝ) (n : ℕ) : ‖cantorCondExp p n‖ = 1 := by
  refine le_antisymm (norm_cantorCondExp_le_one p n) ?_
  have h := (cantorCondExp p n).le_opNorm (rootVector p)
  simpa using h

/-- Explicit expansion of `E_n f` on level-`n` cylinders (`0 < p < 1`). -/
theorem cantorCondExp_eq_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) (f : CantorL2 p) :
    cantorCondExp p n f =
      ∑ w ∈ cantorWordsOfLen n,
        ((cantorWordWeight p w : ℂ)⁻¹ * ⟪cantorIndicator p w, f⟫_ℂ) • cantorIndicator p w := by
  let P : CantorL2 p :=
    ∑ w ∈ cantorWordsOfLen n,
      ((cantorWordWeight p w : ℂ)⁻¹ * ⟪cantorIndicator p w, f⟫_ℂ) • cantorIndicator p w
  have hP_mem : P ∈ MeasureTheory.lpMeas ℂ ℂ (cantorSigmaAlg n) 2 (bernoulliCantorMeasure p) := by
    rw [mem_lpMeas_cantorSigmaAlg_iff]
    exact Submodule.sum_mem _ fun w hw ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  have hperp : ∀ w ∈ cantorWordsOfLen n, ⟪cantorIndicator p w, cantorCondExp p n f - P⟫_ℂ = 0 := by
    intro w hw
    rw [inner_sub_right]
    have h1 : ⟪cantorIndicator p w, cantorCondExp p n f⟫_ℂ = ⟪cantorIndicator p w, f⟫_ℂ := by
      rw [← ContinuousLinearMap.coe_coe (cantorCondExp p n),
        ← (isSelfAdjoint_cantorCondExp p n).isSymmetric, ContinuousLinearMap.coe_coe,
        cantorCondExp_cantorIndicator_of_len_le p (mem_cantorWordsOfLen.mp hw).le]
    have h2 : ⟪cantorIndicator p w, P⟫_ℂ = ⟪cantorIndicator p w, f⟫_ℂ := by
      simp only [P, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single w]
      · rw [inner_cantorIndicator_of_prefix hp0.le hp1.le (List.prefix_refl w)]
        have hne : (cantorWordWeight p w : ℂ) ≠ 0 := by
          exact_mod_cast (cantorWordWeight_pos hp0 hp1 w).ne'
        field_simp
      · intro v hv hne
        rw [pairwise_orthogonal_cantorIndicator_len p n hw hv hne.symm, mul_zero]
      · intro hnot; exact False.elim (hnot hw)
    rw [h1, h2, sub_self]
  have hdiff_mem : cantorCondExp p n f - P ∈
      Submodule.span ℂ ((cantorWordsOfLen n : Set (List Bool)).image (cantorIndicator p)) :=
    (mem_lpMeas_cantorSigmaAlg_iff p n _).mp
      (Submodule.sub_mem _ (cantorCondExp_mem_lpMeas p n f) hP_mem)
  have hzero : ∀ x ∈ Submodule.span ℂ
      ((cantorWordsOfLen n : Set (List Bool)).image (cantorIndicator p)),
      ⟪x, cantorCondExp p n f - P⟫_ℂ = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun a u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hx
    rintro _ ⟨w, hw, rfl⟩
    exact hperp w hw
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero _ hdiff_mem))

/-- `μ_p`-a.e. constant value `(E_n f)|_{C_w} = μ_p(C_w)⁻¹ ∫_{C_w} f dμ_p` (`|w| = n`,
`0 < p < 1`). -/
theorem cantorCondExp_ae_eq_on_cylinder {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w : List Bool} {n : ℕ} (hw : w.length = n) (f : CantorL2 p) :
    ∀ᵐ x ∂(bernoulliCantorMeasure p), x ∈ cantorCylinder w →
      (cantorCondExp p n f : ℝ → ℂ) x =
        (cantorWordWeight p w : ℂ)⁻¹ *
          ∫ y in cantorCylinder w, f y ∂(bernoulliCantorMeasure p) := by
  have hsum := cantorCondExp_eq_sum hp0 hp1 n f
  have hfin := coeFn_finset_sum p (cantorWordsOfLen n)
    (fun u ↦ ((cantorWordWeight p u : ℂ)⁻¹ * ⟪cantorIndicator p u, f⟫_ℂ) • cantorIndicator p u)
  have hterm : ∀ u : List Bool,
      (⇑(((cantorWordWeight p u : ℂ)⁻¹ * ⟪cantorIndicator p u, f⟫_ℂ) •
        cantorIndicator p u) : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
        fun x ↦ ((cantorWordWeight p u : ℂ)⁻¹ * ⟪cantorIndicator p u, f⟫_ℂ) *
          (cantorCylinder u).indicator (fun _ ↦ (1 : ℂ)) x := fun u ↦ by
    filter_upwards [MeasureTheory.Lp.coeFn_smul
        ((cantorWordWeight p u : ℂ)⁻¹ * ⟪cantorIndicator p u, f⟫_ℂ) (cantorIndicator p u),
      cantorIndicator_coeFn_ae p u] with x hsmul hind
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hind]
  filter_upwards [hfin, ae_all_iff.mpr hterm] with x hxfin hall hxw
  rw [hsum, hxfin]
  simp_rw [hall]
  have hwmem : w ∈ cantorWordsOfLen n := mem_cantorWordsOfLen.mpr hw
  rw [Finset.sum_eq_single w]
  · rw [Set.indicator_of_mem hxw, mul_one, inner_cantorIndicator_left]
  · intro u hu hne
    have hdisj := pairwiseDisjoint_cantorCylinder_len n hu hwmem hne
    rw [Set.indicator_of_notMem (fun hx ↦ hdisj.le_bot ⟨hx, hxw⟩), mul_zero]
  · intro hnot; exact False.elim (hnot hwmem)

end FiltrationAndConditionalExpectation

section MultiplicationAndMassOperators

private lemma mulBoundedMeasurable_memLp (p : ℝ) (g : ℝ → ℂ) (hg : Measurable g)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) (f : CantorL2 p) :
    MemLp (fun x ↦ g x * f x) 2 (bernoulliCantorMeasure p) :=
  ((MeasureTheory.Lp.memLp f).const_mul (C : ℂ)).mono
    (hg.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x ↦ by
      change ‖g x * f x‖ ≤ ‖(C : ℂ) * f x‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

private noncomputable def mulBoundedMeasurableToFun (p : ℝ) (g : ℝ → ℂ) (hg : Measurable g)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) (f : CantorL2 p) : CantorL2 p :=
  (mulBoundedMeasurable_memLp p g hg C hC0 hC f).toLp (fun x ↦ g x * f x)

private lemma mulBoundedMeasurableToFun_norm_le (p : ℝ) (g : ℝ → ℂ) (hg : Measurable g)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) (f : CantorL2 p) :
    ‖mulBoundedMeasurableToFun p g hg C hC0 hC f‖ ≤ C * ‖f‖ := by
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
  have he : eLpNorm (mulBoundedMeasurableToFun p g hg C hC0 hC f : ℝ → ℂ) 2
      (bernoulliCantorMeasure p) ≤
      ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) 2 (bernoulliCantorMeasure p) := by
    rw [mulBoundedMeasurableToFun, eLpNorm_congr_ae (MeasureTheory.MemLp.coeFn_toLp _)]
    calc eLpNorm (fun x ↦ g x * f x) 2 (bernoulliCantorMeasure p)
        ≤ eLpNorm (fun x ↦ (C : ℂ) * f x) 2 (bernoulliCantorMeasure p) := by
          refine eLpNorm_mono_ae
            (hg.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable f))
            (Filter.Eventually.of_forall fun x ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0]
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
      _ = ‖(C : ℂ)‖ₑ * eLpNorm (f : ℝ → ℂ) 2 (bernoulliCantorMeasure p) := by
          have hsm : (fun x ↦ (C : ℂ) * f x) = (C : ℂ) • (f : ℝ → ℂ) := rfl
          rw [hsm, eLpNorm_const_smul]
      _ = ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) 2 (bernoulliCantorMeasure p) := by
          congr 1; rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC0]
  have hfin : eLpNorm (f : ℝ → ℂ) 2 (bernoulliCantorMeasure p) ≠ ⊤ :=
    (MeasureTheory.Lp.eLpNorm_lt_top f).ne
  calc (eLpNorm (mulBoundedMeasurableToFun p g hg C hC0 hC f : ℝ → ℂ) 2
          (bernoulliCantorMeasure p)).toReal
      ≤ (ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) 2 (bernoulliCantorMeasure p)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) he
    _ = C * (eLpNorm (f : ℝ → ℂ) 2 (bernoulliCantorMeasure p)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

private noncomputable def mulBoundedMeasurable (p : ℝ) (g : ℝ → ℂ) (hg : Measurable g)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) : CantorL2 p →L[ℂ] CantorL2 p :=
  let toFun := mulBoundedMeasurableToFun p g hg C hC0 hC
  have hadd : ∀ f₁ f₂ : CantorL2 p, toFun (f₁ + f₂) = toFun f₁ + toFun f₂ := fun f₁ f₂ ↦ by
    apply MeasureTheory.Lp.ext
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp (mulBoundedMeasurable_memLp p g hg C hC0 hC
        (f₁ + f₂)),
      MeasureTheory.MemLp.coeFn_toLp (mulBoundedMeasurable_memLp p g hg C hC0 hC f₁),
      MeasureTheory.MemLp.coeFn_toLp (mulBoundedMeasurable_memLp p g hg C hC0 hC f₂),
      MeasureTheory.Lp.coeFn_add (toFun f₁) (toFun f₂),
      MeasureTheory.Lp.coeFn_add f₁ f₂] with x h0 h1 h2 hsum hadd'
    dsimp only [toFun, mulBoundedMeasurableToFun] at hsum ⊢
    rw [h0, hsum, Pi.add_apply, h1, h2, hadd', Pi.add_apply, mul_add]
  have hsmul : ∀ (c : ℂ) (f : CantorL2 p), toFun (c • f) = c • toFun f := fun c f ↦ by
    apply MeasureTheory.Lp.ext
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp (mulBoundedMeasurable_memLp p g hg C hC0 hC
        (c • f)),
      MeasureTheory.MemLp.coeFn_toLp (mulBoundedMeasurable_memLp p g hg C hC0 hC f),
      MeasureTheory.Lp.coeFn_smul c (toFun f), MeasureTheory.Lp.coeFn_smul c f]
      with x h0 h1 hsm1 hsm2
    dsimp only [toFun, mulBoundedMeasurableToFun] at hsm1 ⊢
    rw [h0, hsm1, Pi.smul_apply, smul_eq_mul, h1, hsm2, Pi.smul_apply, smul_eq_mul,
      mul_left_comm]
  LinearMap.mkContinuous { toFun := toFun, map_add' := hadd, map_smul' := hsmul } C
    (mulBoundedMeasurableToFun_norm_le p g hg C hC0 hC)

private lemma mulBoundedMeasurable_coeFn_ae (p : ℝ) (g : ℝ → ℂ) (hg : Measurable g)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) (f : CantorL2 p) :
    (mulBoundedMeasurable p g hg C hC0 hC f : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
      fun x ↦ g x * f x :=
  MeasureTheory.MemLp.coeFn_toLp (mulBoundedMeasurable_memLp p g hg C hC0 hC f)

private lemma opNorm_mulBoundedMeasurable_le (p : ℝ) (g : ℝ → ℂ) (hg : Measurable g)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) :
    ‖mulBoundedMeasurable p g hg C hC0 hC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun f ↦
    mulBoundedMeasurableToFun_norm_le p g hg C hC0 hC f

private lemma isSelfAdjoint_mulBoundedMeasurable {p : ℝ} (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, |g x| ≤ C) :
    IsSelfAdjoint (mulBoundedMeasurable p (fun x ↦ (g x : ℂ))
      (Complex.continuous_ofReal.measurable.comp hg)
      C hC0 (fun x ↦ by simpa using hC x)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f₁ f₂
  let M := mulBoundedMeasurable p (fun x ↦ (g x : ℂ))
    (Complex.continuous_ofReal.measurable.comp hg) C hC0 (fun x ↦ by simpa using hC x)
  change ⟪M f₁, f₂⟫_ℂ = ⟪f₁, M f₂⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [mulBoundedMeasurable_coeFn_ae p _ _ C hC0 _ f₁,
    mulBoundedMeasurable_coeFn_ae p _ _ C hC0 _ f₂] with x hx1 hx2
  rw [hx1, hx2]
  simp only [RCLike.inner_apply, Complex.conj_ofReal, map_mul]
  ring

private lemma isPositive_smul_ofReal_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →L[ℂ] E} (hT : T.IsPositive) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • T).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex] at hT ⊢
  intro x
  obtain ⟨heq, hle⟩ := hT x
  rw [smul_apply, inner_smul_left, Complex.conj_ofReal, ← heq, ← Complex.ofReal_mul]
  exact ⟨by simp, by simpa using mul_nonneg hc hle⟩

/-- Multiplication operator `M_{1_s}` by the indicator function of a Borel set `s` on
`CantorL2 p`. -/
noncomputable def cantorIndicatorMul (p : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    CantorL2 p →L[ℂ] CantorL2 p :=
  mulBoundedMeasurable p (s.indicator fun _ ↦ (1 : ℂ))
    (measurable_const.indicator hs) 1 zero_le_one
    fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

lemma cantorIndicatorMul_apply_ae (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (f : CantorL2 p) :
    (cantorIndicatorMul p s hs f : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
      fun x ↦ s.indicator (fun _ ↦ (1 : ℂ)) x * f x :=
  mulBoundedMeasurable_coeFn_ae p _ _ 1 zero_le_one _ f

/-- `M_{1_s}` is self-adjoint on `CantorL2 p`. -/
theorem isSelfAdjoint_cantorIndicatorMul (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    IsSelfAdjoint (cantorIndicatorMul p s hs) := by
  have heq : cantorIndicatorMul p s hs =
      mulBoundedMeasurable p (fun x ↦ ((s.indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ))
        (Complex.continuous_ofReal.measurable.comp (measurable_const.indicator hs)) 1 zero_le_one
        (fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]) := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    apply MeasureTheory.Lp.ext
    filter_upwards [cantorIndicatorMul_apply_ae p hs f,
      mulBoundedMeasurable_coeFn_ae p _ _ 1 zero_le_one _ f] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ s <;> simp [hx]
  rw [heq]
  exact isSelfAdjoint_mulBoundedMeasurable _ (measurable_const.indicator hs) 1 zero_le_one
    fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- `M_{1_s}` is an orthogonal star projection on `CantorL2 p`. -/
theorem isStarProjection_cantorIndicatorMul (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    IsStarProjection (cantorIndicatorMul p s hs) := by
  refine ⟨?_, isSelfAdjoint_cantorIndicatorMul p hs⟩
  rw [IsIdempotentElem, ContinuousLinearMap.mul_def]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply MeasureTheory.Lp.ext
  filter_upwards [cantorIndicatorMul_apply_ae p hs (cantorIndicatorMul p s hs f),
    cantorIndicatorMul_apply_ae p hs f] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h2]
  by_cases hx : x ∈ s <;> simp [hx]

/-- `M_{1_s}` is positive on `CantorL2 p`. -/
theorem isPositive_cantorIndicatorMul (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (cantorIndicatorMul p s hs).IsPositive :=
  ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_cantorIndicatorMul p hs)

/-- `M_{1_s} 1_{C_w} = 1_{C_w}` when `C_w ⊆ s`. -/
lemma cantorIndicatorMul_cantorIndicator_of_subset (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    {w : List Bool} (hsub : cantorCylinder w ⊆ s) :
    cantorIndicatorMul p s hs (cantorIndicator p w) = cantorIndicator p w := by
  apply MeasureTheory.Lp.ext
  filter_upwards [cantorIndicatorMul_apply_ae p hs (cantorIndicator p w),
    cantorIndicator_coeFn_ae p w] with x hmul hind
  rw [hmul, hind]
  by_cases hxw : x ∈ cantorCylinder w
  · simp [hxw, hsub hxw]
  · simp [hxw]

/-- `M_{1_s} 1_{C_w} = 0` when `Disjoint s (cantorCylinder w)`. -/
lemma cantorIndicatorMul_cantorIndicator_of_disjoint (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    {w : List Bool} (hdisj : Disjoint s (cantorCylinder w)) :
    cantorIndicatorMul p s hs (cantorIndicator p w) = 0 := by
  apply MeasureTheory.Lp.ext
  filter_upwards [cantorIndicatorMul_apply_ae p hs (cantorIndicator p w),
    cantorIndicator_coeFn_ae p w, MeasureTheory.Lp.coeFn_zero ℂ 2 (bernoulliCantorMeasure p)]
    with x hmul hind hz
  rw [hmul, hind, hz]
  by_cases hxs : x ∈ s
  · have hxw : x ∉ cantorCylinder w := fun hx ↦ hdisj.le_bot ⟨hxs, hx⟩
    simp [hxs, hxw]
  · simp [hxs]

/-- Level-`n` mass multiplier function `x ↦ ∑_{|w| = n} μ_p(C_w) 1_{C_w}(x)`. -/
noncomputable def cantorMassWeightFn (p : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ w ∈ cantorWordsOfLen n, (cantorCylinder w).indicator (fun _ ↦ cantorWordWeight p w) x

private lemma measurable_cantorMassWeightFn (p : ℝ) (n : ℕ) :
    Measurable (cantorMassWeightFn p n) := by
  refine Finset.measurable_sum _ fun w _ ↦ ?_
  exact measurable_const.indicator (measurableSet_cantorCylinder w)

private lemma abs_cantorMassWeightFn_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (x : ℝ) :
    |cantorMassWeightFn p n x| ≤ (max p (1 - p)) ^ n := by
  rw [cantorMassWeightFn]
  by_cases hex : ∃ w ∈ cantorWordsOfLen n, x ∈ cantorCylinder w
  · rcases hex with ⟨w₀, hw₀, hxw₀⟩
    rw [Finset.sum_eq_single w₀]
    · rw [Set.indicator_of_mem hxw₀, abs_of_nonneg (cantorWordWeight_nonneg hp0 hp1 w₀),
        ← mem_cantorWordsOfLen.mp hw₀]
      exact cantorWordWeight_le_max_pow hp0 hp1 w₀
    · intro w hw hne
      have hdisj := pairwiseDisjoint_cantorCylinder_len n hw hw₀ hne
      rw [Set.indicator_of_notMem (fun hx ↦ hdisj.le_bot ⟨hx, hxw₀⟩)]
    · intro hnot; exact False.elim (hnot hw₀)
  · push Not at hex
    have h0 : ∑ w ∈ cantorWordsOfLen n,
        (cantorCylinder w).indicator (fun _ ↦ cantorWordWeight p w) x = 0 :=
      Finset.sum_eq_zero fun w hw ↦ Set.indicator_of_notMem (hex w hw) _
    rw [h0, abs_zero]
    positivity

/-- The level-`n` mass multiplication operator `D_n` (`D_n f = ∑_{|w| = n} μ_p(C_w) 1_{C_w} f`)
on `CantorL2 p`. -/
noncomputable def cantorMassOp (p : ℝ) (n : ℕ) : CantorL2 p →L[ℂ] CantorL2 p :=
  ∑ w ∈ cantorWordsOfLen n,
    (cantorWordWeight p w : ℂ) • cantorIndicatorMul p (cantorCylinder w)
      (measurableSet_cantorCylinder w)

lemma cantorMassOp_def (p : ℝ) (n : ℕ) :
    cantorMassOp p n =
      ∑ w ∈ cantorWordsOfLen n,
        (cantorWordWeight p w : ℂ) • cantorIndicatorMul p (cantorCylinder w)
          (measurableSet_cantorCylinder w) := by rfl

lemma cantorMassOp_apply_ae (p : ℝ) (n : ℕ) (f : CantorL2 p) :
    (cantorMassOp p n f : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
      fun x ↦ (cantorMassWeightFn p n x : ℂ) * f x := by
  have hsum : ∀ w : List Bool,
      (⇑(((cantorWordWeight p w : ℂ) • cantorIndicatorMul p (cantorCylinder w)
        (measurableSet_cantorCylinder w)) f) : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
        fun x ↦ Complex.ofReal ((cantorCylinder w).indicator (fun _ ↦ cantorWordWeight p w) x) *
          f x :=
    fun w ↦ by
      filter_upwards [MeasureTheory.Lp.coeFn_smul (cantorWordWeight p w : ℂ)
        (cantorIndicatorMul p (cantorCylinder w) (measurableSet_cantorCylinder w) f),
        cantorIndicatorMul_apply_ae p (measurableSet_cantorCylinder w) f] with x hsm hmul
      rw [smul_apply, hsm, Pi.smul_apply, smul_eq_mul, hmul]
      by_cases hx : x ∈ cantorCylinder w
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Complex.ofReal_zero, zero_mul,
          mul_zero]
  rw [cantorMassOp_def, sum_apply]
  have hfin := coeFn_finset_sum p (cantorWordsOfLen n)
    (fun w ↦ ((cantorWordWeight p w : ℂ) • cantorIndicatorMul p (cantorCylinder w)
      (measurableSet_cantorCylinder w)) f)
  filter_upwards [hfin, ae_all_iff.mpr hsum] with x hxfin hall
  rw [hxfin]
  simp_rw [hall, cantorMassWeightFn, Complex.ofReal_sum, Finset.sum_mul]

/-- Operator norm bound `‖D_n‖ ≤ max(p, 1 - p)^n` for `0 ≤ p ≤ 1`. -/
theorem opNorm_cantorMassOp_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ‖cantorMassOp p n‖ ≤ (max p (1 - p)) ^ n := by
  have hmax : 0 ≤ (max p (1 - p)) ^ n := by positivity
  let M := mulBoundedMeasurable p (fun x ↦ (cantorMassWeightFn p n x : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_cantorMassWeightFn p n))
    ((max p (1 - p)) ^ n) hmax (fun x ↦ by
      simpa [Complex.norm_real] using abs_cantorMassWeightFn_le hp0 hp1 n x)
  have heq : cantorMassOp p n = M := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    apply MeasureTheory.Lp.ext
    filter_upwards [cantorMassOp_apply_ae p n f,
      mulBoundedMeasurable_coeFn_ae p _ _ _ hmax _ f] with x h1 h2
    exact h1.trans h2.symm
  rw [heq]
  exact opNorm_mulBoundedMeasurable_le p _ _ _ hmax _

/-- `D_n` is self-adjoint on `CantorL2 p`. -/
theorem isSelfAdjoint_cantorMassOp (p : ℝ) (n : ℕ) : IsSelfAdjoint (cantorMassOp p n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [cantorMassOp_apply_ae p n f, cantorMassOp_apply_ae p n g] with x hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, Complex.conj_ofReal, map_mul]
  ring

/-- `D_n` is positive on `CantorL2 p` for `0 ≤ p ≤ 1`. -/
theorem isPositive_cantorMassOp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (cantorMassOp p n).IsPositive := by
  rw [cantorMassOp_def]
  refine ContinuousLinearMap.isPositive_sum _ fun w _ ↦ ?_
  exact isPositive_smul_ofReal_nonneg
    (isPositive_cantorIndicatorMul p (measurableSet_cantorCylinder w))
    (cantorWordWeight_nonneg hp0 hp1 w)

/-- On a level-`n` cylinder indicator `1_{C_w}`, `D_n 1_{C_w} = μ_p(C_w) 1_{C_w}`. -/
theorem cantorMassOp_cantorIndicator_of_len (p : ℝ) {w : List Bool} {n : ℕ}
    (hw : w.length = n) :
    cantorMassOp p n (cantorIndicator p w) = (cantorWordWeight p w : ℂ) • cantorIndicator p w := by
  rw [cantorMassOp_def, sum_apply]
  have hwmem : w ∈ cantorWordsOfLen n := mem_cantorWordsOfLen.mpr hw
  rw [Finset.sum_eq_single w]
  · rw [smul_apply, cantorIndicatorMul_cantorIndicator_of_subset p _ Set.Subset.rfl]
  · intro u hu hne
    rw [smul_apply, cantorIndicatorMul_cantorIndicator_of_disjoint p _
      (pairwiseDisjoint_cantorCylinder_len n hu hwmem hne), smul_zero]
  · intro hnot; exact False.elim (hnot hwmem)

/-- Symmetric (`p = 1/2`) mass operator collapses to scalar multiplication: `D_n = 2^{-n} I`. -/
theorem cantorMassOp_half (n : ℕ) :
    cantorMassOp (1 / 2) n = ((2 : ℂ)⁻¹ ^ n) • (1 : CantorL2 (1 / 2) →L[ℂ] CantorL2 (1 / 2)) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply MeasureTheory.Lp.ext
  filter_upwards [cantorMassOp_apply_ae (1 / 2) n f,
    MeasureTheory.Lp.coeFn_smul ((2 : ℂ)⁻¹ ^ n) f,
    ae_iff.mpr (bernoulliCantorMeasure_compl_cantorSet (1 / 2))] with x hx hsm hxC
  rw [hx, smul_apply, one_apply_eq_self, hsm, Pi.smul_apply, smul_eq_mul]
  have hxC' : x ∈ cantorSet := hxC
  rw [← biUnion_cantorCylinder_len n, Set.mem_iUnion] at hxC'
  rcases hxC' with ⟨w₀, hw₀⟩
  rw [Set.mem_iUnion] at hw₀
  rcases hw₀ with ⟨hw₀_mem, hxw₀⟩
  have hwt : cantorMassWeightFn (1 / 2) n x = (2 : ℝ)⁻¹ ^ n := by
    rw [cantorMassWeightFn, Finset.sum_eq_single w₀]
    · rw [Set.indicator_of_mem hxw₀, cantorWordWeight_half, mem_cantorWordsOfLen.mp hw₀_mem]
    · intro u hu hne
      have hdisj := pairwiseDisjoint_cantorCylinder_len n hu hw₀_mem hne
      rw [Set.indicator_of_notMem (fun hx ↦ hdisj.le_bot ⟨hx, hxw₀⟩)]
    · intro hnot; exact False.elim (hnot hw₀_mem)
  rw [hwt]
  push_cast
  rfl

end MultiplicationAndMassOperators

section FrameOperatorsAndDensity

/-- The finite-dimensional subspace `ℱ_m = span {1_{C_u} : |u| ≤ m}` of `CantorL2 p`. -/
noncomputable def cantorFrameSubspace (p : ℝ) (m : ℕ) : Submodule ℂ (CantorL2 p) :=
  Submodule.span ℂ ((cantorWordsUpTo m : Set (List Bool)).image (cantorIndicator p))

lemma cantorFrameSubspace_def (p : ℝ) (m : ℕ) :
    cantorFrameSubspace p m =
      Submodule.span ℂ ((cantorWordsUpTo m : Set (List Bool)).image (cantorIndicator p)) := by rfl

lemma cantorIndicator_mem_cantorFrameSubspace (p : ℝ) {m : ℕ} {u : List Bool} (hu : u.length ≤ m) :
    cantorIndicator p u ∈ cantorFrameSubspace p m := by
  rw [cantorFrameSubspace_def]
  exact Submodule.subset_span ⟨u, by simpa using hu, rfl⟩

@[simp]
lemma rootVector_mem_cantorFrameSubspace (p : ℝ) (m : ℕ) :
    rootVector p ∈ cantorFrameSubspace p m := by
  rw [rootVector_def]
  exact cantorIndicator_mem_cantorFrameSubspace p (Nat.zero_le m)

lemma cantorFrameSubspace_mono (p : ℝ) : Monotone (cantorFrameSubspace p) := by
  intro m n hmn
  rw [cantorFrameSubspace_def, cantorFrameSubspace_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, Finset.mem_coe.mpr (mem_cantorWordsUpTo.mpr
    ((mem_cantorWordsUpTo.mp (Finset.mem_coe.mp hu)).trans hmn)), rfl⟩

/-- `ℱ_m` equals `span {1_{C_w} : |w| = m}`. -/
theorem cantorFrameSubspace_eq_span_len (p : ℝ) (m : ℕ) :
    cantorFrameSubspace p m =
      Submodule.span ℂ ((cantorWordsOfLen m : Set (List Bool)).image (cantorIndicator p)) := by
  apply le_antisymm
  · rw [cantorFrameSubspace_def, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have hulen : u.length ≤ m := mem_cantorWordsUpTo.mp (Finset.mem_coe.mp hu)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hulen
    rw [cantorIndicator_eq_sum_len_descendants p u k, hk]
    exact Submodule.sum_mem _ fun w hw ↦
      Submodule.subset_span ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mp hw).1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact cantorIndicator_mem_cantorFrameSubspace p
      (mem_cantorWordsOfLen.mp (Finset.mem_coe.mp hw)).le

/-- `ℱ_m` is finite-dimensional over `ℂ`. -/
instance finiteDimensional_cantorFrameSubspace (p : ℝ) (m : ℕ) :
    FiniteDimensional ℂ (cantorFrameSubspace p m) := by
  rw [cantorFrameSubspace_def]
  exact FiniteDimensional.span_of_finite ℂ ((cantorWordsUpTo m).finite_toSet.image _)

/-- `E_n` equals the orthogonal projection onto `ℱ_n`. -/
theorem cantorCondExp_eq_starProjection (p : ℝ) (n : ℕ) :
    cantorCondExp p n = (cantorFrameSubspace p n).starProjection := by
  rw [ContinuousLinearMap.IsStarProjection.ext_iff (isStarProjection_cantorCondExp p n)
    isStarProjection_starProjection, Submodule.range_starProjection,
    range_cantorCondExp_eq_lpMeas, cantorFrameSubspace_eq_span_len]
  ext f
  exact mem_lpMeas_cantorSigmaAlg_iff p n f

/-- For `0 < p < 1`, `dim ℱ_m = 2 ^ m`. -/
theorem finrank_cantorFrameSubspace {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Module.finrank ℂ (cantorFrameSubspace p m) = 2 ^ m := by
  rw [cantorFrameSubspace_eq_span_len p m]
  have hrange : Set.range (fun w : cantorWordsOfLen m ↦ cantorIndicator p w.1) =
      (cantorWordsOfLen m : Set (List Bool)).image (cantorIndicator p) := by
    ext x; simp
  rw [← hrange, finrank_span_eq_card (linearIndependent_cantorIndicator_len hp0 hp1 m),
    Fintype.card_coe, card_cantorWordsOfLen]

/-- Synthesis operator `Φ_m : ℓ²({0, 2}^{≤ m}) → L²(μ_p)` given by
`Φ_m c = ∑_{|u| ≤ m} c_u 1_{C_u}`. -/
noncomputable def cantorSynthesisOp (p : ℝ) (m : ℕ) :
    EuclideanSpace ℂ (cantorWordsUpTo m) →L[ℂ] CantorL2 p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ ∑ u : cantorWordsUpTo m, c u • cantorIndicator p u.1
      map_add' := fun c d ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }

lemma cantorSynthesisOp_def (p : ℝ) (m : ℕ) (c : EuclideanSpace ℂ (cantorWordsUpTo m)) :
    cantorSynthesisOp p m c = ∑ u : cantorWordsUpTo m, c u • cantorIndicator p u.1 := by rfl

@[simp]
lemma cantorSynthesisOp_apply (p : ℝ) (m : ℕ) (c : EuclideanSpace ℂ (cantorWordsUpTo m)) :
    cantorSynthesisOp p m c = ∑ u : cantorWordsUpTo m, c u • cantorIndicator p u.1 := by rfl

/-- Analysis operator `Φ_m^* : L²(μ_p) → ℓ²({0, 2}^{≤ m})`. -/
noncomputable def cantorAnalysisOp (p : ℝ) (m : ℕ) :
    CantorL2 p →L[ℂ] EuclideanSpace ℂ (cantorWordsUpTo m) :=
  (cantorSynthesisOp p m).adjoint

lemma cantorAnalysisOp_def (p : ℝ) (m : ℕ) :
    cantorAnalysisOp p m = (cantorSynthesisOp p m).adjoint := by rfl

/-- Coordinate formula `(Φ_m^* f)_u = ⟪1_{C_u}, f⟫` for `|u| ≤ m`. -/
@[simp]
theorem cantorAnalysisOp_apply (p : ℝ) (m : ℕ) (f : CantorL2 p) (u : cantorWordsUpTo m) :
    cantorAnalysisOp p m f u = ⟪cantorIndicator p u.1, f⟫_ℂ := by
  have h1 : ⟪EuclideanSpace.single u (1 : ℂ), cantorAnalysisOp p m f⟫_ℂ =
      cantorAnalysisOp p m f u := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← h1, cantorAnalysisOp_def, ContinuousLinearMap.adjoint_inner_right,
    cantorSynthesisOp_apply]
  have hsingle : (∑ v : cantorWordsUpTo m,
      (EuclideanSpace.single u (1 : ℂ) v) • cantorIndicator p v.1) =
      cantorIndicator p u.1 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [hvu]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ u))
  rw [hsingle]

/-- Finite cylinder frame operator `K_m = Φ_m Φ_m^*` on `CantorL2 p`. -/
noncomputable def cantorFrameOp (p : ℝ) (m : ℕ) : CantorL2 p →L[ℂ] CantorL2 p :=
  (cantorSynthesisOp p m).comp (cantorAnalysisOp p m)

lemma cantorFrameOp_def (p : ℝ) (m : ℕ) :
    cantorFrameOp p m = (cantorSynthesisOp p m).comp (cantorAnalysisOp p m) := by rfl

/-- Rank-one decomposition `K_m = ∑_{|u| ≤ m} |1_{C_u}⟩⟨1_{C_u}|`. -/
theorem cantorFrameOp_eq_sum_rankOne (p : ℝ) (m : ℕ) :
    cantorFrameOp p m =
      ∑ u ∈ cantorWordsUpTo m,
        InnerProductSpace.rankOne ℂ (cantorIndicator p u) (cantorIndicator p u) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [cantorFrameOp_def, ContinuousLinearMap.comp_apply, cantorSynthesisOp_apply,
    sum_apply, ← Finset.sum_attach (cantorWordsUpTo m)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [cantorAnalysisOp_apply, InnerProductSpace.rankOne_apply]

/-- Pointwise evaluation `K_m f = ∑_{|u| ≤ m} ⟪1_{C_u}, f⟫ 1_{C_u}`. -/
@[simp]
theorem cantorFrameOp_apply (p : ℝ) (m : ℕ) (f : CantorL2 p) :
    cantorFrameOp p m f =
      ∑ u ∈ cantorWordsUpTo m, ⟪cantorIndicator p u, f⟫_ℂ • cantorIndicator p u := by
  rw [cantorFrameOp_eq_sum_rankOne, sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [InnerProductSpace.rankOne_apply]

/-- Quadratic form `⟪f, K_m g⟫ = ∑_{|u| ≤ m} ⟪f, 1_{C_u}⟫ ⟪1_{C_u}, g⟫`. -/
theorem inner_cantorFrameOp_eq (p : ℝ) (m : ℕ) (f g : CantorL2 p) :
    ⟪f, cantorFrameOp p m g⟫_ℂ =
      ∑ u ∈ cantorWordsUpTo m, ⟪f, cantorIndicator p u⟫_ℂ * ⟪cantorIndicator p u, g⟫_ℂ := by
  rw [cantorFrameOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [inner_smul_right, mul_comm]

/-- `K_0` coincides with the rank-one projection `P_φ`. -/
@[simp]
theorem cantorFrameOp_zero_eq_rootProj (p : ℝ) :
    cantorFrameOp p 0 = rootProj p := by
  rw [cantorFrameOp_eq_sum_rankOne, cantorWordsUpTo_zero, Finset.sum_singleton,
    cantorIndicator_nil, rootProj_def]

/-- `K_m` is a compact operator on `CantorL2 p`. -/
theorem isCompactOperator_cantorFrameOp (p : ℝ) (m : ℕ) :
    IsCompactOperator (cantorFrameOp p m) := by
  rw [cantorFrameOp_def]
  exact (isCompactOperator_of_locallyCompactSpace_dom (cantorAnalysisOp p m)).clm_comp
    (cantorSynthesisOp p m)

/-- `K_m` is self-adjoint on `CantorL2 p`. -/
theorem isSelfAdjoint_cantorFrameOp (p : ℝ) (m : ℕ) :
    IsSelfAdjoint (cantorFrameOp p m) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [cantorFrameOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    cantorAnalysisOp_def, ← ContinuousLinearMap.adjoint_inner_right (cantorSynthesisOp p m),
    ← ContinuousLinearMap.adjoint_inner_left (cantorSynthesisOp p m)]

/-- `K_m` is a positive operator on `CantorL2 p`. -/
theorem isPositive_cantorFrameOp (p : ℝ) (m : ℕ) :
    (cantorFrameOp p m).IsPositive := by
  rw [cantorFrameOp_def, cantorAnalysisOp_def]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint (cantorSynthesisOp p m)

/-- `K_m` maps every vector of `CantorL2 p` into `ℱ_m`. -/
theorem cantorFrameOp_apply_mem_subspace (p : ℝ) (m : ℕ) (f : CantorL2 p) :
    cantorFrameOp p m f ∈ cantorFrameSubspace p m := by
  rw [cantorFrameOp_apply]
  exact Submodule.sum_mem _ fun u hu ↦
    Submodule.smul_mem _ _ (cantorIndicator_mem_cantorFrameSubspace p (mem_cantorWordsUpTo.mp hu))

/-- `K_m` leaves `ℱ_m` invariant. -/
theorem cantorFrameOp_mapsTo_subspace (p : ℝ) (m : ℕ) :
    ∀ f ∈ cantorFrameSubspace p m, cantorFrameOp p m f ∈ cantorFrameSubspace p m :=
  fun f _ ↦ cantorFrameOp_apply_mem_subspace p m f

/-- `K_m` vanishes on the orthogonal complement `ℱ_m^⊥`. -/
theorem cantorFrameOp_eq_zero_of_mem_orthogonal {p : ℝ} {m : ℕ} {f : CantorL2 p}
    (hf : f ∈ (cantorFrameSubspace p m)ᗮ) : cantorFrameOp p m f = 0 := by
  rw [cantorFrameOp_apply]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hmem := cantorIndicator_mem_cantorFrameSubspace p (mem_cantorWordsUpTo.mp hu)
  rw [(Submodule.mem_orthogonal _ _).mp hf _ hmem, zero_smul]

/-- The linear span of all cylinder indicators `{1_{C_w}}` is dense in `CantorL2 p`. -/
theorem dense_span_cantorIndicators (p : ℝ) :
    (Submodule.span ℂ (Set.range (cantorIndicator p))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hf_int : Integrable (f : ℝ → ℂ) (bernoulliCantorMeasure p) :=
    (MeasureTheory.Lp.memLp f).integrable one_le_two
  have hzero : ∀ w : List Bool,
      ∫ x in cantorCylinder w, (f : ℝ → ℂ) x ∂(bernoulliCantorMeasure p) = 0 := fun w ↦ by
    rw [← inner_cantorIndicator_left]
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨w, rfl⟩)
  exact MeasureTheory.Lp.ext
    ((ae_eq_zero_of_forall_setIntegral_cantorCylinder_eq_zero hf_int hzero).trans
      (MeasureTheory.Lp.coeFn_zero ℂ 2 (bernoulliCantorMeasure p)).symm)

end FrameOperatorsAndDensity

end Papers.arxiv_2604_04257
