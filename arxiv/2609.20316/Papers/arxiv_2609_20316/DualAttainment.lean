module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamila Malagoda Gamage, "Continuous Dual
   Maximizers for Fixed-Reference Entropy-Regularized Wasserstein Barycenters",
   arXiv:2609.20316, https://arxiv.org/abs/2609.20316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2609_20316.Defs
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2609_20316.DualBounds
import Papers.arxiv_2609_20316.SourceTransform
import Papers.arxiv_2609_20316.TargetTransform

/-!
# Continuous Dual Attainment and Regularity

Formalization of continuous dual attainment via source transformation, additive gauge
normalization, barycentric target transformation, and Arzelà--Ascoli compactness
(`thm:dual-attainment`), together with transform fixed-point identities, modulus of continuity
bounds, and Lipschitz regularity for every continuous dual maximizer (`cor:regularity`,
`eq:maximizer-transforms`).

## Main declarations

- `maximizing_sequence_uniform_subseq`, `exists_continuous_dual_maximizer`
- `maximizer_transform_identities`, `maximizer_modulus_bounds`,
  `maximizer_lipschitz_of_cost_lipschitz`

## Source correspondence

- `entropy_regularized_barycenter.tex` (`arXiv:2609.20316`),
  Section 5 (`thm:dual-attainment`, `cor:regularity`, `eq:maximizer-transforms`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20316

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction NNReal Topology

section Helpers

private theorem integrable_of_compact {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) :
    Integrable f (μ : Measure Z) :=
  (ContinuousMap.equivBoundedOfCompact Z ℝ ⟨f, hf⟩).integrable (μ := (μ : Measure Z))

private theorem integrable_prod_of_compact {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B]
    (μ : ProbabilityMeasure A) (η : ProbabilityMeasure B) {f : A × B → ℝ} (hf : Continuous f) :
    Integrable f (refProd μ η : Measure (A × B)) :=
  integrable_of_compact (refProd μ η) hf

private theorem abs_continuousMap_apply_le_norm {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f : C(Z, ℝ)) (z : Z) : |f z| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f z

private theorem tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t ha ih =>
    have heq : (fun n ↦ ∑ i ∈ insert a t, f i n) = fun n ↦ f a n + ∑ i ∈ t, f i n := by
      ext n
      exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem eventually_omegaX_lt {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    (c : C(A × Y, ℝ)) (x₀ : A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 x₀, omegaX c x₀ x < δ := by
  have hsub : {x₀} ×ˢ (univ : Set Y) ⊆ {p : A × Y | |c (x₀, p.2) - c p| < δ / 2} := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    simp only [mem_singleton_iff] at hx
    subst hx
    simp [half_pos hδ]
  have hopen : IsOpen {p : A × Y | |c (x₀, p.2) - c p| < δ / 2} :=
    isOpen_lt ((c.continuous.comp (continuous_const.prodMk continuous_snd)).sub
      c.continuous).abs continuous_const
  obtain ⟨U, V, hU, _, hx₀U, hunivV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  filter_upwards [hU.mem_nhds (hx₀U rfl)] with x hx
  by_cases hY : Nonempty Y
  · have hle : omegaX c x₀ x ≤ δ / 2 := by
      rw [omegaX_def]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      exact le_of_lt (hUV (⟨hx, hunivV (mem_univ y)⟩ : (x, y) ∈ U ×ˢ V))
    exact lt_of_le_of_lt hle (half_lt_self hδ)
  · rw [not_nonempty_iff] at hY
    rw [omegaX_def, range_eq_empty _, Real.sSup_empty]
    exact hδ

private theorem eventually_omegaY_lt {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (y₀ : Y) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 y₀, omegaY c y₀ y < δ := by
  have hsub : (univ : Set A) ×ˢ {y₀} ⊆ {p : A × Y | |c (p.1, y₀) - c p| < δ / 2} := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    simp only [mem_singleton_iff] at hy
    subst hy
    simp [half_pos hδ]
  have hopen : IsOpen {p : A × Y | |c (p.1, y₀) - c p| < δ / 2} :=
    isOpen_lt ((c.continuous.comp (continuous_fst.prodMk continuous_const)).sub
      c.continuous).abs continuous_const
  obtain ⟨U, V, _, hV, hunivU, hy₀V, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  filter_upwards [hV.mem_nhds (hy₀V rfl)] with y hy
  by_cases hA : Nonempty A
  · have hle : omegaY c y₀ y ≤ δ / 2 := by
      rw [omegaY_def]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      exact le_of_lt (hUV (⟨hunivU (mem_univ x), hy⟩ : (x, y) ∈ U ×ˢ V))
    exact lt_of_le_of_lt hle (half_lt_self hδ)
  · rw [not_nonempty_iff] at hA
    rw [omegaY_def, range_eq_empty _, Real.sSup_empty]
    exact hδ

private theorem abs_exp_sub_exp_le {R a b : ℝ} (ha : a ≤ R) (hb : b ≤ R) (hab : |a - b| ≤ 1 / 2) :
    |Real.exp a - Real.exp b| ≤ 2 * Real.exp R * |a - b| := by
  suffices h : ∀ u v : ℝ, v ≤ u → u ≤ R → u - v ≤ 1 / 2 →
      Real.exp u - Real.exp v ≤ 2 * Real.exp R * (u - v) by
    rcases le_total b a with hba | hab'
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h a b hba ha (by rwa [abs_of_nonneg (sub_nonneg.mpr hba)] at hab)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab')),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab')]
      exact h b a hab' hb (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab')] at hab)
  intro u v hvu huR huv
  set t := u - v
  have ht0 : 0 ≤ t := sub_nonneg.mpr hvu
  have h1 : 1 - t ≤ (Real.exp t)⁻¹ := by
    have h0 := Real.add_one_le_exp (-t)
    rw [Real.exp_neg] at h0
    linarith
  have hexp_t : Real.exp t ≤ 1 + 2 * t := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
    rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ 1 + 2 * t)
    nlinarith [Real.exp_pos t]
  have hu : u = v + t := by simp [t]
  rw [hu, Real.exp_add]
  have hvR : Real.exp v ≤ Real.exp R := Real.exp_le_exp.mpr (hvu.trans huR)
  nlinarith [Real.exp_pos v, Real.exp_pos R]

end Helpers

section DualAttainment

private theorem tendsto_dualFunctional_of_tendsto {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (potSeq : ℕ → AdmissiblePotentials X Y lam) (potStar : AdmissiblePotentials X Y lam)
    (hphi_lim : ∀ i, Tendsto (fun n ↦ (potSeq n).phi i) atTop (𝓝 (potStar.phi i)))
    (hpsi_lim : ∀ i, Tendsto (fun n ↦ (potSeq n).psi i) atTop (𝓝 (potStar.psi i))) :
    Tendsto (fun n ↦ dualFunctional c lam ε ν η (potSeq n)) atTop
      (𝓝 (dualFunctional c lam ε ν η potStar)) := by
  simp_rw [dualFunctional_def]
  refine tendsto_finset_sum' Finset.univ _ _ fun i _ ↦ Tendsto.const_mul (lam i) (Tendsto.sub ?_ ?_)
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    have hprob : IsProbabilityMeasure (ν i : Measure (X i)) := (ν i).2
    filter_upwards [(Metric.tendsto_nhds.mp (hphi_lim i)) δ hδ] with n hn
    let diff : X i →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact (X i) ℝ
      ((potSeq n).phi i - potStar.phi i)
    have hdiff_norm : ‖diff‖ < δ := by
      change ‖BoundedContinuousFunction.mkOfCompact ((potSeq n).phi i - potStar.phi i)‖ < δ
      rw [BoundedContinuousFunction.norm_mkOfCompact]
      simpa [dist_eq_norm] using hn
    have hint1 := integrable_of_compact (ν i) ((potSeq n).phi i).continuous
    have hint2 := integrable_of_compact (ν i) (potStar.phi i).continuous
    calc
      dist (∫ x, (potSeq n).phi i x ∂(ν i : Measure (X i)))
          (∫ x, potStar.phi i x ∂(ν i : Measure (X i)))
        = ‖∫ x, diff x ∂(ν i : Measure (X i))‖ := by
            rw [Real.dist_eq, ← integral_sub hint1 hint2, Real.norm_eq_abs]; rfl
      _ ≤ ‖diff‖ := diff.norm_integral_le_norm (μ := (ν i : Measure (X i)))
      _ < δ := hdiff_norm
  · refine Tendsto.const_mul ε ?_
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hprob : IsProbabilityMeasure (refProd (ν i) η : Measure (X i × Y)) := (refProd (ν i) η).2
    let R : ℝ := (‖potStar.phi i‖ + 1 + (‖potStar.psi i‖ + 1) + ‖c i‖) / ε
    let K : ℝ := 2 * Real.exp R
    have hK_pos : 0 < K := mul_pos two_pos (Real.exp_pos R)
    let η₀ : ℝ := min (ε / 4) (ε * δ / (4 * K))
    have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
    filter_upwards [(Metric.tendsto_nhds.mp (hphi_lim i)) (min 1 η₀) (lt_min zero_lt_one hη₀_pos),
      (Metric.tendsto_nhds.mp (hpsi_lim i)) (min 1 η₀) (lt_min zero_lt_one hη₀_pos)]
      with n hn_phi hn_psi
    have hphi_lt : ‖(potSeq n).phi i - potStar.phi i‖ < min 1 η₀ := by
      simpa [dist_eq_norm] using hn_phi
    have hpsi_lt : ‖(potSeq n).psi i - potStar.psi i‖ < min 1 η₀ := by
      simpa [dist_eq_norm] using hn_psi
    have hphi_bd : ‖(potSeq n).phi i‖ ≤ ‖potStar.phi i‖ + 1 := by
      have h := norm_sub_norm_le ((potSeq n).phi i) (potStar.phi i)
      linarith [lt_of_lt_of_le hphi_lt (min_le_left 1 η₀)]
    have hpsi_bd : ‖(potSeq n).psi i‖ ≤ ‖potStar.psi i‖ + 1 := by
      have h := norm_sub_norm_le ((potSeq n).psi i) (potStar.psi i)
      linarith [lt_of_lt_of_le hpsi_lt (min_le_left 1 η₀)]
    let f_n : C(X i × Y, ℝ) :=
      ⟨fun z ↦ Real.exp (((potSeq n).phi i z.1 + (potSeq n).psi i z.2 - c i z) / ε),
        (((((potSeq n).phi i).continuous.comp continuous_fst).add
          (((potSeq n).psi i).continuous.comp continuous_snd)).sub (c i).continuous).div_const
            ε |>.rexp⟩
    let f_star : C(X i × Y, ℝ) :=
      ⟨fun z ↦ Real.exp ((potStar.phi i z.1 + potStar.psi i z.2 - c i z) / ε),
        ((((potStar.phi i).continuous.comp continuous_fst).add
          ((potStar.psi i).continuous.comp continuous_snd)).sub (c i).continuous).div_const
            ε |>.rexp⟩
    let diff : (X i × Y) →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact (X i × Y) ℝ (f_n - f_star)
    have hdiff_norm : ‖diff‖ ≤ δ / 2 := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z ↦ ?_
      rw [Real.norm_eq_abs]
      change |f_n z - f_star z| ≤ δ / 2
      let a : ℝ := ((potSeq n).phi i z.1 + (potSeq n).psi i z.2 - c i z) / ε
      let b : ℝ := (potStar.phi i z.1 + potStar.psi i z.2 - c i z) / ε
      have haR : a ≤ R := by
        have h1 : |(potSeq n).phi i z.1| ≤ ‖potStar.phi i‖ + 1 :=
          (abs_continuousMap_apply_le_norm ((potSeq n).phi i) z.1).trans hphi_bd
        have h2 : |(potSeq n).psi i z.2| ≤ ‖potStar.psi i‖ + 1 :=
          (abs_continuousMap_apply_le_norm ((potSeq n).psi i) z.2).trans hpsi_bd
        have h3 : |c i z| ≤ ‖c i‖ := abs_continuousMap_apply_le_norm (c i) z
        exact div_le_div_of_nonneg_right
          (by linarith [(le_abs_self _).trans h1, (le_abs_self _).trans h2, neg_le_of_abs_le h3])
          hε.le
      have hbR : b ≤ R := by
        have h1 := abs_continuousMap_apply_le_norm (potStar.phi i) z.1
        have h2 := abs_continuousMap_apply_le_norm (potStar.psi i) z.2
        have h3 := abs_continuousMap_apply_le_norm (c i) z
        exact div_le_div_of_nonneg_right
          (by linarith [(le_abs_self _).trans h1, (le_abs_self _).trans h2, neg_le_of_abs_le h3])
          hε.le
      have hab_diff : |a - b| ≤ 2 * η₀ / ε := by
        have hrew : a - b =
            (((potSeq n).phi i - potStar.phi i) z.1 + ((potSeq n).psi i - potStar.psi i) z.2) /
              ε := by simp only [a, b, ContinuousMap.sub_apply]; ring
        rw [hrew, abs_div, abs_of_pos hε]
        have h1 : |((potSeq n).phi i - potStar.phi i) z.1| ≤ η₀ :=
          (abs_continuousMap_apply_le_norm ((potSeq n).phi i - potStar.phi i) z.1).trans
            (le_of_lt (lt_of_lt_of_le hphi_lt (min_le_right 1 η₀)))
        have h2 : |((potSeq n).psi i - potStar.psi i) z.2| ≤ η₀ :=
          (abs_continuousMap_apply_le_norm ((potSeq n).psi i - potStar.psi i) z.2).trans
            (le_of_lt (lt_of_lt_of_le hpsi_lt (min_le_right 1 η₀)))
        exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hε.le
      have hab_half : |a - b| ≤ 1 / 2 := by
        have hη1 : η₀ ≤ ε / 4 := min_le_left _ _
        have h2 : 2 * η₀ / ε ≤ 1 / 2 := by rw [div_le_div_iff₀ hε two_pos]; linarith
        exact hab_diff.trans h2
      have hexp_le := abs_exp_sub_exp_le haR hbR hab_half
      have hK_mul : K * (2 * η₀ / ε) ≤ δ / 2 := by
        have hη2 : η₀ ≤ ε * δ / (4 * K) := min_le_right _ _
        rw [le_div_iff₀ (by positivity : 0 < 4 * K)] at hη2
        rw [mul_div_assoc', div_le_div_iff₀ hε two_pos]
        have hring : K * (2 * η₀) * 2 = η₀ * (4 * K) := by ring
        linarith
      exact hexp_le.trans ((mul_le_mul_of_nonneg_left hab_diff hK_pos.le).trans hK_mul)
    have hint1 := integrable_prod_of_compact (ν i) η f_n.continuous
    have hint2 := integrable_prod_of_compact (ν i) η f_star.continuous
    change dist (∫ z, f_n z ∂(refProd (ν i) η : Measure (X i × Y)))
      (∫ z, f_star z ∂(refProd (ν i) η : Measure (X i × Y))) < δ
    calc
      dist (∫ z, f_n z ∂(refProd (ν i) η : Measure (X i × Y)))
          (∫ z, f_star z ∂(refProd (ν i) η : Measure (X i × Y)))
        = ‖∫ z, diff z ∂(refProd (ν i) η : Measure (X i × Y))‖ := by
            rw [Real.dist_eq, ← integral_sub hint1 hint2, Real.norm_eq_abs]; rfl
      _ ≤ ‖diff‖ := diff.norm_integral_le_norm (μ := (refProd (ν i) η : Measure (X i × Y)))
      _ ≤ δ / 2 := hdiff_norm
      _ < δ := half_lt_self hδ

/-- Sequential compactness improvement for maximizing sequences of admissible potentials:
every maximizing sequence can be modified without lowering its dual values so that a
subsequence converges uniformly to a continuous dual maximizer (`thm:dual-attainment`). -/
theorem maximizing_sequence_uniform_subseq {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (potSeq : ℕ → AdmissiblePotentials X Y lam)
    (hmax : Tendsto (fun n ↦ dualFunctional c lam ε ν η (potSeq n)) atTop
      (𝓝 (sSup (Set.range (dualFunctional c lam ε ν η))))) :
    ∃ (potMod : ℕ → AdmissiblePotentials X Y lam) (ns : ℕ → ℕ)
      (potStar : AdmissiblePotentials X Y lam),
      StrictMono ns ∧
      (∀ n, dualFunctional c lam ε ν η (potSeq n) ≤ dualFunctional c lam ε ν η (potMod n)) ∧
      (∀ i, Tendsto (fun n ↦ (potMod (ns n)).phi i) atTop (𝓝 (potStar.phi i))) ∧
      (∀ i, Tendsto (fun n ↦ (potMod (ns n)).psi i) atTop (𝓝 (potStar.psi i))) ∧
      IsContinuousDualMaximizer c lam ε ν η potStar := by
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ (hlam_pos i).le
  let pot₁ : ℕ → AdmissiblePotentials X Y lam :=
    fun n ↦ sourceTransformAdmissible c lam ε η (potSeq n)
  let s : ℕ → Fin p → ℝ := fun n i ↦ softMax ε η ((potSeq n).psi i)
  let sMean : ℕ → ℝ := fun n ↦ ∑ i, lam i * s n i
  let a : ℕ → Fin p → ℝ := fun n i ↦ sMean n - s n i
  have ha : ∀ n, ∑ i, lam i * a n i = 0 := fun n ↦ by
    simp only [a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam_sum, one_mul, sMean,
      sub_self]
  let pot₂ : ℕ → AdmissiblePotentials X Y lam := fun n ↦ gaugeTransform (pot₁ n) (a n) (ha n)
  let potMod : ℕ → AdmissiblePotentials X Y lam :=
    fun n ↦ targetTransformAdmissible c lam ε ν (pot₂ n) hlam_sum
  have hmono_val : ∀ n,
      dualFunctional c lam ε ν η (potSeq n) ≤ dualFunctional c lam ε ν η (potMod n) := by
    intro n
    calc
      dualFunctional c lam ε ν η (potSeq n)
        ≤ dualFunctional c lam ε ν η (pot₁ n) :=
          dualFunctional_le_sourceTransform c lam hε ν η (potSeq n) hlam_nonneg
      _ = dualFunctional c lam ε ν η (pot₂ n) :=
          (dualFunctional_gaugeTransform c lam ε ν η (pot₁ n) (a n) (ha n)).symm
      _ ≤ dualFunctional c lam ε ν η (potMod n) :=
          dualFunctional_le_targetTransform c lam hε ν η (pot₂ n) hlam_nonneg hlam_sum
  have hpot₂_phi : ∀ n i, (pot₂ n).phi i = sourceTransform (c i) ε η ((pot₂ n).psi i) := by
    intro n i
    have hpsi : (pot₂ n).psi i = (potSeq n).psi i + ContinuousMap.const Y (a n i) := by
      ext y
      simp [pot₂, pot₁]
    rw [hpsi, sourceTransform_add_const (c i) hε.ne' η ((potSeq n).psi i) (a n i)]
    ext x
    simp [pot₂, pot₁]
  have hsMean_eq : ∀ n i, softMax ε η ((pot₂ n).psi i) = sMean n := by
    intro n i
    have hpsi : (pot₂ n).psi i = (potSeq n).psi i + ContinuousMap.const Y (a n i) := by
      ext y
      simp [pot₂, pot₁]
    rw [hpsi, softMax_add_const hε.ne' η ((potSeq n).psi i) (a n i)]
    simp [s, a]
  let Jsup : ℝ := sSup (Set.range (dualFunctional c lam ε ν η))
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hmax) 1 zero_lt_one
  let B : ℝ := min (Jsup - 1)
    ((Finset.range (N₀ + 1)).inf' (Finset.nonempty_range_add_one)
      fun n ↦ dualFunctional c lam ε ν η (potSeq n))
  have hB_le : ∀ n, B ≤ dualFunctional c lam ε ν η (potSeq n) := by
    intro n
    by_cases hn : N₀ ≤ n
    · have hdist := hN₀ n hn
      rw [Real.dist_eq, abs_lt] at hdist
      exact (min_le_left _ _).trans (by linarith [hdist.1])
    · push Not at hn
      exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (by omega)))
  let M0 : ℝ := ∑ i, lam i * ‖c i‖
  let S_max : ℝ := max 0 (M0 - ε - B)
  have hsMean_bd : ∀ n, |sMean n| ≤ S_max := by
    intro n
    have hnonneg : 0 ≤ sMean n := softMax_weighted_sum_nonneg hε hlam_pos hlam_sum η (potSeq n)
    have hval_bd : dualFunctional c lam ε ν η (pot₂ n) ≤
        -(∑ i, lam i * softMax ε η ((pot₂ n).psi i)) + M0 - ε :=
      (dualFunctional_bounds_of_sourceTransform c lam hε ν η hlam_nonneg
        hlam_sum (pot₂ n) (hpot₂_phi n)).2
    have hsum_s : ∑ i, lam i * softMax ε η ((pot₂ n).psi i) = sMean n := by
      simp_rw [hsMean_eq n, ← Finset.sum_mul, hlam_sum, one_mul]
    rw [hsum_s] at hval_bd
    have hJ : B ≤ dualFunctional c lam ε ν η (pot₂ n) := by
      calc
        B ≤ dualFunctional c lam ε ν η (potSeq n) := hB_le n
        _ ≤ dualFunctional c lam ε ν η (pot₁ n) :=
            dualFunctional_le_sourceTransform c lam hε ν η (potSeq n) hlam_nonneg
        _ = dualFunctional c lam ε ν η (pot₂ n) :=
            (dualFunctional_gaugeTransform c lam ε ν η (pot₁ n) (a n) (ha n)).symm
    rw [abs_of_nonneg hnonneg]
    exact le_trans (by linarith) (le_max_right 0 (M0 - ε - B))
  let C_sum : ℝ := ∑ j, ‖c j‖
  let C_phi : ℝ := C_sum + S_max
  have hphi_norm_bd : ∀ n i, ‖(potMod n).phi i‖ ≤ C_phi := by
    intro n i
    have hphi_eq : (potMod n).phi i = (pot₂ n).phi i := by simp [potMod]
    rw [hphi_eq]
    have h1 := norm_sourceTransform_add_softMax_le (c i) hε η ((pot₂ n).psi i)
    rw [← hpot₂_phi n i, hsMean_eq n i] at h1
    have h2 : ‖(pot₂ n).phi i‖ ≤
        ‖(pot₂ n).phi i + ContinuousMap.const (X i) (sMean n)‖ +
          ‖ContinuousMap.const (X i) (sMean n)‖ := by
      simpa using norm_add_le
        ((pot₂ n).phi i + ContinuousMap.const (X i) (sMean n))
        (-ContinuousMap.const (X i) (sMean n))
    have hconst_le : ‖ContinuousMap.const (X i) (sMean n)‖ ≤ |sMean n| := by
      rw [ContinuousMap.norm_le _ (abs_nonneg _)]
      intro _
      simp [Real.norm_eq_abs]
    have hci_le := Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) (Finset.mem_univ i)
    linarith [hsMean_bd n]
  let C_psi : ℝ := (C_phi + C_sum) + ∑ j, lam j * (C_phi + ‖c j‖)
  have hpsi_norm_bd : ∀ n i, ‖(potMod n).psi i‖ ≤ C_psi := by
    intro n i
    have hpsi_eq : (potMod n).psi i = targetTransform c lam ε ν (pot₂ n).phi i := by
      simp [potMod]
    rw [hpsi_eq]
    have h1 := norm_targetTransform_le c lam hε ν (pot₂ n).phi hlam_nonneg (hphi_norm_bd n) i
    have hci_le := Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) (Finset.mem_univ i)
    exact h1.trans (by dsimp only [C_psi]; linarith)
  let toBCF_X : ∀ i, C(X i, ℝ) ≃ᵢ (X i →ᵇ ℝ) :=
    fun i ↦ ContinuousMap.isometryEquivBoundedOfCompact (X i) ℝ
  let toBCF_Y : C(Y, ℝ) ≃ᵢ (Y →ᵇ ℝ) :=
    ContinuousMap.isometryEquivBoundedOfCompact Y ℝ
  let A_phi : ∀ i, Set (X i →ᵇ ℝ) := fun i ↦ Set.range (fun n ↦ toBCF_X i ((potMod n).phi i))
  let A_psi : ∀ i, Set (Y →ᵇ ℝ) := fun i ↦ Set.range (fun n ↦ toBCF_Y ((potMod n).psi i))
  have hK_phi : ∀ i, IsCompact (closure (A_phi i)) := by
    intro i
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-C_phi) C_phi) isCompact_Icc
      (A_phi i) ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      exact abs_le.mp ((abs_continuousMap_apply_le_norm ((potMod n).phi i) x).trans
        (hphi_norm_bd n i))
    · intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro δ hδ
      filter_upwards [eventually_omegaX_lt (c i) x₀ hδ] with x hx
      rintro ⟨f, n, rfl⟩
      have hmod : dist ((potMod n).phi i x₀) ((potMod n).phi i x) ≤ omegaX (c i) x₀ x := by
        rw [Real.dist_eq]
        have hphi_eq : (potMod n).phi i = sourceTransform (c i) ε η ((pot₂ n).psi i) := by
          simp [potMod, hpot₂_phi n i]
        rw [hphi_eq]
        exact abs_sourceTransform_sub_le (c i) hε η ((pot₂ n).psi i) x₀ x
      exact hmod.trans_lt hx
  have hK_psi : ∀ i, IsCompact (closure (A_psi i)) := by
    intro i
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-C_psi) C_psi) isCompact_Icc
      (A_psi i) ?_ ?_
    · rintro _ y ⟨n, rfl⟩
      exact abs_le.mp ((abs_continuousMap_apply_le_norm ((potMod n).psi i) y).trans
        (hpsi_norm_bd n i))
    · intro y₀
      rw [Metric.equicontinuousAt_iff_right]
      intro δ hδ
      let δ' := δ / 2
      have hδ' : 0 < δ' := half_pos hδ
      have hev_all : ∀ᶠ y in 𝓝 y₀, ∀ j ∈ Finset.univ, omegaY (c j) y₀ y < δ' :=
        (eventually_all_finset Finset.univ).mpr fun j _ ↦ eventually_omegaY_lt (c j) y₀ hδ'
      filter_upwards [eventually_omegaY_lt (c i) y₀ hδ', hev_all] with y hlt_i hlt_j
      rintro ⟨f, n, rfl⟩
      have hmod : dist ((potMod n).psi i y₀) ((potMod n).psi i y) ≤
          omegaY (c i) y₀ y + ∑ j, lam j * omegaY (c j) y₀ y := by
        rw [Real.dist_eq]
        simp only [potMod, targetTransformAdmissible_psi]
        exact abs_targetTransform_sub_le c lam hε ν (pot₂ n).phi hlam_nonneg i y₀ y
      have hsum_lt : ∑ j, lam j * omegaY (c j) y₀ y ≤ δ' := by
        calc
          ∑ j, lam j * omegaY (c j) y₀ y
            ≤ ∑ j, lam j * δ' := Finset.sum_le_sum fun j hj ↦
                mul_le_mul_of_nonneg_left (hlt_j j hj).le (hlam_nonneg j)
          _ = δ' := by rw [← Finset.sum_mul, hlam_sum, one_mul]
      have htot : omegaY (c i) y₀ y + ∑ j, lam j * omegaY (c j) y₀ y < δ := by
        dsimp only [δ'] at hlt_i hsum_lt
        linarith
      exact hmod.trans_lt htot
  let K_all : Set ((∀ i, X i →ᵇ ℝ) × (∀ i, Y →ᵇ ℝ)) :=
    (Set.univ.pi fun i ↦ closure (A_phi i)) ×ˢ (Set.univ.pi fun i ↦ closure (A_psi i))
  have hK_all : IsCompact K_all := (isCompact_univ_pi hK_phi).prod (isCompact_univ_pi hK_psi)
  let seqBCF : ℕ → (∀ i, X i →ᵇ ℝ) × (∀ i, Y →ᵇ ℝ) :=
    fun n ↦ (fun i ↦ toBCF_X i ((potMod n).phi i), fun i ↦ toBCF_Y ((potMod n).psi i))
  obtain ⟨limBCF, _, ns, hns_mono, hns_lim⟩ := hK_all.tendsto_subseq (x := seqBCF) fun n ↦
    ⟨fun i _ ↦ subset_closure ⟨n, rfl⟩, fun i _ ↦ subset_closure ⟨n, rfl⟩⟩
  let phiStar : ∀ i, C(X i, ℝ) := fun i ↦ (toBCF_X i).symm (limBCF.1 i)
  let psiStar : ∀ i, C(Y, ℝ) := fun i ↦ toBCF_Y.symm (limBCF.2 i)
  have hphi_lim : ∀ i, Tendsto (fun n ↦ (potMod (ns n)).phi i) atTop (𝓝 (phiStar i)) := by
    intro i
    have h1 := ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hns_lim
    simpa [Function.comp_def, seqBCF, phiStar] using
      (toBCF_X i).symm.continuous.continuousAt.tendsto.comp h1
  have hpsi_lim : ∀ i, Tendsto (fun n ↦ (potMod (ns n)).psi i) atTop (𝓝 (psiStar i)) := by
    intro i
    have h1 := ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hns_lim
    simpa [Function.comp_def, seqBCF, psiStar] using
      toBCF_Y.symm.continuous.continuousAt.tendsto.comp h1
  have hsum_psiStar : ∀ y, ∑ i, lam i * psiStar i y = 0 := by
    intro y
    have hlim_y : Tendsto (fun n ↦ ∑ i, lam i * (potMod (ns n)).psi i y) atTop
        (𝓝 (∑ i, lam i * psiStar i y)) := by
      refine tendsto_finset_sum' Finset.univ _ _ fun i _ ↦ Tendsto.const_mul (lam i) ?_
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [(Metric.tendsto_nhds.mp (hpsi_lim i)) δ hδ] with n hn
      exact (ContinuousMap.dist_apply_le_dist y).trans_lt hn
    have hzero : (fun n ↦ ∑ i, lam i * (potMod (ns n)).psi i y) = fun _ ↦ 0 := by
      ext n
      exact (potMod (ns n)).sum_mul_psi y
    rw [hzero] at hlim_y
    exact tendsto_nhds_unique hlim_y tendsto_const_nhds
  let potStar : AdmissiblePotentials X Y lam := ⟨phiStar, psiStar, hsum_psiStar⟩
  have hJ_lim : Tendsto (fun n ↦ dualFunctional c lam ε ν η (potMod (ns n))) atTop
      (𝓝 (dualFunctional c lam ε ν η potStar)) :=
    tendsto_dualFunctional_of_tendsto c lam hε ν η (fun n ↦ potMod (ns n)) potStar
      hphi_lim hpsi_lim
  have hJ_sub_lim : Tendsto (fun n ↦ dualFunctional c lam ε ν η (potMod (ns n))) atTop
      (𝓝 Jsup) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hmax.comp hns_mono.tendsto_atTop)
      tendsto_const_nhds (fun n ↦ hmono_val (ns n)) fun n ↦ ?_
    exact le_csSup (dualFunctional_bddAbove c lam hε ν η hlam_pos hlam_sum) ⟨potMod (ns n), rfl⟩
  have hJ_star : dualFunctional c lam ε ν η potStar = Jsup :=
    tendsto_nhds_unique hJ_lim hJ_sub_lim
  refine ⟨potMod, ns, potStar, hns_mono, hmono_val, hphi_lim, hpsi_lim, fun pot' ↦ ?_⟩
  change dualFunctional c lam ε ν η pot' ≤ dualFunctional c lam ε ν η potStar
  rw [hJ_star]
  exact le_csSup (dualFunctional_bddAbove c lam hε ν η hlam_pos hlam_sum) ⟨pot', rfl⟩

/-- Existence of a continuous dual maximizer `(φ*, ψ*) ∈ 𝒜_C` (`thm:dual-attainment`). -/
theorem exists_continuous_dual_maximizer {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1) :
    ∃ potStar : AdmissiblePotentials X Y lam, IsContinuousDualMaximizer c lam ε ν η potStar := by
  let pot0 : AdmissiblePotentials X Y lam :=
    { phi := fun _ ↦ 0, psi := fun _ ↦ 0, sum_mul_psi := fun _ ↦ by simp }
  obtain ⟨u, _, hu_lim, hu_mem⟩ := exists_seq_tendsto_sSup
    (⟨_, ⟨pot0, rfl⟩⟩ : (Set.range (dualFunctional c lam ε ν η)).Nonempty)
    (dualFunctional_bddAbove c lam hε ν η hlam_pos hlam_sum)
  have hex : ∀ n, ∃ pot, dualFunctional c lam ε ν η pot = u n := fun n ↦ hu_mem n
  choose potSeq hpotSeq using hex
  have hmax : Tendsto (fun n ↦ dualFunctional c lam ε ν η (potSeq n)) atTop
      (𝓝 (sSup (Set.range (dualFunctional c lam ε ν η)))) := by simpa [hpotSeq] using hu_lim
  obtain ⟨_, _, potStar, _, _, _, _, hstar⟩ :=
    maximizing_sequence_uniform_subseq c lam hε ν η hlam_pos hlam_sum potSeq hmax
  exact ⟨potStar, hstar⟩

end DualAttainment

section Regularity

/-- Transform identities `φᵢ* = 𝒯ᵢ ψᵢ*` and `ψᵢ* = ℬᵢ(φ*)` for every continuous dual maximizer
(`cor:regularity`, `eq:maximizer-transforms`). -/
theorem maximizer_transform_identities {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {potStar : AdmissiblePotentials X Y lam}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hsupp_ν : ∀ i, isFullSupport (ν i)) (hsupp_η : isFullSupport η)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar) :
    (∀ i, potStar.phi i = sourceTransform (c i) ε η (potStar.psi i)) ∧
      (∀ i, potStar.psi i = targetTransform c lam ε ν potStar.phi i) := by
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ (hlam_pos i).le
  constructor
  · have hphi := (dualFunctional_eq_sourceTransform_iff c lam hε ν η potStar
      hlam_pos hsupp_ν).mp (le_antisymm
        (dualFunctional_le_sourceTransform c lam hε ν η potStar hlam_nonneg)
        (hmax (sourceTransformAdmissible c lam ε η potStar)))
    exact fun i ↦ congrFun hphi i
  · have hpsi := (dualFunctional_eq_targetTransform_iff c lam hε ν η potStar
      hlam_pos hlam_sum hsupp_η).mp (le_antisymm
        (dualFunctional_le_targetTransform c lam hε ν η potStar hlam_nonneg hlam_sum)
        (hmax (targetTransformAdmissible c lam ε ν potStar hlam_sum)))
    exact fun i ↦ congrFun hpsi i

/-- Modulus of continuity bounds inherited by every continuous dual maximizer from the cost
functions (`cor:regularity`). -/
theorem maximizer_modulus_bounds {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {potStar : AdmissiblePotentials X Y lam}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hsupp_ν : ∀ i, isFullSupport (ν i)) (hsupp_η : isFullSupport η)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar) :
    (∀ i x x', |potStar.phi i x - potStar.phi i x'| ≤ omegaX (c i) x x') ∧
      (∀ i y y', |potStar.psi i y - potStar.psi i y'| ≤
        omegaY (c i) y y' + ∑ j, lam j * omegaY (c j) y y') := by
  obtain ⟨hphi, hpsi⟩ :=
    maximizer_transform_identities hε hlam_pos hlam_sum hsupp_ν hsupp_η hmax
  refine ⟨fun i x x' ↦ ?_, fun i y y' ↦ ?_⟩
  · rw [hphi i]
    exact abs_sourceTransform_sub_le (c i) hε η (potStar.psi i) x x'
  · rw [hpsi i]
    exact abs_targetTransform_sub_le c lam hε ν potStar.phi (fun j ↦ (hlam_pos j).le) i y y'

/-- Lipschitz regularity of continuous dual maximizers when each cost `cᵢ` is Lipschitz in its
first and second arguments (`cor:regularity`). -/
theorem maximizer_lipschitz_of_cost_lipschitz {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [PseudoMetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {potStar : AdmissiblePotentials X Y lam}
    {L_X L_Y : Fin p → ℝ≥0}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hsupp_ν : ∀ i, isFullSupport (ν i)) (hsupp_η : isFullSupport η)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar)
    (hLX : ∀ i y, LipschitzWith (L_X i) (fun x ↦ c i (x, y)))
    (hLY : ∀ i x, LipschitzWith (L_Y i) (fun y ↦ c i (x, y))) :
    (∀ i, LipschitzWith (L_X i) (potStar.phi i)) ∧
      (∀ i, LipschitzWith (L_Y i + ∑ j, Real.toNNReal (lam j) * L_Y j) (potStar.psi i)) := by
  have hprob_η : IsProbabilityMeasure (η : Measure Y) := η.2
  have hY_ne : Nonempty Y :=
    (nonempty_of_measure_ne_zero (by simp : (η : Measure Y) univ ≠ 0)).to_type
  have hX_ne : ∀ i, Nonempty (X i) := fun i ↦ by
    have hprob_i : IsProbabilityMeasure (ν i : Measure (X i)) := (ν i).2
    exact (nonempty_of_measure_ne_zero (by simp : (ν i : Measure (X i)) univ ≠ 0)).to_type
  obtain ⟨hmod_phi, hmod_psi⟩ :=
    maximizer_modulus_bounds hε hlam_pos hlam_sum hsupp_ν hsupp_η hmax
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x x'
    have homega : omegaX (c i) x x' ≤ (L_X i : ℝ) * dist x x' := by
      rw [omegaX_def]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      simpa [Real.dist_eq] using (hLX i y).dist_le_mul x x'
    rw [Real.dist_eq]
    exact (hmod_phi i x x').trans homega
  · rw [lipschitzWith_iff_dist_le_mul]
    intro y y'
    have homega : ∀ j, omegaY (c j) y y' ≤ (L_Y j : ℝ) * dist y y' := fun j ↦ by
      have hne_j : Nonempty (X j) := hX_ne j
      rw [omegaY_def]
      refine csSup_le (@range_nonempty _ _ hne_j _) ?_
      rintro _ ⟨x, rfl⟩
      simpa [Real.dist_eq] using (hLY j x).dist_le_mul y y'
    rw [Real.dist_eq]
    calc
      |potStar.psi i y - potStar.psi i y'|
        ≤ omegaY (c i) y y' + ∑ j, lam j * omegaY (c j) y y' := hmod_psi i y y'
      _ ≤ (L_Y i : ℝ) * dist y y' + ∑ j, lam j * ((L_Y j : ℝ) * dist y y') :=
          add_le_add (homega i) (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (homega j) (hlam_pos j).le)
      _ = ((L_Y i + ∑ j, Real.toNNReal (lam j) * L_Y j : ℝ≥0) : ℝ) * dist y y' := by
          push_cast
          have hcoe : ∀ j ∈ Finset.univ,
              lam j * ((L_Y j : ℝ) * dist y y') =
                (Real.toNNReal (lam j) : ℝ) * (L_Y j : ℝ) * dist y y' := fun j _ ↦ by
            rw [Real.coe_toNNReal (lam j) (hlam_pos j).le]
            ring
          rw [add_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl hcoe

end Regularity

end Papers.arxiv_2609_20316
