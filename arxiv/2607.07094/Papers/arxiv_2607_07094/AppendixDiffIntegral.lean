module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomei Sun, Anqiang Zhu, "A note on the
   first variation of the total mass", arXiv:2607.07094, https://arxiv.org/abs/2607.07094.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Appendix: Differentiation Under the Integral Sign

Formalization of the two integral differentiation theorems in the Appendix of Sun and Zhu's note
on the first variation of log-concave total mass:

1. Differentiation under the integral sign over a compact set $K$ with continuous partial
   derivative $\partial_y f \in C(K \times [a, b])$, proved via the mean value theorem and uniform
   continuity on $K \times [a, b]$.
2. Differentiation under the integral sign over a finite-dimensional normed space when
   $\int \partial_y f(x, y) \, d\mu(x)$ converges uniformly in $y \in [a, b]$, proved by ball
   exhaustion, annular mean value bounds, and a $3\varepsilon$ triangle inequality.

Both theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `hasDerivWithinAt_setIntegral_of_isCompact`: differentiation under the integral sign over a
  compact domain $K$.
- `hasDerivWithinAt_integral_of_tendstoUniformly`: differentiation under the integral sign over
  the whole space under uniform tail convergence of the differentiated integral.

## Source correspondence

- `A_note_on_first_variation_of_logconcave_mass.tex`
  (`arXiv:2607.07094`): Section 4 (`\label{thm:compactdiff}` and `\label{thm:diffunderint}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2607_07094

/-- **Theorem 4.1**: Let $K$ be a compact subset of a normed space
$E$ equipped with a locally finite Borel measure $\mu$, let $a < b$, and suppose
$f, \partial_y f : E \to \mathbb{R} \to \mathbb{R}$ satisfy:
1. $x \mapsto f(x, y)$ is continuous on $K$ for each $y \in [a, b]$;
2. $(x, y) \mapsto \partial_y f(x, y)$ is continuous on $K \times [a, b]$;
3. $t \mapsto f(x, t)$ has derivative $\partial_y f(x, y)$ within $[a, b]$ at every $y \in [a, b]$
   and $x \in K$.

Then $y \mapsto \int_K f(x, y) \, d\mu(x)$ is differentiable within $[a, b]$ at every
$y_0 \in [a, b]$ with derivative $\int_K \partial_y f(x, y_0) \, d\mu(x)$. -/
theorem hasDerivWithinAt_setIntegral_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {K : Set E} (hK : IsCompact K)
    {a b : ℝ} (hab : a < b)
    {f df : E → ℝ → ℝ}
    (hf_cont : ∀ y ∈ Icc a b, ContinuousOn (fun x ↦ f x y) K)
    (hdf_cont : ContinuousOn (Function.uncurry df) (K ×ˢ Icc a b))
    (hderiv : ∀ x ∈ K, ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun t ↦ f x t) (df x y) (Icc a b) y)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ ∫ x in K, f x y ∂μ) (∫ x in K, df x y₀ ∂μ) (Icc a b) y₀ := by
  have hIcc_ne : (Icc a b).Nonempty := nonempty_Icc.mpr hab.le
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hK_fin : μ K < ⊤ := hK.measure_lt_top
  set C : ℝ := μ.real K + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ μ.real K := ENNReal.toReal_nonneg
    linarith
  set ε' : ℝ := ε / C
  have hε'_pos : 0 < ε' := div_pos hε hC_pos
  have hunif : UniformContinuousOn (Function.uncurry df) (K ×ˢ Icc a b) :=
    (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hdf_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε' hε'_pos
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  rcases hy with ⟨hy_Icc, hy_ne⟩
  have hsub_ne : y - y₀ ≠ 0 := sub_ne_zero.mpr hy_ne
  have h_ptwise : ∀ x ∈ K, ‖(y - y₀)⁻¹ * (f x y - f x y₀) - df x y₀‖ ≤ ε' := by
    intro x hx
    have hseg_sub : uIcc y₀ y ⊆ Icc a b := uIcc_subset_Icc hy₀ hy_Icc
    have hg_deriv : ∀ t ∈ uIcc y₀ y,
        HasDerivWithinAt (fun s ↦ f x s - df x y₀ * s) (df x t - df x y₀) (uIcc y₀ y) t := by
      intro t ht
      have h1 := (hderiv x hx t (hseg_sub ht)).mono hseg_sub
      have h2 : HasDerivWithinAt (fun s ↦ df x y₀ * s) (df x y₀) (uIcc y₀ y) t := by
        simpa using ((hasDerivWithinAt_id t (uIcc y₀ y)).const_mul (df x y₀))
      exact h1.sub h2
    have hg_bound : ∀ t ∈ uIcc y₀ y, ‖df x t - df x y₀‖ ≤ ε' := by
      intro t ht
      have ht_dist : dist t y₀ ≤ dist y y₀ := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total y₀ y with hle | hle
        · rw [uIcc_of_le hle] at ht
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [ht.2]
        · rw [uIcc_of_ge hle] at ht
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [ht.1]
      have hpair_dist : dist (x, t) (x, y₀) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact lt_of_le_of_lt ht_dist hdist
      have hle := hδ (x, t) ⟨hx, hseg_sub ht⟩ (x, y₀) ⟨hx, hy₀⟩ hpair_dist
      rw [Real.dist_eq] at hle
      exact le_of_lt hle
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_bound (convex_uIcc y₀ y) left_mem_uIcc right_mem_uIcc
    have hdiff :
        (f x y - df x y₀ * y) - (f x y₀ - df x y₀ * y₀) =
          (y - y₀) * ((y - y₀)⁻¹ * (f x y - f x y₀) - df x y₀) := by
      field_simp [hsub_ne]
      ring
    rw [hdiff, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [Real.norm_eq_abs]
    have habs_pos : 0 < |y - y₀| := abs_pos.mpr hsub_ne
    nlinarith
  have hint_fy : IntegrableOn (fun x ↦ f x y) K μ :=
    (hf_cont y hy_Icc).integrableOn_compact hK
  have hint_fy₀ : IntegrableOn (fun x ↦ f x y₀) K μ :=
    (hf_cont y₀ hy₀).integrableOn_compact hK
  have hdf_y₀_cont : ContinuousOn (fun x ↦ df x y₀) K := by
    have hpair : ContinuousOn (fun x : E ↦ (x, y₀)) K :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact hdf_cont.comp hpair (fun x hx ↦ ⟨hx, hy₀⟩)
  have hint_dfy₀ : IntegrableOn (fun x ↦ df x y₀) K μ :=
    hdf_y₀_cont.integrableOn_compact hK
  have hslope_eq :
      slope (fun t ↦ ∫ x in K, f x t ∂μ) y₀ y - ∫ x in K, df x y₀ ∂μ =
        ∫ x in K, ((y - y₀)⁻¹ * (f x y - f x y₀) - df x y₀) ∂μ := by
    rw [slope_def_field, div_eq_inv_mul]
    rw [← integral_sub hint_fy hint_fy₀, ← integral_const_mul, ← integral_sub _ hint_dfy₀]
    exact (hint_fy.sub hint_fy₀).const_mul _
  rw [Real.dist_eq, ← Real.norm_eq_abs, hslope_eq]
  have hint_bound := norm_setIntegral_le_of_norm_le_const hK_fin h_ptwise
  have hlt : ε' * μ.real K < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hC_pos]
    dsimp [C]
    nlinarith
  exact lt_of_le_of_lt hint_bound hlt

/-- Passing from open-ball tail bounds `R' > R` to the closed-ball complement bound at `R`. -/
private lemma abs_setIntegral_compl_closedBall_le
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E}
    {g : E → ℝ} (hg : Integrable g μ)
    {R ε : ℝ}
    (hbound : ∀ R' : ℝ, R < R' → |∫ x in (ball (0 : E) R')ᶜ, g x ∂μ| < ε) :
    |∫ x in (closedBall (0 : E) R)ᶜ, g x ∂μ| ≤ ε := by
  let s : ℕ → Set E := fun n ↦ ball (0 : E) (R + 1 / ((n : ℝ) + 1))
  have hsm : ∀ n, MeasurableSet (s n) := fun _ ↦ isOpen_ball.measurableSet
  have hanti : Antitone s := by
    intro m n hmn
    apply ball_subset_ball
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm_pos hmn'
    linarith
  have hinter : (⋂ n, s n) = closedBall (0 : E) R := by
    ext x
    simp only [s, mem_iInter, mem_ball, mem_closedBall]
    constructor
    · intro hx
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hxn := hx n
      linarith
    · intro hx n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have htendsto_ball := hanti.tendsto_setIntegral hsm hg.integrableOn
  rw [hinter] at htendsto_ball
  have htendsto_compl :
      Tendsto (fun n ↦ ∫ x in (s n)ᶜ, g x ∂μ) atTop
        (𝓝 (∫ x in (closedBall (0 : E) R)ᶜ, g x ∂μ)) := by
    have h1 : ∀ n, ∫ x in (s n)ᶜ, g x ∂μ = (∫ x, g x ∂μ) - ∫ x in s n, g x ∂μ := by
      intro n
      have h := integral_add_compl (hsm n) hg
      linarith
    have h2 : ∫ x in (closedBall (0 : E) R)ᶜ, g x ∂μ =
        (∫ x, g x ∂μ) - ∫ x in closedBall (0 : E) R, g x ∂μ := by
      have h := integral_add_compl (isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet hg
      linarith
    simp_rw [h1]
    rw [h2]
    exact tendsto_const_nhds.sub htendsto_ball
  refine le_of_tendsto' htendsto_compl.norm fun n ↦ ?_
  rw [Real.norm_eq_abs]
  have hgt : R < R + 1 / ((n : ℝ) + 1) := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact le_of_lt (hbound _ hgt)

/-- Tail integrals of an integrable function over `(closedBall 0 n)ᶜ` vanish as `n → ∞`. -/
private lemma tendsto_setIntegral_compl_closedBall_nat
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E}
    {g : E → ℝ} (hg : Integrable g μ) :
    Tendsto (fun n : ℕ ↦ ∫ x in (closedBall (0 : E) (n : ℝ))ᶜ, g x ∂μ) atTop (𝓝 0) := by
  let s : ℕ → Set E := fun n ↦ (closedBall (0 : E) (n : ℝ))ᶜ
  have hsm : ∀ n, MeasurableSet (s n) := fun _ ↦ isClosed_closedBall.isOpen_compl.measurableSet
  have hanti : Antitone s := by
    intro m n hmn
    apply compl_subset_compl.mpr
    exact closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
  have hinter : (⋂ n, s n) = ∅ := by
    ext x
    simp only [s, mem_iInter, mem_compl_iff, mem_closedBall, not_le, mem_empty_iff_false,
      iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
    exact ⟨n, hn.le⟩
  have htendsto := hanti.tendsto_setIntegral hsm hg.integrableOn
  rw [hinter, setIntegral_empty] at htendsto
  exact htendsto

/-- Annular mean-value bound: if the tail integral of `df` beyond `A₀` is uniformly small on
`[a, b]`, then for `R' > A₀` and `y ≠ y₀` in `[a, b]`, the difference quotient integral on
`(ball 0 R')ᶜ` is bounded by `ε / 2`. -/
private lemma abs_setIntegral_compl_ball_quotient_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {a b : ℝ} (hab : a < b)
    {f df : E → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc a b))
    (hdf_cont : ContinuousOn (Function.uncurry df) (univ ×ˢ Icc a b))
    (hderiv : ∀ x : E, ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun t ↦ f x t) (df x y) (Icc a b) y)
    (hf_int : ∀ y ∈ Icc a b, Integrable (fun x ↦ f x y) μ)
    (hdf_int : ∀ y ∈ Icc a b, Integrable (fun x ↦ df x y) μ)
    {A₀ R' ε : ℝ} (hAR' : A₀ < R')
    (hball_df : ∀ R'' : ℝ, A₀ < R'' → ∀ y ∈ Icc a b,
      |∫ x in (ball (0 : E) R'')ᶜ, df x y ∂μ| < ε / 4)
    (htail_df : ∀ R'' : ℝ, A₀ < R'' → ∀ y ∈ Icc a b,
      |∫ x in (closedBall (0 : E) R'')ᶜ, df x y ∂μ| ≤ ε / 4)
    {y₀ y : ℝ} (hy₀ : y₀ ∈ Icc a b) (hy : y ∈ Icc a b) (hy_ne : y ≠ y₀) :
    |∫ x in (ball (0 : E) R')ᶜ, ((y - y₀)⁻¹ * (f x y - f x y₀)) ∂μ| ≤ ε / 2 := by
  let q : E → ℝ := fun x ↦ (y - y₀)⁻¹ * (f x y - f x y₀)
  have hq_int : Integrable q μ := ((hf_int y hy).sub (hf_int y₀ hy₀)).const_mul _
  have hann_bound : ∀ᶠ n : ℕ in atTop,
      |∫ x in closedBall (0 : E) (n : ℝ) \ ball (0 : E) R', q x ∂μ| ≤ ε / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt R'
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hRn : R' < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    set K : Set E := closedBall (0 : E) (n : ℝ) \ ball (0 : E) R'
    have hK : IsCompact K := (isCompact_closedBall (0 : E) (n : ℝ)).diff isOpen_ball
    have hsplit_set : (ball (0 : E) R')ᶜ = K ∪ (closedBall (0 : E) (n : ℝ))ᶜ := by
      ext x
      simp only [K, mem_compl_iff, mem_ball, mem_closedBall, mem_union, Set.mem_sdiff]
      constructor
      · intro hx
        by_cases hxn : dist x 0 ≤ (n : ℝ)
        · exact Or.inl ⟨hxn, hx⟩
        · exact Or.inr hxn
      · rintro (⟨_, hx⟩ | hx)
        · exact hx
        · exact fun hlt ↦ hx (le_of_lt (hlt.trans hRn))
    have hdisj : Disjoint K (closedBall (0 : E) (n : ℝ))ᶜ := by
      rw [disjoint_left]
      intro x hxK hxn
      exact hxn hxK.1
    have hK_df : ∀ t ∈ Icc a b, ‖∫ x in K, df x t ∂μ‖ ≤ ε / 2 := by
      intro t ht
      have h1 := (hdf_int t ht).integrableOn (s := K)
      have h2 := (hdf_int t ht).integrableOn (s := (closedBall (0 : E) (n : ℝ))ᶜ)
      have hunion := setIntegral_union hdisj isClosed_closedBall.isOpen_compl.measurableSet h1 h2
      rw [← hsplit_set] at hunion
      have hsub :
          ∫ x in K, df x t ∂μ =
            (∫ x in (ball (0 : E) R')ᶜ, df x t ∂μ) -
              (∫ x in (closedBall (0 : E) (n : ℝ))ᶜ, df x t ∂μ) := by
        linarith
      rw [Real.norm_eq_abs, hsub]
      calc
        |(∫ x in (ball (0 : E) R')ᶜ, df x t ∂μ) -
            (∫ x in (closedBall (0 : E) (n : ℝ))ᶜ, df x t ∂μ)|
          ≤ |∫ x in (ball (0 : E) R')ᶜ, df x t ∂μ| +
              |∫ x in (closedBall (0 : E) (n : ℝ))ᶜ, df x t ∂μ| := abs_sub _ _
        _ ≤ ε / 4 + ε / 4 :=
            add_le_add (le_of_lt (hball_df R' hAR' t ht)) (htail_df _ (hAR'.trans hRn) t ht)
        _ = ε / 2 := by ring
    have hη_deriv : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ ∫ x in K, f x s ∂μ) (∫ x in K, df x t ∂μ) (Icc a b) t := by
      intro t ht
      refine hasDerivWithinAt_setIntegral_of_isCompact hK hab ?_ ?_ ?_ ht
      · intro s hs
        have hpair : ContinuousOn (fun x : E ↦ (x, s)) K :=
          (continuous_id.prodMk continuous_const).continuousOn
        exact hf_cont.comp hpair (fun x _ ↦ ⟨mem_univ x, hs⟩)
      · exact hdf_cont.mono (prod_mono (subset_univ K) Subset.rfl)
      · intro x _ s hs
        exact hderiv x s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hη_deriv hK_df (convex_Icc a b) hy₀ hy
    have hq_eq :
        ∫ x in K, q x ∂μ =
          (y - y₀)⁻¹ * ((∫ x in K, f x y ∂μ) - (∫ x in K, f x y₀ ∂μ)) := by
      dsimp [q]
      rw [integral_const_mul,
        integral_sub (hf_int y hy).integrableOn (hf_int y₀ hy₀).integrableOn]
    rw [hq_eq, abs_mul, abs_inv]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hsub_ne : y - y₀ ≠ 0 := sub_ne_zero.mpr hy_ne
    have habs_pos : 0 < |y - y₀| := abs_pos.mpr hsub_ne
    rw [inv_mul_le_iff₀ habs_pos]
    linarith
  have htendsto_q :
      Tendsto (fun n : ℕ ↦ ∫ x in closedBall (0 : E) (n : ℝ) \ ball (0 : E) R', q x ∂μ)
        atTop (𝓝 (∫ x in (ball (0 : E) R')ᶜ, q x ∂μ)) := by
    have htail_lim := tendsto_setIntegral_compl_closedBall_nat (μ := μ) hq_int
    have hev : ∀ᶠ n : ℕ in atTop,
        ∫ x in closedBall (0 : E) (n : ℝ) \ ball (0 : E) R', q x ∂μ =
          (∫ x in (ball (0 : E) R')ᶜ, q x ∂μ) -
            (∫ x in (closedBall (0 : E) (n : ℝ))ᶜ, q x ∂μ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt R'
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hRn : R' < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      set K : Set E := closedBall (0 : E) (n : ℝ) \ ball (0 : E) R'
      have hsplit_set : (ball (0 : E) R')ᶜ = K ∪ (closedBall (0 : E) (n : ℝ))ᶜ := by
        ext x
        simp only [K, mem_compl_iff, mem_ball, mem_closedBall, mem_union, Set.mem_sdiff]
        constructor
        · intro hx
          by_cases hxn : dist x 0 ≤ (n : ℝ)
          · exact Or.inl ⟨hxn, hx⟩
          · exact Or.inr hxn
        · rintro (⟨_, hx⟩ | hx)
          · exact hx
          · exact fun hlt ↦ hx (le_of_lt (hlt.trans hRn))
      have hdisj : Disjoint K (closedBall (0 : E) (n : ℝ))ᶜ := by
        rw [disjoint_left]
        intro x hxK hxn
        exact hxn hxK.1
      have hunion := setIntegral_union hdisj isClosed_closedBall.isOpen_compl.measurableSet
        (hq_int.integrableOn (s := K)) (hq_int.integrableOn (s := (closedBall (0 : E) (n : ℝ))ᶜ))
      rw [← hsplit_set] at hunion
      linarith
    have hsub_lim :=
      (tendsto_const_nhds (x := ∫ x in (ball (0 : E) R')ᶜ, q x ∂μ)).sub htail_lim
    rw [sub_zero] at hsub_lim
    exact hsub_lim.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim_norm := htendsto_q.norm
  rw [Real.norm_eq_abs] at hlim_norm
  exact le_of_tendsto hlim_norm (hann_bound.mono fun n hn ↦ by simpa [Real.norm_eq_abs] using hn)

/-- **Theorem 4.2**: Let $E$ be a finite-dimensional real normed
space equipped with a locally finite Borel measure $\mu$, let $a < b$, and suppose
$f, \partial_y f : E \to \mathbb{R} \to \mathbb{R}$ satisfy:
1. $f$ and $\partial_y f$ are jointly continuous on $E \times [a, b]$;
2. $t \mapsto f(x, t)$ has derivative $\partial_y f(x, y)$ within $[a, b]$ at every $y \in [a, b]$
   and $x \in E$;
3. $x \mapsto f(x, y)$ and $x \mapsto \partial_y f(x, y)$ are $\mu$-integrable for every
   $y \in [a, b]$;
4. $\int_E \partial_y f(x, y) \, d\mu(x)$ converges uniformly in $y \in [a, b]$ in the sense that
   $\sup_{y \in [a, b]} \left|\int_{B(0, R)^c} \partial_y f(x, y) \, d\mu(x)\right| \to 0$ as
   $R \to \infty$.

Then $y \mapsto \int_E f(x, y) \, d\mu(x)$ is differentiable within $[a, b]$ at every
$y_0 \in [a, b]$ with derivative $\int_E \partial_y f(x, y_0) \, d\mu(x)$. -/
theorem hasDerivWithinAt_integral_of_tendstoUniformly
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {a b : ℝ} (hab : a < b)
    {f df : E → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc a b))
    (hdf_cont : ContinuousOn (Function.uncurry df) (univ ×ˢ Icc a b))
    (hderiv : ∀ x : E, ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun t ↦ f x t) (df x y) (Icc a b) y)
    (hf_int : ∀ y ∈ Icc a b, Integrable (fun x ↦ f x y) μ)
    (hdf_int : ∀ y ∈ Icc a b, Integrable (fun x ↦ df x y) μ)
    (hdf_unif : ∀ ε > 0, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ R : ℝ, A₀ < R → ∀ y ∈ Icc a b,
      |∫ x in (ball (0 : E) R)ᶜ, df x y ∂μ| < ε)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ ∫ x, f x y ∂μ) (∫ x, df x y₀ ∂μ) (Icc a b) y₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨A₀, _, hA₀⟩ := hdf_unif (ε / 4) (by linarith)
  have htail_df : ∀ R' : ℝ, A₀ < R' → ∀ y ∈ Icc a b,
      |∫ x in (closedBall (0 : E) R')ᶜ, df x y ∂μ| ≤ ε / 4 := by
    intro R' hR' y hy
    refine abs_setIntegral_compl_closedBall_le (hdf_int y hy) fun R'' hR'' ↦ ?_
    exact hA₀ R'' (hR'.trans hR'') y hy
  set R : ℝ := A₀ + 1
  have hAR : A₀ < R := by linarith
  set K : Set E := closedBall (0 : E) R
  have hK : IsCompact K := isCompact_closedBall (0 : E) R
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet
  have hK_deriv :
      HasDerivWithinAt (fun y ↦ ∫ x in K, f x y ∂μ) (∫ x in K, df x y₀ ∂μ) (Icc a b) y₀ := by
    refine hasDerivWithinAt_setIntegral_of_isCompact hK hab ?_ ?_ ?_ hy₀
    · intro y hy
      have hpair : ContinuousOn (fun x : E ↦ (x, y)) K :=
        (continuous_id.prodMk continuous_const).continuousOn
      exact hf_cont.comp hpair (fun x _ ↦ ⟨mem_univ x, hy⟩)
    · exact hdf_cont.mono (prod_mono (subset_univ K) Subset.rfl)
    · intro x _ y hy
      exact hderiv x y hy
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hK_deriv
  obtain ⟨δ, hδ_pos, hδ⟩ := hK_deriv (ε / 6) (by linarith)
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  rcases hy with ⟨hy_Icc, hy_ne⟩
  let q : E → ℝ := fun x ↦ (y - y₀)⁻¹ * (f x y - f x y₀)
  have hq_int : Integrable q μ := ((hf_int y hy_Icc).sub (hf_int y₀ hy₀)).const_mul _
  have hslope_K :
      slope (fun t ↦ ∫ x in K, f x t ∂μ) y₀ y = ∫ x in K, q x ∂μ := by
    rw [slope_def_field, div_eq_inv_mul]
    dsimp [q]
    rw [integral_const_mul,
      integral_sub (hf_int y hy_Icc).integrableOn (hf_int y₀ hy₀).integrableOn]
  have hslope_full :
      slope (fun t ↦ ∫ x, f x t ∂μ) y₀ y = (∫ x in K, q x ∂μ) + (∫ x in Kᶜ, q x ∂μ) := by
    rw [slope_def_field, div_eq_inv_mul]
    have hq_eq :
        (y - y₀)⁻¹ * ((∫ x, f x y ∂μ) - (∫ x, f x y₀ ∂μ)) = ∫ x, q x ∂μ := by
      dsimp [q]
      rw [integral_const_mul, integral_sub (hf_int y hy_Icc) (hf_int y₀ hy₀)]
    rw [hq_eq, ← integral_add_compl hK_meas hq_int]
  have hdf_full :
      ∫ x, df x y₀ ∂μ = (∫ x in K, df x y₀ ∂μ) + (∫ x in Kᶜ, df x y₀ ∂μ) :=
    (integral_add_compl hK_meas (hdf_int y₀ hy₀)).symm
  have h1 : |∫ x in K, q x ∂μ - ∫ x in K, df x y₀ ∂μ| < ε / 6 := by
    have h := hδ ⟨hy_Icc, hy_ne⟩ hdist
    rwa [Real.dist_eq, hslope_K] at h
  have h2 : |∫ x in Kᶜ, q x ∂μ| ≤ 7 * ε / 12 := by
    refine abs_setIntegral_compl_closedBall_le hq_int fun R' hR' ↦ ?_
    have hle := abs_setIntegral_compl_ball_quotient_le hab hf_cont hdf_cont hderiv hf_int hdf_int
      (hAR.trans hR') hA₀ htail_df hy₀ hy_Icc hy_ne
    linarith
  have h3 : |∫ x in Kᶜ, df x y₀ ∂μ| ≤ ε / 4 := htail_df R hAR y₀ hy₀
  rw [Real.dist_eq, hslope_full, hdf_full]
  have hrearr :
      ((∫ x in K, q x ∂μ) + (∫ x in Kᶜ, q x ∂μ)) -
        ((∫ x in K, df x y₀ ∂μ) + (∫ x in Kᶜ, df x y₀ ∂μ)) =
      ((∫ x in K, q x ∂μ) - (∫ x in K, df x y₀ ∂μ)) +
        (∫ x in Kᶜ, q x ∂μ) - (∫ x in Kᶜ, df x y₀ ∂μ) := by
    ring
  rw [hrearr]
  calc
    |((∫ x in K, q x ∂μ) - (∫ x in K, df x y₀ ∂μ)) +
        (∫ x in Kᶜ, q x ∂μ) - (∫ x in Kᶜ, df x y₀ ∂μ)|
      ≤ |((∫ x in K, q x ∂μ) - (∫ x in K, df x y₀ ∂μ)) + (∫ x in Kᶜ, q x ∂μ)| +
          |∫ x in Kᶜ, df x y₀ ∂μ| := abs_sub _ _
    _ ≤ (|∫ x in K, q x ∂μ - ∫ x in K, df x y₀ ∂μ| + |∫ x in Kᶜ, q x ∂μ|) +
          |∫ x in Kᶜ, df x y₀ ∂μ| := by
        gcongr
        exact abs_add_le _ _
    _ < ε / 6 + 7 * ε / 12 + ε / 4 := by linarith
    _ = ε := by ring

end Papers.arxiv_2607_07094
