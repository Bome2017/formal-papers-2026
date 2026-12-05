module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2610_21231.GenVariance

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Divergence Functional $\Theta_{p, W}$ and Concavity

This module formalizes the finite-alphabet positive-PMF divergence formula, posterior PMFs, and
the conditional $f$-divergence difference functional $\Theta_{p, W}$ (Lemma 4) for *On the
Subadditivity of Mutual $f$-Information* (`arXiv:2610.21231v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21231.fDiv_PMF_eq_ofReal_sum_of_pos`,
  `Papers.arxiv_2610_21231.posteriorPMF`,
  `Papers.arxiv_2610_21231.thetaFunctional`,
  `Papers.arxiv_2610_21231.thetaFunctional_eq_fDiv`,
  `Papers.arxiv_2610_21231.concaveOn_thetaFunctional`,
  `Papers.arxiv_2610_21231.concaveOn_thetaFunctional_of_thm1`.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  `\label{yhn:1}`, `\label{lemma4}` (Lemma 4 in Appendix `\label{app:mutual-f-subadditivity}`).

## Formalization Notes

None.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

private lemma convex_posSimplex (α : Type*) [Fintype α] :
    Convex ℝ {q : α → ℝ | (∀ x, 0 < q x) ∧ ∑ x, q x = 1} := by
  rintro q₀ ⟨hq₀_pos, hq₀_sum⟩ q₁ ⟨hq₁_pos, hq₁_sum⟩ a b ha hb hab
  refine ⟨fun x ↦ ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hq₀_sum, hq₁_sum, hab]⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hq₁_pos x
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hq₀_pos x)) (mul_nonneg hb (hq₁_pos x).le)

private lemma contDiffOn_two_hasDerivAt {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ioi 0))
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt g (deriv g y) y ∧ HasDerivAt (deriv g) (deriv (deriv g) y) y :=
  ⟨((hg.differentiableOn (by norm_num) y hy).differentiableAt
      (isOpen_Ioi.mem_nhds hy)).hasDerivAt,
    (((hg.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
      (by norm_num) y hy).differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt⟩

/-! ### Conditional divergence functional $\Theta_{p, W}(r)$ and concavity -/

section ThetaFunctional

/-- Conditional $f$-divergence difference functional
$\Theta_{p, W}(r) = \sum_y r_Y(y)\,D_f(r_{X \mid y} \Vert p) - D_f(r \Vert p)$ for positive
reference weights `p`, channel `W`, and input weights `r`. -/
noncomputable def thetaFunctional (f : ℝ → ℝ) {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (W : α → β → ℝ) (r : α → ℝ) : ℝ :=
  (∑ y : β, (∑ x : α, r x * W x y) *
    (∑ x : α, p x * f ((r x * W x y / (∑ x' : α, r x' * W x' y)) / p x))) -
    ∑ x : α, p x * f (r x / p x)

/-- Unapplied definitional unfolding of `thetaFunctional`. -/
theorem thetaFunctional_def (f : ℝ → ℝ) {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (W : α → β → ℝ) :
    thetaFunctional f p W =
      fun r ↦ (∑ y : β, (∑ x : α, r x * W x y) *
        (∑ x : α, p x * f ((r x * W x y / (∑ x' : α, r x' * W x' y)) / p x))) -
        ∑ x : α, p x * f (r x / p x) := by
  rfl

/-- Pointwise evaluation of `thetaFunctional`. -/
@[simp]
theorem thetaFunctional_apply (f : ℝ → ℝ) {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (W : α → β → ℝ) (r : α → ℝ) :
    thetaFunctional f p W r =
      (∑ y : β, (∑ x : α, r x * W x y) *
        (∑ x : α, p x * f ((r x * W x y / (∑ x' : α, r x' * W x' y)) / p x))) -
        ∑ x : α, p x * f (r x / p x) := by
  rfl

/-- Real finite-sum formula for `InformationTheory.fDiv` between strictly positive `PMF`s on a
finite alphabet. -/
theorem fDiv_PMF_eq_ofReal_sum_of_pos {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p q : PMF α) (hp : ∀ x, p x ≠ 0) (hq : ∀ x, q x ≠ 0) :
    InformationTheory.fDiv f p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ x : α, (q x).toReal * f ((p x).toReal / (q x).toReal)) := by
  have hac : p.toMeasure ≪ q.toMeasure :=
    pmf_absolutelyContinuous_of_zero fun x hqx ↦ absurd hqx (hq x)
  set a : ℝ := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t :=
    fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hac, lintegral_fintype]
  have hterm_nn : ∀ x : α, 0 ≤ (q x).toReal * (f ((p x).toReal / (q x).toReal) -
      a * ((p x).toReal / (q x).toReal - 1)) := fun x ↦
    mul_nonneg (ENNReal.toReal_pos (hq x) (q.apply_ne_top x)).le
      (sub_nonneg.mpr (ha _ (div_pos (ENNReal.toReal_pos (hp x) (p.apply_ne_top x))
        (ENNReal.toReal_pos (hq x) (q.apply_ne_top x)))))
  have hpt : ∀ x : α,
      InformationTheory.fDivShifted f a (p.toMeasure.rnDeriv q.toMeasure x).toReal *
          q.toMeasure {x} =
        ENNReal.ofReal ((q x).toReal * (f ((p x).toReal / (q x).toReal) -
          a * ((p x).toReal / (q x).toReal - 1))) := fun x ↦ by
    have hq_meas : q.toMeasure {x} = q x :=
      PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)
    have hp_meas : p.toMeasure {x} = p x :=
      PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)
    have hq_ne : q.toMeasure {x} ≠ 0 := by rw [hq_meas]; exact hq x
    rw [Measure.rnDeriv_eq_measure_singleton_div hq_ne (measure_ne_top q.toMeasure _),
      hp_meas, hq_meas, ENNReal.toReal_div]
    have hq_pos := ENNReal.toReal_pos (hq x) (q.apply_ne_top x)
    rw [InformationTheory.fDivShifted_of_pos f a
      (div_pos (ENNReal.toReal_pos (hp x) (p.apply_ne_top x)) hq_pos)]
    nth_rw 3 [(ENNReal.ofReal_toReal (q.apply_ne_top x)).symm]
    rw [← ENNReal.ofReal_mul' hq_pos.le]; congr 1; ring
  simp_rw [hpt]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hterm_nn x]
  congr 1
  have hlin : ∀ x : α, (q x).toReal * (f ((p x).toReal / (q x).toReal) -
        a * ((p x).toReal / (q x).toReal - 1)) =
      (q x).toReal * f ((p x).toReal / (q x).toReal) - a * ((p x).toReal - (q x).toReal) :=
    fun x ↦ by field_simp [(ENNReal.toReal_pos (hq x) (q.apply_ne_top x)).ne']
  rw [Finset.sum_congr rfl fun x _ ↦ hlin x, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, p.sum_toReal_eq_one, q.sum_toReal_eq_one, sub_self, mul_zero,
    sub_zero]

private lemma sum_pos_fDiv_nonneg {α : Type*} [Fintype α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p q : α → ℝ) (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) :
    0 ≤ ∑ x : α, q x * f (p x / q x) := by
  set a : ℝ := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  have hnn : 0 ≤ ∑ x : α, q x * (f (p x / q x) - a * (p x / q x - 1)) := Finset.sum_nonneg
    fun x _ ↦ mul_nonneg (hq x).le (sub_nonneg.mpr (ha _ (div_pos (hp x) (hq x))))
  have heq : (∑ x : α, q x * (f (p x / q x) - a * (p x / q x - 1))) =
      ∑ x : α, q x * f (p x / q x) := by
    have hlin : ∀ x : α, q x * (f (p x / q x) - a * (p x / q x - 1)) =
        q x * f (p x / q x) - a * (p x - q x) := fun x ↦ by field_simp [(hq x).ne']
    rw [Finset.sum_congr rfl fun x _ ↦ hlin x, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hp1, hq1, sub_self, mul_zero, sub_zero]
  linarith

private lemma posteriorPMF_sum {α β : Type*} [Fintype α] (r : PMF α) (W : α → PMF β)
    (hr : ∀ x, r x ≠ 0) (hW : ∀ x y, W x y ≠ 0) (y : β) :
    ∑ x : α, (r x * W x y) * (∑ x' : α, r x' * W x' y)⁻¹ = 1 := by
  have hne : Nonempty α := by by_contra! hemp; have h1 := r.tsum_coe; simp at h1
  obtain ⟨x₀⟩ := hne
  have hsum_ne_zero : ∑ x' : α, r x' * W x' y ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (pos_iff_ne_zero.mpr (mul_ne_zero (hr x₀) (hW x₀ y)))
    (Finset.single_le_sum (f := fun x ↦ r x * W x y) (fun _ _ ↦ zero_le) (Finset.mem_univ x₀)))
  have hsum_ne_top : ∑ x' : α, r x' * W x' y ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun x' _ ↦
      ENNReal.mul_ne_top (r.apply_ne_top x') ((W x').apply_ne_top y)
  rw [← Finset.sum_mul, ENNReal.mul_inv_cancel hsum_ne_zero hsum_ne_top]

/-- Posterior distribution `r_{X | y}` induced by a strictly positive prior `r : PMF α` and a
strictly positive transition channel `W : α → PMF β`. -/
noncomputable def posteriorPMF {α β : Type*} [Fintype α] (r : PMF α) (W : α → PMF β)
    (hr : ∀ x, r x ≠ 0) (hW : ∀ x y, W x y ≠ 0) (y : β) : PMF α :=
  PMF.ofFintype (fun x ↦ (r x * W x y) * (∑ x' : α, r x' * W x' y)⁻¹)
    (posteriorPMF_sum r W hr hW y)

/-- Pointwise evaluation of `posteriorPMF`. -/
@[simp]
theorem posteriorPMF_apply {α β : Type*} [Fintype α] (r : PMF α) (W : α → PMF β)
    (hr : ∀ x, r x ≠ 0) (hW : ∀ x y, W x y ≠ 0) (y : β) (x : α) :
    posteriorPMF r W hr hW y x = (r x * W x y) * (∑ x' : α, r x' * W x' y)⁻¹ := by
  rfl

/-- Bridge identifying `thetaFunctional` on strictly positive finite-alphabet `PMF`s and channels
with the exact `InformationTheory.fDiv` expression
$\sum_y r_Y(y)\,D_f(r_{X \mid y} \Vert p) - D_f(r \Vert p)$. -/
theorem thetaFunctional_eq_fDiv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p r : PMF α) (W : α → PMF β)
    (hp : ∀ x, p x ≠ 0) (hr : ∀ x, r x ≠ 0) (hW : ∀ x y, W x y ≠ 0) :
    thetaFunctional f (fun x ↦ (p x).toReal) (fun x y ↦ (W x y).toReal)
        (fun x ↦ (r x).toReal) =
      (∑ y : β, (∑ x : α, (r x).toReal * (W x y).toReal) *
        (InformationTheory.fDiv f
          (posteriorPMF r W hr hW y).toMeasure p.toMeasure).toReal) -
      (InformationTheory.fDiv f r.toMeasure p.toMeasure).toReal := by
  rw [thetaFunctional_apply]
  have hp_pos : ∀ x, 0 < (p x).toReal := fun x ↦ ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
  have hr_pos : ∀ x, 0 < (r x).toReal := fun x ↦ ENNReal.toReal_pos (hr x) (r.apply_ne_top x)
  rw [fDiv_PMF_eq_ofReal_sum_of_pos hf hf1 r p hr hp,
    ENNReal.toReal_ofReal (sum_pos_fDiv_nonneg hf hf1 _ _ hr_pos r.sum_toReal_eq_one
      hp_pos p.sum_toReal_eq_one)]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
  let rCond : PMF α := posteriorPMF r W hr hW y
  have hden_ne_top : ∑ x' : α, r x' * W x' y ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun x' _ ↦
      ENNReal.mul_ne_top (r.apply_ne_top x') ((W x').apply_ne_top y)
  have hrCond_ne : ∀ x, rCond x ≠ 0 := fun x ↦ by
    simp only [rCond, posteriorPMF_apply]
    exact mul_ne_zero (mul_ne_zero (hr x) (hW x y)) (ENNReal.inv_ne_zero.mpr hden_ne_top)
  have hrCond_toReal : ∀ x, (rCond x).toReal =
      (r x).toReal * (W x y).toReal / ∑ x' : α, (r x').toReal * (W x' y).toReal := fun x ↦ by
    simp only [rCond, posteriorPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    rw [ENNReal.toReal_sum fun x' _ ↦
      ENNReal.mul_ne_top (r.apply_ne_top x') ((W x').apply_ne_top y)]
    simp_rw [ENNReal.toReal_mul]
  rw [fDiv_PMF_eq_ofReal_sum_of_pos hf hf1 rCond p hrCond_ne hp,
    ENNReal.toReal_ofReal (sum_pos_fDiv_nonneg hf hf1 _ _
      (fun x ↦ ENNReal.toReal_pos (hrCond_ne x) (rCond.apply_ne_top x)) rCond.sum_toReal_eq_one
      hp_pos p.sum_toReal_eq_one)]
  exact (Finset.sum_congr rfl fun x _ ↦ by rw [hrCond_toReal x]).symm

private lemma hasDerivAt2_perspective {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {px : ℝ} (hpx : 0 < px) (a₀ a' b₀ b' : ℝ) {t : ℝ}
    (ha_pos : 0 < a₀ + t * a') (hb_pos : 0 < b₀ + t * b') :
    let z : ℝ → ℝ := fun s ↦ (a₀ + s * a') / ((b₀ + s * b') * px)
    HasDerivAt (fun s ↦ (b₀ + s * b') * f (z s))
        (b' * f (z t) + deriv f (z t) * (a' / px - b' * z t)) t ∧
      HasDerivAt (fun s ↦ b' * f (z s) + deriv f (z s) * (a' / px - b' * z s))
        ((b₀ + t * b') * deriv (deriv f) (z t) *
          ((a' / px - b' * z t) / (b₀ + t * b')) ^ 2) t := by
  intro z
  obtain ⟨hdf, hddf⟩ := contDiffOn_two_hasDerivAt hf (div_pos ha_pos (mul_pos hb_pos hpx))
  have ha_d : HasDerivAt (fun s ↦ a₀ + s * a') a' t := by
    simpa using ((hasDerivAt_id t).mul_const a').const_add a₀
  have hb_d : HasDerivAt (fun s ↦ b₀ + s * b') b' t := by
    simpa using ((hasDerivAt_id t).mul_const b').const_add b₀
  have hz_d : HasDerivAt z ((a' / px - b' * z t) / (b₀ + t * b')) t := by
    refine (ha_d.fun_div (hb_d.mul_const px) (mul_pos hb_pos hpx).ne').congr_deriv ?_
    dsimp [z]; field_simp [hb_pos.ne', hpx.ne']
  have hfz : HasDerivAt (fun s ↦ f (z s))
      (deriv f (z t) * ((a' / px - b' * z t) / (b₀ + t * b'))) t := hdf.comp t hz_d
  have hdfz : HasDerivAt (fun s ↦ deriv f (z s))
      (deriv (deriv f) (z t) * ((a' / px - b' * z t) / (b₀ + t * b'))) t :=
    hddf.comp (h₂ := deriv f) t hz_d
  have hsub_d : HasDerivAt (fun s ↦ a' / px - b' * z s)
      (-(b' * ((a' / px - b' * z t) / (b₀ + t * b')))) t := by
    simpa using (hasDerivAt_const t (a' / px)).fun_sub (hz_d.const_mul b')
  refine ⟨(hb_d.fun_mul hfz).congr_deriv
      (by rw [mul_left_comm, mul_div_cancel₀ _ hb_pos.ne']),
    ((hfz.const_mul b').fun_add (hdfz.fun_mul hsub_d)).congr_deriv ?_⟩
  field_simp [hb_pos.ne']; ring

/-- **Concavity of $\Theta_{p, W}$ from concavity of $\mathcal{L}_{u, p}$**: if `f` is $C^2$ on
`(0, ∞)`, `p` lies in the positive probability simplex, `W` is a strictly positive stochastic
matrix, and `genVarianceFunctional (fun x ↦ x ^ 2 * deriv (deriv f) x) u p` is concave on the
positive probability simplex for every `u : α → ℝ`, then `thetaFunctional f p W` is concave on
the positive probability simplex. -/
theorem concaveOn_thetaFunctional {f : ℝ → ℝ} {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (W : α → β → ℝ)
    (hp_pos : ∀ x, 0 < p x) (_hp_sum : ∑ x, p x = 1)
    (hW_pos : ∀ x y, 0 < W x y) (hW_sum : ∀ x, ∑ y, W x y = 1)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hL_conc : ∀ u : α → ℝ,
      ConcaveOn ℝ {q : α → ℝ | (∀ x, 0 < q x) ∧ ∑ x, q x = 1}
        (genVarianceFunctional (fun x ↦ x ^ 2 * deriv (deriv f) x) u p)) :
    ConcaveOn ℝ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1}
      (thetaFunctional f p W) := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 * deriv (deriv f) x
  refine ⟨convex_posSimplex α, ?_⟩
  rintro r₀ hr₀ r₁ hr₁ a b ha hb hab
  have hne_α : Nonempty α := by by_contra! hemp; have h1 := hr₀.2; simp at h1
  let v : α → ℝ := fun x ↦ r₁ x - r₀ x
  have hv_sum : ∑ x : α, v x = 0 := by simp [v, Finset.sum_sub_distrib, hr₁.2, hr₀.2]
  let rt : ℝ → α → ℝ := fun t x ↦ (1 - t) * r₀ x + t * r₁ x
  have hrt_eq : ∀ t x, rt t x = r₀ x + t * v x := fun t x ↦ by dsimp [rt, v]; ring
  have hrt_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      rt t ∈ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1} :=
    fun t ht ↦ convex_posSimplex α hr₀ hr₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let rYt : ℝ → β → ℝ := fun t y ↦ ∑ x : α, rt t x * W x y
  let vY : β → ℝ := fun y ↦ ∑ x : α, v x * W x y
  have hrYt_eq : ∀ t y, rYt t y = rYt 0 y + t * vY y := fun t y ↦ by
    simp only [rYt, vY, hrt_eq, zero_mul, add_zero]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hrYt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : β, 0 < rYt t y := fun t ht y ↦ by
    obtain ⟨x₀⟩ := hne_α
    exact lt_of_lt_of_le (mul_pos ((hrt_mem t ht).1 x₀) (hW_pos x₀ y))
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg ((hrt_mem t ht).1 x).le (hW_pos x y).le)
        (Finset.mem_univ x₀))
  let zY : ℝ → α → β → ℝ := fun t x y ↦ (rt t x * W x y / rYt t y) / p x
  let ψ : ℝ → ℝ := fun t ↦ thetaFunctional f p W (rt t)
  let ψ1 : ℝ → ℝ := fun t ↦ (∑ y : β, ∑ x : α, p x * (vY y * f (zY t x y) +
    deriv f (zY t x y) * ((v x * W x y) / p x - vY y * zY t x y))) -
    ∑ x : α, p x * (deriv f (rt t x / p x) * (v x / p x))
  let ψ2 : ℝ → ℝ := fun t ↦ (∑ y : β, ∑ x : α, p x * (rYt t y * deriv (deriv f) (zY t x y) *
    (((v x * W x y) / p x - vY y * zY t x y) / rYt t y) ^ 2)) -
    ∑ x : α, p x * (deriv (deriv f) (rt t x / p x) * (v x / p x) ^ 2)
  have hψ_eq : ∀ t : ℝ, ψ t = (∑ y : β, ∑ x : α, p x * (rYt t y * f (zY t x y))) -
      ∑ x : α, p x * ((1 + t * 0) * f (rt t x / ((1 + t * 0) * p x))) := fun t ↦ by
    dsimp only [ψ, thetaFunctional, rYt, zY]; simp only [mul_zero, add_zero, one_mul]; congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    dsimp only [ψ, thetaFunctional]
    refine ContinuousOn.sub (continuousOn_finsetSum Finset.univ fun y _ ↦ ?_)
      (continuousOn_finsetSum Finset.univ fun x _ ↦ continuousOn_const.mul
        (hf_c2.continuousOn.comp (by dsimp only [rt]; fun_prop)
          fun t ht ↦ div_pos ((hrt_mem t ht).1 x) (hp_pos x)))
    have hb_cont : ContinuousOn (fun t ↦ ∑ x : α, rt t x * W x y) (Set.Icc 0 1) := by
      dsimp only [rt]; fun_prop
    refine hb_cont.mul (continuousOn_finsetSum Finset.univ fun x _ ↦ continuousOn_const.mul
      (hf_c2.continuousOn.comp ((ContinuousOn.div (by dsimp only [rt]; fun_prop) hb_cont
        fun t ht ↦ (hrYt_pos t ht y).ne').div_const (p x)) fun t ht ↦
        div_pos (div_pos (mul_pos ((hrt_mem t ht).1 x) (hW_pos x y)) (hrYt_pos t ht y))
          (hp_pos x)))
  have hψ_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ1 t) t ∧ HasDerivAt ψ1 (ψ2 t) t := by
    intro t ht; have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hpersp1 : ∀ (y : β) (x : α),
        HasDerivAt (fun s ↦ p x * (rYt s y * f (zY s x y)))
          (p x * (vY y * f (zY t x y) +
            deriv f (zY t x y) * ((v x * W x y) / p x - vY y * zY t x y))) t ∧
        HasDerivAt (fun s ↦ p x * (vY y * f (zY s x y) +
            deriv f (zY s x y) * ((v x * W x y) / p x - vY y * zY s x y)))
          (p x * (rYt t y * deriv (deriv f) (zY t x y) *
            (((v x * W x y) / p x - vY y * zY t x y) / rYt t y) ^ 2)) t := fun y x ↦ by
      have ha_eq : ∀ s, rt s x * W x y = r₀ x * W x y + s * (v x * W x y) := fun s ↦ by
        rw [hrt_eq]; ring
      have hz_eq : ∀ s, zY s x y =
          (r₀ x * W x y + s * (v x * W x y)) / ((rYt 0 y + s * vY y) * p x) := fun s ↦ by
        dsimp [zY]; rw [ha_eq s, hrYt_eq s y, div_div]
      obtain ⟨hd1, hd2⟩ := hasDerivAt2_perspective hf_c2 (hp_pos x) (r₀ x * W x y) (v x * W x y)
        (rYt 0 y) (vY y) (by rw [← ha_eq t]; exact mul_pos ((hrt_mem t ht_cc).1 x) (hW_pos x y))
        (by rw [← hrYt_eq t y]; exact hrYt_pos t ht_cc y)
      simp_rw [← hz_eq, ← hrYt_eq] at hd1 hd2
      exact ⟨hd1.const_mul (p x), hd2.const_mul (p x)⟩
    have hpersp2 : ∀ x : α,
        HasDerivAt (fun s ↦ p x * ((1 + s * 0) * f (rt s x / ((1 + s * 0) * p x))))
          (p x * (deriv f (rt t x / p x) * (v x / p x))) t ∧
        HasDerivAt (fun s ↦ p x * (deriv f (rt s x / p x) * (v x / p x)))
          (p x * (deriv (deriv f) (rt t x / p x) * (v x / p x) ^ 2)) t := fun x ↦ by
      obtain ⟨hd1, hd2⟩ := hasDerivAt2_perspective hf_c2 (hp_pos x) (r₀ x) (v x) 1 0
        (by rw [← hrt_eq t x]; exact (hrt_mem t ht_cc).1 x) (by norm_num)
      simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, div_one] at hd1 hd2
      simp_rw [← hrt_eq] at hd1 hd2
      exact ⟨hd1.const_mul (p x) |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp only [mul_zero, add_zero, one_mul]),
        hd2.const_mul (p x)⟩
    have hd_sum1 : HasDerivAt (fun s ↦ (∑ y : β, ∑ x : α, p x * (rYt s y * f (zY s x y))) -
        ∑ x : α, p x * ((1 + s * 0) * f (rt s x / ((1 + s * 0) * p x)))) (ψ1 t) t :=
      (HasDerivAt.fun_sum fun y _ ↦ HasDerivAt.fun_sum fun x _ ↦
        (hpersp1 y x).1).fun_sub (HasDerivAt.fun_sum fun x _ ↦ (hpersp2 x).1)
    have hd_sum2 : HasDerivAt ψ1 (ψ2 t) t :=
      (HasDerivAt.fun_sum fun y _ ↦ HasDerivAt.fun_sum fun x _ ↦
        (hpersp1 y x).2).fun_sub (HasDerivAt.fun_sum fun x _ ↦ (hpersp2 x).2)
    exact ⟨hd_sum1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hψ_eq s), hd_sum2⟩
  have hψ2_nonpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ψ2 t ≤ 0 := by
    intro t ht; have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    let βX : α → ℝ := fun x ↦ v x / rt t x
    let qY : β → α → ℝ := fun y x ↦ rt t x * W x y / rYt t y
    have hqY_mem : ∀ y : β, qY y ∈ {q : α → ℝ | (∀ x, 0 < q x) ∧ ∑ x, q x = 1} := fun y ↦
      ⟨fun x ↦ div_pos (mul_pos ((hrt_mem t ht_cc).1 x) (hW_pos x y)) (hrYt_pos t ht_cc y),
        by dsimp only [qY]; rw [← Finset.sum_div, div_self (hrYt_pos t ht_cc y).ne']⟩
    have hrYt_sum : ∑ y : β, rYt t y = 1 := by
      dsimp only [rYt]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hW_sum, mul_one]
      exact (hrt_mem t ht_cc).2
    have hqY_bary : (∑ y : β, rYt t y • qY y) = rt t := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, qY]
      simp_rw [fun y : β ↦ mul_div_cancel₀ (rt t x * W x y) (hrYt_pos t ht_cc y).ne',
        ← Finset.mul_sum, hW_sum x, mul_one]
    have hβ_mean : ∑ x' : α, rt t x' * βX x' = 0 := by
      simp_rw [show ∀ x' : α, rt t x' * βX x' = v x' from fun x' ↦
        mul_div_cancel₀ (v x') ((hrt_mem t ht_cc).1 x').ne', hv_sum]
    have hψ2_id : ψ2 t = (∑ y : β, rYt t y * genVarianceFunctional g βX p (qY y)) -
        genVarianceFunctional g βX p (rt t) := by
      dsimp only [ψ2]; congr 1
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [genVarianceFunctional_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hmean_y : ∑ x' : α, qY y x' * βX x' = vY y / rYt t y := by
          have hmul : ∀ x' : α, qY y x' * βX x' = (v x' * W x' y) / rYt t y := fun x' ↦ by
            dsimp only [qY, βX]
            field_simp [((hrt_mem t ht_cc).1 x').ne', (hrYt_pos t ht_cc y).ne']
          simp_rw [hmul, ← Finset.sum_div]; rfl
        rw [hmean_y]; dsimp only [g, zY, qY, βX]
        field_simp [(hp_pos x).ne', ((hrt_mem t ht_cc).1 x).ne', (hrYt_pos t ht_cc y).ne']
      · rw [genVarianceFunctional_apply, hβ_mean]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only [g, βX]
        field_simp [(hp_pos x).ne', ((hrt_mem t ht_cc).1 x).ne']; ring
    rw [hψ2_id]
    have hjensen := (hL_conc βX).le_map_sum (t := Finset.univ) (w := fun y ↦ rYt t y) (p := qY)
      (fun y _ ↦ (hrYt_pos t ht_cc y).le) hrYt_sum (fun y _ ↦ hqY_mem y)
    simp only [smul_eq_mul] at hjensen; rw [hqY_bary] at hjensen; linarith
  have hi : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  have h1d := (concaveOn_of_hasDerivWithinAt2_nonpos (f' := ψ1) (f'' := ψ2) (convex_Icc 0 1)
    hψ_cont (fun t ht ↦ (hψ_d t (hi ▸ ht)).1.hasDerivWithinAt)
    (fun t ht ↦ (hψ_d t (hi ▸ ht)).2.hasDerivWithinAt)
    (fun t ht ↦ hψ2_nonpos t (hi ▸ ht))).2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h1d
  have hψ0 : ψ 0 = thetaFunctional f p W r₀ := by dsimp [ψ, rt]; congr 1; ext x; ring
  have hψ1 : ψ 1 = thetaFunctional f p W r₁ := by dsimp [ψ, rt]; congr 1; ext x; ring
  have hψb : ψ b = thetaFunctional f p W (a • r₀ + b • r₁) := by
    dsimp [ψ, rt]; congr 1; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -r₀ x * hab
  rwa [hψ0, hψ1, hψb] at h1d

/-- Concavity of `thetaFunctional f p W` on the positive probability simplex under the
fourth-order differential assumptions on `f`. -/
theorem concaveOn_thetaFunctional_of_thm1 {f : ℝ → ℝ} {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (W : α → β → ℝ)
    (hp_pos : ∀ x, 0 < p x) (hp_sum : ∑ x, p x = 1)
    (hW_pos : ∀ x y, 0 < W x y) (hW_sum : ∀ x, ∑ y, W x y = 1)
    (hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0))
    (hg_neg : ∀ x > 0, deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x < 0)
    (hbound : ∃ η_g > 0, ∃ ℓ_g : ℝ, ∀ x > 0,
      (x ^ 2 * deriv (deriv f) x) +
        2 * (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t) x - η_g) ^ 2 /
          (-deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x) ≤
        2 * η_g + (x - 1) * ℓ_g) :
    ConcaveOn ℝ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1}
      (thetaFunctional f p W) :=
  concaveOn_thetaFunctional p W hp_pos hp_sum hW_pos hW_sum (hf_c4.of_le (by norm_num)) fun u ↦
    concaveOn_genVarianceFunctional_of_diff_cond u p hp_pos hp_sum
      ((contDiffOn_id.pow 2).mul
        ((hf_c4.deriv_of_isOpen isOpen_Ioi (m := 3) (by norm_num)).deriv_of_isOpen
          isOpen_Ioi (m := 2) (by norm_num)))
      hg_neg hbound

end ThetaFunctional

end Papers.arxiv_2610_21231
