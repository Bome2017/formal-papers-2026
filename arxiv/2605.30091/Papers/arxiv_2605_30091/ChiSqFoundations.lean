module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper De Bock, "Computing lower
   expectations with respect to total variation distance and chi-squared divergence balls",
   arXiv:2605.30091, https://arxiv.org/abs/2605.30091. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2605_30091.Setting

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Lower Expectations with Respect to Chi-Squared Divergence Balls: Foundations

This module develops the finite-state $\chi^2$-divergence definitions and structural lemmas from
Section 4 and Appendix B of Jasper De Bock, *"Computing lower expectations
with respect to total variation distance and chi-squared divergence balls"* (`arXiv:2605.30091`).

Specifically, we define:
- `Papers.arxiv_2605_30091.finChiSqDiv`: finite-space Pearson $\chi^2$-divergence
  $d_{\chi^2}(q, p) = \sum_{x \in \mathcal{X}} (q(x) - p(x))^2 / p(x)$ (bridged to
  `InformationTheory.chiSqDiv` when $p$ is strictly positive and `IsProbDist q`),
- `Papers.arxiv_2605_30091.chiSqBall`: $\chi^2$-divergence ball $B_{\chi^2}(p, \delta)$
  (coinciding with `divergenceBall finChiSqDiv p δ`),
- `Papers.arxiv_2605_30091.chiSqLowerExpectation`:
  $\underline{E}^{\chi^2}_{p, \delta}(f)$,
- `Papers.arxiv_2605_30091.chiSqPrefixSet` ($\mathcal{Q}_k$) and its convexity
  (`convex_chiSqPrefixSet`),
- `Papers.arxiv_2605_30091.minSetEndIndex` ($\ell$), prefix masses $m_k$, conditional means
  $\mu_k$, conditional variances $\sigma_k^2$, critical radii $\delta_k$ (in `WithTop ℝ` to handle
  $\delta_\ell = +\infty$ uniformly), and the optimal distribution `chiSqOptVec` ($q_k$),
- `Papers.arxiv_2605_30091.chiSqPrefixSet_nonempty_iff` and
  `Papers.arxiv_2605_30091.lemma_lowerexpectationchi2` (Lemma 2),
- `Papers.arxiv_2605_30091.chiSqCritRadius_pos` and
  `Papers.arxiv_2605_30091.chiSqCritRadius_antitone` (Proposition 1).

## Source correspondence

Corresponds to Section 4 and Appendix B of
`lowerexpectations.tex` (`arXiv:2605.30091`). Indices on `Fin n` are $0$-based.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2605_30091

section ChiSqDivAndBall

variable {X : Type*} [Fintype X]

/-- Finite-space Pearson $\chi^2$-divergence
$d_{\chi^2}(q, p) = \sum_{x \in \mathcal{X}} (q(x) - p(x))^2 / p(x)$ for $q, p : \mathcal{X} \to
\mathbb{R}$. Intended for strictly positive $p$. -/
noncomputable def finChiSqDiv (q p : X → ℝ) : ℝ :=
  ∑ x : X, (q x - p x) ^ 2 / p x

/-- Unfolding formula for `finChiSqDiv`. -/
lemma finChiSqDiv_def (q p : X → ℝ) :
    finChiSqDiv q p = ∑ x : X, (q x - p x) ^ 2 / p x :=
  rfl

/-- Evaluation formula for `finChiSqDiv`. -/
@[simp, grind =]
lemma finChiSqDiv_apply (q p : X → ℝ) :
    finChiSqDiv q p = ∑ x : X, (q x - p x) ^ 2 / p x :=
  rfl

/-- Equivalent weighted-squared-ratio form
$d_{\chi^2}(q, p) = \sum_{x} p(x) (q(x) / p(x) - 1)^2$ when $p$ is strictly positive. -/
lemma finChiSqDiv_eq_sum_mul_div_sub_one_sq (q : X → ℝ) {p : X → ℝ} (hp_pos : ∀ x, 0 < p x) :
    finChiSqDiv q p = ∑ x : X, p x * (q x / p x - 1) ^ 2 := by
  rw [finChiSqDiv_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpx : p x ≠ 0 := (hp_pos x).ne'
  field_simp [hpx]

/-- Nonnegativity of `finChiSqDiv q p` whenever `∀ x, 0 < p x`. -/
lemma finChiSqDiv_nonneg (q : X → ℝ) {p : X → ℝ} (hp_pos : ∀ x, 0 < p x) :
    0 ≤ finChiSqDiv q p :=
  Finset.sum_nonneg fun x _ ↦ div_nonneg (sq_nonneg _) (hp_pos x).le

/-- On the diagonal, `finChiSqDiv p p = 0`. -/
lemma finChiSqDiv_self (p : X → ℝ) : finChiSqDiv p p = 0 := by
  simp [finChiSqDiv_apply]

/-- Continuity of `q ↦ finChiSqDiv q p` on `X → ℝ` in the product topology. -/
@[fun_prop]
lemma continuous_finChiSqDiv (p : X → ℝ) : Continuous (fun q : X → ℝ ↦ finChiSqDiv q p) := by
  simp only [finChiSqDiv_def]
  fun_prop

/-- Measure-theoretic bridge: for probability distributions `q` and strictly positive `p` on a
finite measurable space with measurable singletons, `finChiSqDiv q p` equals the real value of
`InformationTheory.chiSqDiv hq.toPMF.toMeasure hp.toPMF.toMeasure` (and that `chiSqDiv` is
finite). -/
theorem finChiSqDiv_eq_toReal_measureChiSqDiv [MeasurableSpace X] [MeasurableSingletonClass X]
    {q p : X → ℝ} (hq : ProbabilityTheory.IsProbDist q) (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) :
    InformationTheory.chiSqDiv hq.toPMF.toMeasure hp.toPMF.toMeasure =
      ENNReal.ofReal (finChiSqDiv q p) := by
  classical
  set μ := hq.toPMF.toMeasure
  set ν := hp.toPMF.toMeasure
  have hν_ne : ∀ x : X, ν {x} ≠ 0 := by
    intro x hzero
    have hpx0 : (hp.toPMF x).toReal = 0 := by
      have h1 : ν {x} = hp.toPMF x :=
        PMF.toMeasure_apply_singleton hp.toPMF x (MeasurableSet.singleton x)
      rw [hzero] at h1
      simp [← h1]
    rw [hp.toReal_toPMF_apply] at hpx0
    exact (hp_pos x).ne' hpx0
  have hac : MeasureTheory.Measure.AbsolutelyContinuous μ ν :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_ne
  rw [InformationTheory.chiSqDiv_of_ac hac, MeasureTheory.lintegral_fintype, finChiSqDiv_apply]
  have hterm : ∀ x : X,
      ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) * ν {x} =
        ENNReal.ofReal ((q x - p x) ^ 2 / p x) := by
    intro x
    have hrn : (μ.rnDeriv ν x).toReal = q x / p x := by
      rw [MeasureTheory.Measure.rnDeriv_eq_measure_singleton_div (hν_ne x)
          (MeasureTheory.measure_ne_top ν _),
        PMF.toMeasure_apply_singleton hq.toPMF x (MeasurableSet.singleton x),
        PMF.toMeasure_apply_singleton hp.toPMF x (MeasurableSet.singleton x),
        ENNReal.toReal_div, hq.toReal_toPMF_apply, hp.toReal_toPMF_apply]
    have hνx : ν {x} = ENNReal.ofReal (p x) := by
      rw [PMF.toMeasure_apply_singleton hp.toPMF x (MeasurableSet.singleton x),
        hp.toPMF_apply]
    rw [hrn, hνx, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have hpx : p x ≠ 0 := (hp_pos x).ne'
    field_simp [hpx]
  simp_rw [hterm]
  exact (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ div_nonneg (sq_nonneg _) (hp_pos x).le).symm

/-- The $\chi^2$-divergence ball $B_{\chi^2}(p, \delta) = \{q \in \Sigma_{\mathcal{X}} \mid
d_{\chi^2}(q, p) \le \delta\}$. -/
noncomputable def chiSqBall (p : X → ℝ) (δ : ℝ) : Set (X → ℝ) :=
  divergenceBall finChiSqDiv p δ

/-- Unfolding formula for `chiSqBall`. -/
lemma chiSqBall_def (p : X → ℝ) (δ : ℝ) :
    chiSqBall p δ = divergenceBall finChiSqDiv p δ :=
  rfl

/-- Membership characterization for `chiSqBall`. -/
@[simp, grind =]
lemma mem_chiSqBall_iff {p q : X → ℝ} {δ : ℝ} :
    q ∈ chiSqBall p δ ↔ ProbabilityTheory.IsProbDist q ∧ finChiSqDiv q p ≤ δ :=
  Iff.rfl

/-- Nonemptiness of `chiSqBall p δ` when `IsProbDist p` and `0 ≤ δ`. -/
lemma chiSqBall_nonempty {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (chiSqBall p δ).Nonempty :=
  ⟨p, ⟨hp, by simp [hδ0]⟩⟩

/-- Closedness of `chiSqBall p δ` in `X → ℝ`. -/
lemma isClosed_chiSqBall (p : X → ℝ) (δ : ℝ) : IsClosed (chiSqBall p δ) := by
  have heq : chiSqBall p δ =
      {q : X → ℝ | ProbabilityTheory.IsProbDist q} ∩
        {q : X → ℝ | finChiSqDiv q p ≤ δ} := by
    ext q
    simp [chiSqBall_def]
  rw [heq]
  exact isCompact_isProbDist.isClosed.inter
    (isClosed_le (continuous_finChiSqDiv p) continuous_const)

/-- Compactness of `chiSqBall p δ` in `X → ℝ`. -/
lemma isCompact_chiSqBall (p : X → ℝ) (δ : ℝ) : IsCompact (chiSqBall p δ) :=
  isCompact_isProbDist.of_isClosed_subset (isClosed_chiSqBall p δ) fun _ hq ↦ hq.1

/-- Lower expectation $\underline{E}^{\chi^2}_{p, \delta}(f)$ over the $\chi^2$-divergence ball
$B_{\chi^2}(p, \delta)$. -/
noncomputable def chiSqLowerExpectation (p : X → ℝ) (δ : ℝ) (f : X → ℝ) : ℝ :=
  lowerExpectation (chiSqBall p δ) f

/-- Unfolding formula for `chiSqLowerExpectation`. -/
lemma chiSqLowerExpectation_def (p : X → ℝ) (δ : ℝ) (f : X → ℝ) :
    chiSqLowerExpectation p δ f = lowerExpectation (chiSqBall p δ) f :=
  rfl

end ChiSqDivAndBall

section PrefixQuantitiesAndConvexity

variable {X : Type*} [Fintype X]

/-- The affine $\chi^2$-feasible prefix set $\mathcal{Q}_k$: real-valued vectors $q$ summing to
$1$, within $\chi^2$-divergence $\delta$ of $p$, and vanishing strictly after index $k$ under
$e : \mathrm{Fin}\,|\mathcal{X}| \simeq \mathcal{X}$. Note that $\mathcal{Q}_k$ does not impose
nonnegativity of $q$. -/
def chiSqPrefixSet (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    (k : Fin (Fintype.card X)) : Set (X → ℝ) :=
  {q : X → ℝ | (∑ x : X, q x = 1) ∧ finChiSqDiv q p ≤ δ ∧ ∀ i : Fin (Fintype.card X), k < i →
    q (e i) = 0}

/-- Unfolding formula for `chiSqPrefixSet`. -/
lemma chiSqPrefixSet_def (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    (k : Fin (Fintype.card X)) :
    chiSqPrefixSet p e δ k =
      {q : X → ℝ | (∑ x : X, q x = 1) ∧ finChiSqDiv q p ≤ δ ∧
        ∀ i : Fin (Fintype.card X), k < i → q (e i) = 0} :=
  rfl

/-- Membership characterization for `chiSqPrefixSet`. -/
@[simp, grind =]
lemma mem_chiSqPrefixSet_iff {p : X → ℝ} {e : Fin (Fintype.card X) ≃ X} {δ : ℝ}
    {k : Fin (Fintype.card X)} {q : X → ℝ} :
    q ∈ chiSqPrefixSet p e δ k ↔
      (∑ x : X, q x = 1) ∧ finChiSqDiv q p ≤ δ ∧ ∀ i : Fin (Fintype.card X), k < i → q (e i) = 0 :=
  Iff.rfl

/-- Inclusion `chiSqPrefixSet p e δ j ⊆ chiSqPrefixSet p e δ k` whenever `j ≤ k`. -/
lemma chiSqPrefixSet_mono (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    {j k : Fin (Fintype.card X)} (hjk : j ≤ k) :
    chiSqPrefixSet p e δ j ⊆ chiSqPrefixSet p e δ k :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, fun i hi ↦ hq.2.2 i (hjk.trans_lt hi)⟩

/-- Any probability distribution $q \in B_{\chi^2}(p, \delta)$ vanishing past $k$ belongs to
$\mathcal{Q}_k$. -/
lemma mem_chiSqPrefixSet_of_mem_chiSqBall {p q : X → ℝ} {e : Fin (Fintype.card X) ≃ X} {δ : ℝ}
    {k : Fin (Fintype.card X)} (hq : q ∈ chiSqBall p δ)
    (hzero : ∀ i : Fin (Fintype.card X), k < i → q (e i) = 0) :
    q ∈ chiSqPrefixSet p e δ k :=
  ⟨hq.1.sum_eq_one, hq.2, hzero⟩

/-- Any nonnegative element of $\mathcal{Q}_k$ belongs to $B_{\chi^2}(p, \delta)$. -/
lemma mem_chiSqBall_of_mem_chiSqPrefixSet {p q : X → ℝ} {e : Fin (Fintype.card X) ≃ X} {δ : ℝ}
    {k : Fin (Fintype.card X)} (hq : q ∈ chiSqPrefixSet p e δ k) (hnn : ∀ x, 0 ≤ q x) :
    q ∈ chiSqBall p δ :=
  ⟨⟨hnn, hq.1⟩, hq.2.1⟩

/-- **Convexity of prefix chi-squared ambiguity sets:**
For any index $k$, equivalence $e$, radius $\delta$, and strictly positive weight function
$p : \mathcal{X} \to \mathbb{R}$, the set $\mathcal{Q}_k = \mathrm{chiSqPrefixSet}\,p\,e\,\delta\,k$
is convex over $\mathbb{R}$. -/
theorem convex_chiSqPrefixSet {p : X → ℝ} (hp_pos : ∀ x, 0 < p x)
    (e : Fin (Fintype.card X) ≃ X) (δ : ℝ) (k : Fin (Fintype.card X)) :
    Convex ℝ (chiSqPrefixSet p e δ k) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq₁.1, hq₂.1, mul_one]
    exact hab
  · have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (t - 1) ^ 2) :=
      (Even.convexOn_pow ⟨1, rfl⟩).comp_affineMap
        (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (1 : ℝ))
    rw [finChiSqDiv_eq_sum_mul_div_sub_one_sq _ hp_pos]
    calc
      ∑ x : X, p x * ((a * q₁ x + b * q₂ x) / p x - 1) ^ 2
        = ∑ x : X, p x * ((a * (q₁ x / p x) + b * (q₂ x / p x)) - 1) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring_nf
      _ ≤ ∑ x : X, p x * (a * (q₁ x / p x - 1) ^ 2 + b * (q₂ x / p x - 1) ^ 2) := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_pos x).le
            have hpt := hconv.2 (Set.mem_univ (q₁ x / p x)) (Set.mem_univ (q₂ x / p x)) ha hb hab
            simpa only [smul_eq_mul] using hpt
      _ = a * finChiSqDiv q₁ p + b * finChiSqDiv q₂ p := by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (p _), ← Finset.mul_sum,
              ← finChiSqDiv_eq_sum_mul_div_sub_one_sq _ hp_pos]
      _ ≤ a * δ + b * δ :=
            add_le_add (mul_le_mul_of_nonneg_left hq₁.2.1 ha)
              (mul_le_mul_of_nonneg_left hq₂.2.1 hb)
      _ = δ := by rw [← add_mul, hab, one_mul]
  · intro i hi
    simp [hq₁.2.2 i hi, hq₂.2.2 i hi]

/-- The largest $0$-based index $\ell$ such that $f(e(\ell)) = f(e(0))$. -/
noncomputable def minSetEndIndex [Nonempty X] (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) :
    Fin (Fintype.card X) := by
  classical
  exact Finset.max'
    (Finset.univ.filter fun i : Fin (Fintype.card X) ↦
      f (e i) = f (e ⟨0, Fintype.card_pos⟩))
    ⟨⟨0, Fintype.card_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Unfolding formula for `minSetEndIndex`. -/
lemma minSetEndIndex_def [Nonempty X] (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) :
    minSetEndIndex f e =
      (by
        classical
        exact Finset.max'
          (Finset.univ.filter fun i : Fin (Fintype.card X) ↦
            f (e i) = f (e ⟨0, Fintype.card_pos⟩))
          ⟨⟨0, Fintype.card_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩) :=
  rfl

/-- At `ℓ = minSetEndIndex f e`, we have `f (e ℓ) = f (e 0)`. -/
lemma apply_minSetEndIndex [Nonempty X] (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) :
    f (e (minSetEndIndex f e)) = f (e ⟨0, Fintype.card_pos⟩) := by
  classical
  rw [minSetEndIndex_def]
  exact (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter fun i : Fin (Fintype.card X) ↦
      f (e i) = f (e ⟨0, Fintype.card_pos⟩))
    ⟨⟨0, Fintype.card_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)).2

/-- For every `i ≤ minSetEndIndex f e` when `f ∘ e` is monotone, `f (e i) = f (e 0)`. -/
lemma apply_eq_zero_of_le_minSetEndIndex [Nonempty X] (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Monotone (f ∘ e)) {i : Fin (Fintype.card X)} (hi : i ≤ minSetEndIndex f e) :
    f (e i) = f (e ⟨0, Fintype.card_pos⟩) := by
  have h0 : f (e ⟨0, Fintype.card_pos⟩) ≤ f (e i) := he (Fin.zero_le i)
  have h1 : f (e i) ≤ f (e (minSetEndIndex f e)) := he hi
  rw [apply_minSetEndIndex f e] at h1
  exact le_antisymm h1 h0

/-- For every `minSetEndIndex f e < i` when `f ∘ e` is monotone, `f (e 0) < f (e i)`. -/
lemma apply_gt_of_minSetEndIndex_lt [Nonempty X] (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Monotone (f ∘ e)) {i : Fin (Fintype.card X)} (hi : minSetEndIndex f e < i) :
    f (e ⟨0, Fintype.card_pos⟩) < f (e i) := by
  classical
  have hle : f (e ⟨0, Fintype.card_pos⟩) ≤ f (e i) := he (Fin.zero_le i)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem : i ∈ Finset.univ.filter fun j : Fin (Fintype.card X) ↦
      f (e j) = f (e ⟨0, Fintype.card_pos⟩) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm⟩
  have hmax : i ≤ minSetEndIndex f e := by
    rw [minSetEndIndex_def]
    exact Finset.le_max' _ _ hmem
  exact hi.not_ge hmax

/-- Prefix probability mass $m_k = \sum_{i \le k} p(e(i))$. -/
noncomputable def prefixMass (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X)) : ℝ :=
  ∑ i : Fin (Fintype.card X) with i ≤ k, p (e i)

/-- Unfolding formula for `prefixMass`. -/
lemma prefixMass_def (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X)) :
    prefixMass p e k = ∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) :=
  rfl

/-- Conditional prefix mean $\mu_k = \frac{1}{m_k} \sum_{i \le k} p(e(i)) f(e(i))$. -/
noncomputable def prefixMean (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X)) : ℝ :=
  (∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * f (e i)) / prefixMass p e k

/-- Unfolding formula for `prefixMean`. -/
lemma prefixMean_def (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X)) :
    prefixMean p f e k = (∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * f (e i)) /
      prefixMass p e k :=
  rfl

/-- Conditional prefix variance $\sigma_k^2 = \frac{1}{m_k} \sum_{i \le k} p(e(i)) (f(e(i)) -
\mu_k)^2$. -/
noncomputable def prefixVar (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X)) : ℝ :=
  (∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * (f (e i) - prefixMean p f e k) ^ 2) /
    prefixMass p e k

/-- Unfolding formula for `prefixVar`. -/
lemma prefixVar_def (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X)) :
    prefixVar p f e k =
      (∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * (f (e i) - prefixMean p f e k) ^ 2) /
        prefixMass p e k :=
  rfl

/-- Conditional prefix standard deviation $\sigma_k = \sqrt{\sigma_k^2}$. -/
noncomputable def prefixStd (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X)) : ℝ :=
  Real.sqrt (prefixVar p f e k)

/-- Unfolding formula for `prefixStd`. -/
lemma prefixStd_def (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X)) :
    prefixStd p f e k = Real.sqrt (prefixVar p f e k) :=
  rfl

/-- Positivity and unit upper bound $0 < m_k \le 1$ when $p$ is a strictly positive probability
distribution. -/
lemma prefixMass_pos_and_le_one {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X)) :
    0 < prefixMass p e k ∧ prefixMass p e k ≤ 1 := by
  classical
  have hpos : 0 < prefixMass p e k := by
    have hk_mem : k ∈ Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i ≤ k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    have hle : p (e k) ≤ prefixMass p e k :=
      Finset.single_le_sum (fun i _ ↦ (hp_pos (e i)).le) hk_mem
    exact lt_of_lt_of_le (hp_pos (e k)) hle
  have hle : prefixMass p e k ≤ 1 := by
    rw [prefixMass_def, ← hp.sum_eq_one, ← Equiv.sum_comp e p]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ hp.nonneg (e i)
  exact ⟨hpos, hle⟩

/-- At the last index `Fin.last`, `prefixMass` equals `1`. -/
lemma prefixMass_last [Nonempty X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (e : Fin (Fintype.card X) ≃ X) :
    prefixMass p e ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 := by
  rw [prefixMass_def]
  have huniv :
      (Finset.univ.filter fun i : Fin (Fintype.card X) ↦
        i ≤ ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) = Finset.univ := by
    ext i
    simp [Fin.le_def, Nat.le_sub_one_of_lt i.isLt]
  rw [huniv, Equiv.sum_comp e p, hp.sum_eq_one]

/-- Nonnegativity of `prefixVar`. -/
lemma prefixVar_nonneg {p : X → ℝ} (hp_pos : ∀ x, 0 < p x) (f : X → ℝ)
    (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X)) :
    0 ≤ prefixVar p f e k := by
  classical
  have hm_nonneg : 0 ≤ prefixMass p e k :=
    Finset.sum_nonneg fun i _ ↦ (hp_pos (e i)).le
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_pos (e i)).le (sq_nonneg _))
    hm_nonneg

/-- For $k \le \ell = \mathrm{minSetEndIndex}\,f\,e$, every $i \le k$ satisfies $f(e(i)) =
f(e(0))$, so $\mu_k = f(e(0))$ and $\sigma_k^2 = 0$. -/
lemma prefixMean_prefixVar_of_le_minSetEndIndex [Nonempty X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hp_pos : ∀ x, 0 < p x) (f : X → ℝ)
    (e : Fin (Fintype.card X) ≃ X) (he : Monotone (f ∘ e)) {k : Fin (Fintype.card X)}
    (hk : k ≤ minSetEndIndex f e) :
    prefixMean p f e k = f (e ⟨0, Fintype.card_pos⟩) ∧ prefixVar p f e k = 0 := by
  classical
  have hm_pos : prefixMass p e k ≠ 0 := (prefixMass_pos_and_le_one hp hp_pos e k).1.ne'
  have hmean : prefixMean p f e k = f (e ⟨0, Fintype.card_pos⟩) := by
    rw [prefixMean_def]
    have hnum : ∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * f (e i) =
        prefixMass p e k * f (e ⟨0, Fintype.card_pos⟩) := by
      have hcongr :
          ∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * f (e i) =
            ∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * f (e ⟨0, Fintype.card_pos⟩) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ minSetEndIndex f e := (Finset.mem_filter.mp hi).2.trans hk
        rw [apply_eq_zero_of_le_minSetEndIndex f e he hik]
      rw [hcongr, ← Finset.sum_mul, prefixMass_def]
    rw [hnum, mul_div_cancel_left₀ _ hm_pos]
  have hvar : prefixVar p f e k = 0 := by
    rw [prefixVar_def, hmean]
    have hnum : ∑ i : Fin (Fintype.card X) with i ≤ k,
        p (e i) * (f (e i) - f (e ⟨0, Fintype.card_pos⟩)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≤ minSetEndIndex f e := (Finset.mem_filter.mp hi).2.trans hk
      rw [apply_eq_zero_of_le_minSetEndIndex f e he hik, sub_self, zero_pow two_ne_zero, mul_zero]
    rw [hnum, zero_div]
  exact ⟨hmean, hvar⟩

/-- For $k > \ell$, the conditional mean satisfies $f(e(0)) < \mu_k < f(e(k))$ and the
conditional variance $\sigma_k^2$ is strictly positive. -/
lemma prefixMean_bounds_and_prefixVar_pos [Nonempty X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hp_pos : ∀ x, 0 < p x) (f : X → ℝ)
    (e : Fin (Fintype.card X) ≃ X) (he : Monotone (f ∘ e)) {k : Fin (Fintype.card X)}
    (hk : minSetEndIndex f e < k) :
    f (e ⟨0, Fintype.card_pos⟩) < prefixMean p f e k ∧
      prefixMean p f e k < f (e k) ∧
      0 < prefixVar p f e k := by
  classical
  have hm_pos : 0 < prefixMass p e k := (prefixMass_pos_and_le_one hp hp_pos e k).1
  have h0k : ⟨0, Fintype.card_pos⟩ ≤ k := Fin.zero_le k
  have hf_k_gt : f (e ⟨0, Fintype.card_pos⟩) < f (e k) :=
    apply_gt_of_minSetEndIndex_lt f e he hk
  have hsum_gt :
      prefixMass p e k * f (e ⟨0, Fintype.card_pos⟩) <
        ∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * f (e i) := by
    rw [prefixMass_def, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (he (Fin.zero_le i))
      (hp_pos (e i)).le) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩,
        mul_lt_mul_of_pos_left hf_k_gt (hp_pos (e k))⟩
  have hsum_lt :
      ∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * f (e i) <
        prefixMass p e k * f (e k) := by
    rw [prefixMass_def, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left
      (he (Finset.mem_filter.mp hi).2) (hp_pos (e i)).le)
      ⟨⟨0, Fintype.card_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0k⟩,
        mul_lt_mul_of_pos_left hf_k_gt (hp_pos _)⟩
  have hmean_lo : f (e ⟨0, Fintype.card_pos⟩) < prefixMean p f e k := by
    rw [prefixMean_def, lt_div_iff₀ hm_pos, mul_comm]
    exact hsum_gt
  have hmean_hi : prefixMean p f e k < f (e k) := by
    rw [prefixMean_def, div_lt_iff₀ hm_pos, mul_comm]
    exact hsum_lt
  have hvar_pos : 0 < prefixVar p f e k := by
    rw [prefixVar_def]
    refine div_pos ?_ hm_pos
    have hterm_k : 0 < p (e k) * (f (e k) - prefixMean p f e k) ^ 2 :=
      mul_pos (hp_pos (e k)) (sq_pos_of_pos (sub_pos.mpr hmean_hi))
    have hk_mem : k ∈ Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i ≤ k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    have hle := Finset.single_le_sum (f := fun i : Fin (Fintype.card X) ↦
      p (e i) * (f (e i) - prefixMean p f e k) ^ 2)
      (fun i _ ↦ mul_nonneg (hp_pos (e i)).le (sq_nonneg _)) hk_mem
    exact lt_of_lt_of_le hterm_k hle
  exact ⟨hmean_lo, hmean_hi, hvar_pos⟩

/-- Critical radius $\delta_k \in \mathrm{WithTop}\,\mathbb{R}$: equal to $\top$ ($+\infty$) for
$k \le \ell = \mathrm{minSetEndIndex}\,f\,e$, and equal to
$\frac{1}{m_k}\bigl(\frac{\sigma_k^2}{(f(e(k)) - \mu_k)^2} + 1 - m_k\bigr)$ for $k > \ell$. -/
noncomputable def chiSqCritRadius [Nonempty X] (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X)) : WithTop ℝ :=
  if k ≤ minSetEndIndex f e then ⊤
  else
    ((1 / prefixMass p e k *
      (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 + 1 - prefixMass p e k) : ℝ) :
      WithTop ℝ)

/-- Unfolding formula for `chiSqCritRadius`. -/
lemma chiSqCritRadius_def [Nonempty X] (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X)) :
    chiSqCritRadius p f e k =
      if k ≤ minSetEndIndex f e then ⊤
      else
        ((1 / prefixMass p e k *
          (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 + 1 - prefixMass p e k) : ℝ) :
          WithTop ℝ) :=
  rfl

/-- For `k ≤ minSetEndIndex f e`, `chiSqCritRadius p f e k = ⊤`. -/
@[simp]
lemma chiSqCritRadius_of_le [Nonempty X] (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    {k : Fin (Fintype.card X)} (hk : k ≤ minSetEndIndex f e) :
    chiSqCritRadius p f e k = ⊤ := by
  rw [chiSqCritRadius_def, ite_eq_left hk]

/-- Real value of `chiSqCritRadius p f e k` when `minSetEndIndex f e < k`. -/
noncomputable def chiSqCritRadiusReal (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X)) : ℝ :=
  1 / prefixMass p e k *
    (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 + 1 - prefixMass p e k)

/-- Unfolding formula for `chiSqCritRadiusReal`. -/
lemma chiSqCritRadiusReal_def (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X)) :
    chiSqCritRadiusReal p f e k =
      1 / prefixMass p e k *
        (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 + 1 - prefixMass p e k) :=
  rfl

/-- For `minSetEndIndex f e < k`, `chiSqCritRadius p f e k = (chiSqCritRadiusReal p f e k : WithTop
ℝ)`. -/
lemma chiSqCritRadius_of_lt [Nonempty X] (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    {k : Fin (Fintype.card X)} (hk : minSetEndIndex f e < k) :
    chiSqCritRadius p f e k = (chiSqCritRadiusReal p f e k : WithTop ℝ) := by
  rw [chiSqCritRadius_def, ite_eq_right hk.not_ge, chiSqCritRadiusReal_def]

/-- Positivity of `chiSqCritRadiusReal p f e k` and lower bound `(1 - m_k)/m_k < δ_k` for
$k > \ell$. -/
lemma chiSqCritRadiusReal_pos [Nonempty X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Monotone (f ∘ e)) {k : Fin (Fintype.card X)} (hk : minSetEndIndex f e < k) :
    0 < chiSqCritRadiusReal p f e k ∧
      (1 - prefixMass p e k) / prefixMass p e k < chiSqCritRadiusReal p f e k := by
  have hm := prefixMass_pos_and_le_one hp hp_pos e k
  have hmv := prefixMean_bounds_and_prefixVar_pos hp hp_pos f e he hk
  have hterm_pos : 0 < prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 :=
    div_pos hmv.2.2 (sq_pos_of_pos (sub_pos.mpr hmv.2.1))
  have h1m : 0 ≤ 1 - prefixMass p e k := sub_nonneg.mpr hm.2
  have hgt : (1 - prefixMass p e k) / prefixMass p e k < chiSqCritRadiusReal p f e k := by
    rw [chiSqCritRadiusReal_def, one_div]
    have heq1 : (1 - prefixMass p e k) / prefixMass p e k =
        (prefixMass p e k)⁻¹ * (0 + 1 - prefixMass p e k) := by ring
    rw [heq1]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hm.1)
    linarith
  have hpos : 0 < chiSqCritRadiusReal p f e k :=
    lt_of_le_of_lt (div_nonneg h1m hm.1.le) hgt
  exact ⟨hpos, hgt⟩

/-- Positivity of `chiSqCritRadius p f e k` in `WithTop ℝ` for all $k$. -/
lemma chiSqCritRadius_pos [Nonempty X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Monotone (f ∘ e)) (k : Fin (Fintype.card X)) :
    (0 : WithTop ℝ) < chiSqCritRadius p f e k := by
  by_cases hk : k ≤ minSetEndIndex f e
  · rw [chiSqCritRadius_of_le p f e hk]
    exact WithTop.coe_lt_top 0
  · have hlt : minSetEndIndex f e < k := lt_of_not_ge hk
    rw [chiSqCritRadius_of_lt p f e hlt]
    exact WithTop.coe_lt_coe.mpr (chiSqCritRadiusReal_pos hp hp_pos f e he hlt).1

/-- The candidate optimal prefix vector $q_k \in \mathbb{R}^{\mathcal{X}}$ minimizing the linear
objective $q \mapsto E_q(f)$ over the prefix $\chi^2$-set $\mathcal{Q}_k$. -/
noncomputable def chiSqOptVec (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    (k : Fin (Fintype.card X)) (x : X) : ℝ :=
  if e.symm x ≤ k then
    p x / prefixMass p e k *
      (1 - (f x - prefixMean p f e k) / prefixStd p f e k *
        Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)))
  else 0

/-- Unfolding formula for `chiSqOptVec`. -/
lemma chiSqOptVec_def (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    (k : Fin (Fintype.card X)) (x : X) :
    chiSqOptVec p f e δ k x =
      (if e.symm x ≤ k then
         p x / prefixMass p e k *
           (1 - (f x - prefixMean p f e k) / prefixStd p f e k *
             Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)))
       else 0) :=
  rfl

/-- Evaluation of `chiSqOptVec` at `e i` for `i ≤ k`. -/
lemma chiSqOptVec_apply_le (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    {k i : Fin (Fintype.card X)} (hi : i ≤ k) :
    chiSqOptVec p f e δ k (e i) =
      p (e i) / prefixMass p e k *
        (1 - (f (e i) - prefixMean p f e k) / prefixStd p f e k *
          Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) := by
  rw [chiSqOptVec_def, Equiv.symm_apply_apply, ite_eq_left hi]

/-- Evaluation of `chiSqOptVec` at `e i` for `k < i`. -/
lemma chiSqOptVec_apply_gt (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    {k i : Fin (Fintype.card X)} (hi : k < i) :
    chiSqOptVec p f e δ k (e i) = 0 := by
  rw [chiSqOptVec_def, Equiv.symm_apply_apply, ite_eq_right hi.not_ge]

end PrefixQuantitiesAndConvexity

section LemmaTwoAndPropOne

variable {X : Type*} [Fintype X]

private lemma prefix_sum_zero_mean {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X)) :
    ∑ i : Fin (Fintype.card X) with i ≤ k,
      (p (e i) / prefixMass p e k) * (f (e i) - prefixMean p f e k) = 0 := by
  classical
  have hm_pos : prefixMass p e k ≠ 0 := (prefixMass_pos_and_le_one hp hp_pos e k).1.ne'
  have h1 :
      ∑ i : Fin (Fintype.card X) with i ≤ k,
        (p (e i) / prefixMass p e k) * (f (e i) - prefixMean p f e k) =
      (∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * f (e i)) / prefixMass p e k -
        prefixMean p f e k *
          ((∑ i : Fin (Fintype.card X) with i ≤ k, p (e i)) / prefixMass p e k) := by
    have hpt : ∀ i : Fin (Fintype.card X),
        (p (e i) / prefixMass p e k) * (f (e i) - prefixMean p f e k) =
          (p (e i) * f (e i)) / prefixMass p e k -
            (p (e i) * prefixMean p f e k) / prefixMass p e k := fun i ↦ by
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_div]
    have hconst :
        (∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * prefixMean p f e k) /
          prefixMass p e k =
        prefixMean p f e k *
          ((∑ i : Fin (Fintype.card X) with i ≤ k, p (e i)) / prefixMass p e k) := by
      rw [← Finset.sum_mul]
      ring
    rw [hconst]
  rw [h1, ← prefixMass_def, div_self hm_pos, mul_one, ← prefixMean_def, sub_self]

private lemma chiSqDiv_of_prefix_eq {p q : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (e : Fin (Fintype.card X) ≃ X) {k : Fin (Fintype.card X)}
    (hsum1 : ∑ x : X, q x = 1) (hzero : ∀ i : Fin (Fintype.card X), k < i → q (e i) = 0) :
    finChiSqDiv q p =
      prefixMass p e k *
        (∑ i : Fin (Fintype.card X) with i ≤ k,
          (p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k) ^ 2) +
        (1 - prefixMass p e k) / prefixMass p e k := by
  classical
  have hm_pos : 0 < prefixMass p e k := (prefixMass_pos_and_le_one hp hp_pos e k).1
  have hm_ne : prefixMass p e k ≠ 0 := hm_pos.ne'
  have hsplit_univ :
      (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i ≤ k) ∪
        (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ k < i) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt i k
  have hdisj :
      Disjoint (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i ≤ k)
        (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ k < i) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact h1.not_gt h2
  have hsum_q_pref : ∑ i : Fin (Fintype.card X) with i ≤ k, q (e i) = 1 := by
    have hq_tot : ∑ i : Fin (Fintype.card X), q (e i) = 1 := by
      rw [Equiv.sum_comp e q]
      exact hsum1
    have hq_tail : ∑ i : Fin (Fintype.card X) with k < i, q (e i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
    have hadd :
        (∑ i : Fin (Fintype.card X) with i ≤ k, q (e i)) +
          ∑ i : Fin (Fintype.card X) with k < i, q (e i) =
            ∑ i : Fin (Fintype.card X), q (e i) := by
      rw [← Finset.sum_union hdisj, hsplit_univ]
    linarith
  have hsum_p_tail : ∑ i : Fin (Fintype.card X) with k < i, p (e i) = 1 - prefixMass p e k := by
    have hp_tot : ∑ i : Fin (Fintype.card X), p (e i) = 1 := by
      rw [Equiv.sum_comp e p]
      exact hp.sum_eq_one
    have hadd :
        prefixMass p e k + ∑ i : Fin (Fintype.card X) with k < i, p (e i) =
          ∑ i : Fin (Fintype.card X), p (e i) := by
      rw [prefixMass_def, ← Finset.sum_union hdisj, hsplit_univ]
    linarith
  have hchi_split :
      finChiSqDiv q p =
        (∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * (q (e i) / p (e i) - 1) ^ 2) +
          (1 - prefixMass p e k) := by
    rw [finChiSqDiv_eq_sum_mul_div_sub_one_sq q hp_pos,
      ← Equiv.sum_comp e fun x ↦ p x * (q x / p x - 1) ^ 2]
    have hsum_eq :
        ∑ i : Fin (Fintype.card X), p (e i) * (q (e i) / p (e i) - 1) ^ 2 =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ i ≤ k),
            p (e i) * (q (e i) / p (e i) - 1) ^ 2) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ k < i),
            p (e i) * (q (e i) / p (e i) - 1) ^ 2) := by
      rw [← Finset.sum_union hdisj, hsplit_univ]
    rw [hsum_eq, ← hsum_p_tail]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hzero i (Finset.mem_filter.mp hi).2]
    simp
  have hu_mean :
      ∑ i : Fin (Fintype.card X) with i ≤ k,
        (p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k) = 0 := by
    have hterm : ∀ i : Fin (Fintype.card X),
        (p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k) =
          (q (e i) - p (e i) / prefixMass p e k) / prefixMass p e k := fun i ↦ by
      have hpx : p (e i) ≠ 0 := (hp_pos (e i)).ne'
      field_simp [hpx, hm_ne]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, hsum_q_pref, ← Finset.sum_div,
      ← prefixMass_def, div_self hm_ne, sub_self, zero_div]
  have hmain_pref :
      ∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * (q (e i) / p (e i) - 1) ^ 2 =
        prefixMass p e k *
          (∑ i : Fin (Fintype.card X) with i ≤ k,
            (p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k) ^ 2) +
          prefixMass p e k * (1 / prefixMass p e k - 1) ^ 2 := by
    have hpt : ∀ i : Fin (Fintype.card X),
        p (e i) * (q (e i) / p (e i) - 1) ^ 2 =
          prefixMass p e k * ((p (e i) / prefixMass p e k) *
            (q (e i) / p (e i) - 1 / prefixMass p e k) ^ 2) +
          2 * (1 / prefixMass p e k - 1) * prefixMass p e k *
            ((p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k)) +
          (p (e i) / prefixMass p e k) * (prefixMass p e k * (1 / prefixMass p e k - 1) ^ 2) :=
      fun i ↦ by
        field_simp [hm_ne]
        ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hu_mean, mul_zero, add_zero]
    have hpm1 :
        ∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) / prefixMass p e k = 1 := by
      rw [← Finset.sum_div, ← prefixMass_def, div_self hm_ne]
    rw [← Finset.sum_mul, hpm1, one_mul]
  rw [hchi_split, hmain_pref]
  field_simp [hm_ne]
  ring

private lemma expectation_of_prefix_eq {p q : X → ℝ} (f : X → ℝ)
    (hp : ProbabilityTheory.IsProbDist p) (hp_pos : ∀ x, 0 < p x)
    (e : Fin (Fintype.card X) ≃ X) {k : Fin (Fintype.card X)}
    (hsum1 : ∑ x : X, q x = 1) (hzero : ∀ i : Fin (Fintype.card X), k < i → q (e i) = 0) :
    expectation q f =
      prefixMean p f e k +
        prefixMass p e k *
          ∑ i : Fin (Fintype.card X) with i ≤ k,
            (p (e i) / prefixMass p e k) *
              (q (e i) / p (e i) - 1 / prefixMass p e k) * (f (e i) - prefixMean p f e k) := by
  classical
  have hm_ne : prefixMass p e k ≠ 0 := (prefixMass_pos_and_le_one hp hp_pos e k).1.ne'
  have hsplit_univ :
      (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i ≤ k) ∪
        (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ k < i) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt i k
  have hdisj :
      Disjoint (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i ≤ k)
        (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ k < i) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact h1.not_gt h2
  have hsum_q_pref : ∑ i : Fin (Fintype.card X) with i ≤ k, q (e i) = 1 := by
    have hq_tot : ∑ i : Fin (Fintype.card X), q (e i) = 1 := by
      rw [Equiv.sum_comp e q]
      exact hsum1
    have hq_tail : ∑ i : Fin (Fintype.card X) with k < i, q (e i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
    have hadd :
        (∑ i : Fin (Fintype.card X) with i ≤ k, q (e i)) +
          ∑ i : Fin (Fintype.card X) with k < i, q (e i) =
            ∑ i : Fin (Fintype.card X), q (e i) := by
      rw [← Finset.sum_union hdisj, hsplit_univ]
    linarith
  have hsum_pref :
      expectation q f = ∑ i : Fin (Fintype.card X) with i ≤ k, q (e i) * f (e i) := by
    rw [expectation_eq_sum_comp e]
    have hsum_eq :
        ∑ i : Fin (Fintype.card X), q (e i) * f (e i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ i ≤ k), q (e i) * f (e i)) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ k < i),
            q (e i) * f (e i)) := by
      rw [← Finset.sum_union hdisj, hsplit_univ]
    have htail :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X) ↦ k < i),
          q (e i) * f (e i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i (Finset.mem_filter.mp hi).2, zero_mul]
    rw [hsum_eq, htail, add_zero]
  have hdiff :
      ∑ i : Fin (Fintype.card X) with i ≤ k, q (e i) * f (e i) - prefixMean p f e k =
        ∑ i : Fin (Fintype.card X) with i ≤ k,
          (q (e i) - p (e i) / prefixMass p e k) * (f (e i) - prefixMean p f e k) := by
    have h1 :
        ∑ i : Fin (Fintype.card X) with i ≤ k,
          (q (e i) - p (e i) / prefixMass p e k) * (f (e i) - prefixMean p f e k) =
        (∑ i : Fin (Fintype.card X) with i ≤ k, q (e i) * f (e i)) -
          prefixMean p f e k * (∑ i : Fin (Fintype.card X) with i ≤ k, q (e i)) -
          (∑ i : Fin (Fintype.card X) with i ≤ k, p (e i) * f (e i)) / prefixMass p e k +
          prefixMean p f e k * ((∑ i : Fin (Fintype.card X) with i ≤ k, p (e i)) /
            prefixMass p e k) := by
      have hpt : ∀ i : Fin (Fintype.card X),
          (q (e i) - p (e i) / prefixMass p e k) * (f (e i) - prefixMean p f e k) =
            q (e i) * f (e i) - prefixMean p f e k * q (e i) -
              (p (e i) * f (e i)) / prefixMass p e k +
              prefixMean p f e k * (p (e i) / prefixMass p e k) := fun i ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_div]
    rw [h1, hsum_q_pref, mul_one, ← prefixMass_def, div_self hm_ne, mul_one, ← prefixMean_def]
    ring
  have hpt2 : ∀ i : Fin (Fintype.card X),
      prefixMass p e k *
        ((p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k) *
          (f (e i) - prefixMean p f e k)) =
        (q (e i) - p (e i) / prefixMass p e k) * (f (e i) - prefixMean p f e k) := fun i ↦ by
    have hpx : p (e i) ≠ 0 := (hp_pos (e i)).ne'
    field_simp [hpx, hm_ne]
  rw [hsum_pref]
  have hprod :
      prefixMass p e k *
        ∑ i : Fin (Fintype.card X) with i ≤ k,
          (p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k) *
            (f (e i) - prefixMean p f e k) =
      ∑ i : Fin (Fintype.card X) with i ≤ k,
        (q (e i) - p (e i) / prefixMass p e k) * (f (e i) - prefixMean p f e k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hpt2 i
  linarith

private lemma finset_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (w u y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * u i * y i) ^ 2 ≤ (∑ i ∈ s, w i * u i ^ 2) * (∑ i ∈ s, w i * y i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i) * u i)
    (fun i ↦ Real.sqrt (w i) * y i)
  have hl : (∑ i ∈ s, (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * y i)) =
      ∑ i ∈ s, w i * u i * y i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    calc
      (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * y i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * u i * y i := by ring
      _ = w i * u i * y i := by rw [Real.mul_self_sqrt (hw i hi)]
  have hr1 : (∑ i ∈ s, (Real.sqrt (w i) * u i) ^ 2) = ∑ i ∈ s, w i * u i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hr2 : (∑ i ∈ s, (Real.sqrt (w i) * y i) ^ 2) = ∑ i ∈ s, w i * y i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hl, hr1, hr2] at hcs
  exact hcs

private lemma finset_cauchy_schwarz_eq_iff {ι : Type*} (s : Finset ι) (w u y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hy_nz : ∃ i ∈ s, y i ≠ 0) :
    (∑ i ∈ s, w i * u i * y i) ^ 2 = (∑ i ∈ s, w i * u i ^ 2) * (∑ i ∈ s, w i * y i ^ 2) ↔
      ∃ α : ℝ, ∀ i ∈ s, u i = α * y i := by
  have hY_pos : 0 < ∑ i ∈ s, w i * y i ^ 2 := by
    obtain ⟨i₀, hi₀, hy₀⟩ := hy_nz
    have ht : 0 < w i₀ * y i₀ ^ 2 := mul_pos (hw i₀ hi₀) (sq_pos_of_ne_zero hy₀)
    exact lt_of_lt_of_le ht
      (Finset.single_le_sum (fun i hi ↦ mul_nonneg (hw i hi).le (sq_nonneg _)) hi₀)
  constructor
  · intro heq
    let A := ∑ i ∈ s, w i * y i ^ 2
    let B := ∑ i ∈ s, w i * u i * y i
    let α := B / A
    refine ⟨α, fun i hi ↦ ?_⟩
    have hsum0 : ∑ j ∈ s, w j * (u j - α * y j) ^ 2 = 0 := by
      have hexp : ∀ j ∈ s,
          w j * (u j - α * y j) ^ 2 =
            w j * u j ^ 2 - 2 * α * (w j * u j * y j) + α ^ 2 * (w j * y j ^ 2) := fun j _ ↦ by
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      change (∑ j ∈ s, w j * u j ^ 2) - 2 * α * B + α ^ 2 * A = 0
      dsimp only [α]
      have hA_ne : A ≠ 0 := hY_pos.ne'
      have hUU : ∑ j ∈ s, w j * u j ^ 2 = B ^ 2 / A := by
        rw [eq_div_iff hA_ne]
        exact heq.symm
      rw [hUU]
      field_simp [hA_ne]
      ring
    have hpt0 : w i * (u i - α * y i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ mul_nonneg (hw j hj).le (sq_nonneg _)).mp hsum0
        i hi
    have hsq0 : (u i - α * y i) ^ 2 = 0 := (mul_eq_zero.mp hpt0).resolve_left (hw i hi).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro ⟨α, hα⟩
    have h1 : ∑ i ∈ s, w i * u i * y i = α * ∑ i ∈ s, w i * y i ^ 2 := by
      have hpt : ∀ i ∈ s, w i * u i * y i = α * (w i * y i ^ 2) := fun i hi ↦ by
        rw [hα i hi]
        ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have h2 : ∑ i ∈ s, w i * u i ^ 2 = α ^ 2 * ∑ i ∈ s, w i * y i ^ 2 := by
      have hpt : ∀ i ∈ s, w i * u i ^ 2 = α ^ 2 * (w i * y i ^ 2) := fun i hi ↦ by
        rw [hα i hi]
        ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    rw [h1, h2]
    ring

/-- **Feasibility characterization for prefix $\chi^2$-sets:**
For any strictly positive probability distribution $p$, equivalence
$e : \mathrm{Fin}\,|\mathcal{X}| \simeq \mathcal{X}$, radius $\delta \in \mathbb{R}$, and index
$k$, the prefix set $\mathcal{Q}_k = \mathrm{chiSqPrefixSet}\,p\,e\,\delta\,k$ is nonempty if
and only if $m_k \delta - (1 - m_k) \ge 0$, which in turn holds if and only if
$(1 - m_k) / m_k \le \delta$. -/
theorem chiSqPrefixSet_nonempty_iff {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (e : Fin (Fintype.card X) ≃ X)
    (δ : ℝ) (k : Fin (Fintype.card X)) :
    ((chiSqPrefixSet p e δ k).Nonempty ↔ 0 ≤ prefixMass p e k * δ - (1 - prefixMass p e k)) ∧
      (0 ≤ prefixMass p e k * δ - (1 - prefixMass p e k) ↔
        (1 - prefixMass p e k) / prefixMass p e k ≤ δ) := by
  classical
  have hm_pos : 0 < prefixMass p e k := (prefixMass_pos_and_le_one hp hp_pos e k).1
  have hm_ne : prefixMass p e k ≠ 0 := hm_pos.ne'
  have hiff2 : 0 ≤ prefixMass p e k * δ - (1 - prefixMass p e k) ↔
      (1 - prefixMass p e k) / prefixMass p e k ≤ δ := by
    rw [sub_nonneg, div_le_iff₀ hm_pos, mul_comm]
  refine ⟨?_, hiff2⟩
  constructor
  · rintro ⟨q, hq⟩
    have hchi := chiSqDiv_of_prefix_eq hp hp_pos e hq.1 hq.2.2
    have hsum_nn : 0 ≤ ∑ i : Fin (Fintype.card X) with i ≤ k,
        (p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (div_nonneg (hp_pos (e i)).le hm_pos.le) (sq_nonneg _)
    have hle1 : (1 - prefixMass p e k) / prefixMass p e k ≤ finChiSqDiv q p := by
      have hmul_nn : 0 ≤ prefixMass p e k * ∑ i : Fin (Fintype.card X) with i ≤ k,
          (p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k) ^ 2 :=
        mul_nonneg hm_pos.le hsum_nn
      linarith
    exact hiff2.mpr (hle1.trans hq.2.1)
  · intro hnn
    let q : X → ℝ := fun x ↦ if e.symm x ≤ k then p x / prefixMass p e k else 0
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [← Equiv.sum_comp e q]
      have hpt : ∀ i : Fin (Fintype.card X),
          q (e i) = if i ≤ k then p (e i) / prefixMass p e k else 0 := fun i ↦ by
        simp [q]
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_div,
        ← prefixMass_def, div_self hm_ne]
    · have hq_sum : ∑ x : X, q x = 1 := by
        rw [← Equiv.sum_comp e q]
        have hpt : ∀ i : Fin (Fintype.card X),
            q (e i) = if i ≤ k then p (e i) / prefixMass p e k else 0 := fun i ↦ by
          simp [q]
        simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_div,
          ← prefixMass_def, div_self hm_ne]
      have hq_zero : ∀ i : Fin (Fintype.card X), k < i → q (e i) = 0 := fun i hi ↦ by
        simp [q, hi.not_ge]
      rw [chiSqDiv_of_prefix_eq hp hp_pos e hq_sum hq_zero]
      have hu0 :
          ∑ i : Fin (Fintype.card X) with i ≤ k,
            (p (e i) / prefixMass p e k) * (q (e i) / p (e i) - 1 / prefixMass p e k) ^ 2 =
              0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i ≤ k := (Finset.mem_filter.mp hi).2
        have hpx : p (e i) ≠ 0 := (hp_pos (e i)).ne'
        have hqi : q (e i) = p (e i) / prefixMass p e k := by simp [q, hik]
        rw [hqi, div_div_cancel_left₀ hpx, one_div, sub_self, zero_pow two_ne_zero, mul_zero]
      rw [hu0, mul_zero, zero_add]
      exact hiff2.mp hnn
    · intro i hi
      simp [q, hi.not_ge]

/-- **Optimality, uniqueness, and sign threshold on prefix $\chi^2$-sets:**
When $\ell = \mathrm{minSetEndIndex}\,f\,e < k$ and $0 \le m_k \delta - (1 - m_k)$ (with $f \circ e$
monotone and $p$ strictly positive), $q_k = \mathrm{chiSqOptVec}\,p\,f\,e\,\delta\,k \in
\mathcal{Q}_k$ is the unique minimizer of $E_q(f)$ over $\mathcal{Q}_k$ with minimum value
$\mu_k - \sigma_k \sqrt{m_k \delta - (1 - m_k)}$; moreover $q_k(e(k)) > 0$ (implying
$q_k(e(i)) > 0$ for all $i \le k$) iff $(\delta : \mathrm{WithTop}\,\mathbb{R}) < \delta_k$, and
$q_k(e(k)) = 0$ (implying $q_k(e(i)) \ge 0$ for all $i \le k$) iff
$(\delta : \mathrm{WithTop}\,\mathbb{R}) = \delta_k$. -/
theorem lemma_lowerexpectationchi2 [Nonempty X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Monotone (f ∘ e)) (δ : ℝ) {k : Fin (Fintype.card X)}
    (hk : minSetEndIndex f e < k) (hfeas : 0 ≤ prefixMass p e k * δ - (1 - prefixMass p e k)) :
    let qk := chiSqOptVec p f e δ k
    let optVal := prefixMean p f e k -
      prefixStd p f e k * Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))
    (qk ∈ chiSqPrefixSet p e δ k ∧
      expectation qk f = optVal ∧
      (∀ q ∈ chiSqPrefixSet p e δ k, optVal ≤ expectation q f ∧
        (expectation q f = optVal → q = qk))) ∧
    ((0 < qk (e k) ↔ (δ : WithTop ℝ) < chiSqCritRadius p f e k) ∧
      (0 < qk (e k) → ∀ i ≤ k, 0 < qk (e i))) ∧
    ((qk (e k) = 0 ↔ (δ : WithTop ℝ) = chiSqCritRadius p f e k) ∧
      (qk (e k) = 0 → ∀ i ≤ k, 0 ≤ qk (e i))) := by
  classical
  have hm_pos : 0 < prefixMass p e k := (prefixMass_pos_and_le_one hp hp_pos e k).1
  have hm_ne : prefixMass p e k ≠ 0 := hm_pos.ne'
  have hmv := prefixMean_bounds_and_prefixVar_pos hp hp_pos f e he hk
  have hvar_pos : 0 < prefixVar p f e k := hmv.2.2
  have hstd_pos : 0 < prefixStd p f e k := Real.sqrt_pos.mpr hvar_pos
  have hstd_ne : prefixStd p f e k ≠ 0 := hstd_pos.ne'
  let s := Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i ≤ k
  let w : Fin (Fintype.card X) → ℝ := fun i ↦ p (e i) / prefixMass p e k
  let y : Fin (Fintype.card X) → ℝ := fun i ↦ f (e i) - prefixMean p f e k
  have hw_pos : ∀ i ∈ s, 0 < w i := fun i _ ↦ div_pos (hp_pos (e i)) hm_pos
  have hy_nz : ∃ i ∈ s, y i ≠ 0 :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, (sub_pos.mpr hmv.2.1).ne'⟩
  have hsum_wy2 : ∑ i ∈ s, w i * y i ^ 2 = prefixVar p f e k := by
    rw [prefixVar_def]
    have hpt : ∀ i : Fin (Fintype.card X),
        w i * y i ^ 2 = (p (e i) * (f (e i) - prefixMean p f e k) ^ 2) / prefixMass p e k :=
      fun i ↦ by dsimp only [w, y]; ring
    simp_rw [hpt, ← Finset.sum_div]
    rfl
  have hsum_w : ∑ i ∈ s, w i = 1 := by
    dsimp only [w, s]
    rw [← Finset.sum_div, ← prefixMass_def, div_self hm_ne]
  have hsum_wy : ∑ i ∈ s, w i * y i = 0 := prefix_sum_zero_mean hp hp_pos f e k
  let qk := chiSqOptVec p f e δ k
  let optVal := prefixMean p f e k -
    prefixStd p f e k * Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))
  have hqk_sum : ∑ x : X, qk x = 1 := by
    rw [← Equiv.sum_comp e qk]
    have hsplit : ∑ i : Fin (Fintype.card X), qk (e i) = ∑ i ∈ s, qk (e i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ≤ k) fun i ↦ qk (e i)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ≤ k), qk (e i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          chiSqOptVec_apply_gt p f e δ (lt_of_not_ge (Finset.mem_filter.mp hi).2)
      rw [h0, add_zero]
    rw [hsplit]
    have hpt : ∀ i ∈ s, qk (e i) =
        w i - (Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixStd p f e k) *
          (w i * y i) := fun i hi ↦ by
      change chiSqOptVec p f e δ k (e i) = _
      rw [chiSqOptVec_apply_le p f e δ (Finset.mem_filter.mp hi).2]
      dsimp only [w, y]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, hsum_w, ← Finset.mul_sum, hsum_wy,
      mul_zero, sub_zero]
  have hqk_zero : ∀ i : Fin (Fintype.card X), k < i → qk (e i) = 0 := fun i hi ↦
    chiSqOptVec_apply_gt p f e δ hi
  have hqk_div : finChiSqDiv qk p ≤ δ := by
    rw [chiSqDiv_of_prefix_eq hp hp_pos e hqk_sum hqk_zero]
    have hpt : ∀ i ∈ s,
        w i * (qk (e i) / p (e i) - 1 / prefixMass p e k) ^ 2 =
          ((prefixMass p e k * δ - (1 - prefixMass p e k)) /
            (prefixMass p e k ^ 2 * prefixVar p f e k)) * (w i * y i ^ 2) := fun i hi ↦ by
      change w i * (chiSqOptVec p f e δ k (e i) / p (e i) - 1 / prefixMass p e k) ^ 2 = _
      rw [chiSqOptVec_apply_le p f e δ (Finset.mem_filter.mp hi).2]
      have hpx : p (e i) ≠ 0 := (hp_pos (e i)).ne'
      have hvar_eq : prefixStd p f e k ^ 2 = prefixVar p f e k :=
        Real.sq_sqrt hvar_pos.le
      have hrad_eq : Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) ^ 2 =
          prefixMass p e k * δ - (1 - prefixMass p e k) :=
        Real.sq_sqrt hfeas
      dsimp only [w, y]
      have hsub :
          p (e i) / prefixMass p e k *
              (1 - (f (e i) - prefixMean p f e k) / prefixStd p f e k *
                Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) / p (e i) -
            1 / prefixMass p e k =
            -(Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) *
              (f (e i) - prefixMean p f e k)) / (prefixMass p e k * prefixStd p f e k) := by
        field_simp [hpx, hm_ne, hstd_ne]
        ring
      rw [hsub, div_pow, neg_sq, mul_pow, hrad_eq, mul_pow, hvar_eq]
      have hvar_ne : prefixVar p f e k ≠ 0 := hvar_pos.ne'
      field_simp [hm_ne, hvar_ne]
    change prefixMass p e k * (∑ i ∈ s, w i * (qk (e i) / p (e i) - 1 / prefixMass p e k) ^ 2) +
      (1 - prefixMass p e k) / prefixMass p e k ≤ δ
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hsum_wy2]
    have hvar_ne : prefixVar p f e k ≠ 0 := hvar_pos.ne'
    have hid : prefixMass p e k *
        ((prefixMass p e k * δ - (1 - prefixMass p e k)) /
          (prefixMass p e k ^ 2 * prefixVar p f e k) * prefixVar p f e k) +
        (1 - prefixMass p e k) / prefixMass p e k = δ := by
      field_simp [hm_ne, hvar_ne]
      ring
    exact le_of_eq hid
  have hqk_mem : qk ∈ chiSqPrefixSet p e δ k := ⟨hqk_sum, hqk_div, hqk_zero⟩
  have hqk_exp : expectation qk f = optVal := by
    rw [expectation_of_prefix_eq f hp hp_pos e hqk_sum hqk_zero]
    have hpt : ∀ i ∈ s,
        w i * (qk (e i) / p (e i) - 1 / prefixMass p e k) * y i =
          -(Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) /
            (prefixMass p e k * prefixStd p f e k)) * (w i * y i ^ 2) := fun i hi ↦ by
      change w i * (chiSqOptVec p f e δ k (e i) / p (e i) - 1 / prefixMass p e k) * y i = _
      rw [chiSqOptVec_apply_le p f e δ (Finset.mem_filter.mp hi).2]
      have hpx : p (e i) ≠ 0 := (hp_pos (e i)).ne'
      dsimp only [w, y]
      field_simp [hpx, hm_ne, hstd_ne]
      ring
    change prefixMean p f e k + prefixMass p e k *
      (∑ i ∈ s, w i * (qk (e i) / p (e i) - 1 / prefixMass p e k) * y i) = optVal
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hsum_wy2]
    have hsq : prefixVar p f e k = prefixStd p f e k ^ 2 :=
      (Real.sq_sqrt hvar_pos.le).symm
    rw [hsq]
    dsimp only [optVal]
    field_simp [hm_ne, hstd_ne]
    ring
  have hopt_all : ∀ q ∈ chiSqPrefixSet p e δ k,
      optVal ≤ expectation q f ∧ (expectation q f = optVal → q = qk) := by
    intro q hq
    let u : Fin (Fintype.card X) → ℝ := fun i ↦ q (e i) / p (e i) - 1 / prefixMass p e k
    have hchi_q := chiSqDiv_of_prefix_eq hp hp_pos e hq.1 hq.2.2
    have hu2_le : ∑ i ∈ s, w i * u i ^ 2 ≤
        (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k ^ 2 := by
      have h1 : prefixMass p e k * (∑ i ∈ s, w i * u i ^ 2) +
          (1 - prefixMass p e k) / prefixMass p e k ≤ δ := by
        simpa only [w, u, s] using hchi_q.symm.trans_le hq.2.1
      have h2 : prefixMass p e k * (∑ i ∈ s, w i * u i ^ 2) ≤
          (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k := by
        linarith [show δ - (1 - prefixMass p e k) / prefixMass p e k =
            (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k by
          field_simp [hm_ne]]
      rw [le_div_iff₀ (sq_pos_of_pos hm_pos)]
      rw [le_div_iff₀ hm_pos] at h2
      nlinarith
    have hcs := finset_cauchy_schwarz_sq s w u y fun i hi ↦ (hw_pos i hi).le
    rw [hsum_wy2] at hcs
    have hwy_abs : |∑ i ∈ s, w i * u i * y i| ≤
        prefixStd p f e k * Real.sqrt (∑ i ∈ s, w i * u i ^ 2) := by
      have hsq : prefixStd p f e k ^ 2 = prefixVar p f e k := Real.sq_sqrt hvar_pos.le
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hstd_pos.le,
        ← Real.sqrt_mul (sq_nonneg _), hsq, mul_comm (prefixVar p f e k)]
      exact Real.sqrt_le_sqrt hcs
    have hsqrt_u2 : Real.sqrt (∑ i ∈ s, w i * u i ^ 2) ≤
        Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k := by
      calc
        Real.sqrt (∑ i ∈ s, w i * u i ^ 2)
          ≤ Real.sqrt ((prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k ^ 2) :=
              Real.sqrt_le_sqrt hu2_le
        _ = Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k := by
              rw [Real.sqrt_div hfeas, Real.sqrt_sq hm_pos.le]
    have hneg_lb : -(prefixStd p f e k *
        Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) / prefixMass p e k ≤
          ∑ i ∈ s, w i * u i * y i := by
      have h1 : -(prefixStd p f e k * Real.sqrt (∑ i ∈ s, w i * u i ^ 2)) ≤
          ∑ i ∈ s, w i * u i * y i := (abs_le.mp hwy_abs).1
      have h2 : prefixStd p f e k * Real.sqrt (∑ i ∈ s, w i * u i ^ 2) ≤
          prefixStd p f e k *
            (Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k) :=
        mul_le_mul_of_nonneg_left hsqrt_u2 hstd_pos.le
      have hmul_div :
          prefixStd p f e k *
              (Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k) =
            (prefixStd p f e k *
              Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) / prefixMass p e k := by
        ring
      have hneg_div :
          -(prefixStd p f e k * Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) /
              prefixMass p e k =
            -((prefixStd p f e k * Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) /
              prefixMass p e k) := by
        ring
      linarith
    have hexp_q := expectation_of_prefix_eq f hp hp_pos e hq.1 hq.2.2
    have hle_opt : optVal ≤ expectation q f := by
      rw [hexp_q]
      have hmul : -(prefixStd p f e k *
          Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) ≤
            prefixMass p e k * ∑ i ∈ s, w i * u i * y i := by
        have h := mul_le_mul_of_nonneg_left hneg_lb hm_pos.le
        rwa [mul_div_cancel₀ _ hm_ne] at h
      dsimp only [optVal]
      linarith
    refine ⟨hle_opt, fun heq ↦ ?_⟩
    have hwy_eq : prefixMass p e k * ∑ i ∈ s, w i * u i * y i =
        -(prefixStd p f e k * Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) := by
      dsimp only [optVal] at heq
      rw [hexp_q] at heq
      linarith
    have hwy_div : ∑ i ∈ s, w i * u i * y i =
        -(prefixStd p f e k * Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) /
          prefixMass p e k := by
      rw [← hwy_eq, mul_div_cancel_left₀ _ hm_ne]
    have hsqrt_eq : Real.sqrt (∑ i ∈ s, w i * u i ^ 2) =
        Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k := by
      apply le_antisymm hsqrt_u2
      have hlow : prefixStd p f e k *
          (Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k) ≤
            prefixStd p f e k * Real.sqrt (∑ i ∈ s, w i * u i ^ 2) := by
        have h1 : (prefixStd p f e k *
            Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) / prefixMass p e k ≤
              |∑ i ∈ s, w i * u i * y i| := by
          rw [hwy_div, abs_div, abs_neg, abs_of_pos hm_pos,
            abs_of_nonneg (mul_nonneg hstd_pos.le (Real.sqrt_nonneg _))]
        linarith [h1, hwy_abs, show prefixStd p f e k *
            (Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k) =
            (prefixStd p f e k * Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) /
              prefixMass p e k by ring]
      exact (mul_le_mul_iff_right₀ hstd_pos).mp hlow
    have hcs_eq : (∑ i ∈ s, w i * u i * y i) ^ 2 =
        (∑ i ∈ s, w i * u i ^ 2) * (∑ i ∈ s, w i * y i ^ 2) := by
      rw [hsum_wy2, hwy_div]
      have hu2_val : ∑ i ∈ s, w i * u i ^ 2 =
          (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k ^ 2 := by
        have hsq' : (Real.sqrt (∑ i ∈ s, w i * u i ^ 2)) ^ 2 =
            (Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) / prefixMass p e k) ^ 2 :=
          congrArg (· ^ 2) hsqrt_eq
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_pos i hi).le (sq_nonneg _)),
          div_pow, Real.sq_sqrt hfeas] at hsq'
        exact hsq'
      rw [hu2_val, div_pow, neg_sq, mul_pow, Real.sq_sqrt hfeas,
        show prefixStd p f e k ^ 2 = prefixVar p f e k from Real.sq_sqrt hvar_pos.le]
      ring
    obtain ⟨α, hα⟩ := (finset_cauchy_schwarz_eq_iff s w u y hw_pos hy_nz).mp hcs_eq
    have hα_val : α = -Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) /
        (prefixMass p e k * prefixStd p f e k) := by
      have hwy_α : ∑ i ∈ s, w i * u i * y i = α * prefixVar p f e k := by
        have hpt : ∀ i ∈ s, w i * u i * y i = α * (w i * y i ^ 2) := fun i hi ↦ by
          rw [hα i hi]
          ring
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hsum_wy2]
      rw [hwy_α, ← Real.sq_sqrt hvar_pos.le] at hwy_div
      change α * prefixStd p f e k ^ 2 =
        -(prefixStd p f e k * Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k))) /
          prefixMass p e k at hwy_div
      rw [eq_div_iff (mul_ne_zero hm_ne hstd_ne)]
      have h2 := congrArg (· * prefixMass p e k) hwy_div
      rw [div_mul_cancel₀ _ hm_ne] at h2
      have h3 : α * (prefixMass p e k * prefixStd p f e k) * prefixStd p f e k =
          -Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) * prefixStd p f e k := by
        linarith
      exact (mul_right_cancel₀ hstd_ne h3)
    ext x
    rw [← e.apply_symm_apply x]
    set i := e.symm x
    by_cases hik : i ≤ k
    · have hi_s : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩
      have hui := hα i hi_s
      rw [hα_val] at hui
      have hpx : p (e i) ≠ 0 := (hp_pos (e i)).ne'
      have hqi_eq : q (e i) = p (e i) * (1 / prefixMass p e k +
          (-Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) /
            (prefixMass p e k * prefixStd p f e k)) * y i) := by
        dsimp only [u] at hui
        have h1 : q (e i) / p (e i) = 1 / prefixMass p e k +
            -Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) /
              (prefixMass p e k * prefixStd p f e k) * y i :=
          sub_eq_iff_eq_add'.mp hui
        rw [← h1]
        field_simp [hpx]
      change q (e i) = chiSqOptVec p f e δ k (e i)
      rw [hqi_eq, chiSqOptVec_apply_le p f e δ hik]
      dsimp only [y]
      field_simp [hm_ne, hstd_ne]
      ring
    · have hgt : k < i := lt_of_not_ge hik
      change q (e i) = chiSqOptVec p f e δ k (e i)
      rw [hq.2.2 i hgt, chiSqOptVec_apply_gt p f e δ hgt]
  have hcrit_real_eq : chiSqCritRadius p f e k = (chiSqCritRadiusReal p f e k : WithTop ℝ) :=
    chiSqCritRadius_of_lt p f e hk
  have hdiff_k_pos : 0 < f (e k) - prefixMean p f e k := sub_pos.mpr hmv.2.1
  have hqk_k_pos_iff : 0 < qk (e k) ↔ (δ : WithTop ℝ) < chiSqCritRadius p f e k := by
    change 0 < chiSqOptVec p f e δ k (e k) ↔ _
    rw [hcrit_real_eq, WithTop.coe_lt_coe, chiSqCritRadiusReal_def,
      chiSqOptVec_apply_le p f e δ le_rfl]
    have hcoeff_pos : 0 < p (e k) / prefixMass p e k := div_pos (hp_pos (e k)) hm_pos
    rw [mul_pos_iff_of_pos_left hcoeff_pos, sub_pos, div_mul_eq_mul_div, div_lt_one hstd_pos]
    calc
      (f (e k) - prefixMean p f e k) *
          Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) < prefixStd p f e k
        ↔ Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) <
            prefixStd p f e k / (f (e k) - prefixMean p f e k) := by
            rw [lt_div_iff₀' hdiff_k_pos]
      _ ↔ prefixMass p e k * δ - (1 - prefixMass p e k) <
            (prefixStd p f e k / (f (e k) - prefixMean p f e k)) ^ 2 := by
            have hmul_pos : 0 < prefixStd p f e k / (f (e k) - prefixMean p f e k) :=
              div_pos hstd_pos hdiff_k_pos
            rw [Real.sqrt_lt' hmul_pos]
      _ ↔ prefixMass p e k * δ - (1 - prefixMass p e k) <
            prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 := by
            rw [div_pow, prefixStd_def, Real.sq_sqrt hvar_pos.le]
      _ ↔ δ < 1 / prefixMass p e k *
            (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 + 1 - prefixMass p e k) := by
            rw [sub_lt_iff_lt_add, ← lt_div_iff₀' hm_pos]
            have hrhs :
                1 / prefixMass p e k *
                    (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 + 1 -
                      prefixMass p e k) =
                  (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 +
                    (1 - prefixMass p e k)) / prefixMass p e k := by
              ring
            rw [hrhs]
  have hqk_k_zero_iff : qk (e k) = 0 ↔ (δ : WithTop ℝ) = chiSqCritRadius p f e k := by
    change chiSqOptVec p f e δ k (e k) = 0 ↔ _
    rw [hcrit_real_eq, WithTop.coe_eq_coe, chiSqCritRadiusReal_def,
      chiSqOptVec_apply_le p f e δ le_rfl]
    have hcoeff_ne : p (e k) / prefixMass p e k ≠ 0 := (div_pos (hp_pos (e k)) hm_pos).ne'
    rw [mul_eq_zero, or_iff_right hcoeff_ne, sub_eq_zero, eq_comm]
    calc
      (f (e k) - prefixMean p f e k) / prefixStd p f e k *
          Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) = 1
        ↔ Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) =
            prefixStd p f e k / (f (e k) - prefixMean p f e k) := by
            rw [div_mul_eq_mul_div, div_eq_one_iff_eq hstd_ne, mul_comm,
              ← eq_div_iff hdiff_k_pos.ne']
      _ ↔ prefixMass p e k * δ - (1 - prefixMass p e k) =
            (prefixStd p f e k / (f (e k) - prefixMean p f e k)) ^ 2 := by
            have hmul_pos : 0 < prefixStd p f e k / (f (e k) - prefixMean p f e k) :=
              div_pos hstd_pos hdiff_k_pos
            constructor
            · intro h
              rw [← h, Real.sq_sqrt hfeas]
            · intro h
              rw [h, Real.sqrt_sq hmul_pos.le]
      _ ↔ prefixMass p e k * δ - (1 - prefixMass p e k) =
            prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 := by
            rw [div_pow, prefixStd_def, Real.sq_sqrt hvar_pos.le]
      _ ↔ δ = 1 / prefixMass p e k *
            (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 + 1 - prefixMass p e k) := by
            rw [sub_eq_iff_eq_add, mul_comm, ← eq_div_iff hm_pos.ne']
            have hrhs :
                1 / prefixMass p e k *
                    (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 + 1 -
                      prefixMass p e k) =
                  (prefixVar p f e k / (f (e k) - prefixMean p f e k) ^ 2 +
                    (1 - prefixMass p e k)) / prefixMass p e k := by
              ring
            rw [hrhs]
  have hmono_pref : ∀ i ≤ k,
      1 - (f (e k) - prefixMean p f e k) / prefixStd p f e k *
          Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) ≤
        1 - (f (e i) - prefixMean p f e k) / prefixStd p f e k *
          Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) := by
    intro i hik
    have hle : f (e i) - prefixMean p f e k ≤ f (e k) - prefixMean p f e k :=
      sub_le_sub_right (he hik) _
    have hdiv : (f (e i) - prefixMean p f e k) / prefixStd p f e k ≤
        (f (e k) - prefixMean p f e k) / prefixStd p f e k :=
      div_le_div_of_nonneg_right hle hstd_pos.le
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)) 1
  have hqk_pos_all : 0 < qk (e k) → ∀ i ≤ k, 0 < qk (e i) := by
    intro hpos i hik
    change 0 < chiSqOptVec p f e δ k (e k) at hpos
    rw [chiSqOptVec_apply_le p f e δ le_rfl] at hpos
    have hcoeff_k : 0 < p (e k) / prefixMass p e k := div_pos (hp_pos (e k)) hm_pos
    have hfac_k : 0 < 1 - (f (e k) - prefixMean p f e k) / prefixStd p f e k *
        Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) :=
      (mul_pos_iff_of_pos_left hcoeff_k).mp hpos
    change 0 < chiSqOptVec p f e δ k (e i)
    rw [chiSqOptVec_apply_le p f e δ hik]
    exact mul_pos (div_pos (hp_pos (e i)) hm_pos) (lt_of_lt_of_le hfac_k (hmono_pref i hik))
  have hqk_nonneg_all : qk (e k) = 0 → ∀ i ≤ k, 0 ≤ qk (e i) := by
    intro hz i hik
    change chiSqOptVec p f e δ k (e k) = 0 at hz
    rw [chiSqOptVec_apply_le p f e δ le_rfl] at hz
    have hcoeff_k : p (e k) / prefixMass p e k ≠ 0 := (div_pos (hp_pos (e k)) hm_pos).ne'
    have hfac_k : 1 - (f (e k) - prefixMean p f e k) / prefixStd p f e k *
        Real.sqrt (prefixMass p e k * δ - (1 - prefixMass p e k)) = 0 :=
      (mul_eq_zero.mp hz).resolve_left hcoeff_k
    change 0 ≤ chiSqOptVec p f e δ k (e i)
    rw [chiSqOptVec_apply_le p f e δ hik]
    exact mul_nonneg (div_nonneg (hp_pos (e i)).le hm_pos.le)
      (hfac_k.symm.trans_le (hmono_pref i hik))
  exact ⟨⟨hqk_mem, hqk_exp, hopt_all⟩, ⟨hqk_k_pos_iff, hqk_pos_all⟩,
    ⟨hqk_k_zero_iff, hqk_nonneg_all⟩⟩

/-- **Antitonicity of critical radii:**
For a strictly positive probability distribution $p$ and sorting equivalence $e$ with $f \circ e$
monotone, the critical values $\delta_k \in \mathrm{WithTop}\,\mathbb{R}$ are non-increasing in
$k$ (so $j \le k \implies \delta_k \le \delta_j$). -/
theorem chiSqCritRadius_antitone [Nonempty X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Monotone (f ∘ e)) {j k : Fin (Fintype.card X)} (hjk : j ≤ k) :
    chiSqCritRadius p f e k ≤ chiSqCritRadius p f e j := by
  by_cases hj : j ≤ minSetEndIndex f e
  · rw [chiSqCritRadius_of_le p f e hj]
    exact le_top
  · have hj_gt : minSetEndIndex f e < j := lt_of_not_ge hj
    have hk_gt : minSetEndIndex f e < k := hj_gt.trans_le hjk
    rw [chiSqCritRadius_of_lt p f e hj_gt, chiSqCritRadius_of_lt p f e hk_gt, WithTop.coe_le_coe]
    rcases hjk.eq_or_lt with rfl | hjk_lt
    · exact le_rfl
    · by_contra! hlt
      have hjk_succ : ∀ a b : Fin (Fintype.card X), a < b → minSetEndIndex f e < a →
          chiSqCritRadiusReal p f e b ≤ chiSqCritRadiusReal p f e a := fun a b hab ha_gt ↦ by
        let rec step : ∀ m : ℕ, ∀ x y : Fin (Fintype.card X), y.1 - x.1 = m → x < y →
            minSetEndIndex f e < x →
            chiSqCritRadiusReal p f e y ≤ chiSqCritRadiusReal p f e x
          | 0, x, y, hm, hxy, _ => by
              have : x.1 < y.1 := hxy
              omega
          | 1, x, y, hm, hxy, hx_gt => by
              by_contra! hbad
              have hy_gt : minSetEndIndex f e < y := hx_gt.trans hxy
              let δy := chiSqCritRadiusReal p f e y
              have hy_feas : 0 ≤ prefixMass p e y * δy - (1 - prefixMass p e y) :=
                (chiSqPrefixSet_nonempty_iff hp hp_pos e δy y).2.mpr
                  (chiSqCritRadiusReal_pos hp hp_pos f e he hy_gt).2.le
              have hy_lem := lemma_lowerexpectationchi2 hp hp_pos f e he δy hy_gt hy_feas
              have hqy_y_zero : chiSqOptVec p f e δy y (e y) = 0 := by
                rw [hy_lem.2.2.1, chiSqCritRadius_of_lt p f e hy_gt]
              have hqy_mem_x : chiSqOptVec p f e δy y ∈ chiSqPrefixSet p e δy x := by
                refine ⟨hy_lem.1.1.1, hy_lem.1.1.2.1, fun i hi ↦ ?_⟩
                have hi_le_y : y < i ∨ i = y := by
                  have h1 : x.1 < i.1 := hi
                  have h2 : y.1 - x.1 = 1 := hm
                  have h3 : x.1 < y.1 := hxy
                  have hle : y ≤ i := Fin.le_def.mpr (by omega)
                  rcases hle.lt_or_eq with hlt_y | rfl
                  · exact Or.inl hlt_y
                  · exact Or.inr rfl
                rcases hi_le_y with hgt_y | rfl
                · exact hy_lem.1.1.2.2 i hgt_y
                · exact hqy_y_zero
              have hx_ne : (chiSqPrefixSet p e δy x).Nonempty := ⟨_, hqy_mem_x⟩
              have hx_feas := (chiSqPrefixSet_nonempty_iff hp hp_pos e δy x).1.mp hx_ne
              have hx_lem := lemma_lowerexpectationchi2 hp hp_pos f e he δy hx_gt hx_feas
              have hqx_neg : chiSqOptVec p f e δy x (e x) < 0 := by
                by_contra! hnn
                rcases hnn.eq_or_lt with hz | hpos
                · have heq := hx_lem.2.2.1.mp hz.symm
                  rw [chiSqCritRadius_of_lt p f e hx_gt, WithTop.coe_eq_coe] at heq
                  linarith
                · have hlt' := hx_lem.2.1.1.mp hpos
                  rw [chiSqCritRadius_of_lt p f e hx_gt, WithTop.coe_lt_coe] at hlt'
                  linarith
              have hneq : chiSqOptVec p f e δy y ≠ chiSqOptVec p f e δy x := fun h ↦ by
                have hval := congrFun h (e x)
                have hqy_x_nn : 0 ≤ chiSqOptVec p f e δy y (e x) :=
                  hy_lem.2.2.2 hqy_y_zero x hxy.le
                linarith
              have hstrict :
                  prefixMean p f e x -
                      prefixStd p f e x *
                        Real.sqrt (prefixMass p e x * δy - (1 - prefixMass p e x)) <
                    expectation (chiSqOptVec p f e δy y) f := by
                have hopt := hx_lem.1.2.2 _ hqy_mem_x
                exact lt_of_le_of_ne hopt.1 fun heq ↦ hneq (hopt.2 heq.symm)
              have hle_min :
                  expectation (chiSqOptVec p f e δy y) f ≤
                    prefixMean p f e x -
                      prefixStd p f e x *
                        Real.sqrt (prefixMass p e x * δy - (1 - prefixMass p e x)) := by
                rw [hy_lem.1.2.1]
                exact (hy_lem.1.2.2 _ (chiSqPrefixSet_mono p e δy hxy.le hx_lem.1.1)).1.trans_eq
                  hx_lem.1.2.1
              linarith
          | m + 2, x, y, hm, hxy, hx_gt => by
              let mid : Fin (Fintype.card X) :=
                ⟨x.1 + 1, Nat.lt_of_le_of_lt (by omega : x.1 + 1 ≤ y.1) y.isLt⟩
              have hx_mid : x < mid := by
                simp only [Fin.lt_def, mid]
                omega
              have hmid_y : mid < y := by
                simp only [Fin.lt_def, mid]
                omega
              have h1 := step 1 x mid (by simp [mid]) hx_mid hx_gt
              have h2 := step (m + 1) mid y (by simp [mid]; omega) hmid_y (hx_gt.trans hx_mid)
              exact h2.trans h1
        exact step (b.1 - a.1) a b rfl hab ha_gt
      exact absurd (hjk_succ j k hjk_lt hj_gt) (not_le_of_gt hlt)

end LemmaTwoAndPropOne

end Papers.arxiv_2605_30091
