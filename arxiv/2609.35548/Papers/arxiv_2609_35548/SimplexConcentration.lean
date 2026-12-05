module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Genheng Zhao, "A note on large clusters of
   $E_2$-numbers", arXiv:2609.35548, https://arxiv.org/abs/2609.35548. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Functionals
public import Papers.arxiv_2609_35548.OneDimAnsatz

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Product Sieve Ansatz, Simplex Concentration, and Good-Region Fiber Identity

This module formalizes the $k$-dimensional truncated product sieve profile $F_{k,A}$, the
$(k-1)$-dimensional good region $\mathcal{G}_m$, the simplex concentration asymptotics, and the
exact affine fiber cancellation on $\mathcal{G}_m$ from Section 4 of Genheng Zhao, *A note on
large clusters of $E_2$-numbers* (`arXiv:2609.35548`).

Given a one-dimensional profile $f : \mathbb{R} \to \mathbb{R}$ satisfying `IsAnsatzFn f` and a
scale parameter $A$, one defines on $\mathbb{R}^k$ the indicator-truncated product
$$
F_{k,A}(u) = \mathbf{1}_{\mathcal{R}_k}(u) \prod_{i=1}^k g_A(k u_i),
$$
and for each coordinate $m \in \{1, \dots, k\}$ the $(k-1)$-dimensional good region
$$
\mathcal{G}_m = \Bigl\{ u_{\widehat m} \in [0, \infty)^{\{i \ne m\}} :
  \sum_{i \ne m} u_i \le 1 - \frac{T_A}{k} \Bigr\}.
$$
When $E < r^2$ and $A = c \log k$ with $0 < c \le 1$, Chebyshev concentration for independent
copies of $X_A$ shows that $I_k(F_{k,A}) = (1 + o_f(1)) \gamma_A^k / k^k$ and that the analogous
$(k-1)$-factor integral over $\mathcal{G}_m$ equals $(1 + o_f(1)) \gamma_A^{k-1} / k^{k-1}$
uniformly in $m$. Moreover, on $\mathcal{G}_m$ the simplex cutoff does not constrain $u_m$ inside
the support of $g_A(k u_m)$, yielding an exact formula for $B_{m,\xi} - \frac{\theta}{\theta -
2\xi} A_m$ in terms of $H_A(2 k \xi / \theta)$.

## Main declarations

* `Papers.arxiv_2609_35548.productAnsatz`: the sharply truncated $k$-dimensional product sieve
  profile $F_{k,A}(u) = \mathbf{1}_{\mathcal{R}_k}(u) \prod_{i=1}^k g_A(k u_i)$, together with
  `extendSimplex_productAnsatz` and `memLp_extendSimplex_productAnsatz`.
* `Papers.arxiv_2609_35548.goodRegion`, `Papers.arxiv_2609_35548.goodRegionProdIntegral`:
  the $(k-1)$-dimensional good region $\mathcal{G}_m$ and the integral of
  $\prod_{i \ne m} g_A(k u_i)^2$ over $\mathcal{G}_m$.
* `Papers.arxiv_2609_35548.tendsto_cutoffTA_mul_log_div_natCast`: sublinear cutoff growth
  $T_{c \log k} / k \to 0$ as $k \to \infty$ for $0 < c \le 1$.
* `Papers.arxiv_2609_35548.tendsto_sonoIntegralI_productAnsatz_div`: simplex concentration
  asymptotic $I_k(F_{k, c \log k}) / (\gamma_{c \log k}^k / k^k) \to 1$ as $k \to \infty$.
* `Papers.arxiv_2609_35548.eventually_goodRegionProdIntegral_div_approx`: $(k-1)$-dimensional
  concentration asymptotic on $\mathcal{G}_m$, uniform across all coordinates $m : \mathrm{Fin}\,k$.
* `Papers.arxiv_2609_35548.fiberA_productAnsatz_on_goodRegion`,
  `Papers.arxiv_2609_35548.fiberB_productAnsatz_on_goodRegion`,
  `Papers.arxiv_2609_35548.fiberB_sub_fiberA_productAnsatz_on_goodRegion`: exact fiber
  evaluations and cancellation identity on $\mathcal{G}_m$.

## Source correspondence

* `\eqref{eq:F-product}`: `productAnsatz`, `productAnsatz_def`, `productAnsatz_of_mem`,
  `productAnsatz_of_notMem`, `extendSimplex_productAnsatz`, `memLp_extendSimplex_productAnsatz`.
* `\label{lem:concentration}`: `goodRegion`, `goodRegion_def`, `mem_goodRegion_iff`,
  `measurableSet_goodRegion`, `cutoffTA_le_of_mem_goodRegion`, `goodRegion_subset_unitCubeHat`,
  `goodRegionProdIntegral`, `goodRegionProdIntegral_def`, `tendsto_cutoffTA_mul_log_div_natCast`,
  `tendsto_sonoIntegralI_productAnsatz_div`, `eventually_goodRegionProdIntegral_div_approx`.
* `\eqref{eq:good-region-identity}`: `fiberA_productAnsatz_on_goodRegion`,
  `fiberB_productAnsatz_on_goodRegion`, `fiberB_sub_fiberA_productAnsatz_on_goodRegion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35548

open scoped Pointwise Topology
open Filter MeasureTheory Set

/-! ### Truncated product ansatz and good region -/

/-- Sharply truncated $k$-dimensional product sieve profile
$F_{k,A}(u) = \mathbf{1}_{\mathcal{R}_k}(u) \prod_{i=1}^k g_A(k u_i)$. -/
noncomputable def productAnsatz (k : ℕ) (f : ℝ → ℝ) (A : ℝ) (u : Fin k → ℝ) : ℝ :=
  (SemiprimeSieve.simplexRk k).indicator (fun u ↦ ∏ i : Fin k, weightGA f A ((k : ℝ) * u i)) u

/-- Definitional formula for `productAnsatz`. -/
theorem productAnsatz_def (k : ℕ) (f : ℝ → ℝ) (A : ℝ) (u : Fin k → ℝ) :
    productAnsatz k f A u =
      (SemiprimeSieve.simplexRk k).indicator
        (fun u ↦ ∏ i : Fin k, weightGA f A ((k : ℝ) * u i)) u := by
  rfl

/-- Inside the standard $k$-simplex $\mathcal{R}_k$, `productAnsatz` evaluates to the coordinate
product $\prod_i g_A(k u_i)$. -/
theorem productAnsatz_of_mem {k : ℕ} {f : ℝ → ℝ} {A : ℝ} {u : Fin k → ℝ}
    (hu : u ∈ SemiprimeSieve.simplexRk k) :
    productAnsatz k f A u = ∏ i : Fin k, weightGA f A ((k : ℝ) * u i) := by
  rw [productAnsatz_def]
  exact Set.indicator_of_mem hu _

/-- Outside the standard $k$-simplex $\mathcal{R}_k$, `productAnsatz` vanishes. -/
theorem productAnsatz_of_notMem {k : ℕ} {f : ℝ → ℝ} {A : ℝ} {u : Fin k → ℝ}
    (hu : u ∉ SemiprimeSieve.simplexRk k) :
    productAnsatz k f A u = 0 := by
  rw [productAnsatz_def]
  exact Set.indicator_of_notMem hu _

/-- Since `productAnsatz` already vanishes outside $\mathcal{R}_k$, applying
`SemiprimeSieve.extendSimplex` leaves it unchanged. -/
@[simp, grind =]
theorem extendSimplex_productAnsatz (k : ℕ) (f : ℝ → ℝ) (A : ℝ) :
    SemiprimeSieve.extendSimplex (productAnsatz k f A) = productAnsatz k f A := by
  ext u
  by_cases hu : u ∈ SemiprimeSieve.simplexRk k
  · exact SemiprimeSieve.extendSimplex_of_mem _ hu
  · rw [SemiprimeSieve.extendSimplex_of_notMem _ hu, productAnsatz_of_notMem hu]

private theorem isClosed_simplexRk (k : ℕ) : IsClosed (SemiprimeSieve.simplexRk k) := by
  rw [SemiprimeSieve.simplexRk_def]
  have h1 : IsClosed {u : Fin k → ℝ | ∀ i, 0 ≤ u i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply i)
  have h2 : IsClosed {u : Fin k → ℝ | ∑ i, u i ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

private theorem isCompact_simplexRk (k : ℕ) : IsCompact (SemiprimeSieve.simplexRk k) := by
  refine (isCompact_univ_pi fun _ : Fin k ↦
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_simplexRk k) fun u hu i _ ↦ ?_
  rw [SemiprimeSieve.mem_simplexRk_iff] at hu
  refine ⟨hu.1 i, ?_⟩
  have hle : u i ≤ ∑ j : Fin k, u j :=
    Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ i)
  exact hle.trans hu.2

private theorem continuousOn_weightGA_Icc {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 0 < A) :
    ContinuousOn (weightGA f A) (Icc 0 (cutoffTA A)) := by
  have hderiv_cont : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))
      (by norm_num)
  have hy_cont : ContinuousOn (logCoordYA A) (Icc 0 (cutoffTA A)) := by
    have heq : logCoordYA A = fun s ↦ Real.log (1 + A * s) / A := funext (logCoordYA_def A)
    rw [heq]
    refine (ContinuousOn.log
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_).div_const A
    intro s hs
    dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
    have : 1 ≤ 1 + A * s := by nlinarith [hs.1]
    linarith
  have hcont : ContinuousOn
      (fun s ↦ derivWithin f (Icc 0 1) (logCoordYA A s) / (1 + A * s))
      (Icc 0 (cutoffTA A)) := by
    refine ContinuousOn.div (hderiv_cont.comp hy_cont fun s hs ↦ logCoordYA_mem_Icc hA hs)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
    intro s hs
    have : 1 ≤ 1 + A * s := by nlinarith [hs.1]
    linarith
  exact hcont.congr fun s hs ↦ weightGA_of_mem hs

private theorem measurable_weightGA {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 0 < A) :
    Measurable (weightGA f A) := by
  refine measurable_of_restrict_of_restrict_compl (s := Icc 0 (cutoffTA A)) measurableSet_Icc ?_ ?_
  · exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_weightGA_Icc hf hA)).measurable
  · have hzero : (Icc 0 (cutoffTA A))ᶜ.domRestrict (weightGA f A) = 0 := by
      ext ⟨s, hs⟩
      exact weightGA_of_notMem hs
    rw [hzero]
    exact measurable_const

private theorem exists_norm_weightGA_le {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 0 < A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, ‖weightGA f A s‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_weightGA_Icc hf hA)
  refine ⟨max M₀ 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc 0 (cutoffTA A)
  · exact (hM₀ s hs).trans (le_max_left _ _)
  · rw [weightGA_of_notMem hs, norm_zero]
    exact le_max_right _ _

/-- For every valid profile `f` and scale `0 < A`, the zero-extended product ansatz belongs to
$L^2(\mathbb{R}^k)$. -/
theorem memLp_extendSimplex_productAnsatz {k : ℕ} {f : ℝ → ℝ} {A : ℝ}
    (hf : IsAnsatzFn f) (hA : 0 < A) :
    MemLp (SemiprimeSieve.extendSimplex (productAnsatz k f A)) 2 volume := by
  rw [extendSimplex_productAnsatz]
  let G : (Fin k → ℝ) → ℝ := fun u ↦ ∏ i : Fin k, weightGA f A ((k : ℝ) * u i)
  have hpa : productAnsatz k f A = (SemiprimeSieve.simplexRk k).indicator G :=
    funext (productAnsatz_def k f A)
  rw [hpa, memLp_indicator_iff_restrict (isClosed_simplexRk k).measurableSet.nullMeasurableSet]
  have hmeasG : Measurable G :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_weightGA hf hA).comp (measurable_const.mul (measurable_pi_apply i))
  obtain ⟨M, _, hM⟩ := exists_norm_weightGA_le hf hA
  have hfin : IsFiniteMeasure (volume.restrict (SemiprimeSieve.simplexRk k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_simplexRk k).measure_lt_top⟩
  refine MemLp.of_bound hmeasG.aestronglyMeasurable (M ^ k)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [G]
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc
    (∏ i : Fin k, |weightGA f A ((k : ℝ) * u i)|)
      ≤ ∏ _ : Fin k, M := by
        gcongr with i
        simpa [Real.norm_eq_abs] using hM ((k : ℝ) * u i)
    _ = M ^ k := by simp

/-- The $(k-1)$-dimensional good region
$\mathcal{G}_m = \{u_{\widehat m} : (\forall i,\, 0 \le u_i) \land
\sum_{i \ne m} u_i \le 1 - T_A / k\}$. -/
def goodRegion {k : ℕ} (m : Fin k) (A : ℝ) : Set ({i : Fin k // i ≠ m} → ℝ) :=
  {uHat | (∀ i, 0 ≤ uHat i) ∧ (∑ i, uHat i) ≤ 1 - cutoffTA A / (k : ℝ)}

/-- Definitional formula for `goodRegion`. -/
theorem goodRegion_def {k : ℕ} (m : Fin k) (A : ℝ) :
    goodRegion m A =
      {uHat | (∀ i, 0 ≤ uHat i) ∧ (∑ i, uHat i) ≤ 1 - cutoffTA A / (k : ℝ)} := by
  rfl

/-- Membership characterization for `goodRegion`. -/
@[simp, grind =]
theorem mem_goodRegion_iff {k : ℕ} {m : Fin k} {A : ℝ}
    {uHat : {i : Fin k // i ≠ m} → ℝ} :
    uHat ∈ goodRegion m A ↔
      (∀ i, 0 ≤ uHat i) ∧ (∑ i, uHat i) ≤ 1 - cutoffTA A / (k : ℝ) := by
  rfl

/-- Measurability of `goodRegion m A`. -/
theorem measurableSet_goodRegion {k : ℕ} (m : Fin k) (A : ℝ) :
    MeasurableSet (goodRegion m A) := by
  rw [goodRegion_def]
  have h1 : IsClosed {uHat : {i : Fin k // i ≠ m} → ℝ | ∀ i, 0 ≤ uHat i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply i)
  have h2 : IsClosed {uHat : {i : Fin k // i ≠ m} → ℝ |
      (∑ i, uHat i) ≤ 1 - cutoffTA A / (k : ℝ)} :=
    isClosed_le (by fun_prop) continuous_const
  exact (h1.inter h2).measurableSet

/-- Nonemptiness of `goodRegion m A` at a point `uHat` forces `cutoffTA A ≤ k`. -/
theorem cutoffTA_le_of_mem_goodRegion {k : ℕ} {m : Fin k} {A : ℝ}
    {uHat : {i : Fin k // i ≠ m} → ℝ} (hu : uHat ∈ goodRegion m A) :
    cutoffTA A ≤ (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr m.pos
  rw [mem_goodRegion_iff] at hu
  have hsum_nn : 0 ≤ ∑ i, uHat i := Finset.sum_nonneg fun i _ ↦ hu.1 i
  have hdiv_le : cutoffTA A / (k : ℝ) ≤ 1 := by linarith [hu.2]
  exact (div_le_one hk_pos).mp hdiv_le

/-- For `0 < A`, the good region `goodRegion m A` is contained in the $(k-1)$-dimensional unit
cube `SemiprimeSieve.unitCubeHat m`. -/
theorem goodRegion_subset_unitCubeHat {k : ℕ} {m : Fin k} {A : ℝ} (hA : 0 < A) :
    goodRegion m A ⊆ SemiprimeSieve.unitCubeHat m := by
  intro uHat hu
  rw [SemiprimeSieve.unitCubeHat_def]
  intro i _
  rw [mem_goodRegion_iff] at hu
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr m.pos
  have hT_pos : 0 < cutoffTA A / (k : ℝ) := div_pos (cutoffTA_pos hA) hk_pos
  have hle_sum : uHat i ≤ ∑ j, uHat j :=
    Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ i)
  exact ⟨hu.1 i, by linarith [hu.2]⟩

/-- Squared product integral over the $(k-1)$-dimensional good region $\mathcal{G}_m$:
$\int_{\mathcal{G}_m} \prod_{i \ne m} g_A(k u_i)^2\,du_{\widehat m}$. -/
noncomputable def goodRegionProdIntegral {k : ℕ} (m : Fin k) (f : ℝ → ℝ) (A : ℝ) : ℝ :=
  ∫ uHat in goodRegion m A,
    ∏ i : {i : Fin k // i ≠ m}, (weightGA f A ((k : ℝ) * uHat i)) ^ 2

/-- Definitional formula for `goodRegionProdIntegral`. -/
theorem goodRegionProdIntegral_def {k : ℕ} (m : Fin k) (f : ℝ → ℝ) (A : ℝ) :
    goodRegionProdIntegral m f A =
      ∫ uHat in goodRegion m A,
        ∏ i : {i : Fin k // i ≠ m}, (weightGA f A ((k : ℝ) * uHat i)) ^ 2 := by
  rfl

/-! ### Scaling helpers and simplex concentration -/

private theorem smul_scaledSimplex_eq {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R) (L : ℝ) :
    R • {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ L / R} =
      {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ L} := by
  ext x
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    refine ⟨fun i ↦ mul_nonneg hR.le (hu1 i), ?_⟩
    have hsum : (∑ i : ι, (R • u) i) = R * ∑ i : ι, u i := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hsum]
    calc
      R * ∑ i : ι, u i ≤ R * (L / R) := mul_le_mul_of_nonneg_left hu2 hR.le
      _ = L := mul_div_cancel₀ L hR.ne'
  · rintro ⟨hx1, hx2⟩
    refine ⟨R⁻¹ • x, ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hR.le) (hx1 i), ?_⟩,
      smul_inv_smul₀ hR.ne' x⟩
    have hsum : (∑ i : ι, (R⁻¹ • x) i) = R⁻¹ * ∑ i : ι, x i := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hsum, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hx2 (inv_nonneg.mpr hR.le)

private theorem setIntegral_prod_weightGA_sq_scaledSimplex {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (A : ℝ) {R : ℝ} (hR : 0 < R) (L : ℝ) :
    (∫ u in {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ L / R},
        ∏ i : ι, (weightGA f A (R * u i)) ^ 2) =
      (1 / R ^ Fintype.card ι) *
        ∫ x in {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ L},
          ∏ i : ι, (weightGA f A (x i)) ^ 2 := by
  let G : (ι → ℝ) → ℝ := fun x ↦ ∏ i : ι, (weightGA f A (x i)) ^ 2
  have hcomp : (fun u : ι → ℝ ↦ ∏ i : ι, (weightGA f A (R * u i)) ^ 2) = fun u ↦ G (R • u) :=
    rfl
  rw [hcomp, (volume : Measure (ι → ℝ)).setIntegral_comp_smul_of_pos G _ hR,
    smul_scaledSimplex_eq hR L, Module.finrank_pi, smul_eq_mul, one_div]

private theorem meanXA_nonneg_of_one_lt {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A) :
    0 ≤ meanXA f A := by
  rw [meanXA_def]
  exact div_nonneg
    (intervalIntegral.integral_nonneg (cutoffTA_pos (zero_lt_one.trans hA)).le
      fun s hs ↦ mul_nonneg hs.1 (sq_nonneg _))
    (gammaA_pos hf hA).le

/-- Sublinear cutoff growth: for $0 < c \le 1$, $T_{c \log k} / k \to 0$ as $k \to \infty$. -/
theorem tendsto_cutoffTA_mul_log_div_natCast {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    Tendsto (fun k : ℕ ↦ cutoffTA (c * Real.log (k : ℝ)) / (k : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun k : ℕ ↦ c * Real.log (k : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₀
  have hinv : Tendsto (fun k : ℕ ↦ (c * Real.log (k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hA : 0 < c * Real.log (k : ℝ) := mul_pos hc₀ (Real.log_pos hk1)
    exact div_nonneg (cutoffTA_pos hA).le (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hk0 : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans hk1
    have hA : 0 < c * Real.log (k : ℝ) := mul_pos hc₀ (Real.log_pos hk1)
    have hexp : Real.exp (c * Real.log (k : ℝ)) ≤ (k : ℝ) := by
      have hrpow : Real.exp (c * Real.log (k : ℝ)) = (k : ℝ) ^ c := by
        rw [mul_comm, ← Real.rpow_def_of_pos hk0]
      rw [hrpow]
      exact (Real.rpow_le_rpow_of_exponent_le hk1.le hc₁).trans_eq (Real.rpow_one (k : ℝ))
    rw [cutoffTA_def, div_div]
    calc
      (Real.exp (c * Real.log (k : ℝ)) - 1) / (c * Real.log (k : ℝ) * (k : ℝ))
        ≤ (k : ℝ) / (c * Real.log (k : ℝ) * (k : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos hA hk0).le
      _ = (c * Real.log (k : ℝ))⁻¹ := by field_simp [hA.ne', hk0.ne']

/-- Simplex concentration for Sono's $I$-functional: if $E < r^2$ and $0 < c \le 1$, then
$I_k(F_{k, c \log k}) / (\gamma_{c \log k}^k / k^k) \to 1$ as $k \to \infty$. -/
theorem tendsto_sonoIntegralI_productAnsatz_div {f : ℝ → ℝ} (hf : IsAnsatzFn f)
    (hE : dirichletEnergy f < (slopeR f) ^ 2) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    Tendsto
      (fun k : ℕ ↦
        SemiprimeSieve.sonoIntegralI k (productAnsatz k f (c * Real.log (k : ℝ))) /
          ((gammaA f (c * Real.log (k : ℝ))) ^ k / (k : ℝ) ^ k))
      atTop (𝓝 1) := by
  let μ₀ : ℝ := dirichletEnergy f / (slopeR f) ^ 2
  have hμ₀_lt : μ₀ < 1 := (div_lt_one hf.slopeR_sq_pos).mpr hE
  let δ : ℝ := (1 - μ₀) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hA_top : Tendsto (fun k : ℕ ↦ c * Real.log (k : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₀
  have hmean : Tendsto (fun k : ℕ ↦ meanXA f (c * Real.log (k : ℝ))) atTop (𝓝 μ₀) :=
    (tendsto_meanXA hf).comp hA_top
  have hupper :
      Tendsto (fun k : ℕ ↦ (cutoffTA (c * Real.log (k : ℝ)) / (k : ℝ)) / δ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_cutoffTA_mul_log_div_natCast hc₀ hc₁).div_const (δ ^ 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  have hevA : ∀ᶠ k : ℕ in atTop, 1 < c * Real.log (k : ℝ) :=
    hA_top.eventually (eventually_gt_atTop 1)
  have hevμ : ∀ᶠ k : ℕ in atTop, meanXA f (c * Real.log (k : ℝ)) < μ₀ + δ :=
    hmean.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 2, hevA, hevμ] with k hk hA hμ
  let A : ℝ := c * Real.log (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hγ_pos : 0 < gammaA f A := gammaA_pos hf hA
  have hμ_nn : 0 ≤ meanXA f A := meanXA_nonneg_of_one_lt hf hA
  have h1sub_ge : δ ≤ 1 - meanXA f A := by dsimp only [δ] at hμ ⊢; linarith
  have hμ_le_one : meanXA f A ≤ 1 := by linarith
  have hL : (Fintype.card (Fin k) : ℝ) * meanXA f A < (k : ℝ) := by
    rw [Fintype.card_fin]
    have : 1 - meanXA f A > 0 := hδ_pos.trans_le h1sub_ge
    nlinarith
  let J : ℝ :=
    ∫ x in {x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ (k : ℝ)},
      ∏ i : Fin k, (weightGA f A (x i)) ^ 2
  have hI_eq : SemiprimeSieve.sonoIntegralI k (productAnsatz k f A) =
      (1 / (k : ℝ) ^ k) * J := by
    rw [SemiprimeSieve.sonoIntegralI_def]
    have hcongr : EqOn (fun u ↦ (productAnsatz k f A u) ^ 2)
        (fun u ↦ ∏ i : Fin k, (weightGA f A ((k : ℝ) * u i)) ^ 2)
        (SemiprimeSieve.simplexRk k) := by
      intro u hu
      dsimp only
      rw [productAnsatz_of_mem hu, Finset.prod_pow]
    rw [setIntegral_congr_fun (isClosed_simplexRk k).measurableSet hcongr]
    have hset : SemiprimeSieve.simplexRk k =
        {u : Fin k → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ (k : ℝ) / (k : ℝ)} := by
      rw [SemiprimeSieve.simplexRk_def, div_self hk_pos.ne']
    rw [hset, setIntegral_prod_weightGA_sq_scaledSimplex f A hk_pos (k : ℝ), Fintype.card_fin]
  have hquot :
      SemiprimeSieve.sonoIntegralI k (productAnsatz k f A) /
          ((gammaA f A) ^ k / (k : ℝ) ^ k) =
        J / (gammaA f A) ^ k := by
    rw [hI_eq]
    have hk_pow : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk_pos.ne'
    have hγ_pow : (gammaA f A) ^ k ≠ 0 := pow_ne_zero k hγ_pos.ne'
    field_simp [hk_pow, hγ_pow]
  obtain ⟨hrem_nn, hrem_le⟩ := prod_weightGA_sq_simplex_concentration (ι := Fin k) hf hA hL
  rw [Fintype.card_fin] at hrem_nn hrem_le
  have hγ_pow_pos : 0 < (gammaA f A) ^ k := pow_pos hγ_pos k
  rw [hquot, Real.norm_eq_abs]
  have habs : |J / (gammaA f A) ^ k - 1| = ((gammaA f A) ^ k - J) / (gammaA f A) ^ k := by
    have hsub_eq : J / (gammaA f A) ^ k - 1 = -(((gammaA f A) ^ k - J) / (gammaA f A) ^ k) := by
      field_simp [hγ_pow_pos.ne']
      ring
    rw [hsub_eq, abs_neg, abs_of_nonneg (div_nonneg hrem_nn hγ_pow_pos.le)]
  rw [habs]
  have hstep1 : ((gammaA f A) ^ k - J) / (gammaA f A) ^ k ≤
      ((k : ℝ) * cutoffTA A * meanXA f A) / ((k : ℝ) - (k : ℝ) * meanXA f A) ^ 2 := by
    rw [div_le_iff₀ hγ_pow_pos]
    convert hrem_le using 1
    ring
  have hT_pos : 0 < cutoffTA A := cutoffTA_pos (zero_lt_one.trans hA)
  have hden_eq : ((k : ℝ) - (k : ℝ) * meanXA f A) ^ 2 =
      (k : ℝ) ^ 2 * (1 - meanXA f A) ^ 2 := by ring
  have hden_ge : (k : ℝ) ^ 2 * δ ^ 2 ≤ ((k : ℝ) - (k : ℝ) * meanXA f A) ^ 2 := by
    rw [hden_eq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδ_pos.le h1sub_ge 2) (sq_nonneg _)
  have hnum_le : (k : ℝ) * cutoffTA A * meanXA f A ≤ (k : ℝ) * cutoffTA A :=
    mul_le_of_le_one_right (mul_pos hk_pos hT_pos).le hμ_le_one
  calc
    ((gammaA f A) ^ k - J) / (gammaA f A) ^ k
      ≤ ((k : ℝ) * cutoffTA A * meanXA f A) / ((k : ℝ) - (k : ℝ) * meanXA f A) ^ 2 := hstep1
    _ ≤ ((k : ℝ) * cutoffTA A) / ((k : ℝ) ^ 2 * δ ^ 2) :=
        div_le_div₀ (mul_nonneg hk_pos.le hT_pos.le) hnum_le
          (mul_pos (sq_pos_of_pos hk_pos) (sq_pos_of_pos hδ_pos)) hden_ge
    _ = (cutoffTA A / (k : ℝ)) / δ ^ 2 := by field_simp [hk_pos.ne', hδ_pos.ne']

/-- Uniform $(k-1)$-dimensional simplex concentration on the good region $\mathcal{G}_m$: if
$E < r^2$ and $0 < c \le 1$, then for every $\varepsilon > 0$ and all sufficiently large $k$,
$|\mathrm{goodRegionProdIntegral}\,m\,f\,(c \log k) / (\gamma_{c \log k}^{k-1} / k^{k-1}) - 1|
< \varepsilon$ simultaneously for all $m : \mathrm{Fin}\,k$. -/
theorem eventually_goodRegionProdIntegral_div_approx {f : ℝ → ℝ} (hf : IsAnsatzFn f)
    (hE : dirichletEnergy f < (slopeR f) ^ 2) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ m : Fin k,
      |goodRegionProdIntegral m f (c * Real.log (k : ℝ)) /
          ((gammaA f (c * Real.log (k : ℝ))) ^ (k - 1) / (k : ℝ) ^ (k - 1)) - 1| < ε := by
  intro ε hε
  let μ₀ : ℝ := dirichletEnergy f / (slopeR f) ^ 2
  have hμ₀_lt : μ₀ < 1 := (div_lt_one hf.slopeR_sq_pos).mpr hE
  let δ : ℝ := (1 - μ₀) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
  have hA_top : Tendsto (fun k : ℕ ↦ c * Real.log (k : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₀
  have hmean : Tendsto (fun k : ℕ ↦ meanXA f (c * Real.log (k : ℝ))) atTop (𝓝 μ₀) :=
    (tendsto_meanXA hf).comp hA_top
  have hT_div := tendsto_cutoffTA_mul_log_div_natCast hc₀ hc₁
  have hupper :
      Tendsto (fun k : ℕ ↦ (cutoffTA (c * Real.log (k : ℝ)) / (k : ℝ)) / (δ / 2) ^ 2)
        atTop (𝓝 0) := by
    simpa using hT_div.div_const ((δ / 2) ^ 2)
  have hevA : ∀ᶠ k : ℕ in atTop, 1 < c * Real.log (k : ℝ) :=
    hA_top.eventually (eventually_gt_atTop 1)
  have hevμ : ∀ᶠ k : ℕ in atTop, meanXA f (c * Real.log (k : ℝ)) < μ₀ + δ :=
    hmean.eventually (eventually_lt_nhds (by linarith))
  have hevT : ∀ᶠ k : ℕ in atTop, cutoffTA (c * Real.log (k : ℝ)) / (k : ℝ) < δ / 2 :=
    hT_div.eventually (eventually_lt_nhds hδ2_pos)
  have hevε : ∀ᶠ k : ℕ in atTop,
      (cutoffTA (c * Real.log (k : ℝ)) / (k : ℝ)) / (δ / 2) ^ 2 < ε :=
    hupper.eventually (eventually_lt_nhds hε)
  filter_upwards [eventually_ge_atTop 2, hevA, hevμ, hevT, hevε] with k hk hA hμ hTk hεk m
  let A : ℝ := c * Real.log (k : ℝ)
  let ι := {i : Fin k // i ≠ m}
  have hcard : Fintype.card ι = k - 1 := by simp [ι]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hγ_pos : 0 < gammaA f A := gammaA_pos hf hA
  have hT_pos : 0 < cutoffTA A := cutoffTA_pos (zero_lt_one.trans hA)
  have hμ_nn : 0 ≤ meanXA f A := meanXA_nonneg_of_one_lt hf hA
  have h1sub_ge : δ ≤ 1 - meanXA f A := by dsimp only [δ] at hμ ⊢; linarith
  have hμ_le_one : meanXA f A ≤ 1 := by linarith
  have hcard_le : (Fintype.card ι : ℝ) ≤ (k : ℝ) := by
    rw [hcard]
    exact_mod_cast Nat.sub_le k 1
  let L : ℝ := (k : ℝ) - cutoffTA A
  have hgap : (k : ℝ) * (δ / 2) ≤ L - (Fintype.card ι : ℝ) * meanXA f A := by
    have hmul_le : (Fintype.card ι : ℝ) * meanXA f A ≤ (k : ℝ) * meanXA f A :=
      mul_le_mul_of_nonneg_right hcard_le hμ_nn
    have hTk' : cutoffTA A < (k : ℝ) * (δ / 2) := by
      have := (div_lt_iff₀ hk_pos).mp hTk
      linarith
    dsimp only [L]
    nlinarith
  have hL : (Fintype.card ι : ℝ) * meanXA f A < L := by
    have : 0 < (k : ℝ) * (δ / 2) := mul_pos hk_pos hδ2_pos
    linarith
  let Jm : ℝ :=
    ∫ x in {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ L},
      ∏ i : ι, (weightGA f A (x i)) ^ 2
  have hG_eq : goodRegionProdIntegral m f A = (1 / (k : ℝ) ^ (k - 1)) * Jm := by
    rw [goodRegionProdIntegral_def]
    have hset : goodRegion m A =
        {uHat : ι → ℝ | (∀ i, 0 ≤ uHat i) ∧ ∑ i, uHat i ≤ L / (k : ℝ)} := by
      rw [goodRegion_def]
      have hdiv : L / (k : ℝ) = 1 - cutoffTA A / (k : ℝ) := by
        dsimp only [L]
        rw [sub_div, div_self hk_pos.ne']
      rw [hdiv]
    rw [hset, setIntegral_prod_weightGA_sq_scaledSimplex f A hk_pos L, hcard]
  have hquot :
      goodRegionProdIntegral m f A / ((gammaA f A) ^ (k - 1) / (k : ℝ) ^ (k - 1)) =
        Jm / (gammaA f A) ^ (k - 1) := by
    rw [hG_eq]
    have hk_pow : (k : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hk_pos.ne'
    have hγ_pow : (gammaA f A) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hγ_pos.ne'
    field_simp [hk_pow, hγ_pow]
  obtain ⟨hrem_nn, hrem_le⟩ := prod_weightGA_sq_simplex_concentration (ι := ι) hf hA hL
  rw [hcard] at hrem_nn
  have hγ_pow_pos : 0 < (gammaA f A) ^ (k - 1) := pow_pos hγ_pos (k - 1)
  have habs :
      |Jm / (gammaA f A) ^ (k - 1) - 1| =
        ((gammaA f A) ^ (k - 1) - Jm) / (gammaA f A) ^ (k - 1) := by
    have hsub_eq :
        Jm / (gammaA f A) ^ (k - 1) - 1 =
          -(((gammaA f A) ^ (k - 1) - Jm) / (gammaA f A) ^ (k - 1)) := by
      field_simp [hγ_pow_pos.ne']
      ring
    rw [hsub_eq, abs_neg, abs_of_nonneg (div_nonneg hrem_nn hγ_pow_pos.le)]
  rw [hquot, habs]
  have hstep1 :
      ((gammaA f A) ^ (k - 1) - Jm) / (gammaA f A) ^ (k - 1) ≤
        ((Fintype.card ι : ℝ) * cutoffTA A * meanXA f A) /
          (L - (Fintype.card ι : ℝ) * meanXA f A) ^ 2 := by
    rw [div_le_iff₀ hγ_pow_pos]
    rw [hcard] at hrem_le ⊢
    convert hrem_le using 1
    ring
  have hnum_le : (Fintype.card ι : ℝ) * cutoffTA A * meanXA f A ≤ (k : ℝ) * cutoffTA A := by
    calc
      (Fintype.card ι : ℝ) * cutoffTA A * meanXA f A
        ≤ (k : ℝ) * cutoffTA A * meanXA f A :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard_le hT_pos.le) hμ_nn
      _ ≤ (k : ℝ) * cutoffTA A :=
          mul_le_of_le_one_right (mul_pos hk_pos hT_pos).le hμ_le_one
  have hden_ge :
      (k : ℝ) ^ 2 * (δ / 2) ^ 2 ≤ (L - (Fintype.card ι : ℝ) * meanXA f A) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_pos hk_pos hδ2_pos).le hgap 2
    linarith [show ((k : ℝ) * (δ / 2)) ^ 2 = (k : ℝ) ^ 2 * (δ / 2) ^ 2 by ring]
  calc
    ((gammaA f A) ^ (k - 1) - Jm) / (gammaA f A) ^ (k - 1)
      ≤ ((Fintype.card ι : ℝ) * cutoffTA A * meanXA f A) /
          (L - (Fintype.card ι : ℝ) * meanXA f A) ^ 2 := hstep1
    _ ≤ ((k : ℝ) * cutoffTA A) / ((k : ℝ) ^ 2 * (δ / 2) ^ 2) :=
        div_le_div₀ (mul_nonneg hk_pos.le hT_pos.le) hnum_le
          (mul_pos (sq_pos_of_pos hk_pos) (sq_pos_of_pos hδ2_pos)) hden_ge
    _ = (cutoffTA A / (k : ℝ)) / (δ / 2) ^ 2 := by field_simp [hk_pos.ne', hδ2_pos.ne']
    _ < ε := hεk

/-! ### Exact fiber evaluations and good-region cancellation identity -/

private theorem sum_insertCoord_eq {k : ℕ} (m : Fin k) (uHat : {i : Fin k // i ≠ m} → ℝ) (v : ℝ) :
    (∑ j : Fin k, SemiprimeSieve.insertCoord m uHat v j) =
      v + ∑ i : {i : Fin k // i ≠ m}, uHat i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), SemiprimeSieve.insertCoord_same]
  congr 1
  refine (Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun i _ ↦ (SemiprimeSieve.insertCoord_coe m uHat v i).symm)).symm

private theorem prod_weightGA_insertCoord_eq {k : ℕ} (m : Fin k) (f : ℝ → ℝ) (A : ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) (v : ℝ) :
    (∏ j : Fin k, weightGA f A ((k : ℝ) * SemiprimeSieve.insertCoord m uHat v j)) =
      weightGA f A ((k : ℝ) * v) *
        ∏ i : {i : Fin k // i ≠ m}, weightGA f A ((k : ℝ) * uHat i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), SemiprimeSieve.insertCoord_same]
  congr 1
  refine (Finset.prod_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun i _ ↦ by rw [SemiprimeSieve.insertCoord_coe])).symm

private theorem productAnsatz_insertCoord_of_mem_goodRegion {k : ℕ} (m : Fin k) (f : ℝ → ℝ)
    (A : ℝ) {uHat : {i : Fin k // i ≠ m} → ℝ} (hu : uHat ∈ goodRegion m A) {v : ℝ} (hv : 0 ≤ v) :
    productAnsatz k f A (SemiprimeSieve.insertCoord m uHat v) =
      weightGA f A ((k : ℝ) * v) *
        ∏ i : {i : Fin k // i ≠ m}, weightGA f A ((k : ℝ) * uHat i) := by
  let u := SemiprimeSieve.insertCoord m uHat v
  by_cases hmem : u ∈ SemiprimeSieve.simplexRk k
  · rw [productAnsatz_of_mem hmem]
    exact prod_weightGA_insertCoord_eq m f A uHat v
  · rw [productAnsatz_of_notMem hmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr m.pos
    rw [mem_goodRegion_iff] at hu
    have hu_nn : ∀ j : Fin k, 0 ≤ u j := by
      intro j
      by_cases hj : j = m
      · subst hj
        simpa [u] using hv
      · simpa [u, hj] using hu.1 ⟨j, hj⟩
    have hsum_gt : 1 < ∑ j : Fin k, u j := by
      by_contra hle
      push Not at hle
      exact hmem (SemiprimeSieve.mem_simplexRk_iff.mpr ⟨hu_nn, hle⟩)
    rw [sum_insertCoord_eq] at hsum_gt
    have hv_gt : cutoffTA A / (k : ℝ) < v := by linarith [hu.2]
    have hkv_gt : cutoffTA A < (k : ℝ) * v := by
      have := (div_lt_iff₀ hk_pos).mp hv_gt
      linarith
    have hnot : (k : ℝ) * v ∉ Icc 0 (cutoffTA A) := fun h ↦ by linarith [h.2]
    rw [weightGA_of_notMem hnot, zero_mul]

/-- On the good region $\mathcal{G}_m$, Sono's fiber integral $A_m(F_{k,A})(u_{\widehat m})$
factors exactly as $\frac{1}{k} \prod_{i \ne m} g_A(k u_i)$. -/
theorem fiberA_productAnsatz_on_goodRegion
    {k : ℕ} (m : Fin k) {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A)
    {uHat : {i : Fin k // i ≠ m} → ℝ} (hu : uHat ∈ goodRegion m A) :
    SemiprimeSieve.fiberA m (productAnsatz k f A) uHat =
      (1 / (k : ℝ)) * ∏ i : {i : Fin k // i ≠ m}, weightGA f A ((k : ℝ) * uHat i) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr m.pos
  have hk_T : cutoffTA A ≤ (k : ℝ) := cutoffTA_le_of_mem_goodRegion hu
  let P : ℝ := ∏ i : {i : Fin k // i ≠ m}, weightGA f A ((k : ℝ) * uHat i)
  rw [SemiprimeSieve.fiberA_def, extendSimplex_productAnsatz]
  have hcongr : (∫ t in (0 : ℝ)..1, productAnsatz k f A (SemiprimeSieve.insertCoord m uHat t)) =
      ∫ t in (0 : ℝ)..1, weightGA f A ((k : ℝ) * t) * P := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact productAnsatz_insertCoord_of_mem_goodRegion m f A hu ht.1
  rw [hcongr, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left (fun s ↦ weightGA f A s) hk_pos.ne',
    mul_zero, mul_one, smul_eq_mul,
    intervalIntegral_weightGA_eq_one_sub_profileHA hf hA le_rfl hk_pos.le hk_T,
    profileHA_zero hf.eval_zero hA0, sub_zero, mul_one, one_div]

/-- On the good region $\mathcal{G}_m$, Sono's transformed fiber integral
$B_{m,\xi}(F_{k,A})(u_{\widehat m})$ evaluates to
$\frac{\theta}{\theta - 2\xi} \frac{1 - H_A(2 k \xi / \theta)}{k} \prod_{i \ne m} g_A(k u_i)$. -/
theorem fiberB_productAnsatz_on_goodRegion
    {k : ℕ} (m : Fin k) {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A θ ξ : ℝ}
    (hA : 1 < A) (hθ : 0 < θ) (hξ₀ : 0 < ξ) (hξ₁ : ξ < θ / 2)
    {uHat : {i : Fin k // i ≠ m} → ℝ} (hu : uHat ∈ goodRegion m A) :
    SemiprimeSieve.fiberB m θ ξ (productAnsatz k f A) uHat =
      (θ / (θ - 2 * ξ)) *
        ((1 - profileHA f A (2 * (k : ℝ) * ξ / θ)) / (k : ℝ)) *
        ∏ i : {i : Fin k // i ≠ m}, weightGA f A ((k : ℝ) * uHat i) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr m.pos
  have hk_T : cutoffTA A ≤ (k : ℝ) := cutoffTA_le_of_mem_goodRegion hu
  have hθξ : 0 < θ - 2 * ξ := by linarith
  let P : ℝ := ∏ i : {i : Fin k // i ≠ m}, weightGA f A ((k : ℝ) * uHat i)
  let α : ℝ := (k : ℝ) * ((θ - 2 * ξ) / θ)
  let β : ℝ := 2 * (k : ℝ) * ξ / θ
  have hα_pos : 0 < α := mul_pos hk_pos (div_pos hθξ hθ)
  have hβ_nn : 0 ≤ β := div_nonneg (by positivity) hθ.le
  have hβ_le : β ≤ (k : ℝ) := by
    dsimp only [β]
    rw [div_le_iff₀ hθ]
    nlinarith
  rw [SemiprimeSieve.fiberB_eq_integral_insertCoord, extendSimplex_productAnsatz]
  have hcongr :
      (∫ t in (0 : ℝ)..1,
          productAnsatz k f A
            (SemiprimeSieve.insertCoord m uHat (2 * ξ / θ + (θ - 2 * ξ) / θ * t))) =
        ∫ t in (0 : ℝ)..1, weightGA f A (α * t + β) * P := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hv_nn : 0 ≤ 2 * ξ / θ + (θ - 2 * ξ) / θ * t :=
      add_nonneg (div_nonneg (by positivity) hθ.le)
        (mul_nonneg (div_nonneg hθξ.le hθ.le) ht.1)
    rw [productAnsatz_insertCoord_of_mem_goodRegion m f A hu hv_nn]
    have hlin : (k : ℝ) * (2 * ξ / θ + (θ - 2 * ξ) / θ * t) = α * t + β := by
      dsimp only [α, β]
      field_simp [hθ.ne']
      ring
    rw [hlin]
  have hend0 : α * 0 + β = β := by ring
  have hend1 : α * 1 + β = (k : ℝ) := by
    dsimp only [α, β]
    field_simp [hθ.ne']
    ring
  rw [hcongr, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_add (fun s ↦ weightGA f A s) hα_pos.ne' β,
    hend0, hend1, smul_eq_mul,
    intervalIntegral_weightGA_eq_one_sub_profileHA hf hA hβ_nn hβ_le hk_T]
  dsimp only [α, β, P]
  field_simp [hk_pos.ne', hθ.ne', hθξ.ne']

/-- Exact good-region cancellation identity: on $\mathcal{G}_m$, for $1 < A$, $0 < \theta$, and
$0 < \xi < \theta / 2$,
$B_{m,\xi} - \frac{\theta}{\theta - 2\xi} A_m =
-\frac{\theta}{\theta - 2\xi} \frac{H_A(2 k \xi / \theta)}{k} \prod_{i \ne m} g_A(k u_i)$. -/
theorem fiberB_sub_fiberA_productAnsatz_on_goodRegion
    {k : ℕ} (m : Fin k) {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A θ ξ : ℝ}
    (hA : 1 < A) (hθ : 0 < θ) (hξ₀ : 0 < ξ) (hξ₁ : ξ < θ / 2)
    {uHat : {i : Fin k // i ≠ m} → ℝ} (hu : uHat ∈ goodRegion m A) :
    SemiprimeSieve.fiberB m θ ξ (productAnsatz k f A) uHat -
        (θ / (θ - 2 * ξ)) * SemiprimeSieve.fiberA m (productAnsatz k f A) uHat =
      -(θ / (θ - 2 * ξ)) * (profileHA f A (2 * (k : ℝ) * ξ / θ) / (k : ℝ)) *
        ∏ i : {i : Fin k // i ≠ m}, weightGA f A ((k : ℝ) * uHat i) := by
  rw [fiberB_productAnsatz_on_goodRegion m hf hA hθ hξ₀ hξ₁ hu,
    fiberA_productAnsatz_on_goodRegion m hf hA hu]
  ring

end Papers.arxiv_2609_35548
