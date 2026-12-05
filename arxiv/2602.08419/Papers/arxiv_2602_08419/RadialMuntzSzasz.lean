module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Radial Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for
   Multidimensional Singularities", arXiv:2602.08419 (v2), https://arxiv.org/abs/2602.08419v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.MuntzSzasz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2602_08419.LogPrimitive
public import Papers.arxiv_2602_08419.RadialCalculus
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Radial Müntz–Szász Theorem and Hypothesis Class Density

This module formalizes the classical Müntz–Szász theorem on $C([0, 1], \mathbb{R})$, concrete
convergent and divergent exponent examples, the radial $L^2$ subspace and radial Müntz space on
closed annuli $A_{a,b} \subset \mathbb{R}^d$, the polar-coordinate isometric equivalence with
weighted univariate $L^2([a, b], \omega_d r^{d-1}\,dr)$, the bilateral and one-sided radial
Müntz–Szász density theorems, the logarithmic limit in $L^2_{\mathrm{rad}}(A_{a,b})$, and the
density of the RMN-Direct hypothesis class in $L^2_{\mathrm{rad}}(A_{a,b})$ (under standard
Lean axioms).

## Main declarations

- `Papers.arxiv_2602_08419.classical_muntz_szasz`,
  `Papers.arxiv_2602_08419.classical_muntz_szasz_tsum_ennreal`:
  the classical Müntz–Szász completeness equivalence on $C([0, 1], \mathbb{R})$ in `Summable` and
  `ℝ≥0∞` series forms.
- `Papers.arxiv_2602_08419.muntz_example_naturals`,
  `Papers.arxiv_2602_08419.muntz_example_half_integers`,
  `Papers.arxiv_2602_08419.muntz_example_squares_not_dense`,
  `Papers.arxiv_2602_08419.muntz_example_squares_not_mem_sqrt`,
  `Papers.arxiv_2602_08419.muntz_example_two_pow_not_dense`,
  `Papers.arxiv_2602_08419.muntz_example_two_pow_zero_not_dense`:
  dense and non-dense Müntz–Szász exponent sequences on $C([0, 1], \mathbb{R})$, including the
  explicit exclusion of $x^{1/2}$ from the closed span of $\{1, x^1, x^4, x^9, \ldots\}$.
- `Papers.arxiv_2602_08419.IsAERadialFunction`,
  `Papers.arxiv_2602_08419.radialL2Subspace`,
  `Papers.arxiv_2602_08419.radialPowerLp`,
  `Papers.arxiv_2602_08419.radialMuntzSpace`,
  `Papers.arxiv_2602_08419.radialL2EquivWeightedLp`,
  `Papers.arxiv_2602_08419.isClosed_radialL2Subspace`,
  `Papers.arxiv_2602_08419.radialMuntzSpace_le_radialL2Subspace`:
  almost-everywhere radial functions, the closed radial $L^2(A_{a,b})$ subspace, the radial Müntz
  space, and the polar-coordinate linear isometric equivalence onto weighted $L^2([a, b])$.
- `Papers.arxiv_2602_08419.bilateralExponents`,
  `Papers.arxiv_2602_08419.zeroOrExponents`,
  `Papers.arxiv_2602_08419.radial_muntz_szasz_density`,
  `Papers.arxiv_2602_08419.radial_muntz_szasz_density_pos`,
  `Papers.arxiv_2602_08419.radial_muntz_szasz_density_neg`,
  `Papers.arxiv_2602_08419.logNormLp`,
  `Papers.arxiv_2602_08419.tendsto_logPrimitive_radialPowerLp_zero`,
  `Papers.arxiv_2602_08419.log_norm_mem_radialMuntzSpace_of_tendsto_zero`,
  `Papers.arxiv_2602_08419.log_norm_mem_radialMuntzSpace_zeroOrExponents`:
  bilateral and one-sided radial Müntz–Szász density theorems on $A_{a,b}$ and $L^2_{\mathrm{rad}}$
  convergence of $(r^{\mu_k} - 1)/\mu_k \to \log r$ as $\mu_k \to 0$.
- `Papers.arxiv_2602_08419.memLp_rmnDirect_eval_annulus`,
  `Papers.arxiv_2602_08419.rmnDirectLp`,
  `Papers.arxiv_2602_08419.rmnDirectHypothesisClass`,
  `Papers.arxiv_2602_08419.span_radialPowerLp_subset_rmnDirectHypothesisClass`,
  `Papers.arxiv_2602_08419.rmn_direct_dense_radialL2`:
  universal density of the cumulative-gap RMN-Direct hypothesis class in
  $L^2_{\mathrm{rad}}(A_{a,b})$.

## Source correspondence

Corresponds to `rmn_jmlr.tex` (`arXiv:2602.08419v2`), Section 3.3
(`\label{subsec:muntz_szasz}`, Theorem 5, Example 1, Definition 6, Theorem 7, Remarks 8–10,
Corollary 11):

- `\label{thm:muntz_szasz}`: `classical_muntz_szasz`, `classical_muntz_szasz_tsum_ennreal`.
- `\label{ex:muntz_examples}`: `muntz_example_naturals`, `muntz_example_half_integers`,
  `muntz_example_squares_not_dense`, `muntz_example_squares_not_mem_sqrt`,
  `muntz_example_two_pow_not_dense`, `muntz_example_two_pow_zero_not_dense`.
- `\label{def:radial_muntz_space}`: `IsAERadialFunction`, `radialL2Subspace`, `radialPowerLp`,
  `radialMuntzSpace`, `isClosed_radialL2Subspace`, `radialMuntzSpace_le_radialL2Subspace`.
- `\label{thm:radial_density}` and
  `\label{rem:classical_relation}`–`\label{rem:negative_exponents}`:
  `radialL2EquivWeightedLp`, `bilateralExponents`, `zeroOrExponents`,
  `radial_muntz_szasz_density`, `radial_muntz_szasz_density_pos`,
  `radial_muntz_szasz_density_neg`.
- `\label{rem:log_extension}`: `logNormLp`, `tendsto_logPrimitive_radialPowerLp_zero`,
  `log_norm_mem_radialMuntzSpace_of_tendsto_zero`,
  `log_norm_mem_radialMuntzSpace_zeroOrExponents`.
- `\label{cor:rmn_density}`: `memLp_rmnDirect_eval_annulus`, `rmnDirectLp`,
  `rmnDirectHypothesisClass`, `span_radialPowerLp_subset_rmnDirectHypothesisClass`,
  `rmn_direct_dense_radialL2`.

## Formalization notes

- Section 3.3 (`rmn_jmlr.tex:541`): the prose proof of Theorem 7 states that
  $\{r^\mu : \mu \in \Lambda\}$ is complete on $[a, b]$ ($0 < a < b$) "if and only if" the
  bilateral Müntz condition holds. Sufficiency (`radial_muntz_szasz_density`) holds, while
  necessity fails on compact $[a, b] \subset (0, \infty)$; see
  `exists_bilateral_complete_not_bilateral_muntz` and `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08419

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Classical Müntz–Szász Theorem on $C([0, 1], \mathbb{R})$ -/

section ClassicalMuntzSzasz

private lemma not_summable_iff_tsum_ofReal_eq_top {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ¬ Summable f ↔ ∑' k : ℕ, ENNReal.ofReal (f k) = ⊤ := by
  let g : ℕ → ℝ≥0 := fun k ↦ ⟨f k, hf k⟩
  have hof : (fun k ↦ ENNReal.ofReal (f k)) = fun k ↦ (g k : ℝ≥0∞) := by
    ext k
    exact ENNReal.ofReal_eq_coe_nnreal (hf k)
  rw [hof, not_iff_comm, ← Ne.eq_def, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  rfl

/-- **Classical Müntz–Szász theorem on $C([0, 1], \mathbb{R})$**: for a strictly increasing
sequence of positive real exponents $0 < \mu_0 < \mu_1 < \cdots$, the linear span of
$\{1, x^{\mu_0}, x^{\mu_1}, \ldots\}$ is uniformly dense in $C([0, 1], \mathbb{R})$ if and only if
$\sum_{k=0}^\infty \mu_k^{-1}$ diverges. -/
theorem classical_muntz_szasz {μ : ℕ → ℝ} (hmono : StrictMono μ) (hpos0 : 0 < μ 0) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ ContinuousMap.muntzPower (μ k)
        (le_trans hpos0.le (hmono.monotone (Nat.zero_le k)))))).topologicalClosure = ⊤ ↔
      ¬ Summable (fun k ↦ 1 / μ k) :=
  ContinuousMap.topologicalClosure_span_insert_one_muntzPower_eq_top_iff_of_strictMono hmono hpos0

/-- Extended-nonnegative-real divergence form of the classical Müntz–Szász theorem on
$C([0, 1], \mathbb{R})$: for $0 < \mu_0 < \mu_1 < \cdots$, the linear span of
$\{1, x^{\mu_0}, x^{\mu_1}, \ldots\}$ is dense in $C([0, 1], \mathbb{R})$ if and only if
$\sum_{k=0}^\infty \mathrm{ofReal}(1 / \mu_k) = \infty$. -/
theorem classical_muntz_szasz_tsum_ennreal {μ : ℕ → ℝ} (hmono : StrictMono μ) (hpos0 : 0 < μ 0) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ ContinuousMap.muntzPower (μ k)
        (le_trans hpos0.le (hmono.monotone (Nat.zero_le k)))))).topologicalClosure = ⊤ ↔
      ∑' k : ℕ, ENNReal.ofReal (1 / μ k) = ⊤ := by
  rw [classical_muntz_szasz hmono hpos0]
  exact not_summable_iff_tsum_ofReal_eq_top fun k ↦
    one_div_nonneg.mpr (le_trans hpos0.le (hmono.monotone (Nat.zero_le k)))

end ClassicalMuntzSzasz

/-! ### 2. Concrete Müntz–Szász Examples -/

section ConcreteExamples

private lemma memLp_extend_unitIcc (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    MeasureTheory.MemLp (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then h ⟨t, ht⟩ else 0) 2
      MeasureTheory.unitIntervalMeasure :=
  MeasureTheory.MemLp.of_bound ((continuousOn_iff_continuous_domRestrict.mpr <|
    h.continuous.congr fun z ↦ by simp [Set.domRestrict, z.2]).aestronglyMeasurable
      measurableSet_Icc) ‖h‖ (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [ht, ↓reduceDIte]
    exact h.norm_coe_le_norm ⟨t, ht⟩)

private noncomputable def extendUnitIccToLpCLM :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 MeasureTheory.unitIntervalMeasure :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_extend_unitIcc h).toLp _
      map_add' := fun x y ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        change (if h : t ∈ Set.Icc (0 : ℝ) 1 then (x + y) ⟨t, h⟩ else 0) = _ + _; simp [ht]
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        change (if h : t ∈ Set.Icc (0 : ℝ) 1 then (a • x) ⟨t, h⟩ else 0) = a • _; simp [ht] }
    1 fun h ↦ by
      have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
      have huniv : MeasureTheory.measureUnivNNReal MeasureTheory.unitIntervalMeasure = 1 := by
        ext; change (Measure.restrict volume (Set.Icc (0 : ℝ) 1) Set.univ).toReal = 1
        rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp
      rw [one_mul]
      refine (MeasureTheory.Lp.norm_le_of_ae_bound (norm_nonneg h) ?_).trans_eq (by simp [huniv])
      filter_upwards [MemLp.coeFn_toLp (memLp_extend_unitIcc h),
        ae_restrict_mem measurableSet_Icc] with t h_ae ht
      change ‖((memLp_extend_unitIcc h).toLp _) t‖ ≤ ‖h‖
      rw [h_ae]; simp only [ht, ↓reduceDIte]; exact h.norm_coe_le_norm ⟨t, ht⟩

private lemma extendUnitIccToLpCLM_muntzPower (α : ℝ) (hα : 0 ≤ α) :
    extendUnitIccToLpCLM (ContinuousMap.muntzPower α hα) =
      MeasureTheory.muntzPowerLp α (by linarith) := by
  dsimp only [extendUnitIccToLpCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, MeasureTheory.muntzPowerLp_def]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp [ht]

private lemma one_sub_ge_exp_neg_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 0 < 1 - u := by linarith
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * u))]
  exact (show (1 : ℝ) ≤ (1 - u) * (1 + 2 * u) by nlinarith).trans
    (mul_le_mul_of_nonneg_left hexp h1.le)

/-- For the natural-number exponents $\mu_k = k + 1$ ($\Lambda = \{0, 1, 2, 3, \ldots\}$), the
span of $\{1, x^1, x^2, \ldots\}$ is uniformly dense in $C([0, 1], \mathbb{R})$. -/
theorem muntz_example_naturals :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k : ℕ ↦
        ContinuousMap.muntzPower ((k : ℝ) + 1) (by positivity)))).topologicalClosure =
      ⊤ := by
  have hmono : StrictMono (fun k : ℕ ↦ (k : ℝ) + 1) := fun i j hij ↦ by
    linarith [show (i : ℝ) < j from Nat.cast_lt.mpr hij]
  rw [classical_muntz_szasz hmono (by norm_num)]
  intro hsum
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hsum))

/-- For the half-integer exponents $\mu_k = (k + 1)/2$ ($\Lambda = \{0, 0.5, 1, 1.5, 2, \ldots\}$),
the span of $\{1, x^{1/2}, x^1, x^{3/2}, \ldots\}$ is uniformly dense in $C([0, 1], \mathbb{R})$. -/
theorem muntz_example_half_integers :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k : ℕ ↦
        ContinuousMap.muntzPower (((k : ℝ) + 1) / 2) (by positivity)))).topologicalClosure =
      ⊤ := by
  have hmono : StrictMono (fun k : ℕ ↦ ((k : ℝ) + 1) / 2) := fun i j hij ↦ by
    linarith [show (i : ℝ) < j from Nat.cast_lt.mpr hij]
  rw [classical_muntz_szasz hmono (by norm_num)]
  intro hsum
  have hnat : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    refine (hsum.mul_left (1 / 2)).congr fun k ↦ ?_
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hnat))

/-- For the squared exponents $\mu_k = (k + 1)^2$ ($\Lambda = \{0, 1, 4, 9, 16, \ldots\}$), the
span of $\{1, x^1, x^4, x^9, \ldots\}$ is not dense in $C([0, 1], \mathbb{R})$. -/
theorem muntz_example_squares_not_dense :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k : ℕ ↦
        ContinuousMap.muntzPower (((k : ℝ) + 1) ^ 2) (by positivity)))).topologicalClosure ≠
      ⊤ :=
  ContinuousMap.topologicalClosure_span_sq_muntzPower_ne_top.2

/-- The square-root function $x \mapsto x^{1/2}$ does not lie in the uniform closure of the span
of $\{1, x^1, x^4, x^9, \ldots\}$ in $C([0, 1], \mathbb{R})$. -/
theorem muntz_example_squares_not_mem_sqrt :
    ContinuousMap.muntzPower (1 / 2 : ℝ) (by norm_num) ∉
      (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
        (Set.range fun k : ℕ ↦
          ContinuousMap.muntzPower (((k : ℝ) + 1) ^ 2) (by positivity)))).topologicalClosure := by
  classical
  intro hmem
  let lam0 : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2
  have hlam0_mono : StrictMono lam0 := fun i j hij ↦ by
    have hij_r : (i : ℝ) < j := Nat.cast_lt.mpr hij
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    dsimp only [lam0]; nlinarith
  have hlam0_half : ∀ k : ℕ, -1 / 2 < lam0 k := fun k ↦ by
    dsimp only [lam0]; linarith [sq_nonneg (k : ℝ)]
  have hsum_sq : Summable (fun k : ℕ ↦ 2 / ((k : ℝ) + 2) ^ 2) :=
    (((summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 2).congr fun k ↦ by
        simp only [Nat.cast_add, Nat.cast_ofNat]; ring
  let f : ℕ → ℝ := fun k ↦ |(1 / 2 : ℝ) - lam0 k| / ((1 / 2 : ℝ) + lam0 k + 1)
  have hf0 (k : ℕ) : 0 ≤ f k := div_nonneg (abs_nonneg _) (by linarith [hlam0_half k])
  let c0 : ℝ := f 0 * f 1
  have hc0_pos : 0 < c0 := by dsimp only [c0, f, lam0]; norm_num
  let δ : ℝ := (1 / Real.sqrt (2 * (1 / 2 : ℝ) + 1)) *
      (c0 * Real.exp (-2 * ∑' k : ℕ, 2 / ((k : ℝ) + 2) ^ 2))
  have hδ_pos : 0 < δ := mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    (mul_pos hc0_pos (Real.exp_pos _))
  have hdist_pos : 0 < Metric.infDist (MeasureTheory.muntzPowerLp (1 / 2 : ℝ) (by norm_num))
      (Submodule.span ℝ (Set.range fun k : ℕ ↦
        MeasureTheory.muntzPowerLp (lam0 k) (hlam0_half k)) :
          Set (MeasureTheory.Lp ℝ 2 MeasureTheory.unitIntervalMeasure)) := by
    refine lt_of_lt_of_le hδ_pos ((Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun y hy ↦ ?_)
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    let m : ℕ := max 2 (c.support.sup (fun n ↦ n) + 1)
    refine le_trans ?_ (Metric.infDist_le_dist_of_mem (s := (Submodule.span ℝ
        (Set.range fun k : Fin m ↦ MeasureTheory.muntzPowerLp (lam0 k) (hlam0_half k)) :
          Set (MeasureTheory.Lp ℝ 2 MeasureTheory.unitIntervalMeasure))) ?_)
    · rw [MeasureTheory.infDist_muntzPowerLp_span_range
        (fun i j hij ↦ Fin.ext (hlam0_mono.injective hij)) (fun k ↦ hlam0_half k) (by norm_num)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m from le_max_left _ _)
      rw [Fin.prod_univ_eq_prod_range f m, hd, Finset.prod_range_add,
        show ∏ k ∈ Finset.range 2, f k = c0 by simp [c0, Finset.prod_range_succ]]
      have hsum_le : ∑ j ∈ Finset.range d, 2 / ((j : ℝ) + 2) ^ 2 ≤
          ∑' k : ℕ, 2 / ((k : ℝ) + 2) ^ 2 :=
        hsum_sq.sum_le_tsum (Finset.range d) fun k _ ↦ by positivity
      have hexp_le : Real.exp (-2 * ∑' k : ℕ, 2 / ((k : ℝ) + 2) ^ 2) ≤
          Real.exp (-2 * ∑ j ∈ Finset.range d, 2 / ((j : ℝ) + 2) ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      refine mul_le_mul_of_nonneg_left (hexp_le.trans ?_) hc0_pos.le
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hlam_eq : lam0 (2 + j) = ((j : ℝ) + 2) ^ 2 := by dsimp only [lam0]; push_cast; ring
      have hge4 : (4 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
      have hden_pos : (0 : ℝ) < ((j : ℝ) + 2) ^ 2 + 3 / 2 := by linarith
      have hf_eq : f (2 + j) = 1 - 2 / (((j : ℝ) + 2) ^ 2 + 3 / 2) := by
        dsimp only [f]; rw [hlam_eq, abs_sub_comm, abs_of_pos (by linarith)]
        field_simp [hden_pos.ne']; ring
      have hu_le : 2 / (((j : ℝ) + 2) ^ 2 + 3 / 2) ≤ 2 / ((j : ℝ) + 2) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hu_half : 2 / (((j : ℝ) + 2) ^ 2 + 3 / 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
      rw [hf_eq]
      exact (Real.exp_le_exp.mpr (by linarith)).trans
        (one_sub_ge_exp_neg_two (by positivity) hu_half)
    · rw [Finsupp.sum]
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      have hk_lt : k < m := by
        have hk_sup : k ≤ c.support.sup (fun n ↦ n) := Finset.le_sup (f := fun n ↦ n) hk; omega
      exact Submodule.subset_span ⟨⟨k, hk_lt⟩, rfl⟩
  have hsub : (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k : ℕ ↦
        ContinuousMap.muntzPower (((k : ℝ) + 1) ^ 2) (by positivity)))).map
        (extendUnitIccToLpCLM : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] _) ≤
      Submodule.span ℝ (Set.range fun k : ℕ ↦
        MeasureTheory.muntzPowerLp (lam0 k) (hlam0_half k)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change extendUnitIccToLpCLM x ∈ _
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
    · rw [← ContinuousMap.muntzPower_zero_eq_one, extendUnitIccToLpCLM_muntzPower]
      refine Submodule.subset_span ⟨0, ?_⟩; simp [lam0]
    · rw [extendUnitIccToLpCLM_muntzPower]
      have hlam_succ : lam0 (k + 1) = ((k : ℝ) + 1) ^ 2 := by dsimp only [lam0]; push_cast; ring
      refine Submodule.subset_span ⟨k + 1, ?_⟩; simp_rw [hlam_succ]
  have hmem_lp := Submodule.topologicalClosure_mono hsub
    (Submodule.topologicalClosure_map extendUnitIccToLpCLM _ (Submodule.mem_map_of_mem hmem))
  rw [show ((extendUnitIccToLpCLM : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] _)
      (ContinuousMap.muntzPower (1 / 2 : ℝ) (by norm_num))) =
        MeasureTheory.muntzPowerLp (1 / 2 : ℝ) (by norm_num) from
      extendUnitIccToLpCLM_muntzPower (1 / 2 : ℝ) (by norm_num),
    ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩] at hmem_lp
  linarith

private lemma not_dense_two_pow_shift (m : ℕ) :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k : ℕ ↦
        ContinuousMap.muntzPower ((2 : ℝ) ^ (k + m)) (by positivity)))).topologicalClosure ≠
      ⊤ := by
  have hmono : StrictMono (fun k : ℕ ↦ (2 : ℝ) ^ (k + m)) := fun i j hij ↦
    pow_lt_pow_right₀ one_lt_two (Nat.add_lt_add_right hij m)
  rw [ne_eq, classical_muntz_szasz hmono (by positivity)]
  push Not
  refine ((summable_nat_add_iff m).mpr summable_geometric_two).congr fun k ↦ ?_
  rw [one_div_pow]

/-- For the dyadic exponents $\mu_k = 2^{k+1}$ ($\Lambda = \{0, 2, 4, 8, 16, \ldots\}$), the
span of $\{1, x^2, x^4, x^8, \ldots\}$ is not dense in $C([0, 1], \mathbb{R})$. -/
theorem muntz_example_two_pow_not_dense :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k : ℕ ↦
        ContinuousMap.muntzPower ((2 : ℝ) ^ (k + 1)) (by positivity)))).topologicalClosure ≠
      ⊤ :=
  not_dense_two_pow_shift 1

/-- For the dyadic exponents $\mu_k = 2^k$, the span of $\{1, x^1, x^2, x^4, x^8, \ldots\}$ is
not dense in $C([0, 1], \mathbb{R})$. -/
theorem muntz_example_two_pow_zero_not_dense :
    (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k : ℕ ↦
        ContinuousMap.muntzPower ((2 : ℝ) ^ k) (by positivity)))).topologicalClosure ≠
      ⊤ := by
  simpa using not_dense_two_pow_shift 0

end ConcreteExamples

/-! ### 3. Radial $L^2$ Subspace, Radial Müntz Space, and Polar-Coordinate Isometry -/

section RadialMuntzSpace

/-- A function $f : E \to \mathbb{R}$ is almost-everywhere radial with respect to a measure $\mu$
if there exists a univariate profile $h : \mathbb{R} \to \mathbb{R}$ such that $f(x) = h(\|x\|)$
for $\mu$-almost every $x \in E$. -/
@[expose] def IsAERadialFunction {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (f : E → ℝ) : Prop :=
  ∃ h : ℝ → ℝ, ∀ᵐ x ∂μ, f x = h ‖x‖

/-- Definitional expansion of `IsAERadialFunction`. -/
theorem isAERadialFunction_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (f : E → ℝ) :
    IsAERadialFunction μ f = ∃ h : ℝ → ℝ, ∀ᵐ x ∂μ, f x = h ‖x‖ := rfl

/-- Unfolding equivalence for `IsAERadialFunction`. -/
@[simp, grind =]
theorem isAERadialFunction_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : MeasureTheory.Measure E} {f : E → ℝ} :
    IsAERadialFunction μ f ↔ ∃ h : ℝ → ℝ, ∀ᵐ x ∂μ, f x = h ‖x‖ := Iff.rfl

/-- Almost-everywhere equal functions have identical `IsAERadialFunction` status. -/
theorem isAERadialFunction_congr_ae {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : MeasureTheory.Measure E} {f g : E → ℝ} (hfg : f =ᵐ[μ] g) :
    IsAERadialFunction μ f ↔ IsAERadialFunction μ g := by
  simp only [isAERadialFunction_iff]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨h, ?_⟩⟩
  · filter_upwards [hfg, hh] with x h1 h2; exact h1.symm.trans h2
  · filter_upwards [hfg, hh] with x h1 h2; exact h1.trans h2

/-- Any composition $x \mapsto h(\|x\|)$ is almost-everywhere radial with respect to any measure. -/
theorem isAERadialFunction_comp_norm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (h : ℝ → ℝ) :
    IsAERadialFunction μ (fun x ↦ h ‖x‖) :=
  ⟨h, Eventually.of_forall fun _ ↦ rfl⟩

private lemma coeFn_finset_sum_smul_Lp {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → MeasureTheory.Lp ℝ 2 μ) (g : ι → α → ℝ)
    (hfg : ∀ i ∈ s, (f i : α → ℝ) =ᵐ[μ] g i) :
    ((∑ i ∈ s, c i • f i : MeasureTheory.Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, c i * g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (c i • f i) (∑ j ∈ s, c j • f j),
      Lp.coeFn_smul (c i) (f i), hfg i (Finset.mem_insert_self i s),
      ih fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)] with x hx1 hx2 hx3 hx4
    simp only [Finset.sum_insert hi, hx1, Pi.add_apply, hx2, Pi.smul_apply, hx3, smul_eq_mul, hx4]

/-- The radial $L^2$ subspace $L^2_{\mathrm{rad}}(A_{a,b}) \subseteq L^2(A_{a,b})$ consisting of
square-integrable functions on the closed annulus $A_{a,b}$ that agree almost everywhere with a
radial function $x \mapsto h(\|x\|)$. -/
@[expose] def radialL2Subspace (d : ℕ) (a b : ℝ) :
    Submodule ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))) where
  carrier := {f | IsAERadialFunction (MeasureTheory.volume.restrict (annulus d a b)) f}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isAERadialFunction_congr_ae (Lp.coeFn_zero ℝ 2 _)]
    exact ⟨fun _ ↦ 0, Eventually.of_forall fun _ ↦ rfl⟩
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, isAERadialFunction_congr_ae (Lp.coeFn_add f g)]
    obtain ⟨hf_h, hhf⟩ := hf
    obtain ⟨hg_h, hhg⟩ := hg
    refine ⟨fun r ↦ hf_h r + hg_h r, ?_⟩
    filter_upwards [hhf, hhg] with x hx1 hx2; simp [hx1, hx2]
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, isAERadialFunction_congr_ae (Lp.coeFn_smul c f)]
    obtain ⟨hf_h, hhf⟩ := hf
    refine ⟨fun r ↦ c * hf_h r, ?_⟩
    filter_upwards [hhf] with x hx; simp [hx]

/-- Definitional expansion of `radialL2Subspace`. -/
theorem radialL2Subspace_def (d : ℕ) (a b : ℝ) :
    (radialL2Subspace d a b :
      Set (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)))) =
      {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)) |
        IsAERadialFunction (MeasureTheory.volume.restrict (annulus d a b)) f} := rfl

/-- Membership characterization for `radialL2Subspace`. -/
@[simp, grind =]
theorem mem_radialL2Subspace_iff {d : ℕ} {a b : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))} :
    f ∈ radialL2Subspace d a b ↔
      IsAERadialFunction (MeasureTheory.volume.restrict (annulus d a b)) f := Iff.rfl

/-- The radial power function $x \mapsto \|x\|^\mu$ as an element of $L^2(A_{a,b})$ for $a > 0$. -/
@[expose] def radialPowerLp (d : ℕ) (a b : ℝ) (ha : 0 < a) (μ : ℝ) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)) :=
  (memLp_norm_rpow_annulus ha μ 2).toLp (fun x ↦ ‖x‖ ^ μ)

/-- Definitional expansion of `radialPowerLp`. -/
theorem radialPowerLp_def (d : ℕ) (a b : ℝ) (ha : 0 < a) (μ : ℝ) :
    radialPowerLp d a b ha μ = (memLp_norm_rpow_annulus ha μ 2).toLp (fun x ↦ ‖x‖ ^ μ) := rfl

/-- Almost-everywhere evaluation of `radialPowerLp d a b ha μ` on $A_{a,b}$ as
$x \mapsto \|x\|^\mu$. -/
theorem coeFn_radialPowerLp (d : ℕ) (a b : ℝ) (ha : 0 < a) (μ : ℝ) :
    (radialPowerLp d a b ha μ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (annulus d a b)] fun x ↦ ‖x‖ ^ μ :=
  MemLp.coeFn_toLp (memLp_norm_rpow_annulus ha μ 2)

/-- Every radial power `radialPowerLp d a b ha μ` belongs to $L^2_{\mathrm{rad}}(A_{a,b})$. -/
theorem radialPowerLp_mem_radialL2Subspace (d : ℕ) (a b : ℝ) (ha : 0 < a) (μ : ℝ) :
    radialPowerLp d a b ha μ ∈ radialL2Subspace d a b :=
  ⟨fun r ↦ r ^ μ, coeFn_radialPowerLp d a b ha μ⟩

/-- The radial Müntz space $\mathcal{M}_\Lambda^{\mathrm{rad}}(A_{a,b})$, defined as the $L^2$
closure of the linear span of $\{x \mapsto \|x\|^{\Lambda(k)} : k \in \mathbb{N}\}$ on $A_{a,b}$. -/
@[expose] def radialMuntzSpace (d : ℕ) (a b : ℝ) (ha : 0 < a) (Λ : ℕ → ℝ) :
    Submodule ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))) :=
  (Submodule.span ℝ (Set.range fun k ↦ radialPowerLp d a b ha (Λ k))).topologicalClosure

/-- Definitional expansion of `radialMuntzSpace`. -/
theorem radialMuntzSpace_def (d : ℕ) (a b : ℝ) (ha : 0 < a) (Λ : ℕ → ℝ) :
    radialMuntzSpace d a b ha Λ =
      (Submodule.span ℝ (Set.range fun k ↦ radialPowerLp d a b ha (Λ k))).topologicalClosure :=
  rfl

/-- Every generator `radialPowerLp d a b ha (Λ k)` belongs to `radialMuntzSpace d a b ha Λ`. -/
theorem radialPowerLp_mem_radialMuntzSpace (d : ℕ) (a b : ℝ) (ha : 0 < a) (Λ : ℕ → ℝ) (k : ℕ) :
    radialPowerLp d a b ha (Λ k) ∈ radialMuntzSpace d a b ha Λ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

private abbrev radialWeightMeas (d : ℕ) (a b : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Icc a b)).withDensity
    (fun r ↦ ENNReal.ofReal
      (MeasureTheory.volume.toSphere.real
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        r ^ (d - 1)))

private lemma ae_Icc_radialWeightMeas (d : ℕ) (a b : ℝ) :
    ∀ᵐ r ∂(radialWeightMeas d a b), r ∈ Set.Icc a b :=
  (withDensity_absolutelyContinuous (MeasureTheory.volume.restrict (Set.Icc a b)) _).ae_le
    (ae_restrict_mem measurableSet_Icc)

private lemma isFiniteMeasure_radialWeightMeas (d : ℕ) (a b : ℝ) :
    IsFiniteMeasure (radialWeightMeas d a b) := by
  refine isFiniteMeasure_withDensity ?_
  let ω : ℝ := MeasureTheory.volume.toSphere.real
    (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
  let C : ℝ := ω * (max |a| |b| + 1) ^ (d - 1)
  have hC_nonneg : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hle : ∫⁻ r in Set.Icc a b, ENNReal.ofReal (ω * r ^ (d - 1)) ∂volume ≤
      ENNReal.ofReal C * volume (Set.Icc a b) := by
    refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r ⟨hra, hrb⟩ ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg))).trans_eq
      (setLIntegral_const (Set.Icc a b) (ENNReal.ofReal C))
    have hr_abs : |r| ≤ max |a| |b| + 1 := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
       by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    calc r ^ (d - 1) ≤ |r ^ (d - 1)| := le_abs_self _
      _ = |r| ^ (d - 1) := abs_pow r (d - 1)
      _ ≤ (max |a| |b| + 1) ^ (d - 1) := pow_le_pow_left₀ (abs_nonneg r) hr_abs _
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc]))).ne

private lemma lintegral_annulus_comp_norm {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in annulus d a b, g ‖x‖ ∂volume) = ∫⁻ r, g r ∂(radialWeightMeas d a b) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  let ω : ℝ := MeasureTheory.volume.toSphere.real
    (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hmeas_ind :
      Measurable ((annulus d a b).indicator fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) :=
    (hg.comp continuous_norm.measurable).indicator (measurableSet_annulus d a b)
  rw [← lintegral_indicator (measurableSet_annulus d a b),
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_ind,
    finrank_euclideanSpace_fin]
  have hray : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) *
          (annulus d a b).indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖)
            (r • (u : EuclideanSpace ℝ (Fin d)))) =
      ∫⁻ r in Set.Icc a b, ENNReal.ofReal (r ^ (d - 1)) * g r := by
    intro u
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1)) *
          (annulus d a b).indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖)
            (r • (u : EuclideanSpace ℝ (Fin d))))
        ((Set.Icc a b).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1)) * g r))
        (Ioi (0 : ℝ)) := by
      intro r (hr_pos : 0 < r)
      dsimp only
      have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
      by_cases hr : r ∈ Set.Icc a b
      · have hx_mem : r • (u : EuclideanSpace ℝ (Fin d)) ∈ annulus d a b := by
          rw [mem_annulus_iff, hnorm]; exact hr
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem hx_mem, hnorm]
      · have hx_not : r • (u : EuclideanSpace ℝ (Fin d)) ∉ annulus d a b := by
          rw [mem_annulus_iff, hnorm]; exact hr
        rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hx_not, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Icc a b) ↦ ha.trans_le hr.1]
  simp_rw [hray]
  have hω_eq : volume.toSphere (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      ENNReal.ofReal ω := by
    dsimp only [ω]; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [lintegral_const, hω_eq, mul_comm,
    lintegral_withDensity_eq_lintegral_mul (volume.restrict (Set.Icc a b)) (by fun_prop) hg,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
  dsimp only [ω]
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul measureReal_nonneg]

private lemma ae_comp_norm_of_ae_radialWeight {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    {h₁ h₂ : ℝ → ℝ} (h : h₁ =ᵐ[radialWeightMeas d a b] h₂) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ h₁ ‖x‖) =ᵐ[
      MeasureTheory.volume.restrict (annulus d a b)] (fun x ↦ h₂ ‖x‖) := by
  have hnull : radialWeightMeas d a b {r | ¬ h₁ r = h₂ r} = 0 := ae_iff.mp h
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null hnull
  change ∀ᵐ x ∂(MeasureTheory.volume.restrict (annulus d a b)), h₁ ‖x‖ = h₂ ‖x‖
  rw [ae_iff]
  refine measure_mono_null (s := {x | ¬ h₁ ‖x‖ = h₂ ‖x‖})
    (t := (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' Z) (fun x hx ↦ hZ_sub hx) ?_
  have hind : (volume.restrict (annulus d a b))
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' Z) =
      ∫⁻ x in annulus d a b, Z.indicator 1 ‖x‖ ∂volume := by
    rw [← lintegral_indicator_one (continuous_norm.measurable hZ_meas)]; rfl
  rw [hind, lintegral_annulus_comp_norm hd ha (measurable_one.indicator hZ_meas),
    lintegral_indicator_one hZ_meas]
  exact hZ_zero

private lemma memLp_comp_norm_of_memLp_radialWeight {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    {h : ℝ → ℝ} (hh : MeasureTheory.MemLp h 2 (radialWeightMeas d a b)) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ h ‖x‖) 2
      (MeasureTheory.volume.restrict (annulus d a b)) ∧
    MeasureTheory.eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦ h ‖x‖) 2
      (MeasureTheory.volume.restrict (annulus d a b)) =
      MeasureTheory.eLpNorm h 2 (radialWeightMeas d a b) := by
  let hm : ℝ → ℝ := hh.aestronglyMeasurable.mk h
  have hhm_meas : Measurable hm := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hhm_norm_ae : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ hm ‖x‖)
      (volume.restrict (annulus d a b)) :=
    (hhm_meas.comp continuous_norm.measurable).aestronglyMeasurable
  have hhm_ae : h =ᵐ[radialWeightMeas d a b] hm := hh.aestronglyMeasurable.ae_eq_mk
  have hcomp_ae : (fun x : EuclideanSpace ℝ (Fin d) ↦ h ‖x‖) =ᵐ[
      volume.restrict (annulus d a b)] (fun x ↦ hm ‖x‖) :=
    ae_comp_norm_of_ae_radialWeight hd ha hhm_ae
  have help_eq : eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦ h ‖x‖) 2
      (volume.restrict (annulus d a b)) = eLpNorm h 2 (radialWeightMeas d a b) := by
    rw [eLpNorm_congr_ae hcomp_ae, eLpNorm_congr_ae hhm_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hhm_norm_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
        hhm_meas.aestronglyMeasurable]
    congr 1
    exact lintegral_annulus_comp_norm hd ha (hhm_meas.eNorm.pow_const _)
  refine ⟨?_, help_eq⟩
  rw [memLp_iff, help_eq]
  exact hh.eLpNorm_lt_top

private noncomputable def radialToLpElem {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (h : MeasureTheory.Lp ℝ 2 (radialWeightMeas d a b)) : radialL2Subspace d a b :=
  ⟨(memLp_comp_norm_of_memLp_radialWeight hd ha (Lp.memLp h)).1.toLp (fun x ↦ (h : ℝ → ℝ) ‖x‖),
    ⟨(h : ℝ → ℝ), MemLp.coeFn_toLp _⟩⟩

private lemma coeFn_radialToLpElem {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (h : MeasureTheory.Lp ℝ 2 (radialWeightMeas d a b)) :
    ((radialToLpElem hd ha h : radialL2Subspace d a b) :
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))) =ᵐ[
        MeasureTheory.volume.restrict (annulus d a b)] fun x ↦ (h : ℝ → ℝ) ‖x‖ :=
  MemLp.coeFn_toLp (memLp_comp_norm_of_memLp_radialWeight hd ha (Lp.memLp h)).1

private noncomputable def radialToLpLinearIsometry {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) (ha : 0 < a) :
    MeasureTheory.Lp ℝ 2 (radialWeightMeas d a b) →ₗᵢ[ℝ] radialL2Subspace d a b where
  toFun := radialToLpElem hd ha
  map_add' h₁ h₂ := by
    ext1
    rw [Lp.ext_iff]
    let L := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))
    filter_upwards [coeFn_radialToLpElem hd ha (h₁ + h₂),
      ae_comp_norm_of_ae_radialWeight hd ha (Lp.coeFn_add h₁ h₂),
      Lp.coeFn_add (radialToLpElem hd ha h₁ : L) (radialToLpElem hd ha h₂ : L),
      coeFn_radialToLpElem hd ha h₁, coeFn_radialToLpElem hd ha h₂] with x hx12 hxs hxadd hx1 hx2
    change ((radialToLpElem hd ha (h₁ + h₂) : L) x) =
      (((radialToLpElem hd ha h₁ : L) + (radialToLpElem hd ha h₂ : L)) x)
    rw [hx12, hxs, hxadd, Pi.add_apply, Pi.add_apply, hx1, hx2]
  map_smul' c h := by
    ext1
    rw [RingHom.id_apply, Lp.ext_iff]
    let L := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))
    filter_upwards [coeFn_radialToLpElem hd ha (c • h),
      ae_comp_norm_of_ae_radialWeight hd ha (Lp.coeFn_smul c h),
      Lp.coeFn_smul c (radialToLpElem hd ha h : L),
      coeFn_radialToLpElem hd ha h] with x hxc hxs hxsmul hx
    change ((radialToLpElem hd ha (c • h) : L) x) = ((c • (radialToLpElem hd ha h : L)) x)
    rw [hxc, hxs, hxsmul, Pi.smul_apply, Pi.smul_apply, hx]
  norm_map' h := by
    change ‖(radialToLpElem hd ha h :
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)))‖ = ‖h‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_radialToLpElem hd ha h),
      (memLp_comp_norm_of_memLp_radialWeight hd ha (Lp.memLp h)).2]

private lemma radialToLpLinearIsometry_surjective {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) (ha : 0 < a) :
    Function.Surjective (radialToLpLinearIsometry hd a b ha) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  intro ⟨f, h₀, hf_eq⟩
  let fm : EuclideanSpace ℝ (Fin d) → ℝ := (Lp.aestronglyMeasurable f).mk (f : _ → ℝ)
  have hfm_meas : Measurable fm := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hfm_rad : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      x ∈ annulus d a b → fm x = h₀ ‖x‖ := by
    rw [← ae_restrict_iff' (measurableSet_annulus d a b)]
    filter_upwards [(Lp.aestronglyMeasurable f).ae_eq_mk, hf_eq] with x hx1 hx2
    exact hx1.symm.trans hx2
  have hne_sphere : (ae (volume.toSphere :
      Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))).NeBot :=
    ae_neBot.mpr (Measure.toSphere_ne_zero volume)
  obtain ⟨θ₀, hθ₀⟩ := (volume.ae_toSphere_ae_Ioi_of_ae hfm_rad).exists
  let h : ℝ → ℝ := fun r ↦ fm (r • (θ₀ : EuclideanSpace ℝ (Fin d)))
  have hh_meas : Measurable h := hfm_meas.comp (continuous_id.smul continuous_const).measurable
  have hh_ae_ν : h =ᵐ[radialWeightMeas d a b] h₀ := by
    have h_icc : ∀ᵐ r : ℝ ∂volume, r ∈ Set.Icc a b → h r = h₀ r := by
      filter_upwards [hθ₀] with r hr_ray hr_icc
      have hr_pos : 0 < r := ha.trans_le hr_icc.1
      have hnorm : ‖r • (θ₀ : EuclideanSpace ℝ (Fin d))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere θ₀, mul_one]
      exact (hr_ray hr_pos (mem_annulus_iff.mpr (by rw [hnorm]; exact hr_icc))).trans
        (congrArg h₀ hnorm)
    exact (withDensity_absolutelyContinuous (volume.restrict (Set.Icc a b)) _).ae_le
      ((ae_restrict_iff' measurableSet_Icc).mpr h_icc)
  have hcomp_ae : (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (annulus d a b)]
      (fun x ↦ h ‖x‖) := by
    filter_upwards [hf_eq, ae_comp_norm_of_ae_radialWeight hd ha hh_ae_ν] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hcomp_mem := (Lp.memLp f).ae_eq hcomp_ae
  have hh_mem : MemLp h 2 (radialWeightMeas d a b) := by
    rw [memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
        hh_meas.aestronglyMeasurable,
      ← lintegral_annulus_comp_norm hd ha (hh_meas.eNorm.pow_const _)]
    have help_f := hcomp_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
      hcomp_mem.aestronglyMeasurable] at help_f
    exact help_f
  refine ⟨hh_mem.toLp h, ?_⟩
  ext1
  rw [Lp.ext_iff]
  filter_upwards [coeFn_radialToLpElem hd ha (hh_mem.toLp h),
    ae_comp_norm_of_ae_radialWeight hd ha (MemLp.coeFn_toLp hh_mem), hcomp_ae] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3.symm)

/-- **Polar-coordinate isometric isomorphism**: for $d \ge 1$ and $0 < a$, the radial $L^2$
subspace $L^2_{\mathrm{rad}}(A_{a,b})$ is linearly isometric to the weighted univariate space
$L^2([a, b], \omega_d r^{d-1}\,dr)$, where $\omega_d = |S^{d-1}|$ is the surface measure of the
unit sphere in $\mathbb{R}^d$. -/
def radialL2EquivWeightedLp {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) (ha : 0 < a) :
    MeasureTheory.Lp ℝ 2 ((MeasureTheory.volume.restrict (Set.Icc a b)).withDensity
      (fun r ↦ ENNReal.ofReal
        (MeasureTheory.volume.toSphere.real
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) *
          r ^ (d - 1)))) ≃ₗᵢ[ℝ]
      radialL2Subspace d a b :=
  LinearIsometryEquiv.ofSurjective (radialToLpLinearIsometry hd a b ha)
    (radialToLpLinearIsometry_surjective hd a b ha)

/-- Almost-everywhere evaluation of `radialL2EquivWeightedLp hd a b ha h` on $A_{a,b}$ as
$x \mapsto h(\|x\|)$. -/
theorem radialL2EquivWeightedLp_apply_ae {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (h : MeasureTheory.Lp ℝ 2 ((MeasureTheory.volume.restrict (Set.Icc a b)).withDensity
      (fun r ↦ ENNReal.ofReal
        (MeasureTheory.volume.toSphere.real
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) *
          r ^ (d - 1))))) :
    ((radialL2EquivWeightedLp hd a b ha h : radialL2Subspace d a b) :
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))) =ᵐ[
        MeasureTheory.volume.restrict (annulus d a b)] fun x ↦ (h : ℝ → ℝ) ‖x‖ :=
  coeFn_radialToLpElem hd ha h

/-- For $d \ge 1$ and $0 < a$, $L^2_{\mathrm{rad}}(A_{a,b})$ is a closed subspace of
$L^2(A_{a,b})$. -/
theorem isClosed_radialL2Subspace {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) :
    IsClosed (radialL2Subspace d a b :
      Set (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)))) := by
  let e := radialL2EquivWeightedLp hd a b ha
  have hcomp : CompleteSpace (radialL2Subspace d a b) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (e.symm.lipschitzWith.cauchySeq_comp hu)
    refine ⟨e x, ?_⟩
    simpa [Function.comp_def] using (e.continuous.tendsto x).comp hx
  exact (completeSpace_coe_iff_isComplete.mp hcomp).isClosed

/-- For $d \ge 1$ and $0 < a$, the radial Müntz space
$\mathcal{M}_\Lambda^{\mathrm{rad}}(A_{a,b})$ is contained in $L^2_{\mathrm{rad}}(A_{a,b})$. -/
theorem radialMuntzSpace_le_radialL2Subspace {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (Λ : ℕ → ℝ) :
    radialMuntzSpace d a b ha Λ ≤ radialL2Subspace d a b := by
  rw [radialMuntzSpace_def]
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_radialL2Subspace hd ha)
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact radialPowerLp_mem_radialL2Subspace d a b ha (Λ k)

end RadialMuntzSpace

/-! ### 4. Bilateral & One-Sided Radial Müntz–Szász Density and Log-Primitive Limit -/

section RadialDensity

/-- Interleaved enumeration of $\{0\} \cup \mathrm{range}\,\mu_{\mathrm{pos}} \cup
\mathrm{range}\,\mu_{\mathrm{neg}}$ sending $0 \mapsto 0$, $2k + 1 \mapsto \mu_{\mathrm{pos}}(k)$,
and $2k + 2 \mapsto \mu_{\mathrm{neg}}(k)$. -/
@[expose] def bilateralExponents (μ_pos μ_neg : ℕ → ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | m + 1 => if Even m then μ_pos (m / 2) else μ_neg (m / 2)

/-- Definitional expansion of `bilateralExponents`. -/
theorem bilateralExponents_def (μ_pos μ_neg : ℕ → ℝ) (n : ℕ) :
    bilateralExponents μ_pos μ_neg n =
      match n with
      | 0 => 0
      | m + 1 => if Even m then μ_pos (m / 2) else μ_neg (m / 2) := rfl

/-- At index $0$, `bilateralExponents` takes the value $0$. -/
@[simp, grind =]
theorem bilateralExponents_zero (μ_pos μ_neg : ℕ → ℝ) :
    bilateralExponents μ_pos μ_neg 0 = 0 := rfl

/-- At odd indices $2k + 1$, `bilateralExponents` takes the value $\mu_{\mathrm{pos}}(k)$. -/
@[simp, grind =]
theorem bilateralExponents_two_mul_add_one (μ_pos μ_neg : ℕ → ℝ) (k : ℕ) :
    bilateralExponents μ_pos μ_neg (2 * k + 1) = μ_pos k := by
  simp [bilateralExponents_def]

/-- At positive even indices $2k + 2$, `bilateralExponents` takes the value
$\mu_{\mathrm{neg}}(k)$. -/
@[simp, grind =]
theorem bilateralExponents_two_mul_add_two (μ_pos μ_neg : ℕ → ℝ) (k : ℕ) :
    bilateralExponents μ_pos μ_neg (2 * k + 2) = μ_neg k := by
  simp [bilateralExponents_def, show ¬ Even (2 * k + 1) by simp, show (2 * k + 1) / 2 = k by omega]

/-- The range of `bilateralExponents μ_pos μ_neg` equals
$\{0\} \cup \mathrm{range}\,\mu_{\mathrm{pos}} \cup \mathrm{range}\,\mu_{\mathrm{neg}}$. -/
theorem range_bilateralExponents (μ_pos μ_neg : ℕ → ℝ) :
    Set.range (bilateralExponents μ_pos μ_neg) =
      insert 0 (Set.range μ_pos ∪ Set.range μ_neg) := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | m, rfl⟩
    · exact Or.inl rfl
    · by_cases hm : Even m
      · exact Or.inr (Or.inl ⟨m / 2, by simp [bilateralExponents_def, hm]⟩)
      · exact Or.inr (Or.inr ⟨m / 2, by simp [bilateralExponents_def, hm]⟩)
  · rintro (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨2 * k + 1, bilateralExponents_two_mul_add_one μ_pos μ_neg k⟩
    · exact ⟨2 * k + 2, bilateralExponents_two_mul_add_two μ_pos μ_neg k⟩

private lemma bilateralExponents_succ_ne_zero {μ_pos μ_neg : ℕ → ℝ}
    (hpos : ∀ k, 0 < μ_pos k) (hneg : ∀ k, μ_neg k < 0) (m : ℕ) :
    bilateralExponents μ_pos μ_neg (m + 1) ≠ 0 := by
  simp only [bilateralExponents_def]
  split_ifs
  · exact (hpos (m / 2)).ne'
  · exact (hneg (m / 2)).ne

/-- When $\mu_{\mathrm{pos}}$ is injective with strictly positive values and $\mu_{\mathrm{neg}}$
is injective with strictly negative values, `bilateralExponents μ_pos μ_neg` is injective. -/
theorem injective_bilateralExponents {μ_pos μ_neg : ℕ → ℝ}
    (hinj_pos : Function.Injective μ_pos) (hpos : ∀ k, 0 < μ_pos k)
    (hinj_neg : Function.Injective μ_neg) (hneg : ∀ k, μ_neg k < 0) :
    Function.Injective (bilateralExponents μ_pos μ_neg) := by
  rintro (_ | m₁) (_ | m₂) h
  · rfl
  · exact absurd h.symm (bilateralExponents_succ_ne_zero hpos hneg m₂)
  · exact absurd h (bilateralExponents_succ_ne_zero hpos hneg m₁)
  · simp only [bilateralExponents_def] at h
    by_cases hm₁ : Even m₁ <;> by_cases hm₂ : Even m₂ <;>
      simp only [hm₁, hm₂, ↓reduceIte] at h
    · have hdiv := hinj_pos h; obtain ⟨k₁, rfl⟩ := hm₁; obtain ⟨k₂, rfl⟩ := hm₂; omega
    · exfalso; linarith [hpos (m₁ / 2), hneg (m₂ / 2)]
    · exfalso; linarith [hneg (m₁ / 2), hpos (m₂ / 2)]
    · have hdiv := hinj_neg h; rw [Nat.not_even_iff_odd] at hm₁ hm₂
      obtain ⟨k₁, rfl⟩ := hm₁; obtain ⟨k₂, rfl⟩ := hm₂; omega

/-- Prepends $0$ to an exponent sequence $\mu : \mathbb{N} \to \mathbb{R}$, sending $0 \mapsto 0$
and $k + 1 \mapsto \mu(k)$. -/
@[expose] def zeroOrExponents (μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | k + 1 => μ k

/-- Definitional expansion of `zeroOrExponents`. -/
theorem zeroOrExponents_def (μ : ℕ → ℝ) (n : ℕ) :
    zeroOrExponents μ n = match n with | 0 => 0 | k + 1 => μ k := rfl

/-- At index $0$, `zeroOrExponents` takes the value $0$. -/
@[simp, grind =]
theorem zeroOrExponents_zero (μ : ℕ → ℝ) : zeroOrExponents μ 0 = 0 := rfl

/-- At index $k + 1$, `zeroOrExponents` takes the value $\mu(k)$. -/
@[simp, grind =]
theorem zeroOrExponents_succ (μ : ℕ → ℝ) (k : ℕ) : zeroOrExponents μ (k + 1) = μ k := rfl

/-- The range of `zeroOrExponents μ` equals `insert 0 (Set.range μ)`. -/
theorem range_zeroOrExponents (μ : ℕ → ℝ) :
    Set.range (zeroOrExponents μ) = insert 0 (Set.range μ) := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff]
  exact ⟨by rintro ⟨_ | k, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨k, rfl⟩],
    by rintro (rfl | ⟨k, rfl⟩); exacts [⟨0, rfl⟩, ⟨k + 1, rfl⟩]⟩

/-- When $\mu$ is injective and nonzero everywhere, `zeroOrExponents μ` is injective. -/
theorem injective_zeroOrExponents {μ : ℕ → ℝ} (hinj : Function.Injective μ)
    (hne : ∀ k, μ k ≠ 0) :
    Function.Injective (zeroOrExponents μ) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h.symm (hne j)
  · exact absurd h (hne i)
  · exact congrArg Nat.succ (hinj h)

private lemma memLp_rpow_radialWeight (d : ℕ) (a b : ℝ) (ha : 0 < a) (α : ℝ) :
    MeasureTheory.MemLp (fun r : ℝ ↦ r ^ α) 2 (radialWeightMeas d a b) := by
  have : IsFiniteMeasure (radialWeightMeas d a b) := isFiniteMeasure_radialWeightMeas d a b
  refine MemLp.of_bound ((continuous_id.measurable.pow_const α).aestronglyMeasurable)
    (max (a ^ α) (b ^ α)) ?_
  filter_upwards [ae_Icc_radialWeightMeas d a b] with r hr
  have hr_pos : 0 < r := ha.trans_le hr.1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le α)]
  rcases le_or_gt 0 α with hα | hα
  · exact (Real.rpow_le_rpow hr_pos.le hr.2 hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hr.1 hα.le).trans (le_max_left _ _)

private noncomputable def radialWeightPowerLp (d : ℕ) (a b : ℝ) (ha : 0 < a) (α : ℝ) :
    MeasureTheory.Lp ℝ 2 (radialWeightMeas d a b) :=
  (memLp_rpow_radialWeight d a b ha α).toLp (fun r : ℝ ↦ r ^ α)

private lemma coeFn_radialWeightPowerLp (d : ℕ) (a b : ℝ) (ha : 0 < a) (α : ℝ) :
    (radialWeightPowerLp d a b ha α : ℝ → ℝ) =ᵐ[radialWeightMeas d a b] fun r : ℝ ↦ r ^ α :=
  MemLp.coeFn_toLp (memLp_rpow_radialWeight d a b ha α)

private lemma radialL2EquivWeightedLp_radialWeightPowerLp {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (α : ℝ) :
    radialL2EquivWeightedLp hd a b ha (radialWeightPowerLp d a b ha α) =
      ⟨radialPowerLp d a b ha α, radialPowerLp_mem_radialL2Subspace d a b ha α⟩ := by
  ext1
  rw [Lp.ext_iff]
  filter_upwards [radialL2EquivWeightedLp_apply_ae hd ha (radialWeightPowerLp d a b ha α),
    ae_comp_norm_of_ae_radialWeight hd ha (coeFn_radialWeightPowerLp d a b ha α),
    coeFn_radialPowerLp d a b ha α] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3.symm)

private lemma radialMuntzSpace_eq_top_of_weighted_span_eq_top {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (Λ : ℕ → ℝ)
    (htop : (Submodule.span ℝ
      (Set.range fun n ↦ radialWeightPowerLp d a b ha (Λ n))).topologicalClosure = ⊤) :
    radialMuntzSpace d a b ha Λ = radialL2Subspace d a b := by
  refine le_antisymm (radialMuntzSpace_le_radialL2Subspace hd ha Λ) fun f hf ↦ ?_
  let e := radialL2EquivWeightedLp hd a b ha
  let W_w := Submodule.span ℝ (Set.range fun n ↦ radialWeightPowerLp d a b ha (Λ n))
  let W_r := Submodule.span ℝ (Set.range fun n ↦ radialPowerLp d a b ha (Λ n))
  have hsub_map : W_w.map (e : _ →ₗ[ℝ] radialL2Subspace d a b) ≤
      W_r.comap (radialL2Subspace d a b).subtype := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change (e (radialWeightPowerLp d a b ha (Λ n)) :
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))) ∈ W_r
    rw [radialL2EquivWeightedLp_radialWeightPowerLp hd ha (Λ n)]
    exact Submodule.subset_span ⟨n, rfl⟩
  have hmem_w : e.symm ⟨f, hf⟩ ∈ W_w.topologicalClosure := by rw [htop]; trivial
  have himg := Submodule.topologicalClosure_map e.toLinearIsometry.toContinuousLinearMap W_w
    (Submodule.mem_map_of_mem hmem_w)
  have he_symm : (e.toLinearIsometry.toContinuousLinearMap : _ →ₗ[ℝ] radialL2Subspace d a b)
      (e.symm ⟨f, hf⟩) = ⟨f, hf⟩ := e.apply_symm_apply ⟨f, hf⟩
  rw [he_symm] at himg
  have hclosed_comap : IsClosed ((W_r.topologicalClosure.comap (radialL2Subspace d a b).subtype :
      Submodule ℝ (radialL2Subspace d a b)) : Set (radialL2Subspace d a b)) :=
    (Submodule.isClosed_topologicalClosure W_r).preimage continuous_subtype_val
  have hle_comap := Submodule.topologicalClosure_minimal _
    (hsub_map.trans (Submodule.comap_mono (Submodule.le_topologicalClosure W_r))) hclosed_comap
  exact hle_comap himg

private lemma exists_pos_lower_bound_of_tendsto_atTop {μ : ℕ → ℝ}
    (hpos : ∀ k, 0 < μ k) (htend : Filter.Tendsto μ Filter.atTop Filter.atTop) :
    ∃ δ > 0, ∀ k, δ ≤ μ k := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  let S : Finset ℕ := Finset.range (N + 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let m : ℝ := S.inf' hSne μ
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hSne).mpr fun k _ ↦ hpos k
  refine ⟨min 1 m, lt_min zero_lt_one hm_pos, fun k ↦ ?_⟩
  rcases le_or_gt N k with hk | hk
  · exact (min_le_left 1 m).trans (hN k hk)
  · exact (min_le_right 1 m).trans
      (Finset.inf'_le μ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))

private lemma exists_finset_sum_muntzPower_approx {lam : ℕ → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (htop : (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ ContinuousMap.muntzPower (lam k) (hlam k)))).topologicalClosure = ⊤)
    (ψ : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₀ : ℝ) (s : Finset ℕ) (c : ℕ → ℝ), ∀ t : Set.Icc (0 : ℝ) 1,
      |ψ t - (c₀ + ∑ k ∈ s, c k * (t : ℝ) ^ lam k)| < ε := by
  classical
  have hψ_mem : ψ ∈ (Submodule.span ℝ (insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
      (Set.range fun k ↦ ContinuousMap.muntzPower (lam k) (hlam k)))).topologicalClosure := by
    rw [htop]; trivial
  obtain ⟨q, hq_span, hq_dist⟩ := Metric.mem_closure_iff.mp
    ((SetLike.mem_coe.mpr hψ_mem) : ψ ∈ closure _) ε hε
  obtain ⟨c₀, v, hv_span, rfl⟩ := Submodule.mem_span_insert.mp hq_span
  obtain ⟨c₁, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv_span
  refine ⟨c₀, c₁.support, fun k ↦ c₁ k, fun t ↦ ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε] at hq_dist
  have h := hq_dist t
  rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one, Finsupp.sum, ContinuousMap.coe_sum,
    Finset.sum_apply, Real.norm_eq_abs] at h
  simpa only [ContinuousMap.smul_apply, ContinuousMap.muntzPower_apply, smul_eq_mul] using h

private lemma exists_uniform_approx_Icc_pos {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ_pos : ℕ → ℝ} (hinj_pos : Function.Injective μ_pos) (hpos : ∀ k, 0 < μ_pos k)
    (htend_pos : Filter.Tendsto μ_pos Filter.atTop Filter.atTop)
    (hdiv_pos : ¬ Summable (fun k ↦ 1 / μ_pos k))
    (g : ℝ → ℝ) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₀ : ℝ) (s : Finset ℕ) (c : ℕ → ℝ), ∀ r ∈ Set.Icc a b,
      |g r - (c₀ + ∑ k ∈ s, c k * r ^ μ_pos k)| < ε := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_lower_bound_of_tendsto_atTop hpos htend_pos
  let φ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ g (max a (b * (t : ℝ))),
    hg.comp (continuous_const.max (continuous_const.mul continuous_subtype_val))⟩
  obtain ⟨c₀, s, c, happrox⟩ := exists_finset_sum_muntzPower_approx (fun k ↦ (hpos k).le)
    ((ContinuousMap.topologicalClosure_span_insert_one_muntzPower_eq_top_iff
      hinj_pos ⟨δ, hδ, hbound⟩).mpr hdiv_pos) φ hε
  refine ⟨c₀, s, fun k ↦ c k * b ^ (-μ_pos k), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := ha.trans_le hr.1
  let t : Set.Icc (0 : ℝ) 1 := ⟨r / b, div_nonneg hr_pos.le hb.le, (div_le_one hb).mpr hr.2⟩
  have hφ_t : φ t = g r := by
    change g (max a (b * (r / b))) = g r; rw [mul_div_cancel₀ _ hb.ne', max_eq_right hr.1]
  have hsum_t : ∑ k ∈ s, c k * (t : ℝ) ^ μ_pos k = ∑ k ∈ s, c k * b ^ (-μ_pos k) * r ^ μ_pos k :=
    Finset.sum_congr rfl fun k _ ↦ by
      change c k * (r / b) ^ μ_pos k = c k * b ^ (-μ_pos k) * r ^ μ_pos k
      rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (inv_nonneg.mpr hb.le),
        ← Real.rpow_neg_one, ← Real.rpow_mul hb.le, neg_one_mul]; ring
  simpa only [hφ_t, hsum_t] using happrox t

private lemma exists_uniform_approx_Icc_neg {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ_neg : ℕ → ℝ} (hinj_neg : Function.Injective μ_neg) (hneg : ∀ k, μ_neg k < 0)
    (htend_neg : Filter.Tendsto μ_neg Filter.atTop Filter.atBot)
    (hdiv_neg : ¬ Summable (fun k ↦ 1 / |μ_neg k|))
    (g : ℝ → ℝ) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₀ : ℝ) (s : Finset ℕ) (c : ℕ → ℝ), ∀ r ∈ Set.Icc a b,
      |g r - (c₀ + ∑ k ∈ s, c k * r ^ μ_neg k)| < ε := by
  have hb : 0 < b := ha.trans hab
  let lam : ℕ → ℝ := fun k ↦ -μ_neg k
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ neg_pos.mpr (hneg k)
  have hlam_div : ¬ Summable (fun k ↦ 1 / lam k) := fun hsum ↦
    hdiv_neg (hsum.congr fun k ↦ by dsimp only [lam]; rw [abs_of_neg (hneg k)])
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_lower_bound_of_tendsto_atTop hlam_pos
    (Filter.tendsto_neg_atBot_atTop.comp htend_neg)
  have hab_div_pos : 0 < a / b := div_pos ha hb
  let ψ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ g (a / max (a / b) (t : ℝ)),
    hg.comp (continuous_const.div (continuous_const.max continuous_subtype_val)
      fun t ↦ (hab_div_pos.trans_le (le_max_left _ _)).ne')⟩
  obtain ⟨c₀, s, c, happrox⟩ := exists_finset_sum_muntzPower_approx (fun k ↦ (hlam_pos k).le)
    ((ContinuousMap.topologicalClosure_span_insert_one_muntzPower_eq_top_iff
      (neg_injective.comp hinj_neg) ⟨δ, hδ, hbound⟩).mpr hlam_div) ψ hε
  refine ⟨c₀, s, fun k ↦ c k * a ^ (-μ_neg k), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := ha.trans_le hr.1
  have ht_ge : a / b ≤ a / r := div_le_div_of_nonneg_left ha.le hr_pos hr.2
  let t : Set.Icc (0 : ℝ) 1 := ⟨a / r, hab_div_pos.le.trans ht_ge, (div_le_one hr_pos).mpr hr.1⟩
  have hψ_t : ψ t = g r := by
    change g (a / max (a / b) (a / r)) = g r; rw [max_eq_right ht_ge, div_div_cancel₀ ha.ne']
  have hsum_t : ∑ k ∈ s, c k * (t : ℝ) ^ lam k = ∑ k ∈ s, c k * a ^ (-μ_neg k) * r ^ μ_neg k :=
    Finset.sum_congr rfl fun k _ ↦ by
      change c k * (a / r) ^ (-μ_neg k) = c k * a ^ (-μ_neg k) * r ^ μ_neg k
      rw [div_eq_mul_inv, Real.mul_rpow ha.le (inv_nonneg.mpr hr_pos.le),
        ← Real.rpow_neg_one, ← Real.rpow_mul hr_pos.le, neg_one_mul, neg_neg, mul_assoc]
  simpa only [hψ_t, hsum_t] using happrox t

private lemma weighted_span_eq_top_of_uniform_approx_Icc (d : ℕ) (a b : ℝ) (ha : 0 < a)
    (Λ : ℕ → ℝ)
    (happrox : ∀ (g : ℝ → ℝ), Continuous g → ∀ {ε : ℝ}, 0 < ε →
      ∃ (s : Finset ℕ) (c : ℕ → ℝ), ∀ r ∈ Set.Icc a b, |g r - ∑ n ∈ s, c n * r ^ Λ n| < ε) :
    (Submodule.span ℝ (Set.range fun n ↦ radialWeightPowerLp d a b ha (Λ n))).topologicalClosure =
      ⊤ := by
  have : IsFiniteMeasure (radialWeightMeas d a b) := isFiniteMeasure_radialWeightMeas d a b
  let W := Submodule.span ℝ (Set.range fun n ↦ radialWeightPowerLp d a b ha (Λ n))
  rw [Submodule.eq_top_iff']
  intro h
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg_eLp, hg_mem⟩ := (Lp.memLp h).exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hg_dist : ‖h - hg_mem.toLp g‖ ≤ ε / 2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub h (hg_mem.toLp g)).trans
      (EventuallyEq.rfl.sub (MemLp.coeFn_toLp hg_mem)))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_eLp).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  let M : ℝ := (MeasureTheory.measureUnivNNReal (radialWeightMeas d a b) ^
    (2 : ℝ≥0∞).toReal⁻¹ : ℝ) + 1
  have hM_pos : 0 < M :=
    by linarith [Real.rpow_nonneg (NNReal.coe_nonneg
      (MeasureTheory.measureUnivNNReal (radialWeightMeas d a b))) (2 : ℝ≥0∞).toReal⁻¹]
  let η : ℝ := ε / (4 * M)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨s, c, h_unif⟩ := happrox (fun r ↦ g r) g.continuous hη_pos
  let u : MeasureTheory.Lp ℝ 2 (radialWeightMeas d a b) :=
    ∑ n ∈ s, c n • radialWeightPowerLp d a b ha (Λ n)
  refine ⟨u, W.sum_mem fun n _ ↦ W.smul_mem _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
  have hnorm_u : ‖hg_mem.toLp g - u‖ ≤ M * η := by
    refine (Lp.norm_le_of_ae_bound hη_pos.le ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) hη_pos.le)
    filter_upwards [Lp.coeFn_sub (hg_mem.toLp g) u, MemLp.coeFn_toLp hg_mem,
      coeFn_finset_sum_smul_Lp (radialWeightMeas d a b) s c
        (fun n ↦ radialWeightPowerLp d a b ha (Λ n)) (fun n r ↦ r ^ Λ n)
        (fun n _ ↦ coeFn_radialWeightPowerLp d a b ha (Λ n)),
      ae_Icc_radialWeightMeas d a b]
      with r hr_sub hr_g hr_u hr_icc
    rw [hr_sub, Pi.sub_apply, hr_g, hr_u, Real.norm_eq_abs]; exact (h_unif r hr_icc).le
  have hMη : M * η = ε / 4 := by dsimp only [η]; field_simp [hM_pos.ne']
  rw [dist_eq_norm]
  calc ‖h - u‖ = ‖(h - hg_mem.toLp g) + (hg_mem.toLp g - u)‖ := by congr 1; abel
    _ ≤ ‖h - hg_mem.toLp g‖ + ‖hg_mem.toLp g - u‖ := norm_add_le _ _
    _ ≤ ε / 2 + M * η := add_le_add hg_dist hnorm_u
    _ = 3 * ε / 4 := by rw [hMη]; ring
    _ < ε := by linarith

/-- **Bilateral Radial Müntz–Szász Density Theorem**: on an annulus $A_{a,b} \subset \mathbb{R}^d$
($d \ge 1$, $0 < a < b$), if $\mu_{\mathrm{pos}}$ and $\mu_{\mathrm{neg}}$ are injective
sequences of positive and negative exponents with $\mu_{\mathrm{pos}}(k) \to +\infty$,
$\mu_{\mathrm{neg}}(k) \to -\infty$, $\sum_k 1/\mu_{\mathrm{pos}}(k) = \infty$, and
$\sum_k 1/|\mu_{\mathrm{neg}}(k)| = \infty$, then the radial Müntz space generated by
$\Lambda = \{0\} \cup \mathrm{range}\,\mu_{\mathrm{pos}} \cup \mathrm{range}\,\mu_{\mathrm{neg}}$
equals all of $L^2_{\mathrm{rad}}(A_{a,b})$. -/
theorem radial_muntz_szasz_density {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ_pos μ_neg : ℕ → ℝ}
    (hinj_pos : Function.Injective μ_pos) (hpos : ∀ k, 0 < μ_pos k)
    (htend_pos : Filter.Tendsto μ_pos Filter.atTop Filter.atTop)
    (hdiv_pos : ¬ Summable (fun k ↦ 1 / μ_pos k))
    (hinj_neg : Function.Injective μ_neg) (hneg : ∀ k, μ_neg k < 0)
    (htend_neg : Filter.Tendsto μ_neg Filter.atTop Filter.atBot)
    (hdiv_neg : ¬ Summable (fun k ↦ 1 / |μ_neg k|)) :
    radialMuntzSpace d a b ha (bilateralExponents μ_pos μ_neg) = radialL2Subspace d a b := by
  classical
  refine radialMuntzSpace_eq_top_of_weighted_span_eq_top hd ha _
    (weighted_span_eq_top_of_uniform_approx_Icc d a b ha _ fun g hg {ε} hε ↦ ?_)
  have hg_half : Continuous (fun r : ℝ ↦ (1 / 2 : ℝ) * g r) := continuous_const.mul hg
  obtain ⟨c₀_pos, s_pos, c_pos, happrox_pos⟩ := exists_uniform_approx_Icc_pos ha hab
    hinj_pos hpos htend_pos hdiv_pos (fun r ↦ (1 / 2 : ℝ) * g r) hg_half (half_pos hε)
  obtain ⟨c₀_neg, s_neg, c_neg, happrox_neg⟩ := exists_uniform_approx_Icc_neg ha hab
    hinj_neg hneg htend_neg hdiv_neg (fun r ↦ (1 / 2 : ℝ) * g r) hg_half (half_pos hε)
  let s_odd : Finset ℕ := s_pos.image (fun k ↦ 2 * k + 1)
  let s_even : Finset ℕ := s_neg.image (fun k ↦ 2 * k + 2)
  let c : ℕ → ℝ := fun n ↦
    match n with
    | 0 => c₀_pos + c₀_neg
    | m + 1 => if Even m then c_pos (m / 2) else c_neg (m / 2)
  refine ⟨insert 0 (s_odd ∪ s_even), c, fun r hr ↦ ?_⟩
  have hdisj : Disjoint s_odd s_even := by
    rw [Finset.disjoint_left]
    rintro n hn1 hn2
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hn1
    obtain ⟨k₂, _, h_eq⟩ := Finset.mem_image.mp hn2
    omega
  have hsum_eq : ∑ n ∈ insert 0 (s_odd ∪ s_even),
      c n * r ^ bilateralExponents μ_pos μ_neg n =
      (c₀_pos + ∑ k ∈ s_pos, c_pos k * r ^ μ_pos k) +
        (c₀_neg + ∑ k ∈ s_neg, c_neg k * r ^ μ_neg k) := by
    rw [Finset.sum_insert (by simp [s_odd, s_even]), Finset.sum_union hdisj,
      Finset.sum_image (fun i _ j _ hij ↦ by omega),
      Finset.sum_image (fun i _ j _ hij ↦ by omega)]
    have h_odd : ∑ k ∈ s_pos, c (2 * k + 1) * r ^ bilateralExponents μ_pos μ_neg (2 * k + 1) =
        ∑ k ∈ s_pos, c_pos k * r ^ μ_pos k := Finset.sum_congr rfl fun k _ ↦ by
      simp [c, show Even (2 * k) from ⟨k, by omega⟩, show (2 * k) / 2 = k by omega,
        bilateralExponents_two_mul_add_one]
    have h_even : ∑ k ∈ s_neg, c (2 * k + 2) * r ^ bilateralExponents μ_pos μ_neg (2 * k + 2) =
        ∑ k ∈ s_neg, c_neg k * r ^ μ_neg k := Finset.sum_congr rfl fun k _ ↦ by
      simp [c, show ¬ Even (2 * k + 1) by simp, show (2 * k + 1) / 2 = k by omega,
        bilateralExponents_two_mul_add_two]
    rw [h_odd, h_even]; simp only [c, bilateralExponents_zero, Real.rpow_zero, mul_one]; ring
  rw [hsum_eq]
  calc |g r - ((c₀_pos + ∑ k ∈ s_pos, c_pos k * r ^ μ_pos k) +
          (c₀_neg + ∑ k ∈ s_neg, c_neg k * r ^ μ_neg k))|
      = |((1 / 2 : ℝ) * g r - (c₀_pos + ∑ k ∈ s_pos, c_pos k * r ^ μ_pos k)) +
          ((1 / 2 : ℝ) * g r - (c₀_neg + ∑ k ∈ s_neg, c_neg k * r ^ μ_neg k))| := by
        congr 1; linarith
    _ ≤ |(1 / 2 : ℝ) * g r - (c₀_pos + ∑ k ∈ s_pos, c_pos k * r ^ μ_pos k)| +
          |(1 / 2 : ℝ) * g r - (c₀_neg + ∑ k ∈ s_neg, c_neg k * r ^ μ_neg k)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (happrox_pos r hr) (happrox_neg r hr)
    _ = ε := add_halves ε

private lemma weighted_span_zeroOrExponents_eq_top (d : ℕ) (a b : ℝ) (ha : 0 < a) (μ : ℕ → ℝ)
    (happrox : ∀ (g : ℝ → ℝ), Continuous g → ∀ {ε : ℝ}, 0 < ε →
      ∃ (c₀ : ℝ) (s : Finset ℕ) (c : ℕ → ℝ), ∀ r ∈ Set.Icc a b,
        |g r - (c₀ + ∑ k ∈ s, c k * r ^ μ k)| < ε) :
    (Submodule.span ℝ (Set.range fun n ↦
      radialWeightPowerLp d a b ha (zeroOrExponents μ n))).topologicalClosure = ⊤ := by
  classical
  refine weighted_span_eq_top_of_uniform_approx_Icc d a b ha _ fun g hg {ε} hε ↦ ?_
  obtain ⟨c₀, s, c, h⟩ := happrox g hg hε
  let c' : ℕ → ℝ := fun n ↦ match n with | 0 => c₀ | k + 1 => c k
  refine ⟨insert 0 (s.image Nat.succ), c', fun r hr ↦ ?_⟩
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun i _ j _ hij ↦ Nat.succ.inj hij)]
  simpa [c', zeroOrExponents_zero, zeroOrExponents_succ] using h r hr

/-- **One-sided positive radial Müntz–Szász density**: on $A_{a,b} \subset \mathbb{R}^d$
($d \ge 1$, $0 < a < b$), if $\mu_{\mathrm{pos}}$ is injective with $\mu_{\mathrm{pos}}(k) > 0$,
$\mu_{\mathrm{pos}}(k) \to +\infty$, and $\sum_k 1/\mu_{\mathrm{pos}}(k) = \infty$, then
$\mathcal{M}_{\{0\} \cup \mathrm{range}\,\mu_{\mathrm{pos}}}^{\mathrm{rad}}(A_{a,b}) =
L^2_{\mathrm{rad}}(A_{a,b})$. -/
theorem radial_muntz_szasz_density_pos {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ_pos : ℕ → ℝ} (hinj_pos : Function.Injective μ_pos) (hpos : ∀ k, 0 < μ_pos k)
    (htend_pos : Filter.Tendsto μ_pos Filter.atTop Filter.atTop)
    (hdiv_pos : ¬ Summable (fun k ↦ 1 / μ_pos k)) :
    radialMuntzSpace d a b ha (zeroOrExponents μ_pos) = radialL2Subspace d a b :=
  radialMuntzSpace_eq_top_of_weighted_span_eq_top hd ha _
    (weighted_span_zeroOrExponents_eq_top d a b ha μ_pos
      (exists_uniform_approx_Icc_pos ha hab hinj_pos hpos htend_pos hdiv_pos))

/-- **One-sided negative radial Müntz–Szász density**: on $A_{a,b} \subset \mathbb{R}^d$
($d \ge 1$, $0 < a < b$), if $\mu_{\mathrm{neg}}$ is injective with $\mu_{\mathrm{neg}}(k) < 0$,
$\mu_{\mathrm{neg}}(k) \to -\infty$, and $\sum_k 1/|\mu_{\mathrm{neg}}(k)| = \infty$, then
$\mathcal{M}_{\{0\} \cup \mathrm{range}\,\mu_{\mathrm{neg}}}^{\mathrm{rad}}(A_{a,b}) =
L^2_{\mathrm{rad}}(A_{a,b})$. -/
theorem radial_muntz_szasz_density_neg {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ_neg : ℕ → ℝ} (hinj_neg : Function.Injective μ_neg) (hneg : ∀ k, μ_neg k < 0)
    (htend_neg : Filter.Tendsto μ_neg Filter.atTop Filter.atBot)
    (hdiv_neg : ¬ Summable (fun k ↦ 1 / |μ_neg k|)) :
    radialMuntzSpace d a b ha (zeroOrExponents μ_neg) = radialL2Subspace d a b :=
  radialMuntzSpace_eq_top_of_weighted_span_eq_top hd ha _
    (weighted_span_zeroOrExponents_eq_top d a b ha μ_neg
      (exists_uniform_approx_Icc_neg ha hab hinj_neg hneg htend_neg hdiv_neg))

/-- The radial logarithm $x \mapsto \log \|x\|$ as an element of $L^2(A_{a,b})$ for $a > 0$. -/
@[expose] def logNormLp (d : ℕ) (a b : ℝ) (ha : 0 < a) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)) :=
  (memLp_log_norm_annulus ha 2).toLp (fun x ↦ Real.log ‖x‖)

/-- Definitional expansion of `logNormLp`. -/
theorem logNormLp_def (d : ℕ) (a b : ℝ) (ha : 0 < a) :
    logNormLp d a b ha = (memLp_log_norm_annulus ha 2).toLp (fun x ↦ Real.log ‖x‖) := rfl

/-- Almost-everywhere evaluation of `logNormLp d a b ha` on $A_{a,b}$ as $x \mapsto \log \|x\|$. -/
theorem coeFn_logNormLp (d : ℕ) (a b : ℝ) (ha : 0 < a) :
    (logNormLp d a b ha : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (annulus d a b)] fun x ↦ Real.log ‖x‖ :=
  MemLp.coeFn_toLp (memLp_log_norm_annulus ha 2)

/-- The radial logarithm `logNormLp d a b ha` belongs to $L^2_{\mathrm{rad}}(A_{a,b})$. -/
theorem logNormLp_mem_radialL2Subspace (d : ℕ) (a b : ℝ) (ha : 0 < a) :
    logNormLp d a b ha ∈ radialL2Subspace d a b :=
  ⟨fun r ↦ Real.log r, coeFn_logNormLp d a b ha⟩

/-- **Logarithmic limit in $L^2(A_{a,b})$**: if $\mu_k \neq 0$ and $\mu_k \to 0$, then the
difference quotients $(\|x\|^{\mu_k} - 1)/\mu_k$ converge to $\log \|x\|$ in $L^2(A_{a,b})$. -/
theorem tendsto_logPrimitive_radialPowerLp_zero (d : ℕ) (a b : ℝ) (ha : 0 < a)
    {μ : ℕ → ℝ} (hμ_ne : ∀ k, μ k ≠ 0) (hμ_tend : Filter.Tendsto μ Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦ (μ k)⁻¹ • (radialPowerLp d a b ha (μ k) - radialPowerLp d a b ha 0))
      Filter.atTop (nhds (logNormLp d a b ha)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (annulus d a b)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (isCompact_annulus d a b).measure_lt_top.ne
  let Lmax : ℝ := max |Real.log a| |Real.log b|
  let C : ℝ := Lmax ^ 2 / 2 + Lmax ^ 3 * Real.exp Lmax / 6
  have hC_nonneg : 0 ≤ C := by positivity
  let M : ℝ := (MeasureTheory.measureUnivNNReal
    (MeasureTheory.volume.restrict (annulus d a b)) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ)
  have habs_tend : Filter.Tendsto (fun k : ℕ ↦ |μ k|) Filter.atTop (nhds 0) := by
    rw [← abs_zero]
    exact (continuous_abs.tendsto (0 : ℝ)).comp hμ_tend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [M, C] using habs_tend.const_mul (M * C))
  filter_upwards [habs_tend.eventually (Iic_mem_nhds zero_lt_one)] with k hk1
  refine (Lp.norm_le_of_ae_bound (mul_nonneg hC_nonneg (abs_nonneg _)) ?_).trans_eq
    (mul_assoc M C |μ k|).symm
  filter_upwards [Lp.coeFn_sub
    ((μ k)⁻¹ • (radialPowerLp d a b ha (μ k) - radialPowerLp d a b ha 0)) (logNormLp d a b ha),
    Lp.coeFn_smul (μ k)⁻¹ (radialPowerLp d a b ha (μ k) - radialPowerLp d a b ha 0),
    Lp.coeFn_sub (radialPowerLp d a b ha (μ k)) (radialPowerLp d a b ha 0),
    coeFn_radialPowerLp d a b ha (μ k), coeFn_radialPowerLp d a b ha 0,
    coeFn_logNormLp d a b ha, ae_restrict_mem (measurableSet_annulus d a b)]
    with x hx_sub1 hx_smul hx_sub2 hx_pow hx_zero hx_log hx_ann
  rw [hx_sub1, Pi.sub_apply, hx_smul, Pi.smul_apply, hx_sub2, Pi.sub_apply, hx_pow, hx_zero,
    hx_log, Real.rpow_zero, smul_eq_mul, ← div_eq_inv_mul,
    ← logPrimitive_of_ne_zero ‖x‖ (hμ_ne k), Real.norm_eq_abs]
  have hx_pos : 0 < ‖x‖ := ha.trans_le hx_ann.1
  have hlog_le : |Real.log ‖x‖| ≤ Lmax := abs_le.mpr
    ⟨by linarith [neg_abs_le (Real.log a), Real.log_le_log ha hx_ann.1,
        le_max_left |Real.log a| |Real.log b|],
      by linarith [le_abs_self (Real.log b), Real.log_le_log hx_pos hx_ann.2,
        le_max_right |Real.log a| |Real.log b|]⟩
  have hquad_le : |μ k * (Real.log ‖x‖) ^ 2 / 2| ≤ Lmax ^ 2 / 2 * |μ k| := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlog_le 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
      (by norm_num)).trans_eq (by ring)
  have hrem_le : |μ k| ^ 2 * |Real.log ‖x‖| ^ 3 * Real.exp |Real.log ‖x‖| / 6 ≤
      Lmax ^ 3 * Real.exp Lmax / 6 * |μ k| := by
    have hpow2 : |μ k| ^ 2 ≤ |μ k| := by nlinarith [abs_nonneg (μ k)]
    have hpow3 := pow_le_pow_left₀ (abs_nonneg _) hlog_le 3
    have hexp := Real.exp_le_exp.mpr hlog_le
    calc |μ k| ^ 2 * |Real.log ‖x‖| ^ 3 * Real.exp |Real.log ‖x‖| / 6
        ≤ |μ k| * Lmax ^ 3 * Real.exp Lmax / 6 := by gcongr
      _ = Lmax ^ 3 * Real.exp Lmax / 6 * |μ k| := by ring
  calc |logPrimitive ‖x‖ (μ k) - Real.log ‖x‖|
      = |(logPrimitive ‖x‖ (μ k) - (Real.log ‖x‖ + μ k * (Real.log ‖x‖) ^ 2 / 2)) +
          μ k * (Real.log ‖x‖) ^ 2 / 2| := by congr 1; ring
    _ ≤ |logPrimitive ‖x‖ (μ k) - (Real.log ‖x‖ + μ k * (Real.log ‖x‖) ^ 2 / 2)| +
          |μ k * (Real.log ‖x‖) ^ 2 / 2| := abs_add_le _ _
    _ ≤ |μ k| ^ 2 * |Real.log ‖x‖| ^ 3 * Real.exp |Real.log ‖x‖| / 6 + Lmax ^ 2 / 2 * |μ k| :=
        add_le_add (abs_logPrimitive_sub_quadratic_taylor_le hx_pos hk1) hquad_le
    _ ≤ Lmax ^ 3 * Real.exp Lmax / 6 * |μ k| + Lmax ^ 2 / 2 * |μ k| := add_le_add_left hrem_le _
    _ = C * |μ k| := by dsimp only [C]; ring

/-- **Logarithmic closure membership**: if $0 \in \mathrm{range}\,\Lambda$ and $\Lambda$ contains a
sequence of nonzero exponents $\mu_k \to 0$, then $\log \|x\|$ belongs to the radial Müntz space
$\mathcal{M}_\Lambda^{\mathrm{rad}}(A_{a,b})$. -/
theorem log_norm_mem_radialMuntzSpace_of_tendsto_zero (d : ℕ) (a b : ℝ) (ha : 0 < a)
    {Λ : ℕ → ℝ} (h0 : 0 ∈ Set.range Λ)
    {μ : ℕ → ℝ} (hμ_ne : ∀ k, μ k ≠ 0) (hμ_tend : Filter.Tendsto μ Filter.atTop (nhds 0))
    (hμ_sub : Set.range μ ⊆ Set.range Λ) :
    logNormLp d a b ha ∈ radialMuntzSpace d a b ha Λ := by
  obtain ⟨n₀, hn₀⟩ := h0
  have hmem_seq : ∀ k : ℕ,
      (μ k)⁻¹ • (radialPowerLp d a b ha (μ k) - radialPowerLp d a b ha 0) ∈
        radialMuntzSpace d a b ha Λ := fun k ↦ by
    obtain ⟨nk, hnk⟩ := hμ_sub ⟨k, rfl⟩
    refine (radialMuntzSpace d a b ha Λ).smul_mem _ ((radialMuntzSpace d a b ha Λ).sub_mem ?_ ?_)
    · simpa only [hnk] using radialPowerLp_mem_radialMuntzSpace d a b ha Λ nk
    · simpa only [hn₀] using radialPowerLp_mem_radialMuntzSpace d a b ha Λ n₀
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (tendsto_logPrimitive_radialPowerLp_zero d a b ha hμ_ne hμ_tend)
    (Eventually.of_forall hmem_seq)

/-- For any sequence $\mu_k \neq 0$ with $\mu_k \to 0$, the radial logarithm `logNormLp d a b ha`
belongs to `radialMuntzSpace d a b ha (zeroOrExponents μ)`. -/
theorem log_norm_mem_radialMuntzSpace_zeroOrExponents (d : ℕ) (a b : ℝ) (ha : 0 < a)
    {μ : ℕ → ℝ} (hμ_ne : ∀ k, μ k ≠ 0) (hμ_tend : Filter.Tendsto μ Filter.atTop (nhds 0)) :
    logNormLp d a b ha ∈ radialMuntzSpace d a b ha (zeroOrExponents μ) :=
  log_norm_mem_radialMuntzSpace_of_tendsto_zero d a b ha ⟨0, rfl⟩ hμ_ne hμ_tend
    (fun _ ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩)

end RadialDensity

/-! ### 5. Density of the RMN-Direct Hypothesis Class -/

section RMNDirectDensity

/-- Every RMN-Direct network evaluation $x \mapsto \phi_{\mathrm{RMN}}(x)$ belongs to $L^2(A_{a,b})$
when $a > 0$. -/
theorem memLp_rmnDirect_eval_annulus (d : ℕ) (a b : ℝ) (ha : 0 < a) {K : ℕ}
    (p : RMNDirectParams K) :
    MeasureTheory.MemLp (p.eval (d := d)) 2
      (MeasureTheory.volume.restrict (annulus d a b)) := by
  refine memLp_of_continuousOn_annulus (fun x hx ↦ ?_) 2
  exact
    (p.contDiffAt_eval (annulus_subset_compl_zero ha hx) (n := 0)).continuousAt.continuousWithinAt

/-- The $L^2(A_{a,b})$ element represented by an RMN-Direct parameter tuple `p : RMNDirectParams K`
for $a > 0$. -/
@[expose] def rmnDirectLp (d : ℕ) (a b : ℝ) (ha : 0 < a) {K : ℕ} (p : RMNDirectParams K) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)) :=
  (memLp_rmnDirect_eval_annulus d a b ha p).toLp p.eval

/-- Definitional expansion of `rmnDirectLp`. -/
theorem rmnDirectLp_def (d : ℕ) (a b : ℝ) (ha : 0 < a) {K : ℕ} (p : RMNDirectParams K) :
    rmnDirectLp d a b ha p = (memLp_rmnDirect_eval_annulus d a b ha p).toLp p.eval := rfl

/-- Almost-everywhere evaluation of `rmnDirectLp d a b ha p` on $A_{a,b}$ as `p.eval`. -/
theorem coeFn_rmnDirectLp (d : ℕ) (a b : ℝ) (ha : 0 < a) {K : ℕ} (p : RMNDirectParams K) :
    (rmnDirectLp d a b ha p : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (annulus d a b)] p.eval :=
  MemLp.coeFn_toLp (memLp_rmnDirect_eval_annulus d a b ha p)

/-- Every RMN-Direct network realization `rmnDirectLp d a b ha p` belongs to
$L^2_{\mathrm{rad}}(A_{a,b})$. -/
theorem rmnDirectLp_mem_radialL2Subspace (d : ℕ) (a b : ℝ) (ha : 0 < a) {K : ℕ}
    (p : RMNDirectParams K) :
    rmnDirectLp d a b ha p ∈ radialL2Subspace d a b := by
  refine ⟨fun r ↦ (∑ k : Fin K, p.coeffs k * r ^ p.exponents k) +
      p.logCoeff * logPrimitive r p.logExp + p.bias, ?_⟩
  filter_upwards [coeFn_rmnDirectLp d a b ha p] with x hx
  exact hx.trans (p.eval_def x)

/-- The RMN-Direct hypothesis class in $L^2(A_{a,b})$: all $L^2(A_{a,b})$ functions realized by
RMN-Direct networks of arbitrary width $K \in \mathbb{N}$ with strictly ordered cumulative-gap
exponents in $(\mu_{\min}, \mu_{\max}]$ for some $\varepsilon > 0$ and $\mu_{\min} < \mu_{\max}$. -/
@[expose] def rmnDirectHypothesisClass (d : ℕ) (a b : ℝ) (ha : 0 < a) :
    Set (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))) :=
  {f | ∃ (K : ℕ) (p : RMNDirectParams K) (μ_min μ_max ε : ℝ) (s : Fin K → ℝ),
    0 < ε ∧ μ_min < μ_max ∧ p.exponents = cumGapExponents K μ_min μ_max ε s ∧
    StrictMono p.exponents ∧ f = rmnDirectLp d a b ha p}

/-- Definitional expansion of `rmnDirectHypothesisClass`. -/
theorem rmnDirectHypothesisClass_def (d : ℕ) (a b : ℝ) (ha : 0 < a) :
    rmnDirectHypothesisClass d a b ha =
      {f | ∃ (K : ℕ) (p : RMNDirectParams K) (μ_min μ_max ε : ℝ) (s : Fin K → ℝ),
        0 < ε ∧ μ_min < μ_max ∧ p.exponents = cumGapExponents K μ_min μ_max ε s ∧
        StrictMono p.exponents ∧ f = rmnDirectLp d a b ha p} := rfl

/-- Membership characterization for `rmnDirectHypothesisClass`. -/
@[simp, grind =]
theorem mem_rmnDirectHypothesisClass_iff {d : ℕ} {a b : ℝ} {ha : 0 < a}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b))} :
    f ∈ rmnDirectHypothesisClass d a b ha ↔
      ∃ (K : ℕ) (p : RMNDirectParams K) (μ_min μ_max ε : ℝ) (s : Fin K → ℝ),
        0 < ε ∧ μ_min < μ_max ∧ p.exponents = cumGapExponents K μ_min μ_max ε s ∧
        StrictMono p.exponents ∧ f = rmnDirectLp d a b ha p := Iff.rfl

/-- Every function in the RMN-Direct hypothesis class belongs to $L^2_{\mathrm{rad}}(A_{a,b})$. -/
theorem rmnDirectHypothesisClass_subset_radialL2Subspace (d : ℕ) (a b : ℝ) (ha : 0 < a) :
    rmnDirectHypothesisClass d a b ha ⊆
      (radialL2Subspace d a b :
        Set (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)))) := by
  rintro f ⟨K, p, _, _, _, _, _, _, _, _, rfl⟩
  exact rmnDirectLp_mem_radialL2Subspace d a b ha p

/-- For any exponent sequence $\Lambda : \mathbb{N} \to \mathbb{R}$, every finite linear
combination of radial powers $\|x\|^{\Lambda(k)}$ belongs to `rmnDirectHypothesisClass d a b ha`. -/
theorem span_radialPowerLp_subset_rmnDirectHypothesisClass (d : ℕ) (a b : ℝ) (ha : 0 < a)
    (Λ : ℕ → ℝ) :
    (Submodule.span ℝ (Set.range fun k ↦ radialPowerLp d a b ha (Λ k)) :
      Set (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)))) ⊆
      rmnDirectHypothesisClass d a b ha := by
  classical
  intro u hu
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  rw [Finsupp.sum]
  rcases c.support.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty]
    let s₀ : Fin 1 → ℝ := fun _ ↦ 0
    let p₀ : RMNDirectParams 1 :=
      { coeffs := fun _ ↦ 0, exponents := cumGapExponents 1 (-1) 1 1 s₀,
        logCoeff := 0, logExp := 0, bias := 0 }
    refine ⟨1, p₀, -1, 1, 1, s₀, zero_lt_one, by norm_num, rfl,
      strictMono_cumGapExponents zero_lt_one (by norm_num) s₀, ?_⟩
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)),
      coeFn_rmnDirectLp d a b ha p₀] with x hx0 hxp
    rw [hx0, hxp]; simp [p₀, RMNDirectParams.eval_def]
  · let S_exp : Finset ℝ := c.support.image Λ
    have hS_ne : S_exp.Nonempty := hne.image Λ
    let J : ℕ := S_exp.card
    let α : Fin J → ℝ := S_exp.orderEmbOfFin rfl
    let μ_min : ℝ := S_exp.min' hS_ne - 1
    let μ_max : ℝ := S_exp.max' hS_ne + 1
    have hμ_lt : μ_min < μ_max := by
      have := Finset.min'_le S_exp _ (Finset.max'_mem S_exp hS_ne)
      dsimp only [μ_min, μ_max]; linarith
    have hα_mem : ∀ j : Fin J, μ_min < α j ∧ α j ≤ μ_max := fun j ↦ by
      have hj := S_exp.orderEmbOfFin_mem rfl j
      exact ⟨by have := Finset.min'_le S_exp _ hj; dsimp only [μ_min]; linarith,
        by have := Finset.le_max' S_exp _ hj; dsimp only [μ_max]; linarith⟩
    let coeff_α : Fin J → ℝ := fun j ↦ ∑ n ∈ c.support.filter (fun n ↦ Λ n = α j), c n
    obtain ⟨p, s_gap, hp_exp, hp_mono, _, hp_eval⟩ :=
      RMNDirectParams.exists_exact_multi_power (d := d) (J := J) (K := J + 1)
        zero_lt_one hμ_lt (Or.inr le_rfl) (S_exp.orderEmbOfFin rfl).injective hα_mem coeff_α
    refine ⟨J + 1, p, μ_min, μ_max, 1, s_gap, zero_lt_one, hμ_lt, hp_exp, hp_mono, ?_⟩
    rw [Lp.ext_iff]
    filter_upwards [coeFn_finset_sum_smul_Lp (MeasureTheory.volume.restrict (annulus d a b))
        c.support c (fun n ↦ radialPowerLp d a b ha (Λ n)) (fun n x ↦ ‖x‖ ^ Λ n)
        (fun n _ ↦ coeFn_radialPowerLp d a b ha (Λ n)),
      coeFn_rmnDirectLp d a b ha p] with x hx_sum hx_p
    rw [hx_sum, hx_p, hp_eval x]
    have hfib : ∑ ν ∈ S_exp, (∑ n ∈ c.support.filter (fun n ↦ Λ n = ν), c n) * ‖x‖ ^ ν =
        ∑ n ∈ c.support, c n * ‖x‖ ^ Λ n := by
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (s := c.support) (t := S_exp) (g := Λ)
        (f := fun n ↦ c n * ‖x‖ ^ Λ n) (fun n hn ↦ Finset.mem_image_of_mem Λ hn)]
      exact Finset.sum_congr rfl fun ν _ ↦
        Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
    rw [← hfib, ← Finset.sum_coe_sort S_exp]
    exact (Fintype.sum_equiv (S_exp.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl).symm

/-- **Density of the RMN-Direct hypothesis class**: for $d \ge 1$ and $0 < a < b$, the
RMN-Direct hypothesis class (with cumulative-gap ordered exponents) is dense in
$L^2_{\mathrm{rad}}(A_{a,b})$. -/
theorem rmn_direct_dense_radialL2 {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    closure (rmnDirectHypothesisClass d a b ha) =
      (radialL2Subspace d a b :
        Set (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (annulus d a b)))) := by
  refine subset_antisymm
    (closure_minimal (rmnDirectHypothesisClass_subset_radialL2Subspace d a b ha)
      (isClosed_radialL2Subspace hd ha)) ?_
  let μ_pos : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let μ_neg : ℕ → ℝ := fun k ↦ -((k : ℝ) + 1)
  have hinj_pos : Function.Injective μ_pos := fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)
  have hpos : ∀ k, 0 < μ_pos k := fun k ↦ by dsimp only [μ_pos]; positivity
  have htend_pos : Filter.Tendsto μ_pos Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  have hdiv_pos : ¬ Summable (fun k ↦ 1 / μ_pos k) := fun h ↦
    Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa [μ_pos] using h))
  have hdiv_neg : ¬ Summable (fun k ↦ 1 / |μ_neg k|) := fun h ↦ hdiv_pos (h.congr fun k ↦ by
    dsimp only [μ_neg, μ_pos]; rw [abs_neg, abs_of_pos (by positivity)])
  have hdens := radial_muntz_szasz_density hd ha hab hinj_pos hpos htend_pos hdiv_pos
    (neg_injective.comp hinj_pos) (fun k ↦ neg_lt_zero.mpr (hpos k))
    (Filter.tendsto_neg_atTop_atBot.comp htend_pos) hdiv_neg
  rw [← hdens, radialMuntzSpace_def, Submodule.topologicalClosure_coe]
  exact closure_mono
    (span_radialPowerLp_subset_rmnDirectHypothesisClass d a b ha (bilateralExponents μ_pos μ_neg))

end RMNDirectDensity

end Papers.arxiv_2602_08419
end
