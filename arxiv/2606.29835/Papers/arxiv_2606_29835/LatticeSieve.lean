module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buxin Su, Weijie Su, Chendi Wang, "A
   Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial
   Census", arXiv:2606.29835 (v1), https://arxiv.org/abs/2606.29835v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DiscreteGaussianSubgaussian
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_29835.PrivacyCurves

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Moments.SubGaussian

/-!
# Lattice Scaling, Tail Truncation, and Repaired Discrete Fourier Inversion

Formalizes Steps 1–2 of Section 4 (`arxiv_sections/04_numerical.tex`) and Appendices A.1 and C.1
(`arxiv_sections/08_appendix.tex`) of Su, Su, and Wang (*A Sieve-Accelerated Quadrature Method for
Exact Privacy Accounting in the 2020 U.S. Decennial Census*, `arXiv:2606.29835v1`):
sub-Gaussian bounds (`prop_subgaussian_mgf`, `prop_subgaussian_tail`,
`weightedDiscreteGaussianSum_abs_ge_le`), lattice scaling (`existsUnique_latticeScale`,
`bezout_of_gcd_eq_one`, `support_weightedDiscreteGaussianSum_eq_univ`), truncation `U`
(`truncationThresholdReal`, `practicalU`, `prop_choice_U`), and repaired Fourier inversion
(`F_complex`, `F_real`, `periodic_F_complex`, `differentiable_F_complex`, `prop_fourier`).

## Formalization Notes

- In `arxiv_sections/04_numerical.tex` (`eqn:F`, `prop:fourier`), the lower summation bound is
  written as $\lceil t_0 \cdot L \rceil$, which includes $t = t_0 \cdot L$ when $t_0 \cdot L \in
  \mathbb{Z}$ whereas the strict-tail event is $t_0 \cdot L < \sum_i w_i X_i \le U$. Using
  $\lfloor t_0 L \rfloor + 1$ matches $(t_0 L, U] \cap \mathbb{Z}$ for all real $t_0, L$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_29835

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

/-! ### Sub-Gaussian bounds for discrete Gaussians and weighted sums -/

section SubGaussianHelpers

private lemma censusNullMeasure_eq_pi {m : ℕ} (σ : Fin m → ℝ) :
    censusNullMeasure σ = Measure.pi fun i ↦ discreteGaussianMeasure 0 (σ i) := rfl

private lemma isProbabilityMeasure_censusNull {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) : IsProbabilityMeasure (censusNullMeasure σ) := by
  rw [censusNullMeasure_eq_pi]
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  infer_instance

/-- **Discrete Gaussian sub-Gaussian MGF bound (`prop:subgaussian`)**: for $\sigma \ge 0$ and
$t \in \mathbb{R}$, $\mathbb{E}[\exp(t X)] \le \exp(t^2 \sigma^2 / 2)$ under
$\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$. -/
theorem prop_subgaussian_mgf {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    mgf (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 σ) t ≤ Real.exp (t ^ 2 * σ ^ 2 / 2) := by
  rw [mul_comm (t ^ 2) (σ ^ 2)]
  exact (hasSubgaussianMGF_discreteGaussianMeasure hσ).mgf_le t

/-- **Discrete Gaussian tail bounds (`prop:subgaussian`)**: for $\sigma > 0$ and $t \ge 0$, both
$\mathbb{P}(X > t) \le \exp(-t^2 / (2\sigma^2))$ and
$\mathbb{P}(|X| > t) \le 2\exp(-t^2 / (2\sigma^2))$ hold under
$\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$. -/
theorem prop_subgaussian_tail {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    (discreteGaussianMeasure 0 σ).real {k : ℤ | t < (k : ℝ)} ≤
        Real.exp (-t ^ 2 / (2 * σ ^ 2)) ∧
      (discreteGaussianMeasure 0 σ).real {k : ℤ | t < |(k : ℝ)|} ≤
        2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
  ⟨discreteGaussianMeasure_real_gt_le hσ ht, discreteGaussianMeasure_real_abs_gt_le hσ ht⟩

/-- **Sub-Gaussian tail bound for weighted discrete Gaussian sums**: for $\sigma_i > 0$, weights
$c : \mathrm{Fin}\, m \to \mathbb{R}$, and $t \ge 0$,
$\mathbb{P}(|\sum_i c_i X_i| \ge t) \le 2\exp(-t^2 / (2 \sum_i c_i^2 \sigma_i^2))$. -/
theorem weightedDiscreteGaussianSum_abs_ge_le {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    (c : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (censusNullMeasure σ).real {x : Fin m → ℤ | t ≤ |∑ i : Fin m, c i * (x i : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i : Fin m, c i ^ 2 * σ i ^ 2)) := by
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  have hindep : iIndepFun (fun i (x : Fin m → ℤ) ↦ (x i : ℝ)) (censusNullMeasure σ) := by
    rw [censusNullMeasure_eq_pi]
    exact iIndepFun_pi (X := fun (_ : Fin m) (k : ℤ) ↦ (k : ℝ))
      (fun _ ↦ measurable_from_top.aemeasurable)
  have hsubG : ∀ i : Fin m, HasSubgaussianMGF (fun x : Fin m → ℤ ↦ (x i : ℝ))
      ⟨σ i ^ 2, sq_nonneg (σ i)⟩ (censusNullMeasure σ) := fun i ↦ by
    refine HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable ?_
    rw [censusNullMeasure_eq_pi,
      (measurePreserving_eval (fun j ↦ discreteGaussianMeasure 0 (σ j)) i).map_eq]
    exact hasSubgaussianMGF_discreteGaussianMeasure (hσ i).le
  exact hindep.measureReal_abs_sum_mul_ge_le_of_iIndepFun hsubG c ht

end SubGaussianHelpers

/-! ### Rational lattice scaling, Bézout identity, and full integer support -/

section LatticeScaling

private lemma bezout_finset {ι : Type*} (s : Finset ι) (w : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * (w i : ℤ) = ((s.gcd w : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c', hc'⟩ := ih; let g := s.gcd w
    refine ⟨fun i ↦ if i = a then Nat.gcdA (w a) g else Nat.gcdB (w a) g * c' i, ?_⟩
    simp only [Finset.sum_insert ha, ↓reduceIte, Finset.gcd_insert]
    rw [show ∑ i ∈ s, (if i = a then Nat.gcdA (w a) g else Nat.gcdB (w a) g * c' i) *
        (w i : ℤ) = Nat.gcdB (w a) g * ∑ i ∈ s, c' i * (w i : ℤ) from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [show i ≠ a from fun h ↦ ha (h ▸ hi), ↓reduceIte, mul_assoc], hc']
    change _ = (Nat.gcd (w a) g : ℤ); linarith [Nat.gcd_eq_gcd_ab (w a) g]

/-- **Multivariate Bézout identity**: if `w : Fin m → ℕ` has `Finset.univ.gcd w = 1`, there
exists an integer coefficient vector `c : Fin m → ℤ` satisfying `∑ i, c i * w i = 1`. -/
theorem bezout_of_gcd_eq_one {m : ℕ} {w : Fin m → ℕ} (hgcd : Finset.univ.gcd w = 1) :
    ∃ c : Fin m → ℤ, ∑ i, c i * (w i : ℤ) = 1 := by
  obtain ⟨c, hc⟩ := bezout_finset Finset.univ w; rw [hgcd, Nat.cast_one] at hc; exact ⟨c, hc⟩

private lemma rat_eq_natCast_of_pos {q : ℚ} {k : ℕ+} (hq : q = (k : ℚ)) : q.num.toNat = k.1 := by
  rw [hq.trans (Int.cast_natCast k.1).symm, Rat.num_intCast]; rfl

/-- **Unique rational lattice scaling**: for $m > 0$ and $a : \mathrm{Fin}\, m \to
\mathbb{Q}_{>0}$, there exists a unique $L \in \mathbb{Q}_{>0}$ such that $a_i L \in
\mathbb{N}_{>0}$ for all $i$ and $\gcd(a_1 L, \dots, a_m L) = 1$. -/
theorem existsUnique_latticeScale {m : ℕ} (hm : 0 < m) {a : Fin m → ℚ} (ha : ∀ i, 0 < a i) :
    ∃! L : ℚ, 0 < L ∧ (∀ i, ∃ k : ℕ+, a i * L = (k : ℚ)) ∧
      Finset.univ.gcd (fun i ↦ (a i * L).num.toNat) = 1 := by
  let D : ℕ := ∏ i : Fin m, (a i).den
  have ha_num (i : Fin m) : 0 < (a i).num := Rat.num_pos.mpr (ha i)
  let n : Fin m → ℕ := fun i ↦ (a i).num.natAbs * ∏ j ∈ Finset.univ.erase i, (a j).den
  have hn_pos (i : Fin m) : 0 < n i :=
    mul_pos (Int.natAbs_pos.mpr (ha_num i).ne') (Finset.prod_pos fun j _ ↦ (a j).pos)
  have hn_eq (i : Fin m) : a i * (D : ℚ) = (n i : ℚ) := by
    have hD := (Finset.mul_prod_erase Finset.univ (fun j ↦ (a j).den) (Finset.mem_univ i)).symm
    have hden : ((a i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a i).den_nz
    nth_rw 1 [← Rat.num_div_den (a i)]
    rw [show (D : ℚ) = ((a i).den : ℚ) * (∏ j ∈ Finset.univ.erase i, (a j).den : ℕ) from by
      dsimp [D]; rw [hD, Nat.cast_mul]]
    field_simp [hden]; dsimp only [n]
    rw [Nat.cast_mul, ← Rat.cast_intCast, ← Int.natAbs_of_nonneg (ha_num i).le]; rfl
  let g : ℕ := Finset.univ.gcd n; let i₀ : Fin m := ⟨0, hm⟩
  have hg_dvd (i : Fin m) : g ∣ n i := Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (hg_dvd i₀) (hn_pos i₀)
  let w : Fin m → ℕ := fun i ↦ n i / g
  have hw_eq (i : Fin m) : n i = g * w i := (Nat.mul_div_cancel' (hg_dvd i)).symm
  have hw_pos (i : Fin m) : 0 < w i := Nat.div_pos (Nat.le_of_dvd (hn_pos i) (hg_dvd i)) hg_pos
  let L₀ : ℚ := (D : ℚ) / (g : ℚ)
  have hL₀_pos : 0 < L₀ :=
    div_pos (Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ (a i).pos)) (Nat.cast_pos.mpr hg_pos)
  have hmul (i : Fin m) : a i * L₀ = ((⟨w i, hw_pos i⟩ : ℕ+) : ℚ) := by
    rw [show a i * L₀ = ((g * w i : ℕ) : ℚ) / (g : ℚ) from by
      dsimp [L₀]; rw [← mul_div_assoc, hn_eq i, hw_eq i]]
    push_cast; field_simp [Nat.cast_ne_zero.mpr hg_pos.ne']
  have hL₀_gcd : Finset.univ.gcd (fun i ↦ (a i * L₀).num.toNat) = 1 := by
    rw [show (fun i : Fin m ↦ (a i * L₀).num.toNat) = w from
      funext fun i ↦ rat_eq_natCast_of_pos (hmul i)]
    exact Finset.extract_gcd' n w ⟨i₀, Finset.mem_univ i₀, (hn_pos i₀).ne'⟩ fun i _ ↦ hw_eq i
  refine ⟨L₀, ⟨hL₀_pos, fun i ↦ ⟨⟨w i, hw_pos i⟩, hmul i⟩, hL₀_gcd⟩, ?_⟩
  rintro L ⟨hL_pos, hL_int, hL_gcd⟩; let r : ℚ := L / L₀
  have hr_eq : (r.num.natAbs : ℚ) / (r.den : ℚ) = L / L₀ := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr (div_pos hL_pos hL₀_pos)).le]
    exact Rat.num_div_den r
  have hcross : (r.num.natAbs : ℚ) * L₀ = (r.den : ℚ) * L := by
    rw [← div_mul_cancel₀ (r.num.natAbs : ℚ) (Nat.cast_ne_zero.mpr r.pos.ne'),
      mul_right_comm, hr_eq]; field_simp [hL₀_pos.ne']
  have hu_eq (i : Fin m) : r.num.natAbs * (a i * L₀).num.toNat = r.den * (a i * L).num.toNat := by
    obtain ⟨k₁, hk₁⟩ := hL_int i
    have hu₀ : ((a i * L₀).num.toNat : ℚ) = a i * L₀ := by
      rw [rat_eq_natCast_of_pos (hmul i)]; exact (hmul i).symm
    have hu₁ : ((a i * L).num.toNat : ℚ) = a i * L := by
      rw [rat_eq_natCast_of_pos hk₁]; exact hk₁.symm
    exact Nat.cast_injective (by
      push_cast; rw [hu₀, hu₁]; linear_combination a i * hcross
      : ((r.num.natAbs * (a i * L₀).num.toNat : ℕ) : ℚ) = _)
  have hq1 : r.den = 1 := Nat.dvd_one.mp (hL₀_gcd ▸ Finset.dvd_gcd fun i _ ↦
    r.reduced.symm.dvd_of_dvd_mul_left ⟨_, hu_eq i⟩)
  have hp1 : r.num.natAbs = 1 := Nat.dvd_one.mp (hL_gcd ▸ Finset.dvd_gcd fun i _ ↦
    r.reduced.dvd_of_dvd_mul_left ⟨_, (hu_eq i).symm⟩)
  exact (div_eq_one_iff_eq hL₀_pos.ne').mp (by rw [← hr_eq, hp1, hq1]; norm_num)

/-- **Full integer lattice support of the scaled weighted sum**: when $\sigma_i > 0$ for all $i$
and $\gcd(w_1, \dots, w_m) = 1$, every integer $t \in \mathbb{Z}$ is attained with strictly
positive probability by $\sum_{i=1}^m w_i X_i$ under `censusNullMeasure σ`. -/
theorem support_weightedDiscreteGaussianSum_eq_univ {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) {w : Fin m → ℕ} (hgcd : Finset.univ.gcd w = 1) (t : ℤ) :
    0 < (censusNullMeasure σ).real {x | ∑ i, (w i : ℤ) * x i = t} := by
  have := isProbabilityMeasure_censusNull hσ
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  obtain ⟨c, hc⟩ := bezout_of_gcd_eq_one hgcd
  let x₀ : Fin m → ℤ := fun i ↦ t * c i
  have hx₀_pos : 0 < (censusNullMeasure σ).real {x₀} := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [censusNullMeasure_eq_pi, Measure.pi_singleton]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (discreteGaussianMeasure_singleton_pos 0 (hσ i) (x₀ i)).ne'
  refine hx₀_pos.trans_le (measureReal_mono fun x hx ↦ ?_)
  rw [Set.mem_singleton_iff] at hx; subst hx
  rw [Set.mem_ofPred_eq, show ∑ i, (w i : ℤ) * x₀ i = t * ∑ i, c i * (w i : ℤ) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [x₀]; ring, hc, mul_one]

end LatticeScaling

/-! ### Practical truncation threshold `U` (`prop:choice_U`) -/

section PracticalTruncation

/-- Real truncation threshold
$L \sqrt{-2 (\sum_{i=1}^m a_i^2 \sigma_i^2) \log(\Delta / 8)}$ from (`eqn:choice_U`). -/
def truncationThresholdReal {m : ℕ} (a σ : Fin m → ℝ) (L Δ : ℝ) : ℝ :=
  L * Real.sqrt (-2 * (∑ i, a i ^ 2 * σ i ^ 2) * Real.log (Δ / 8))

/-- Definitional formula for `truncationThresholdReal`. -/
lemma truncationThresholdReal_def {m : ℕ} (a σ : Fin m → ℝ) (L Δ : ℝ) :
    truncationThresholdReal a σ L Δ =
      L * Real.sqrt (-2 * (∑ i, a i ^ 2 * σ i ^ 2) * Real.log (Δ / 8)) := rfl

/-- Nonnegativity of `truncationThresholdReal` when `0 ≤ L`. -/
theorem truncationThresholdReal_nonneg {m : ℕ} (a σ : Fin m → ℝ) {L Δ : ℝ} (hL : 0 ≤ L) :
    0 ≤ truncationThresholdReal a σ L Δ := by
  rw [truncationThresholdReal_def]; exact mul_nonneg hL (Real.sqrt_nonneg _)

/-- Practical integer truncation level `U` (`prop:choice_U`): the smallest positive integer
strictly greater than `truncationThresholdReal a σ L Δ`. -/
def practicalU {m : ℕ} (a σ : Fin m → ℝ) (L Δ : ℝ) : ℕ :=
  Int.toNat ⌊truncationThresholdReal a σ L Δ⌋ + 1

/-- Definitional formula for `practicalU`. -/
lemma practicalU_def {m : ℕ} (a σ : Fin m → ℝ) (L Δ : ℝ) :
    practicalU a σ L Δ = Int.toNat ⌊truncationThresholdReal a σ L Δ⌋ + 1 := rfl

/-- `practicalU` is always strictly positive. -/
theorem practicalU_pos {m : ℕ} (a σ : Fin m → ℝ) (L Δ : ℝ) : 0 < practicalU a σ L Δ := by
  rw [practicalU_def]; exact Nat.succ_pos _

/-- For `0 ≤ L`, `truncationThresholdReal a σ L Δ < practicalU a σ L Δ`. -/
theorem truncationThresholdReal_lt_practicalU {m : ℕ} (a σ : Fin m → ℝ) {L Δ : ℝ}
    (hL : 0 ≤ L) : truncationThresholdReal a σ L Δ < (practicalU a σ L Δ : ℝ) := by
  have hcast : ((Int.toNat ⌊truncationThresholdReal a σ L Δ⌋ : ℕ) : ℝ) =
      (⌊truncationThresholdReal a σ L Δ⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg
      (Int.floor_nonneg.mpr (truncationThresholdReal_nonneg a σ hL))
  rw [practicalU_def, Nat.cast_add, Nat.cast_one, hcast]
  exact Int.lt_floor_add_one (truncationThresholdReal a σ L Δ)

/-- `practicalU` is the least natural number strictly exceeding `truncationThresholdReal`
whenever `0 ≤ L`. -/
theorem practicalU_le_of_lt {m : ℕ} (a σ : Fin m → ℝ) {L Δ : ℝ} (hL : 0 ≤ L) {U : ℕ}
    (hU : truncationThresholdReal a σ L Δ < (U : ℝ)) : practicalU a σ L Δ ≤ U := by
  rw [practicalU_def]
  exact Nat.add_one_le_iff.mpr ((Int.toNat_lt (Int.floor_nonneg.mpr
    (truncationThresholdReal_nonneg a σ hL))).mpr (Int.floor_lt.mpr (by exact_mod_cast hU)))

/-- **Practical choice of truncation `U` (`prop:choice_U`, `eqn:choice_U`)**: for positive
scales $\sigma_i > 0$, $L > 0$, tolerance $0 < \Delta < 8$, integer weights $w_i = a_i L$, and
$U \ge L \sqrt{-2 (\sum_{i=1}^m a_i^2 \sigma_i^2) \log(\Delta/8)}$, truncating at $U$ incurs
error at most $\Delta / 4$. -/
theorem prop_choice_U {m : ℕ} {a σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) {t₀ L Δ : ℝ}
    (hL : 0 < L) (hΔ0 : 0 < Δ) (hΔ8 : Δ < 8) {w : Fin m → ℕ}
    (hw : ∀ i, a i * L = (w i : ℝ)) {U : ℕ}
    (hU : truncationThresholdReal a σ L Δ ≤ (U : ℝ)) :
    |(censusNullMeasure σ).real {x | t₀ < ∑ i, a i * (x i : ℝ)} -
      (censusNullMeasure σ).real
        {x | t₀ * L < ((∑ i, (w i : ℤ) * x i : ℤ) : ℝ) ∧
          ∑ i, (w i : ℤ) * x i ≤ (U : ℤ)}| ≤ Δ / 4 := by
  have := isProbabilityMeasure_censusNull hσ
  let S : (Fin m → ℤ) → ℤ := fun x ↦ ∑ i, (w i : ℤ) * x i
  have hS_real (x : Fin m → ℤ) : (S x : ℝ) = ∑ i, (w i : ℝ) * (x i : ℝ) := by
    simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  let A : Set (Fin m → ℤ) := {x | t₀ < ∑ i, a i * (x i : ℝ)}
  let B : Set (Fin m → ℤ) := {x | t₀ * L < (S x : ℝ) ∧ S x ≤ (U : ℤ)}
  have hA_eq : A = {x | t₀ * L < (S x : ℝ)} := by
    ext x; simp only [A, Set.mem_ofPred_eq]
    rw [← mul_lt_mul_iff_left₀ hL, Finset.sum_mul, hS_real, show
      ∑ i, a i * (x i : ℝ) * L = ∑ i, (w i : ℝ) * (x i : ℝ) from
        Finset.sum_congr rfl fun i _ ↦ by rw [← hw i]; ring]
  have hB_sub : B ⊆ A := by rw [hA_eq]; exact fun _ hx ↦ hx.1
  change |(censusNullMeasure σ).real A - (censusNullMeasure σ).real B| ≤ Δ / 4
  rw [← measureReal_sdiff hB_sub .of_discrete,
    abs_of_nonneg (measureReal_nonneg (μ := censusNullMeasure σ))]
  let V : ℝ := ∑ i, a i ^ 2 * σ i ^ 2
  rcases (Finset.sum_nonneg fun i _ ↦ by positivity : 0 ≤ V).eq_or_lt with hV0 | hV_pos
  · have ha0 (i : Fin m) : a i = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp
        hV0.symm i (Finset.mem_univ i))).resolve_right (sq_pos_of_ne_zero (hσ i).ne').ne')
    have hAB : A = B := subset_antisymm (by
      rw [hA_eq]; intro x hx; refine ⟨hx, ?_⟩
      have hS0 : S x = 0 := Finset.sum_eq_zero fun i _ ↦ by
        simp [Nat.cast_eq_zero.mp (by rw [← hw i, ha0 i, zero_mul] : (w i : ℝ) = 0)]
      rw [hS0]; exact U.cast_nonneg') hB_sub
    rw [hAB, Set.sdiff_self, measureReal_empty]; linarith
  · have hsub_tail : A \ B ⊆ {x : Fin m → ℤ | (U : ℝ) ≤ |∑ i, (w i : ℝ) * (x i : ℝ)|} := by
      intro x hx
      have hxA : t₀ * L < (S x : ℝ) := by simpa only [hA_eq, Set.mem_ofPred_eq] using hx.1
      have hxU : (U : ℤ) < S x := by by_contra hle; exact hx.2 ⟨hxA, not_lt.mp hle⟩
      rw [Set.mem_ofPred_eq, ← hS_real x]
      exact (Int.cast_lt.mpr hxU : (U : ℝ) < (S x : ℝ)).le.trans (le_abs_self _)
    have hden_eq : ∑ i, (w i : ℝ) ^ 2 * σ i ^ 2 = L ^ 2 * V := by
      simp only [V, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hw i]; ring
    have hlog_neg : Real.log (Δ / 8) < 0 := Real.log_neg (by positivity) (by linarith)
    have hrad : 0 ≤ -2 * V * Real.log (Δ / 8) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hlog_neg.le
    have hexp_le : -(U : ℝ) ^ 2 / (2 * (L ^ 2 * V)) ≤ Real.log (Δ / 8) := by
      rw [truncationThresholdReal_def] at hU
      have hmul := mul_self_le_mul_self (mul_nonneg hL.le (Real.sqrt_nonneg _)) hU
      have hsqrt : (L * Real.sqrt (-2 * V * Real.log (Δ / 8))) *
          (L * Real.sqrt (-2 * V * Real.log (Δ / 8))) = L ^ 2 * (-2 * V * Real.log (Δ / 8)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hrad, ← sq]
      rw [div_le_iff₀ (by positivity : 0 < 2 * (L ^ 2 * V))]; linarith [hmul, hsqrt, sq (U : ℝ)]
    calc (censusNullMeasure σ).real (A \ B)
        ≤ 2 * Real.exp (-(U : ℝ) ^ 2 / (2 * ∑ i, (w i : ℝ) ^ 2 * σ i ^ 2)) :=
          (measureReal_mono hsub_tail).trans
            (weightedDiscreteGaussianSum_abs_ge_le hσ (fun i ↦ (w i : ℝ)) (Nat.cast_nonneg U))
      _ ≤ 2 * Real.exp (Real.log (Δ / 8)) := by
          rw [hden_eq]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ = Δ / 4 := by rw [Real.exp_log (by positivity)]; ring

end PracticalTruncation

/-! ### Repaired discrete Fourier inversion (`prop:fourier`, `eqn:F`) -/

section FourierInversion

/-- Complex analytic cosine-weighted Fourier integrand (`eqn:F`) with the repaired lower
summation limit $\lfloor t_0 L \rfloor + 1$:
$$F(z) = \frac{1}{2\pi} \left(\sum_{t = \lfloor t_0 L \rfloor + 1}^{U} \cos(z t)\right)
  \prod_{i=1}^m \varphi_{\mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2)}(w_i z).$$ -/
def F_complex {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) (z : ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Complex.cos (z * (t : ℂ))) *
    ∏ i : Fin m, discreteGaussianCharFun (σ i) ((w i : ℂ) * z)

/-- Definitional formula for `F_complex`. -/
lemma F_complex_def {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) :
    F_complex w σ t₀ L U = fun z : ℂ ↦
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Complex.cos (z * (t : ℂ))) *
        ∏ i : Fin m, discreteGaussianCharFun (σ i) ((w i : ℂ) * z) := rfl

/-- Pointwise evaluation formula for `F_complex`. -/
@[simp]
lemma F_complex_apply {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) (z : ℂ) :
    F_complex w σ t₀ L U z =
      (Real.pi : ℂ)⁻¹ * 2⁻¹ *
        (∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Complex.cos (z * (t : ℂ))) *
        ∏ i : Fin m, discreteGaussianCharFun (σ i) ((w i : ℂ) * z) := by
  rw [F_complex_def]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_inv_rev]

/-- Real-valued restriction of `F_complex` along the real axis:
`F_real w σ t₀ L U ζ = (F_complex w σ t₀ L U (ζ : ℂ)).re`. -/
def F_real {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) (ζ : ℝ) : ℝ :=
  (F_complex w σ t₀ L U (ζ : ℂ)).re

/-- Definitional formula for `F_real`. -/
lemma F_real_def {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) :
    F_real w σ t₀ L U = fun ζ : ℝ ↦ (F_complex w σ t₀ L U (ζ : ℂ)).re := rfl

/-- Pointwise evaluation formula for `F_real`. -/
lemma F_real_apply {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) (ζ : ℝ) :
    F_real w σ t₀ L U ζ = (F_complex w σ t₀ L U (ζ : ℂ)).re := rfl

/-- Closed-form real expression for `F_real` along the real axis:
$$F(\zeta) = \frac{1}{2\pi} \left(\sum_{t = \lfloor t_0 L \rfloor + 1}^{U} \cos(\zeta t)\right)
  \prod_{i=1}^m \mathrm{Re}\,\varphi_{\mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2)}(w_i \zeta).$$ -/
theorem F_real_eq {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) (ζ : ℝ) :
    F_real w σ t₀ L U ζ = (1 / (2 * Real.pi)) *
      (∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζ * (t : ℝ))) *
      ∏ i : Fin m, (discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ))).re := by
  rw [F_real_apply, F_complex_def]; dsimp only
  have hcos : ∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Complex.cos ((ζ : ℂ) * (t : ℂ)) =
      ((∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζ * (t : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show (ζ : ℂ) * (t : ℂ) = ((ζ * (t : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cos]
  have hprod : ∏ i : Fin m, discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ)) =
      ((∏ i : Fin m, (discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ))).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have him : (discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ))).im = 0 := by
      rw [show (w i : ℂ) * (ζ : ℂ) = (((w i : ℝ) * ζ : ℝ) : ℂ) by push_cast; rfl]
      exact discreteGaussianCharFun_im_eq_zero (σ i) ((w i : ℝ) * ζ)
    exact (Complex.re_add_im _).symm.trans (by simp [him])
  rw [hcos, hprod, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Complex $2\pi$-periodicity of `F_complex`. -/
theorem periodic_F_complex {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) :
    Function.Periodic (F_complex w σ t₀ L U) (2 * Real.pi : ℂ) := by
  intro z; simp only [F_complex_apply]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [add_mul, mul_comm (2 * (Real.pi : ℂ)) (t : ℂ)]
    exact Complex.cos_add_int_mul_two_pi (z * (t : ℂ)) t
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_add, mul_comm (w i : ℂ) (2 * (Real.pi : ℂ)), mul_comm (2 * (Real.pi : ℂ)) (w i : ℂ)]
    exact (discreteGaussianCharFun_periodic (σ i)).nat_mul (w i) ((w i : ℂ) * z)

/-- Real $2\pi$-periodicity of `F_real`. -/
theorem periodic_F_real {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) :
    Function.Periodic (F_real w σ t₀ L U) (2 * Real.pi) := fun ζ ↦ by
  simp only [F_real_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [periodic_F_complex w σ t₀ L U (ζ : ℂ)]

/-- Entire complex differentiability of `F_complex` when $\sigma_i > 0$ for all $i$. -/
theorem differentiable_F_complex {m : ℕ} (w : Fin m → ℕ) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    (t₀ L : ℝ) (U : ℕ) : Differentiable ℂ (F_complex w σ t₀ L U) := by
  rw [F_complex_def]
  have hsum : Differentiable ℂ
      (fun z : ℂ ↦ ∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Complex.cos (z * (t : ℂ))) :=
    Differentiable.fun_sum fun t _ ↦
      Complex.differentiable_cos.comp (differentiable_id.mul_const _)
  have hprod : Differentiable ℂ
      (fun z : ℂ ↦ ∏ i : Fin m, discreteGaussianCharFun (σ i) ((w i : ℂ) * z)) := by
    clear hsum; induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, differentiable_const]
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((differentiable_discreteGaussianCharFun (hσ i)).comp
        ((differentiable_const _).mul differentiable_id)).mul ih
  exact ((differentiable_const _).mul hsum).mul hprod

private lemma prod_discreteGaussianCharFun_eq_tsum {m : ℕ} (w : Fin m → ℕ)
    {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) (ζ : ℝ) :
    ∏ i : Fin m, discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ)) =
      ∑' x : Fin m → ℤ, ((censusNullMeasure σ).real {x} : ℂ) *
        Complex.exp (Complex.I * (ζ : ℂ) * ((∑ i, (w i : ℤ) * x i : ℤ) : ℂ)) := by
  have := isProbabilityMeasure_censusNull hσ
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  let g : Fin m → ℤ → ℂ := fun i k ↦ Complex.exp (Complex.I * (ζ : ℂ) * (w i : ℂ) * (k : ℂ))
  have hfactor (i : Fin m) : ∫ k : ℤ, g i k ∂(discreteGaussianMeasure 0 (σ i)) =
      discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ)) := by
    rw [integral_countable (Integrable.of_bound
        (measurable_from_top : Measurable (g i)).aestronglyMeasurable 1 (.of_forall fun k ↦ by
          dsimp only [g]; rw [show Complex.I * (ζ : ℂ) * (w i : ℂ) * (k : ℂ) =
            ((ζ * (w i : ℝ) * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])),
      show (w i : ℂ) * (ζ : ℂ) = (((w i : ℝ) * ζ : ℝ) : ℂ) by push_cast; rfl,
      discreteGaussianCharFun_real_eq_charFun (hσ i),
      ← (hasSum_charFun_map_intCast_discreteGaussianMeasure 0 (hσ i) ((w i : ℝ) * ζ)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [discreteGaussianMeasure_real_singleton 0 (hσ i) k, Complex.real_smul]
    congr 2; simp only [g]; congr 1; push_cast; ring
  have hprod_exp (x : Fin m → ℤ) : ∏ i : Fin m, g i (x i) =
      Complex.exp (Complex.I * (ζ : ℂ) * ((∑ i, (w i : ℤ) * x i : ℤ) : ℂ)) := by
    simp only [g, ← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_prod : Integrable (fun x : Fin m → ℤ ↦ ∏ i : Fin m, g i (x i))
      (censusNullMeasure σ) :=
    Integrable.of_bound (Finset.measurable_prod _ fun i _ ↦
      (measurable_from_top (f := g i)).comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [hprod_exp x, show Complex.I * (ζ : ℂ) * ((∑ i, (w i : ℤ) * x i : ℤ) : ℂ) =
          ((ζ * ((∑ i, (w i : ℤ) * x i : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  rw [← (Finset.prod_congr rfl fun i _ ↦ hfactor i),
    ← MeasureTheory.integral_fintype_prod_eq_prod g, ← censusNullMeasure_eq_pi,
    integral_countable hint_prod]
  exact tsum_congr fun x ↦ by rw [Complex.real_smul, hprod_exp x]

private lemma integral_cos_int_mul (n : ℤ) :
    ∫ ζ in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * ζ) = if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with hn
  · simp only [hn, Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]; ring
  · have hderiv : ∀ ζ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * ζ)) ζ :=
      fun ζ _ ↦ (((hasDerivAt_id' ζ).const_mul (n : ℝ)).sin.div_const (n : ℝ)).congr_deriv
        (by field_simp [Int.cast_ne_zero.mpr hn])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      mul_neg, Real.sin_neg, show Real.sin ((n : ℝ) * Real.pi) = 0 from by
        simpa only [mul_comm] using Real.sin_int_mul_pi n]; ring

private lemma integral_cos_mul_cos (t k : ℤ) :
    (1 / (2 * Real.pi)) *
        ∫ ζ in (-Real.pi)..Real.pi, Real.cos (ζ * (t : ℝ)) * Real.cos (ζ * (k : ℝ)) =
      (if k = t then (1 / 2 : ℝ) else 0) + (if -k = t then (1 / 2 : ℝ) else 0) := by
  have hid (ζ : ℝ) : Real.cos (ζ * (t : ℝ)) * Real.cos (ζ * (k : ℝ)) =
      (1 / 2 : ℝ) * Real.cos (((t - k : ℤ) : ℝ) * ζ) +
        (1 / 2 : ℝ) * Real.cos (((t + k : ℤ) : ℝ) * ζ) := by
    have h2 := Real.two_mul_cos_mul_cos (ζ * (t : ℝ)) (ζ * (k : ℝ))
    rw [show ζ * (t : ℝ) - ζ * (k : ℝ) = ((t - k : ℤ) : ℝ) * ζ by push_cast; ring,
      show ζ * (t : ℝ) + ζ * (k : ℝ) = ((t + k : ℤ) : ℝ) * ζ by push_cast; ring] at h2; linarith
  simp_rw [hid]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_mul (t - k), integral_cos_int_mul (t + k),
    if_congr (by omega : t - k = 0 ↔ k = t) rfl rfl,
    if_congr (by omega : t + k = 0 ↔ -k = t) rfl rfl]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; split_ifs <;> field_simp [hpi] <;> ring

private lemma censusNullMeasure_real_neg {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    (x : Fin m → ℤ) : (censusNullMeasure σ).real {-x} = (censusNullMeasure σ).real {x} := by
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  rw [censusNullMeasure_eq_pi, measureReal_def, measureReal_def, Measure.pi_singleton,
    Measure.pi_singleton, ENNReal.toReal_prod, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (discreteGaussianMeasure 0 (σ i)).real {-x i} =
    (discreteGaussianMeasure 0 (σ i)).real {x i}
  rw [discreteGaussianMeasure_real_singleton 0 (hσ i),
    discreteGaussianMeasure_real_singleton 0 (hσ i),
    discreteGaussianWeightReal_def, discreteGaussianWeightReal_def]
  simp only [Int.cast_neg, sub_zero, neg_sq]

/-- **Repaired discrete Fourier inversion (`prop:fourier`, `eqn:F`)**: for integer weights
$w : \mathrm{Fin}\, m \to \mathbb{N}$, positive widths $\sigma_i > 0$, real $t_0, L$, and $U \in
\mathbb{N}$,
$$\mathbb{P}_{X_i \sim \mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2)}
  \left(t_0 L < \sum_{i=1}^m w_i X_i \le U\right) = \int_{-\pi}^{\pi} F_{\mathrm{real}}(\zeta)
  \,\mathrm{d}\zeta.$$ -/
theorem prop_fourier {m : ℕ} (w : Fin m → ℕ) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    (t₀ L : ℝ) (U : ℕ) :
    (censusNullMeasure σ).real
        {x | t₀ * L < ((∑ i, (w i : ℤ) * x i : ℤ) : ℝ) ∧ ∑ i, (w i : ℤ) * x i ≤ (U : ℤ)} =
      ∫ ζ in (-Real.pi)..Real.pi, F_real w σ t₀ L U ζ := by
  have := isProbabilityMeasure_censusNull hσ
  let S : (Fin m → ℤ) → ℤ := fun x ↦ ∑ i, (w i : ℤ) * x i
  let I : Finset ℤ := Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ)
  let P : (Fin m → ℤ) → ℝ := fun x ↦ (censusNullMeasure σ).real {x}
  have hP_nonneg (x : Fin m → ℤ) : 0 ≤ P x := measureReal_nonneg
  have hS_neg (x : Fin m → ℤ) : S (-x) = -S x := by
    simp only [S, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hsumm_prob : Summable P := (ENNReal.summable_toReal (by
    have h1 : (∑' x : Fin m → ℤ, (censusNullMeasure σ) {x}) = (censusNullMeasure σ) Set.univ := by
      conv_rhs => rw [← Measure.sum_smul_dirac (censusNullMeasure σ)]
      rw [Measure.sum_apply _ MeasurableSet.univ]; exact tsum_congr fun x ↦ by simp
    exact h1 ▸ measure_univ (μ := censusNullMeasure σ) ▸ ENNReal.one_ne_top)).congr fun x ↦
      (measureReal_def _ _).symm
  let C : ℝ := (1 / (2 * Real.pi)) * (I.card : ℝ)
  let term : (Fin m → ℤ) → C(ℝ, ℝ) := fun x ↦
    ⟨fun ζ ↦ P x * ((1 / (2 * Real.pi)) * (∑ t ∈ I, Real.cos (ζ * (t : ℝ))) *
      Real.cos (ζ * (S x : ℝ))), by fun_prop⟩
  have hterm_norm (x : Fin m → ℤ) :
      ‖(term x).restrict (⟨uIcc (-Real.pi) Real.pi, isCompact_uIcc⟩ : Compacts ℝ)‖ ≤
        P x * C := by
    rw [ContinuousMap.norm_le _ (mul_nonneg (hP_nonneg x) (by positivity))]
    intro ζ; simp only [term, ContinuousMap.restrict_apply, ContinuousMap.coe_mk,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nonneg x),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
    refine mul_le_mul_of_nonneg_left ?_ (hP_nonneg x)
    have hsum_le : |∑ t ∈ I, Real.cos ((ζ : ℝ) * (t : ℝ))| ≤ (I.card : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun t _ ↦ Real.abs_cos_le_one _).trans (by simp))
    calc (1 / (2 * Real.pi)) * |∑ t ∈ I, Real.cos ((ζ : ℝ) * (t : ℝ))| *
          |Real.cos ((ζ : ℝ) * (S x : ℝ))|
        ≤ (1 / (2 * Real.pi)) * (I.card : ℝ) * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = C := mul_one C
  have hF_tsum (ζ : ℝ) : F_real w σ t₀ L U ζ = ∑' x : Fin m → ℤ, term x ζ := by
    rw [F_real_apply, F_complex_def]; dsimp only; rw [prod_discreteGaussianCharFun_eq_tsum w hσ ζ]
    let Aζ : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∑ t ∈ I, Complex.cos ((ζ : ℂ) * (t : ℂ)))
    have hAζ : Aζ = (((1 / (2 * Real.pi)) * ∑ t ∈ I, Real.cos (ζ * (t : ℝ)) : ℝ) : ℂ) := by
      simp only [Aζ, Complex.ofReal_mul, Complex.ofReal_sum]; congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [show (ζ : ℂ) * (t : ℂ) = ((ζ * (t : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cos]
    have hI (x : Fin m → ℤ) : Complex.I * (ζ : ℂ) * (S x : ℂ) =
        ((ζ * (S x : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hsum_c : Summable fun x : Fin m → ℤ ↦
        Aζ * ((P x : ℂ) * Complex.exp (Complex.I * (ζ : ℂ) * (S x : ℂ))) :=
      (hsumm_prob.mul_left ‖Aζ‖).of_norm_bounded fun x ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_nonneg x), hI x,
          Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
    change (Aζ * ∑' x : Fin m → ℤ,
      (P x : ℂ) * Complex.exp (Complex.I * (ζ : ℂ) * (S x : ℂ))).re = _
    rw [← tsum_mul_left, Complex.re_tsum hsum_c]; refine tsum_congr fun x ↦ ?_
    rw [hI x, show Aζ * ((P x : ℂ) * Complex.exp (((ζ * (S x : ℝ) : ℝ) : ℂ) * Complex.I)) =
        ((P x * ((1 / (2 * Real.pi)) * ∑ t ∈ I, Real.cos (ζ * (t : ℝ))) : ℝ) : ℂ) *
          Complex.exp (((ζ * (S x : ℝ) : ℝ) : ℂ) * Complex.I) from by rw [hAζ]; push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp only [term, ContinuousMap.coe_mk]; ring
  have hswap : ∫ ζ in (-Real.pi)..Real.pi, F_real w σ t₀ L U ζ =
      ∑' x : Fin m → ℤ, ∫ ζ in (-Real.pi)..Real.pi, term x ζ := by
    simp_rw [hF_tsum]
    exact (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
      ((hsumm_prob.mul_right C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm)).symm
  have hterm_int (x : Fin m → ℤ) : ∫ ζ in (-Real.pi)..Real.pi, term x ζ =
      P x * ((if S x ∈ I then (1 / 2 : ℝ) else 0) + (if S (-x) ∈ I then (1 / 2 : ℝ) else 0)) := by
    have hfun : (fun ζ : ℝ ↦ term x ζ) = fun ζ ↦ P x *
        ∑ t ∈ I, (1 / (2 * Real.pi)) * (Real.cos (ζ * (t : ℝ)) * Real.cos (ζ * (S x : ℝ))) := by
      ext ζ; simp only [term, ContinuousMap.coe_mk, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun t _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos _ (S x)]
    rw [Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq, hS_neg x]
  have hsumm_half (g : (Fin m → ℤ) → Prop) [DecidablePred g] :
      Summable fun x : Fin m → ℤ ↦ P x * (if g x then (1 / 2 : ℝ) else 0) :=
    (hsumm_prob.mul_right (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ by
      split_ifs <;> nlinarith [hP_nonneg x]
  have hsymm_tsum : (∑' x : Fin m → ℤ, P x * (if S (-x) ∈ I then (1 / 2 : ℝ) else 0)) =
      ∑' x : Fin m → ℤ, P x * (if S x ∈ I then (1 / 2 : ℝ) else 0) := by
    rw [← (Equiv.neg (Fin m → ℤ)).tsum_eq]
    exact tsum_congr fun x ↦ by
      simp only [Equiv.neg_apply, neg_neg, P, censusNullMeasure_real_neg hσ]
  have hE_eq : {x : Fin m → ℤ | t₀ * L < (S x : ℝ) ∧ S x ≤ (U : ℤ)} = {x | S x ∈ I} := by
    ext x; simp only [I, Set.mem_ofPred_eq, Finset.mem_Icc, ← Int.lt_iff_add_one_le, Int.floor_lt]
  have hcalc := integral_countable (Integrable.indicator (integrable_const (1 : ℝ))
    (MeasurableSet.of_discrete (s := {x | S x ∈ I})) : Integrable _ (censusNullMeasure σ))
  rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
    mul_one] at hcalc
  calc (censusNullMeasure σ).real
        {x | t₀ * L < ((∑ i, (w i : ℤ) * x i : ℤ) : ℝ) ∧ ∑ i, (w i : ℤ) * x i ≤ (U : ℤ)}
      = ∑' x : Fin m → ℤ, P x * (if S x ∈ I then (1 : ℝ) else 0) := by
        rw [show {x | t₀ * L < ((∑ i, (w i : ℤ) * x i : ℤ) : ℝ) ∧
          ∑ i, (w i : ℤ) * x i ≤ (U : ℤ)} = {x | S x ∈ I} from hE_eq, hcalc]
        exact tsum_congr fun x ↦ by by_cases hx : S x ∈ I <;> simp [P, hx]
    _ = (∑' x : Fin m → ℤ, P x * (if S x ∈ I then (1 / 2 : ℝ) else 0)) +
        (∑' x : Fin m → ℤ, P x * (if S (-x) ∈ I then (1 / 2 : ℝ) else 0)) := by
        rw [hsymm_tsum, ← (hsumm_half _).tsum_add (hsumm_half _)]
        exact tsum_congr fun x ↦ by split_ifs <;> ring
    _ = ∑' x : Fin m → ℤ, ∫ ζ in (-Real.pi)..Real.pi, term x ζ := by
        rw [← (hsumm_half _).tsum_add (hsumm_half _)]
        exact tsum_congr fun x ↦ by rw [hterm_int x, mul_add]
    _ = ∫ ζ in (-Real.pi)..Real.pi, F_real w σ t₀ L U ζ := hswap.symm

end FourierInversion

end Papers.arxiv_2606_29835

end
