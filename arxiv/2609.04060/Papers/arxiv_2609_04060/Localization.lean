module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hainzl, Riccardo Panza, "A simple
   derivation of the zero-temperature BCS functional from the reduced BCS Hamiltonian",
   arXiv:2609.04060 (v1), https://arxiv.org/abs/2609.04060. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04060.Defs
public import Papers.arxiv_2609_04060.FockAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Variable Spectral Localization and IMS Estimate

Formalization of the smooth compactly supported partition of unity, spectral localization
operators $A_{jk} = \chi((X - j\ell)/\ell)\,\chi((Y - k\ell)/\ell)$, IMS double-commutator
estimate, and collective pair-field localization bound of Lemma 4.3 (`lem:abstract-localization`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_04060.bcsBumpChi`: smooth, even, compactly supported partition-of-unity
  bump function satisfying $\sum_{j \in \mathbb{Z}} \chi(t - j)^2 = 1$.
* `Papers.arxiv_2609_04060.locConstChi`, `Papers.arxiv_2609_04060.locConstChi_pos`: positive
  universal localization constant $C_\chi > 0$.
* `Papers.arxiv_2609_04060.locSupportBound`, `Papers.arxiv_2609_04060.locOpX`,
  `Papers.arxiv_2609_04060.locOpY`, `Papers.arxiv_2609_04060.locOpXY`: finite spectral cutoff
  and continuous-functional-calculus localization operators $\chi_j$, $\theta_k$, and $A_{jk}$.
* `Papers.arxiv_2609_04060.sum_norm_locOpXY_sq`: partition-of-unity norm identity
  $\sum_{j,k} \|A_{jk}\psi\|^2 = \|\psi\|^2$.
* `Papers.arxiv_2609_04060.ims_localization_bound`: two-variable IMS localization bound on
  $\langle\psi, H\psi\rangle - \sum_{j,k} \langle A_{jk}\psi, H A_{jk}\psi\rangle$.
* `Papers.arxiv_2609_04060.pairField_localization_bound`: pair-field localization estimate
  $\sum_{j,k} \|(X + iY - (j + ik)\ell) A_{jk}\psi\|^2 \le
  C_\chi(\ell^2 + \|[X,Y]\|^2/\ell^2)\|\psi\|^2$.

## Source correspondence

Corresponds to `BCS_HP.tex` (`arXiv:2609.04060v1`), Section 4
(`eq:partition-chi`, `eq:chi-theta`, `eq:partition-A`, Lemma 4.3 `lem:abstract-localization`,
`eq:IMS-general`, `eq:Eloc-bound-general`, `eq:Zlocal-general`).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal ContDiff SchwartzMap FourierTransform

namespace Papers.arxiv_2609_04060

/-! ### Smooth Even Partition of Unity -/

private def rawBump : ContDiffBump (0 : ℝ) where
  rIn := 3 / 4
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma rawBump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : rawBump t = 0 :=
  rawBump.zero_of_le_dist (by simpa [rawBump, Real.dist_eq] using ht)

private lemma rawBump_eq_one_of_le {t : ℝ} (ht : |t| ≤ 3 / 4) : rawBump t = 1 :=
  rawBump.one_of_mem_closedBall (by simpa [rawBump, Metric.mem_closedBall, Real.dist_eq] using ht)

private def rawBumpSqSum (t : ℝ) : ℝ :=
  ∑' j : ℤ, (rawBump (t - (j : ℝ))) ^ 2

private lemma rawBump_shift_eq_zero {t : ℝ} {N : ℤ} (hN : |t| + 1 ≤ (N : ℝ))
    {j : ℤ} (hj : j ∉ Finset.Icc (-N) N) : rawBump (t - (j : ℝ)) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  refine rawBump_eq_zero_of_one_le ?_
  rcases hj with hj | hj
  · have : (j : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hj
    linarith [neg_abs_le t, le_abs_self (t - (j : ℝ))]
  · have : (N : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hj
    linarith [le_abs_self t, neg_le_abs (t - (j : ℝ))]

private lemma rawBumpSqSum_eq_sum {t : ℝ} {N : ℤ} (hN : |t| + 1 ≤ (N : ℝ)) :
    rawBumpSqSum t = ∑ j ∈ Finset.Icc (-N) N, (rawBump (t - (j : ℝ))) ^ 2 :=
  tsum_eq_sum fun j hj ↦ by rw [rawBump_shift_eq_zero hN hj, sq, mul_zero]

private lemma one_le_rawBumpSqSum (t : ℝ) : 1 ≤ rawBumpSqSum t := by
  set j0 : ℤ := ⌊t⌋
  have hj0_le : (j0 : ℝ) ≤ t := Int.floor_le t
  have hlt_j0 : t < (j0 : ℝ) + 1 := Int.lt_floor_add_one t
  have hN : |t| + 1 ≤ ((|j0| + 3 : ℤ) : ℝ) := by
    have habs : |t| ≤ |(j0 : ℝ)| + 1 := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le (j0 : ℝ), le_abs_self (j0 : ℝ)]
    have hcast : |(j0 : ℝ)| = ((|j0| : ℤ) : ℝ) := by simp
    push_cast; linarith
  rw [rawBumpSqSum_eq_sum hN]
  have hmem_of : ∀ k : ℤ, k = j0 ∨ k = j0 + 1 → k ∈ Finset.Icc (-(|j0| + 3)) (|j0| + 3) := by
    rintro k (rfl | rfl) <;> rw [Finset.mem_Icc] <;>
      constructor <;> linarith [neg_abs_le j0, le_abs_self j0]
  have hof_one : ∀ k : ℤ, k ∈ Finset.Icc (-(|j0| + 3)) (|j0| + 3) → rawBump (t - (k : ℝ)) = 1 →
      1 ≤ ∑ j ∈ Finset.Icc (-(|j0| + 3)) (|j0| + 3), (rawBump (t - (j : ℝ))) ^ 2 := fun k hk h1 ↦
    calc (1 : ℝ) = (rawBump (t - (k : ℝ))) ^ 2 := by rw [h1, one_pow]
      _ ≤ _ := Finset.single_le_sum (f := fun j : ℤ ↦ (rawBump (t - (j : ℝ))) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hk
  by_cases hhalf : t - (j0 : ℝ) ≤ 3 / 4
  · exact hof_one j0 (hmem_of j0 (Or.inl rfl))
      (rawBump_eq_one_of_le (by rw [abs_of_nonneg (sub_nonneg.mpr hj0_le)]; exact hhalf))
  · push Not at hhalf
    refine hof_one (j0 + 1) (hmem_of (j0 + 1) (Or.inr rfl)) (rawBump_eq_one_of_le ?_)
    push_cast; rw [abs_le]; constructor <;> linarith

private lemma contDiff_rawBumpSqSum : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rawBumpSqSum := by
  rw [contDiff_iff_contDiffAt]; intro t0
  set N : ℤ := ⌈|t0|⌉₊ + 3
  have hmem : t0 ∈ Set.Ioo (t0 - 1) (t0 + 1) := ⟨by linarith, by linarith⟩
  have hcd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t ↦ ∑ j ∈ Finset.Icc (-N) N, (rawBump (t - (j : ℝ))) ^ 2)
      (Set.Ioo (t0 - 1) (t0 + 1)) :=
    ContDiffOn.sum fun _ _ ↦
      ((rawBump.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2).contDiffOn
  refine (hcd.contDiffAt (isOpen_Ioo.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
  have ht_abs : |t| ≤ |t0| + 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, neg_abs_le t0, le_abs_self t0]
  exact rawBumpSqSum_eq_sum (by dsimp [N]; push_cast; linarith [Nat.le_ceil |t0|])

private lemma rawBumpSqSum_neg (t : ℝ) : rawBumpSqSum (-t) = rawBumpSqSum t := by
  set N : ℤ := ⌈|t|⌉₊ + 2
  have hN : |t| + 1 ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil |t|]
  rw [rawBumpSqSum_eq_sum (by rwa [abs_neg]), rawBumpSqSum_eq_sum hN]
  refine Finset.sum_bij (fun j _ ↦ -j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; constructor <;> linarith)
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun j hj ↦ ⟨-j, by rw [Finset.mem_Icc] at hj ⊢; constructor <;> linarith, neg_neg j⟩)
    (fun j _ ↦ ?_)
  rw [show -t - (j : ℝ) = -(t - ((-j : ℤ) : ℝ)) by push_cast; ring, rawBump.neg]

private lemma rawBumpSqSum_sub_int (t : ℝ) (k : ℤ) :
    rawBumpSqSum (t - (k : ℝ)) = rawBumpSqSum t := by
  unfold rawBumpSqSum
  rw [← (Equiv.addRight k).tsum_eq (fun j ↦ (rawBump (t - (j : ℝ))) ^ 2)]
  exact tsum_congr fun j ↦ by
    change (rawBump (t - (k : ℝ) - (j : ℝ))) ^ 2 = (rawBump (t - ((j + k : ℤ) : ℝ))) ^ 2
    push_cast; ring_nf

/-- Smooth, even, compactly supported partition-of-unity function $\chi \in C_c^\infty(\mathbb{R})$
satisfying $\sum_{j \in \mathbb{Z}} \chi(t - j)^2 = 1$ (`eq:partition-chi`). -/
def bcsBumpChi (t : ℝ) : ℝ :=
  rawBump t / Real.sqrt (rawBumpSqSum t)

/-- `bcsBumpChi` is smooth ($C^\infty$). -/
theorem bcsBumpChi_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bcsBumpChi :=
  rawBump.contDiff.div
    (contDiff_rawBumpSqSum.sqrt fun t ↦ by linarith [one_le_rawBumpSqSum t])
    fun t ↦ (Real.sqrt_pos.mpr (by linarith [one_le_rawBumpSqSum t])).ne'

/-- `bcsBumpChi` is even: $\chi(-t) = \chi(t)$. -/
theorem bcsBumpChi_even (t : ℝ) : bcsBumpChi (-t) = bcsBumpChi t := by
  simp only [bcsBumpChi, rawBump.neg, rawBumpSqSum_neg]

/-- `bcsBumpChi` is everywhere non-negative. -/
theorem bcsBumpChi_nonneg (t : ℝ) : 0 ≤ bcsBumpChi t :=
  div_nonneg rawBump.nonneg (Real.sqrt_nonneg _)

/-- `bcsBumpChi` is bounded above by $1$. -/
theorem bcsBumpChi_le_one (t : ℝ) : bcsBumpChi t ≤ 1 :=
  (div_le_div₀ zero_le_one rawBump.le_one zero_lt_one
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_rawBumpSqSum t))).trans_eq (div_one 1)

/-- `bcsBumpChi t = 0` whenever $|t| \ge 1$. -/
theorem bcsBumpChi_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : bcsBumpChi t = 0 := by
  simp [bcsBumpChi, rawBump_eq_zero_of_one_le ht]

/-- `bcsBumpChi` has compact support contained in $[-1, 1]$. -/
theorem hasCompactSupport_bcsBumpChi : HasCompactSupport bcsBumpChi := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun t ht ↦ ?_
  rw [Function.mem_support] at ht; by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt <;>
    exact ht (bcsBumpChi_eq_zero_of_one_le (by linarith [neg_abs_le t, le_abs_self t]))

/-- Partition-of-unity identity $\sum_{j \in \mathbb{Z}} \chi(t - j)^2 = 1$ (`eq:partition-chi`). -/
theorem tsum_bcsBumpChi_sq (t : ℝ) :
    ∑' j : ℤ, bcsBumpChi (t - (j : ℝ)) ^ 2 = 1 := by
  have hpos : 0 < rawBumpSqSum t := by linarith [one_le_rawBumpSqSum t]
  have hterm : ∀ j : ℤ, bcsBumpChi (t - (j : ℝ)) ^ 2 =
      (rawBump (t - (j : ℝ))) ^ 2 / rawBumpSqSum t := fun j ↦ by
    rw [bcsBumpChi, div_pow, Real.sq_sqrt (by linarith [one_le_rawBumpSqSum (t - (j : ℝ))]),
      rawBumpSqSum_sub_int t j]
  simp_rw [hterm, div_eq_mul_inv]
  rw [tsum_mul_right, ← rawBumpSqSum, mul_inv_cancel₀ hpos.ne']

/-- Finite-sum form of the partition-of-unity identity $\sum_{j=-N}^N \chi(t - j)^2 = 1$
whenever $|t| + 1 \le N$. -/
theorem sum_bcsBumpChi_sq {t : ℝ} {N : ℤ} (hN : |t| + 1 ≤ (N : ℝ)) :
    ∑ j ∈ Finset.Icc (-N) N, bcsBumpChi (t - (j : ℝ)) ^ 2 = 1 := by
  rw [← tsum_bcsBumpChi_sq t]
  refine (tsum_eq_sum fun j hj ↦ ?_).symm
  rw [bcsBumpChi, rawBump_shift_eq_zero hN hj, zero_div, sq, mul_zero]

/-- Quadratic moment bound $\sum_{j=-N}^N (t - j)^2 \chi(t - j)^2 \le 1$ whenever
$|t| + 1 \le N$. -/
theorem sum_sq_mul_bcsBumpChi_sq_le {t : ℝ} {N : ℤ} (hN : |t| + 1 ≤ (N : ℝ)) :
    ∑ j ∈ Finset.Icc (-N) N, (t - (j : ℝ)) ^ 2 * bcsBumpChi (t - (j : ℝ)) ^ 2 ≤ 1 := by
  calc ∑ j ∈ Finset.Icc (-N) N, (t - (j : ℝ)) ^ 2 * bcsBumpChi (t - (j : ℝ)) ^ 2
      ≤ ∑ j ∈ Finset.Icc (-N) N, 1 * bcsBumpChi (t - (j : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hlt : |t - (j : ℝ)| < 1
        · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          simpa only [sq_abs, one_pow] using (pow_le_pow_left₀ (abs_nonneg _) hlt.le 2)
        · push Not at hlt; rw [bcsBumpChi_eq_zero_of_one_le hlt]; simp
    _ = 1 := by simpa only [one_mul] using sum_bcsBumpChi_sq hN

/-! ### Schwartz Fourier Transform and Universal Localization Constant -/

private def bcsBumpChiSchwartz : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_bcsBumpChi.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bcsBumpChi_contDiff)

private def bcsBumpChiHat : 𝓢(ℝ, ℂ) := 𝓕 bcsBumpChiSchwartz

private lemma bcsBumpChiHat_decay_inv_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| * ‖bcsBumpChiHat x‖ ≤ C / (1 + x ^ 2) := by
  rcases bcsBumpChiHat.decay 0 0 with ⟨C0, _, h0⟩
  rcases bcsBumpChiHat.decay 3 0 with ⟨C3, _, h3⟩
  refine ⟨2 * (C0 + C3), by positivity, fun x ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hx0 : ‖bcsBumpChiHat x‖ ≤ C0 := by simpa using h0 x
  have hx3 : |x| ^ 3 * ‖bcsBumpChiHat x‖ ≤ C3 := by simpa [Real.norm_eq_abs] using h3 x
  have h1 : |x| ≤ 1 + |x| ^ 3 := by
    by_cases hx1 : |x| ≤ 1
    · linarith [pow_nonneg (abs_nonneg x) 3]
    · have hlt : |x| ^ 1 ≤ |x| ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      simp only [pow_one] at hlt; linarith
  have h2 : |x| * x ^ 2 = |x| ^ 3 := by rw [← sq_abs, ← pow_succ']
  have hpoly : |x| * (1 + x ^ 2) ≤ 2 * (1 + |x| ^ 3) := by linarith
  calc |x| * ‖bcsBumpChiHat x‖ * (1 + x ^ 2)
      = (|x| * (1 + x ^ 2)) * ‖bcsBumpChiHat x‖ := by ring
    _ ≤ (2 * (1 + |x| ^ 3)) * ‖bcsBumpChiHat x‖ := mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
    _ = 2 * (‖bcsBumpChiHat x‖ + |x| ^ 3 * ‖bcsBumpChiHat x‖) := by ring
    _ ≤ 2 * (C0 + C3) := by linarith

private lemma summable_inv_one_add_int_sq :
    Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
    rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩

private lemma inv_one_add_shift_sq_le (u : ℝ) (m : ℤ) :
    (1 + ((m : ℝ) - u) ^ 2)⁻¹ ≤ 3 * (1 + ((m : ℝ) - (⌊u⌋ : ℝ)) ^ 2)⁻¹ := by
  have hm0_le : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hlt_m0 : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
  have h1 : ((m : ℝ) - (⌊u⌋ : ℝ)) ^ 2 ≤ 2 * ((m : ℝ) - u) ^ 2 + 2 := by
    rw [show (m : ℝ) - (⌊u⌋ : ℝ) = ((m : ℝ) - u) + (u - (⌊u⌋ : ℝ)) by ring]
    nlinarith [sq_nonneg (((m : ℝ) - u) - (u - (⌊u⌋ : ℝ)))]
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith [sq_nonneg ((m : ℝ) - u)]

private lemma summable_inv_one_add_shift_floor_sq (u : ℝ) :
    Summable (fun m : ℤ ↦ (1 + ((m : ℝ) - (⌊u⌋ : ℝ)) ^ 2)⁻¹) := by
  convert (Equiv.subRight ⌊u⌋).summable_iff.mpr summable_inv_one_add_int_sq using 1
  ext m; simp [Equiv.subRight_apply]

private lemma bcsBumpChiHat_shift_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ) (m : ℤ),
      |(m : ℝ) - u| * ‖bcsBumpChiHat ((m : ℝ) - u)‖ ≤
        (3 * C) * (1 + ((m : ℝ) - (⌊u⌋ : ℝ)) ^ 2)⁻¹ := by
  rcases bcsBumpChiHat_decay_inv_sq with ⟨C, hC, hdec⟩
  refine ⟨C, hC, fun u m ↦ ?_⟩
  have h1 : |(m : ℝ) - u| * ‖bcsBumpChiHat ((m : ℝ) - u)‖ ≤ C * (1 + ((m : ℝ) - u) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]; exact hdec _
  have h2 := mul_le_mul_of_nonneg_left (inv_one_add_shift_sq_le u m) hC
  linarith

private lemma summable_shift_mul_bcsBumpChiHat (u : ℝ) :
    Summable (fun m : ℤ ↦ |(m : ℝ) - u| * ‖bcsBumpChiHat ((m : ℝ) - u)‖) := by
  rcases bcsBumpChiHat_shift_bound with ⟨C, _, hb⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hb u)
    ((summable_inv_one_add_shift_floor_sq u).mul_left (3 * C))

private lemma bddAbove_shift_tsum_bcsBumpChiHat :
    BddAbove
      (Set.range (fun u : ℝ ↦ ∑' m : ℤ, |(m : ℝ) - u| * ‖bcsBumpChiHat ((m : ℝ) - u)‖)) := by
  rcases bcsBumpChiHat_shift_bound with ⟨C, _, hb⟩
  refine ⟨3 * C * ∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hreindex : (∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹) =
      ∑' m : ℤ, (1 + ((m : ℝ) - (⌊u⌋ : ℝ)) ^ 2)⁻¹ := by
    rw [← (Equiv.subRight ⌊u⌋).tsum_eq (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2)⁻¹)]
    exact tsum_congr fun m ↦ by simp [Equiv.subRight_apply]
  refine ((summable_shift_mul_bcsBumpChiHat u).tsum_le_tsum (hb u)
    ((summable_inv_one_add_shift_floor_sq u).mul_left _)).trans_eq ?_
  rw [tsum_mul_left, ← hreindex]

private lemma integrable_abs_mul_bcsBumpChiHat :
    MeasureTheory.Integrable (fun η : ℝ ↦ |η| * ‖bcsBumpChiHat η‖) := by
  rcases bcsBumpChiHat_decay_inv_sq with ⟨C, _, hdec⟩
  refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
    (by fun_prop) (Filter.Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]; exact hdec η

private def chiMomentConst : ℝ :=
  (∫ η : ℝ, |η| * ‖bcsBumpChiHat η‖) *
    (⨆ u : ℝ, ∑' m : ℤ, |(m : ℝ) - u| * ‖bcsBumpChiHat ((m : ℝ) - u)‖)

private lemma chiMomentConst_nonneg : 0 ≤ chiMomentConst :=
  mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ by positivity)
    (Real.iSup_nonneg fun _ ↦ tsum_nonneg fun _ ↦ by positivity)

/-- Universal positive constant $C_\chi > 0$ depending only on the smooth partition-of-unity
bump function `bcsBumpChi` (Lemma 4.3). -/
def locConstChi : ℝ := max 6 (16 * Real.pi ^ 2 * chiMomentConst)

/-- Positivity of the universal localization constant $C_\chi > 0$. -/
lemma locConstChi_pos : 0 < locConstChi := lt_of_lt_of_le (by norm_num) (le_max_left 6 _)

private lemma six_le_locConstChi : 6 ≤ locConstChi := le_max_left 6 _
private lemma locConstChi_pair_bound : 16 * Real.pi ^ 2 * chiMomentConst ≤ locConstChi :=
  le_max_right 6 _
private lemma locConstChi_ims_bound :
    (1 / 2 : ℝ) * (4 * Real.pi ^ 2 * chiMomentConst) ≤ locConstChi := by
  have : 0 ≤ Real.pi ^ 2 * chiMomentConst := mul_nonneg (sq_nonneg _) chiMomentConst_nonneg
  linarith [locConstChi_pair_bound]

/-! ### Spectral Localization Operators and Partition of Unity -/

/-- Finite spectral cutoff $N_A(\ell) := \lceil \|A\| / \ell \rceil + 1$ for a bounded operator
$A$ at localization scale $\ell > 0$. -/
@[expose] def locSupportBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (ℓ : ℝ) : ℤ :=
  (Nat.ceil (‖A‖ / ℓ) : ℤ) + 1
theorem locSupportBound_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    @locSupportBound H _ _ = fun A ℓ ↦ (Nat.ceil (‖A‖ / ℓ) : ℤ) + 1 := rfl
@[simp] theorem locSupportBound_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (ℓ : ℝ) :
    locSupportBound A ℓ = (Nat.ceil (‖A‖ / ℓ) : ℤ) + 1 := rfl

/-- Spectral localization operator $\chi_j := \chi((X - j\ell)/\ell)$ (`eq:chi-theta`). -/
@[expose] def locOpX {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : H →L[ℂ] H) (ℓ : ℝ) (j : ℤ) : H →L[ℂ] H :=
  cfc (fun t : ℝ ↦ bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ)) X
theorem locOpX_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    @locOpX H _ _ _ =
      fun X ℓ (j : ℤ) ↦ cfc (fun t : ℝ ↦ bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ)) X := rfl
@[simp] theorem locOpX_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : H →L[ℂ] H) (ℓ : ℝ) (j : ℤ) :
    locOpX X ℓ j = cfc (fun t : ℝ ↦ bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ)) X := rfl

/-- Spectral localization operator $\theta_k := \chi((Y - k\ell)/\ell)$ (`eq:chi-theta`). -/
@[expose] def locOpY {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Y : H →L[ℂ] H) (ℓ : ℝ) (k : ℤ) : H →L[ℂ] H :=
  cfc (fun t : ℝ ↦ bcsBumpChi ((t - (k : ℝ) * ℓ) / ℓ)) Y
theorem locOpY_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    @locOpY H _ _ _ =
      fun Y ℓ (k : ℤ) ↦ cfc (fun t : ℝ ↦ bcsBumpChi ((t - (k : ℝ) * ℓ) / ℓ)) Y := rfl
@[simp] theorem locOpY_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Y : H →L[ℂ] H) (ℓ : ℝ) (k : ℤ) :
    locOpY Y ℓ k = cfc (fun t : ℝ ↦ bcsBumpChi ((t - (k : ℝ) * ℓ) / ℓ)) Y := rfl

/-- Joint two-variable spectral localization operator $A_{jk} := \chi_j \theta_k$
(`eq:chi-theta`). -/
@[expose] def locOpXY {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X Y : H →L[ℂ] H) (ℓ : ℝ) (j k : ℤ) : H →L[ℂ] H :=
  locOpX X ℓ j ∘L locOpY Y ℓ k
theorem locOpXY_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    @locOpXY H _ _ _ = fun X Y ℓ j k ↦ locOpX X ℓ j ∘L locOpY Y ℓ k := rfl

@[simp] theorem locOpXY_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X Y : H →L[ℂ] H) (ℓ : ℝ) (j k : ℤ) :
    locOpXY X Y ℓ j k = locOpX X ℓ j ∘L locOpY Y ℓ k := rfl

private lemma re_inner_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : RCLike.re (inner ℂ v v) = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

private lemma spectrum_abs_div_add_one_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {t : ℝ} (ht : t ∈ spectrum ℝ A) :
    |t / ℓ| + 1 ≤ (locSupportBound A ℓ : ℝ) := by
  obtain hH | hH := subsingleton_or_nontrivial H
  · exfalso; rw [Subsingleton.elim A 0, spectrum.of_subsingleton] at ht; exact ht
  · have hnorm : |t| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ht
    have hdiv : |t / ℓ| ≤ ‖A‖ / ℓ := by
      rw [abs_div, abs_of_pos hℓ]; exact div_le_div_of_nonneg_right hnorm hℓ.le
    rw [locSupportBound_apply]; push_cast; linarith [Nat.le_ceil (‖A‖ / ℓ)]

private lemma continuous_bcsBumpChi_shift (ℓ : ℝ) (j : ℤ) :
    Continuous (fun t : ℝ ↦ bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ)) :=
  bcsBumpChi_contDiff.continuous.comp (by fun_prop)

private lemma isSelfAdjoint_locOpX {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (X : H →L[ℂ] H) (ℓ : ℝ) (j : ℤ) :
    IsSelfAdjoint (locOpX X ℓ j) := by rw [locOpX_apply]; exact IsSelfAdjoint.cfc

private lemma isSelfAdjoint_locOpY {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Y : H →L[ℂ] H) (ℓ : ℝ) (k : ℤ) :
    IsSelfAdjoint (locOpY Y ℓ k) := by rw [locOpY_apply]; exact IsSelfAdjoint.cfc

private lemma locOpX_eq_zero_of_not_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : H →L[ℂ] H} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {j : ℤ} (hj : j ∉ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ)) :
    locOpX X ℓ j = 0 := by
  rw [locOpX_apply]
  have heq : (spectrum ℝ X).EqOn (fun t : ℝ ↦ bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ)) 0 := fun t ht ↦ by
    have hN := spectrum_abs_div_add_one_le hℓ ht
    dsimp only [Pi.zero_apply]
    rw [show (t - (j : ℝ) * ℓ) / ℓ = t / ℓ - (j : ℝ) by field_simp, bcsBumpChi,
      rawBump_shift_eq_zero hN hj, zero_div]
  rw [cfc_congr heq, cfc_zero]

private lemma sum_locOpX_sq_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
      locOpX X ℓ j ∘L locOpX X ℓ j = 1 := by
  have hsq : ∀ j : ℤ, locOpX X ℓ j ∘L locOpX X ℓ j =
      cfc (fun t : ℝ ↦ bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ) ^ 2) X := fun j ↦ by
    rw [locOpX_apply, ← ContinuousLinearMap.mul_def, ← sq, ← cfc_pow _ 2 X
      (hf := (continuous_bcsBumpChi_shift ℓ j).continuousOn)]
  simp_rw [hsq]
  rw [← cfc_sum (R := ℝ) (fun (j : ℤ) t ↦ bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ) ^ 2) X _
    (hf := fun j _ ↦ ((continuous_bcsBumpChi_shift ℓ j).pow 2).continuousOn)]
  have heq : (spectrum ℝ X).EqOn
      (∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
        fun t : ℝ ↦ bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ) ^ 2) (fun _ : ℝ ↦ 1) := fun t ht ↦ by
    rw [Finset.sum_apply]
    simp_rw [show ∀ j : ℤ, (t - (j : ℝ) * ℓ) / ℓ = t / ℓ - (j : ℝ) from fun _ ↦ by field_simp]
    exact sum_bcsBumpChi_sq (spectrum_abs_div_add_one_le hℓ ht)
  rw [cfc_congr heq, cfc_const_one ℝ X]

private lemma sum_norm_sub_smul_locOpX_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ϕ : H) :
    ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
      ‖(X - (((j : ℝ) * ℓ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (locOpX X ℓ j ϕ)‖ ^ 2 ≤
      ℓ ^ 2 * ‖ϕ‖ ^ 2 := by
  let Xj : ℤ → H →L[ℂ] H := fun j ↦ X - (((j : ℝ) * ℓ : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  let g : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
    (t - (j : ℝ) * ℓ) ^ 2 * bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ) ^ 2
  have hop : ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
      locOpX X ℓ j ∘L (Xj j ∘L Xj j) ∘L locOpX X ℓ j = cfc g X := by
    have hterm : ∀ j : ℤ, locOpX X ℓ j ∘L (Xj j ∘L Xj j) ∘L locOpX X ℓ j =
        cfc (fun t : ℝ ↦ (t - (j : ℝ) * ℓ) ^ 2 * bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ) ^ 2) X := by
      intro j
      have hlin : Xj j = cfc (fun t : ℝ ↦ t - (j : ℝ) * ℓ) X := by
        dsimp only [Xj]
        have hconst : (((j : ℝ) * ℓ : ℝ) : ℂ) • (1 : H →L[ℂ] H) =
            cfc (fun _ : ℝ ↦ (j : ℝ) * ℓ) X := by rw [cfc_const ((j : ℝ) * ℓ) X]; rfl
        have hid : X = cfc (fun t : ℝ ↦ t) X := (cfc_id ℝ X).symm
        conv_lhs => rw [hid, hconst]
        exact (cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (j : ℝ) * ℓ) X
          (hf := continuous_id.continuousOn) (hg := continuous_const.continuousOn)).symm
      let f1 : ℝ → ℝ := fun t ↦ bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ)
      let f2 : ℝ → ℝ := fun t ↦ t - (j : ℝ) * ℓ
      have hc1 : ContinuousOn f1 (spectrum ℝ X) := (continuous_bcsBumpChi_shift ℓ j).continuousOn
      have hc2 : ContinuousOn f2 (spectrum ℝ X) := (continuous_id.sub continuous_const).continuousOn
      have hm1 : cfc f1 X * cfc f2 X = cfc (fun t ↦ f1 t * f2 t) X := (cfc_mul _ _ X hc1 hc2).symm
      have hm2 : cfc (fun t ↦ f1 t * f2 t) X * cfc f2 X = cfc (fun t ↦ f1 t * f2 t * f2 t) X :=
        (cfc_mul _ _ X (hc1.mul hc2) hc2).symm
      have hm3 : cfc (fun t ↦ f1 t * f2 t * f2 t) X * cfc f1 X =
          cfc (fun t ↦ f1 t * f2 t * f2 t * f1 t) X :=
        (cfc_mul _ _ X ((hc1.mul hc2).mul hc2) hc1).symm
      rw [locOpX_apply, hlin]; simp only [← ContinuousLinearMap.mul_def, ← mul_assoc]
      rw [hm1, hm2, hm3]; exact cfc_congr fun t _ ↦ by dsimp only [f1, f2]; ring
    simp_rw [hterm]
    rw [← cfc_sum (R := ℝ) (fun (j : ℤ) (t : ℝ) ↦
        (t - (j : ℝ) * ℓ) ^ 2 * bcsBumpChi ((t - (j : ℝ) * ℓ) / ℓ) ^ 2) X _
      (hf := fun j _ ↦ (((continuous_id.sub continuous_const).pow 2).mul
        ((continuous_bcsBumpChi_shift ℓ j).pow 2)).continuousOn)]
    congr 1; ext t; exact Finset.sum_apply t _ _
  have hnorm_cfc : ‖cfc g X‖ ≤ ℓ ^ 2 := by
    refine norm_cfc_le (sq_nonneg ℓ) fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity)]
    change g t ≤ ℓ ^ 2
    have hrew : g t = ℓ ^ 2 * ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
        (t / ℓ - (j : ℝ)) ^ 2 * bcsBumpChi (t / ℓ - (j : ℝ)) ^ 2 := by
      dsimp [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (t - (j : ℝ) * ℓ) / ℓ = t / ℓ - (j : ℝ) by field_simp,
        show t - (j : ℝ) * ℓ = ℓ * (t / ℓ - (j : ℝ)) by field_simp]; ring
    rw [hrew]
    exact mul_le_of_le_one_right (sq_nonneg ℓ)
      (sum_sq_mul_bcsBumpChi_sq_le (spectrum_abs_div_add_one_le hℓ ht))
  have hsum_eq : ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
      ‖Xj j (locOpX X ℓ j ϕ)‖ ^ 2 = RCLike.re (inner ℂ ϕ (cfc g X ϕ)) := by
    rw [← hop, sum_apply, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadj : (locOpX X ℓ j).adjoint = locOpX X ℓ j := (isSelfAdjoint_locOpX X ℓ j).star_eq
    have hadjXj : (Xj j).adjoint = Xj j := by
      change star (Xj j) = Xj j; dsimp only [Xj]
      rw [star_sub, hX.star_eq, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
    simp only [ContinuousLinearMap.comp_apply]
    conv_rhs => rw [← hadj]
    rw [ContinuousLinearMap.adjoint_inner_right, hadj]
    conv_rhs => rw [← hadjXj]
    rw [ContinuousLinearMap.adjoint_inner_right, hadjXj, re_inner_self_eq_norm_sq]
  change ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
    ‖Xj j (locOpX X ℓ j ϕ)‖ ^ 2 ≤ ℓ ^ 2 * ‖ϕ‖ ^ 2
  rw [hsum_eq]
  have h1 := (le_abs_self (RCLike.re (inner ℂ ϕ (cfc g X ϕ)))).trans (RCLike.abs_re_le_norm _)
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) ϕ (cfc g X ϕ)).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  nlinarith [norm_nonneg ϕ]

private lemma sum_norm_locOpX_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {ℓ : ℝ} (hℓ : 0 < ℓ) (ϕ : H) :
    ∑ j ∈ Finset.Icc (-locSupportBound A ℓ) (locSupportBound A ℓ),
      ‖locOpX A ℓ j ϕ‖ ^ 2 = ‖ϕ‖ ^ 2 := by
  have hterm : ∀ j : ℤ, ‖locOpX A ℓ j ϕ‖ ^ 2 =
      RCLike.re (inner ℂ ϕ ((locOpX A ℓ j ∘L locOpX A ℓ j) ϕ)) := fun j ↦ by
    have hadj : (locOpX A ℓ j).adjoint = locOpX A ℓ j := (isSelfAdjoint_locOpX A ℓ j).star_eq
    rw [ContinuousLinearMap.comp_apply, ← hadj, ContinuousLinearMap.adjoint_inner_right, hadj,
      re_inner_self_eq_norm_sq]
  simp_rw [hterm]
  rw [← map_sum, ← inner_sum, ← sum_apply, sum_locOpX_sq_eq_one hA hℓ,
    one_apply_eq_self, re_inner_self_eq_norm_sq]

/-- Partition-of-unity norm identity $\sum_{j,k} \|A_{jk}\psi\|^2 = \|\psi\|^2$
(`eq:partition-A`, Lemma 4.3). -/
theorem sum_norm_locOpXY_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X Y : H →L[ℂ] H} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ψ : H) :
    ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
      ∑ k ∈ Finset.Icc (-locSupportBound Y ℓ) (locSupportBound Y ℓ),
        ‖locOpXY X Y ℓ j k ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hinner : ∀ k : ℤ,
      ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
        ‖locOpXY X Y ℓ j k ψ‖ ^ 2 = ‖locOpY Y ℓ k ψ‖ ^ 2 := fun k ↦
    sum_norm_locOpX_sq hX hℓ (locOpY Y ℓ k ψ)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ ↦ hinner k]; exact sum_norm_locOpX_sq hY hℓ ψ

/-! ### Unitary Exponential Groups, Duhamel Expansion, and Fourier Representation -/

private def commOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : H →L[ℂ] H := A ∘L B - B ∘L A

private def unitaryExp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp (((s : ℂ) * Complex.I) • A)

private lemma unitaryExp_mem_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (s : ℝ) :
    unitaryExp A s ∈ unitary (H →L[ℂ] H) := by
  have hsa : IsSelfAdjoint ((s : ℂ) • A) := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hA.star_eq]
  have hval : (selfAdjoint.expUnitary ⟨(s : ℂ) • A, hsa⟩ : H →L[ℂ] H) = unitaryExp A s := by
    simp only [selfAdjoint.expUnitary_coe, unitaryExp, smul_smul, mul_comm Complex.I]
  rw [← hval]; exact (selfAdjoint.expUnitary ⟨(s : ℂ) • A, hsa⟩).2

private lemma norm_unitaryExp_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (s : ℝ) :
    ‖unitaryExp A s‖ ≤ 1 := by
  have hstar : (unitaryExp A s).adjoint ∘L unitaryExp A s = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self ⟨unitaryExp A s, unitaryExp_mem_unitary hA s⟩)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  have hsq : ‖unitaryExp A s ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← re_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, hstar, one_apply_eq_self, re_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (unitaryExp A s ψ), norm_nonneg ψ]

private lemma norm_commOp_unitaryExp_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (s : ℝ) :
    ‖commOp B (unitaryExp A s)‖ ≤ |s| * ‖commOp B A‖ := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  let Xs : H →L[ℂ] H := ((s : ℂ) * Complex.I) • A
  let g : ℝ → H →L[ℂ] H := fun r ↦ NormedSpace.exp ((1 - r) • Xs) * B * NormedSpace.exp (r • Xs)
  let g' : ℝ → H →L[ℂ] H := fun r ↦
    NormedSpace.exp ((1 - r) • Xs) * (commOp B Xs) * NormedSpace.exp (r • Xs)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' r) r := fun r _ ↦ by
    have h1 := hasDerivAt_exp_smul_const' Xs r
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1 : ℝ) r := by
      simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((1 - u) • Xs))
        (-(NormedSpace.exp ((1 - r) • Xs) * Xs)) r := by
      convert (hasDerivAt_exp_smul_const Xs (1 - r)).scomp r hsub using 1
      · ext u; simp [Algebra.smul_def]
      · simp
    refine ((h2.mul_const B).mul h1).congr_deriv ?_
    dsimp only [g', commOp]
    change -(NormedSpace.exp ((1 - r) • Xs) * Xs) * B * NormedSpace.exp (r • Xs) +
        NormedSpace.exp ((1 - r) • Xs) * B * (Xs * NormedSpace.exp (r • Xs)) =
      NormedSpace.exp ((1 - r) • Xs) * (B * Xs - Xs * B) * NormedSpace.exp (r • Xs)
    noncomm_ring
  have hcont_g' : Continuous g' :=
    ((NormedSpace.exp_continuous.comp (by fun_prop)).mul continuous_const).mul
      (NormedSpace.exp_continuous.comp (by fun_prop))
  have hftc : ∫ r in (0 : ℝ)..1, g' r = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_g'.intervalIntegrable 0 1)
  have hg10 : g 1 - g 0 = commOp B (unitaryExp A s) := by
    dsimp only [g, unitaryExp, Xs]
    rw [sub_self, zero_smul, sub_zero, one_smul, NormedSpace.exp_zero, one_mul, mul_one]; rfl
  have hcomm_Xs : commOp B Xs = ((s : ℂ) * Complex.I) • commOp B A := by
    dsimp only [commOp, Xs]
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_sub]
  have hbound : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖g' r‖ ≤ |s| * ‖commOp B A‖ := fun r _ ↦ by
    have hu : ∀ a : ℝ, NormedSpace.exp (a • Xs) = unitaryExp A (a * s) := fun a ↦ by
      dsimp only [unitaryExp, Xs]; rw [← smul_assoc]; congr 2
      rw [Complex.real_smul]; push_cast; ring
    have hn1 := norm_unitaryExp_le_one hA ((1 - r) * s)
    have hn2 := norm_unitaryExp_le_one hA (r * s)
    dsimp only [g']
    rw [hu (1 - r), hu r, hcomm_Xs, mul_smul_comm, smul_mul_assoc, norm_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc |s| * ‖unitaryExp A ((1 - r) * s) * commOp B A * unitaryExp A (r * s)‖
        ≤ |s| * ((‖unitaryExp A ((1 - r) * s)‖ * ‖commOp B A‖) * ‖unitaryExp A (r * s)‖) := by
          gcongr
          exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ |s| * ((1 * ‖commOp B A‖) * 1) := by gcongr
      _ = |s| * ‖commOp B A‖ := by ring
  rw [← hg10, ← hftc]
  simpa [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := |s| * ‖commOp B A‖) fun r hr ↦
        hbound r (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le zero_le_one] using hr))

private lemma norm_commOp_unitaryExp_double_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ham : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (s t : ℝ) :
    ‖commOp (unitaryExp A s) (commOp Ham (unitaryExp A t))‖ ≤
      |s| * |t| * ‖commOp A (commOp Ham A)‖ := by
  have hcomm_AU : Commute A (unitaryExp A t) := by
    simpa [unitaryExp] using
      (((Commute.refl A).smul_left (1 : ℂ)).smul_right ((t : ℂ) * Complex.I)).exp_right
  have hjacobi : commOp (commOp Ham (unitaryExp A t)) A =
      commOp (commOp Ham A) (unitaryExp A t) := by
    dsimp only [commOp]
    change (Ham * unitaryExp A t - unitaryExp A t * Ham) * A -
        A * (Ham * unitaryExp A t - unitaryExp A t * Ham) =
      (Ham * A - A * Ham) * unitaryExp A t - unitaryExp A t * (Ham * A - A * Ham)
    have h1 : A * unitaryExp A t = unitaryExp A t * A := hcomm_AU.eq
    have hA_comm : A * (unitaryExp A t * Ham) = unitaryExp A t * (A * Ham) := by
      rw [← mul_assoc, h1, mul_assoc]
    noncomm_ring; rw [h1, hA_comm]; abel_nf
  rw [show commOp (unitaryExp A s) (commOp Ham (unitaryExp A t)) =
    -commOp (commOp Ham (unitaryExp A t)) (unitaryExp A s) from (neg_sub _ _).symm, norm_neg]
  calc ‖commOp (commOp Ham (unitaryExp A t)) (unitaryExp A s)‖
      ≤ |s| * ‖commOp (commOp Ham (unitaryExp A t)) A‖ := norm_commOp_unitaryExp_le hA _ s
    _ = |s| * ‖commOp (commOp Ham A) (unitaryExp A t)‖ := by rw [hjacobi]
    _ ≤ |s| * (|t| * ‖commOp (commOp Ham A) A‖) :=
        mul_le_mul_of_nonneg_left (norm_commOp_unitaryExp_le hA _ t) (abs_nonneg s)
    _ = |s| * |t| * ‖commOp A (commOp Ham A)‖ := by
        rw [show commOp (commOp Ham A) A = -commOp A (commOp Ham A) from (neg_sub _ _).symm,
          norm_neg]; ring

private lemma hasTemperateGrowth_unitaryExp_bilin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (c : ℝ) (L1 R1 L2 R2 : H →L[ℂ] H) (ψ ϕ : H) :
    Function.HasTemperateGrowth
      (fun ξ : ℝ ↦ inner ℂ ψ
        ((L1 ∘L unitaryExp A (c * ξ) ∘L R1 + L2 ∘L unitaryExp A (c * ξ) ∘L R2) ϕ)) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  let B : H →L[ℂ] H := (((c : ℂ) * Complex.I) • A)
  let u : ℝ → H →L[ℂ] H := fun ξ ↦ NormedSpace.exp (ξ • B)
  have hu_eq : ∀ ξ : ℝ, u ξ = unitaryExp A (c * ξ) := fun ξ ↦ by
    dsimp only [u, unitaryExp, B]; rw [← smul_assoc]; congr 2
    rw [Complex.real_smul]; push_cast; ring
  have hu_deriv : ∀ (n : ℕ) (ξ : ℝ), iteratedDeriv n u ξ = u ξ * B ^ n := by
    intro n; induction n with
    | zero => intro ξ; simp [u]
    | succ n ih =>
      intro ξ; rw [iteratedDeriv_succ, show iteratedDeriv n u = fun x ↦ u x * B ^ n from funext ih]
      rw [((hasDerivAt_exp_smul_const B ξ).mul_const (B ^ n)).deriv, mul_assoc, ← pow_succ']
  have hu_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u :=
    contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
      rw [show iteratedDeriv m u = fun x ↦ u x * B ^ m from funext (hu_deriv m)]
      exact fun ξ ↦ ((hasDerivAt_exp_smul_const B ξ).mul_const (B ^ m)).differentiableAt
  have hu_temp : u.HasTemperateGrowth := by
    refine ⟨hu_smooth, fun n ↦ ⟨0, ‖B‖ ^ n, fun ξ ↦ ?_⟩⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hu_deriv n ξ, pow_zero, mul_one, hu_eq ξ]
    obtain hH | hH := subsingleton_or_nontrivial H
    · rw [Subsingleton.elim (unitaryExp A (c * ξ)) 0, zero_mul, norm_zero]; positivity
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (norm_unitaryExp_le_one hA _) (norm_pow_le B n) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _))
  let L : (H →L[ℂ] H) →L[ℝ] ℂ :=
    { toFun := fun T ↦ inner ℂ ψ ((L1 ∘L T ∘L R1 + L2 ∘L T ∘L R2) ϕ)
      map_add' := fun _ _ ↦ by
        simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, add_apply,
          inner_add_right]; abel
      map_smul' := fun r T ↦ by
        change inner ℂ ψ ((L1 ∘L (r • T) ∘L R1 + L2 ∘L (r • T) ∘L R2) ϕ) =
          r • inner ℂ ψ ((L1 ∘L T ∘L R1 + L2 ∘L T ∘L R2) ϕ)
        have hlin : (L1 ∘L (r • T) ∘L R1 + L2 ∘L (r • T) ∘L R2) ϕ =
            (r : ℂ) • ((L1 ∘L T ∘L R1 + L2 ∘L T ∘L R2) ϕ) := by
          simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, add_apply,
            smul_apply, ← smul_add]; exact (algebraMap_smul ℂ r _).symm
        rw [hlin, inner_smul_right, Complex.real_smul]
      cont := by fun_prop }
  simp_rw [← hu_eq]
  exact L.hasTemperateGrowth.comp hu_temp

private lemma locOpX_eq_integral_unitaryExp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℤ) :
    locOpX A ℓ j =
      ∫ ξ : ℝ,
        (bcsBumpChiHat ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (j : ℂ))) •
          unitaryExp A (2 * Real.pi * ξ / ℓ) := by
  let w : ℝ → ℂ := fun ξ ↦
    bcsBumpChiHat ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (j : ℂ))
  have hw_norm : ∀ ξ : ℝ, ‖w ξ‖ = ‖bcsBumpChiHat ξ‖ := fun ξ ↦ by
    dsimp only [w]; rw [norm_mul]
    have harg : -2 * Real.pi * Complex.I * (ξ : ℂ) * (j : ℂ) =
        (((-2 * Real.pi * ξ * (j : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  let G0 : C(ℝ × spectrum ℂ A, ℂ) :=
    ⟨fun p ↦ Complex.exp ((2 * Real.pi * Complex.I * (p.1 : ℂ) / (ℓ : ℂ)) * (p.2 : ℂ)),
      by fun_prop⟩
  let g0 : ℝ → C(spectrum ℂ A, ℂ) := G0.curry
  let f : ℝ → C(spectrum ℂ A, ℂ) := fun ξ ↦ w ξ • g0 ξ
  have hf_cont : Continuous f :=
    (bcsBumpChiHat.continuous.mul (by fun_prop)).smul G0.curry.continuous
  have hf_int : MeasureTheory.Integrable f := by
    refine bcsBumpChiHat.integrable.norm.mono' hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [f]; rw [norm_smul, hw_norm ξ]
    refine mul_le_of_le_one_right (norm_nonneg _) ((ContinuousMap.norm_le _ zero_le_one).mpr ?_)
    rintro ⟨z, hz⟩
    dsimp only [g0, G0, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
    have hz_real : z = (z.re : ℂ) := SpectrumRestricts.real_iff.mp hA.spectrumRestricts z hz
    have hmul : (2 * Real.pi * Complex.I * (ξ : ℂ) / (ℓ : ℂ)) * z =
        (((2 * Real.pi * ξ / ℓ * z.re : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hz_real]
      push_cast; ring
    change ‖Complex.exp _‖ ≤ 1
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hcfc_step : ∀ ξ : ℝ,
      cfcHom hA.isStarNormal (f ξ) = w ξ • unitaryExp A (2 * Real.pi * ξ / ℓ) := fun ξ ↦ by
    have hsmul_norm : IsStarNormal ((2 * Real.pi * Complex.I * (ξ : ℂ) / (ℓ : ℂ)) • A) :=
      ⟨by simp only [star_smul, hA.star_eq]
          exact Commute.smul_right (Commute.smul_left (Commute.refl A) _) _⟩
    have h1 : cfcHom hA.isStarNormal (f ξ) =
        cfc (fun z : ℂ ↦ w ξ * Complex.exp ((2 * Real.pi * Complex.I * (ξ : ℂ) / (ℓ : ℂ)) * z))
          A := by rw [cfc_apply _ A (ha := hA.isStarNormal) (hf := (by fun_prop))]; rfl
    rw [h1, cfc_const_mul (w ξ) _ A (hf := (by fun_prop)),
      show (fun z : ℂ ↦ Complex.exp ((2 * Real.pi * Complex.I * (ξ : ℂ) / (ℓ : ℂ)) * z)) =
        (fun z : ℂ ↦ Complex.exp ((2 * Real.pi * Complex.I * (ξ : ℂ) / (ℓ : ℂ)) • z)) from
        funext fun z ↦ by rw [smul_eq_mul],
      cfc_comp_smul (2 * Real.pi * Complex.I * (ξ : ℂ) / (ℓ : ℂ)) Complex.exp A
        (hf := Complex.continuous_exp.continuousOn),
      CFC.complex_exp_eq_normedSpace_exp (ha := hsmul_norm)]
    have hℓ_ne : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
    dsimp only [unitaryExp]; congr 1; push_cast; field_simp [hℓ_ne]
  dsimp only [w] at hcfc_step; simp_rw [← hcfc_step]
  rw [cfcHom_integral A f hf_int hA.isStarNormal, locOpX_apply, cfc_real_eq_complex _ hA,
    cfc_apply (fun x : ℂ ↦ (bcsBumpChi ((x.re - (j : ℝ) * ℓ) / ℓ) : ℂ)) A
      (ha := hA.isStarNormal)
      (hf := (Complex.continuous_ofReal.comp
        (bcsBumpChi_contDiff.continuous.comp (by fun_prop))).continuousOn)]
  congr 1; ext ⟨z, hz⟩
  rw [ContinuousMap.integral_apply hf_int ⟨z, hz⟩]
  have hz_real : z = (z.re : ℂ) := SpectrumRestricts.real_iff.mp hA.spectrumRestricts z hz
  have hinv : (bcsBumpChi ((z.re - (j : ℝ) * ℓ) / ℓ) : ℂ) =
      (𝓕⁻ bcsBumpChiHat) ((z.re - (j : ℝ) * ℓ) / ℓ) := by
    change bcsBumpChiSchwartz _ = _; dsimp only [bcsBumpChiHat]
    rw [FourierTransform.fourierInv_fourier_eq]
  dsimp only [ContinuousMap.coe_mk, Set.domRestrict_apply]
  rw [hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [f, g0, G0, ContinuousMap.coe_smul, Pi.smul_apply, ContinuousMap.curry_apply,
    ContinuousMap.coe_mk, w]
  rw [hz_real, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, smul_eq_mul,
    mul_comm _ (bcsBumpChiHat ξ), mul_assoc (bcsBumpChiHat ξ), ← Complex.exp_add]
  congr 1; have hℓ_ne : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_re]
  push_cast; field_simp [hℓ_ne]; congr 1; ring

private lemma bcsBumpChiHat_even (x : ℝ) : bcsBumpChiHat (-x) = bcsBumpChiHat x := by
  change (𝓕 bcsBumpChiSchwartz) (-x) = (𝓕 bcsBumpChiSchwartz) x
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  have hval : bcsBumpChiSchwartz (-t) = bcsBumpChiSchwartz t := by
    change (bcsBumpChi (-t) : ℂ) = (bcsBumpChi t : ℂ); rw [bcsBumpChi_even]
  dsimp only; rw [inner_neg_neg, hval]

private lemma locOpX_eq_integral_unitaryExp_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℤ) :
    locOpX A ℓ j =
      ∫ η : ℝ,
        (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
          unitaryExp A (-2 * Real.pi * η / ℓ) := by
  rw [locOpX_eq_integral_unitaryExp hA hℓ j, ← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  have harg1 : -2 * Real.pi * Complex.I * ((-η : ℝ) : ℂ) * (j : ℂ) =
      2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ) := by push_cast; ring
  dsimp only
  rw [bcsBumpChiHat_even, harg1, show 2 * Real.pi * (-η) / ℓ = -2 * Real.pi * η / ℓ by ring]

private def sandwichCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L R : H →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) where
  toFun X := L ∘L X ∘L R
  map_add' _ _ := by simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_smul' _ _ := by
    simp only [RingHom.id_apply, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  cont := by fun_prop

private def evalInnerCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ ϕ : H) : (H →L[ℂ] H) →L[ℂ] ℂ where
  toFun X := inner ℂ ψ (X ϕ)
  map_add' _ _ := by simp only [add_apply, inner_add_right]
  map_smul' _ _ := by simp only [RingHom.id_apply, smul_apply, inner_smul_right, smul_eq_mul]
  cont := by fun_prop

private lemma continuous_unitaryExp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (c : ℝ) : Continuous (fun ξ : ℝ ↦ unitaryExp A (c * ξ)) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  exact NormedSpace.exp_continuous.comp (by fun_prop)

private lemma continuous_unitaryExp_neg_two_pi_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (ℓ : ℝ) :
    Continuous (fun η : ℝ ↦ unitaryExp A (-2 * Real.pi * η / ℓ)) := by
  simpa only [show ∀ η : ℝ, -2 * Real.pi * η / ℓ = (-2 * Real.pi / ℓ) * η from fun _ ↦ by ring]
    using continuous_unitaryExp A (-2 * Real.pi / ℓ)

private lemma norm_exp_two_pi_I_mul (η : ℝ) (j : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ) =
      (((2 * Real.pi * η * (j : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_inner_clm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ϕ ψ : H) (T : H →L[ℂ] H) : ‖inner ℂ ϕ (T ψ)‖ ≤ ‖T‖ * ‖ϕ‖ * ‖ψ‖ :=
  (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
    (norm_nonneg _)).trans_eq (by ring))

private lemma integrable_bcsBumpChiHat_exp_unitaryExp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (c : ℝ) (j : ℤ) :
    MeasureTheory.Integrable (fun η : ℝ ↦
      (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
        unitaryExp A (c * η)) := by
  have hc : Continuous (fun η : ℝ ↦
      (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
        unitaryExp A (c * η)) :=
    (bcsBumpChiHat.continuous.mul (by fun_prop)).smul (continuous_unitaryExp A c)
  refine bcsBumpChiHat.integrable.norm.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun η ↦ ?_)
  rw [norm_smul, norm_mul, norm_exp_two_pi_I_mul, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_unitaryExp_le_one hA _)

private lemma abs_neg_two_pi_div {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    |-2 * Real.pi * x / ℓ| = (2 * Real.pi / ℓ) * |x| := by
  rw [abs_div, abs_of_pos hℓ, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]; ring

private lemma abs_pos_two_pi_div {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    |2 * Real.pi * x / ℓ| = (2 * Real.pi / ℓ) * |x| := by
  rw [abs_div, abs_of_pos hℓ, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]; ring

private def leftCommRightCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B Q : H →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) where
  toFun U := commOp B U ∘L Q
  map_add' _ _ := by dsimp only [commOp]; ext v; simp [add_apply]; abel
  map_smul' _ _ := by dsimp only [commOp]; ext v; simp [smul_sub]
  cont := by dsimp only [commOp]; fun_prop

private lemma clm_locOpX_eq_integral_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (T : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (j : ℤ) :
    T (locOpX A ℓ j) =
      ∫ η : ℝ,
        (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
          T (unitaryExp A (-2 * Real.pi * η / ℓ)) := by
  have hint_η : MeasureTheory.Integrable (fun η : ℝ ↦
      (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
        unitaryExp A (-2 * Real.pi * η / ℓ)) := by
    simpa only [show ∀ η : ℝ, (-2 * Real.pi / ℓ) * η = -2 * Real.pi * η / ℓ from
      fun _ ↦ by ring] using integrable_bcsBumpChiHat_exp_unitaryExp hA (-2 * Real.pi / ℓ) j
  rw [locOpX_eq_integral_unitaryExp_neg hA hℓ j, ← T.integral_comp_comm hint_η]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ T.map_smul _ _)

/-! ### Poisson Summation Commutator Estimate -/

private lemma integrable_finset_sum_aux {α E : Type*} [NormedAddCommGroup E]
    (s : Finset α) {f : α → ℝ → E} (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    MeasureTheory.Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → ℝ → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_sum_fourier_kernel_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (L R : Fin 4 → ℝ → (H →L[ℂ] H))
    (hL_cont : ∀ r, Continuous (L r)) (hR_cont : ∀ r, Continuous (R r))
    (hL_bdd : ∀ r, ∃ CL, ∀ η, ‖L r η‖ ≤ CL) (hR_bdd : ∀ r, ∃ CR, ∀ η, ‖R r η‖ ≤ CR)
    {K : ℝ} (hK : 0 ≤ K)
    (hΦ_bound : ∀ η ξ : ℝ,
      ‖∑ r : Fin 4, L r η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R r η‖ ≤ K * |η| * |ξ|)
    (Op : ℤ → (H →L[ℂ] H))
    (hOp_eq : ∀ j : ℤ, Op j =
      ∫ η : ℝ,
        (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
          (∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η)) :
    ‖∑ j ∈ Finset.Icc (-locSupportBound A ℓ) (locSupportBound A ℓ), Op j‖ ≤
      K * chiMomentConst := by
  let IX := Finset.Icc (-locSupportBound A ℓ) (locSupportBound A ℓ)
  let S_sup : ℝ := ⨆ u : ℝ, ∑' m : ℤ, |(m : ℝ) - u| * ‖bcsBumpChiHat ((m : ℝ) - u)‖
  have hS_nonneg : 0 ≤ S_sup := Real.iSup_nonneg fun _ ↦ tsum_nonneg fun _ ↦ by positivity
  have hI_nonneg : 0 ≤ ∫ η : ℝ, |η| * ‖bcsBumpChiHat η‖ :=
    MeasureTheory.integral_nonneg fun _ ↦ by positivity
  let M_rhs : ℝ := K * (∫ η : ℝ, |η| * ‖bcsBumpChiHat η‖) * S_sup
  have hM_nonneg : 0 ≤ M_rhs := by positivity
  choose CL hCL using hL_bdd
  choose CR hCR using hR_bdd
  let C_op : ℝ := ∑ r : Fin 4, CL r * CR r
  have hC_op_nn : 0 ≤ C_op := Finset.sum_nonneg fun r _ ↦
    mul_nonneg (le_trans (norm_nonneg _) (hCL r 0)) (le_trans (norm_nonneg _) (hCR r 0))
  have hint_unitary : ∀ j : ℤ, MeasureTheory.Integrable (fun ξ : ℝ ↦
      (bcsBumpChiHat ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (j : ℂ))) •
        unitaryExp A (2 * Real.pi * ξ / ℓ)) := fun j ↦ by
    simpa only [Int.cast_neg, mul_neg, neg_mul, show ∀ ξ : ℝ, (2 * Real.pi / ℓ) * ξ =
      2 * Real.pi * ξ / ℓ from fun _ ↦ by ring] using
      integrable_bcsBumpChiHat_exp_unitaryExp hA (2 * Real.pi / ℓ) (-j)
  have hinner_bound : ∀ ϕ ψ : H, ‖inner ℂ ϕ ((∑ j ∈ IX, Op j) ψ)‖ ≤ M_rhs * ‖ϕ‖ * ‖ψ‖ := by
    intro ϕ ψ
    let g : ℝ → ℝ → ℂ := fun η ξ ↦ inner ℂ ϕ
      ((∑ r : Fin 4, L r η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R r η) ψ)
    have hg_temp : ∀ η : ℝ, Function.HasTemperateGrowth (g η) := fun η ↦ by
      have hsplit : g η =
          (fun ξ : ℝ ↦ inner ℂ ϕ
            ((L 0 η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R 0 η +
              L 1 η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R 1 η) ψ)) +
          (fun ξ : ℝ ↦ inner ℂ ϕ
            ((L 2 η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R 2 η +
              L 3 η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R 3 η) ψ)) := by
        ext ξ; dsimp only [g, Pi.add_apply]
        simp only [Fin.sum_univ_four, add_apply, inner_add_right, add_assoc]
      rw [hsplit]
      simp_rw [show ∀ ξ : ℝ, 2 * Real.pi * ξ / ℓ = (2 * Real.pi / ℓ) * ξ from fun _ ↦ by ring]
      exact (hasTemperateGrowth_unitaryExp_bilin hA (2 * Real.pi / ℓ)
          (L 0 η) (R 0 η) (L 1 η) (R 1 η) ϕ ψ).add
        (hasTemperateGrowth_unitaryExp_bilin hA (2 * Real.pi / ℓ)
          (L 2 η) (R 2 η) (L 3 η) (R 3 η) ϕ ψ)
    have hpoisson : ∀ η : ℝ,
        ∑ j ∈ IX, Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ)) *
          inner ℂ ϕ ((∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η) ψ) =
        ∑' m : ℤ, bcsBumpChiHat (η + (m : ℝ)) * g η (η + (m : ℝ)) := by
      intro η
      let Fη : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (g η) bcsBumpChiHat
      have hfourier_j : ∀ j : ℤ,
          (𝓕 Fη) (j : ℝ) = inner ℂ ϕ ((∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η) ψ) := by
        intro j; rw [SchwartzMap.fourier_coe, Real.fourier_eq]
        have hint_r : ∀ r : Fin 4, MeasureTheory.Integrable (fun ξ : ℝ ↦
            (bcsBumpChiHat ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (j : ℂ))) •
              (L r η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R r η)) := fun r ↦
          ((sandwichCLM (L r η) (R r η)).integrable_comp (hint_unitary j)).congr
            (Filter.Eventually.of_forall fun ξ ↦ by
              dsimp only [Function.comp_apply, sandwichCLM, ContinuousLinearMap.coe_mk',
                LinearMap.coe_mk, AddHom.coe_mk]
              rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul])
        have hstep1 : ∀ ξ : ℝ,
            Real.fourierChar (-inner ℝ ξ (j : ℝ)) • Fη ξ =
            (evalInnerCLM ϕ ψ) (∑ r : Fin 4,
              (bcsBumpChiHat ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (j : ℂ))) •
                (L r η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R r η)) := fun ξ ↦ by
          dsimp only [Fη, evalInnerCLM, ContinuousLinearMap.coe_mk',
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [Circle.smul_def, Real.fourierChar_apply,
            SchwartzMap.smulLeftCLM_apply_apply (hg_temp η), smul_eq_mul, smul_eq_mul,
            mul_left_comm, mul_comm, mul_comm (Complex.exp _)]
          have hvec :
              (bcsBumpChiHat ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (j : ℂ))) •
                (∑ r : Fin 4, L r η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R r η) =
              ∑ r : Fin 4,
                (bcsBumpChiHat ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (j : ℂ))) •
                  (L r η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R r η) := Finset.smul_sum
          dsimp only [g]; rw [← hvec, smul_apply, inner_smul_right]; congr 2
          simp only [RCLike.inner_apply, conj_trivial]; push_cast; congr 1; ring
        simp_rw [hstep1]
        rw [(evalInnerCLM ϕ ψ).integral_comp_comm
            (integrable_finset_sum_aux Finset.univ fun r _ ↦ hint_r r),
          integral_finset_sum_aux Finset.univ fun r _ ↦ hint_r r]
        dsimp only [evalInnerCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        congr 2
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [locOpX_eq_integral_unitaryExp hA hℓ j]
        change _ = (sandwichCLM (L r η) (R r η)) _
        rw [← (sandwichCLM (L r η) (R r η)).integral_comp_comm (hint_unitary j)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [sandwichCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      have htsum_eq : ∑' j : ℤ, (𝓕 Fη) (j : ℝ) * fourier j (η : UnitAddCircle) =
          ∑ j ∈ IX, Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ)) *
            inner ℂ ϕ ((∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η) ψ) := by
        rw [tsum_eq_sum (s := IX)]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hfourier_j j, fourier_coe_apply, Complex.ofReal_one, div_one, mul_comm]; congr 2; ring
        · intro j hj; rw [hfourier_j j, locOpX_eq_zero_of_not_mem hℓ hj]; simp
      rw [← htsum_eq, ← SchwartzMap.tsum_eq_tsum_fourier Fη η]
      exact tsum_congr fun m ↦ by
        dsimp only [Fη]; rw [SchwartzMap.smulLeftCLM_apply_apply (hg_temp η), smul_eq_mul, mul_comm]
    have hint_outer : ∀ j ∈ IX, MeasureTheory.Integrable (fun η : ℝ ↦
        (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
          (∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η)) := fun j _ ↦ by
      have hcomp : ∀ r : Fin 4, Continuous (fun η : ℝ ↦ L r η ∘L locOpX A ℓ j ∘L R r η) :=
        fun r ↦ by
          have := (ContinuousLinearMap.compL ℂ H H H).continuous₂.comp
            ((hL_cont r).prodMk
              ((ContinuousLinearMap.compL ℂ H H H (locOpX A ℓ j)).continuous.comp (hR_cont r)))
          simpa only [Function.comp_def, Function.uncurry_apply_pair,
            ContinuousLinearMap.compL_apply] using this
      have hc : Continuous (fun η : ℝ ↦
          (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
            (∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η)) :=
        (bcsBumpChiHat.continuous.mul (by fun_prop)).smul (by fun_prop)
      refine (bcsBumpChiHat.integrable.norm.mul_const (C_op * ‖locOpX A ℓ j‖)).mono'
        hc.aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ ?_)
      rw [norm_smul, norm_mul, norm_exp_two_pi_I_mul, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (s := Finset.univ)
          (g := fun r : Fin 4 ↦ (CL r * CR r) * ‖locOpX A ℓ j‖)
          fun r _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul]))
      have hLr := hCL r η; have hRr := hCR r η
      have hCL_nn : 0 ≤ CL r := le_trans (norm_nonneg _) hLr
      have hCR_nn : 0 ≤ CR r := le_trans (norm_nonneg _) hRr
      have hop := le_trans (ContinuousLinearMap.opNorm_comp_le (L r η) (locOpX A ℓ j ∘L R r η))
        (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le (locOpX A ℓ j) (R r η)) (norm_nonneg (L r η)))
      have hmul : ‖L r η‖ * (‖locOpX A ℓ j‖ * ‖R r η‖) ≤ CL r * (‖locOpX A ℓ j‖ * CR r) := by
        gcongr
      linarith [show CL r * (‖locOpX A ℓ j‖ * CR r) = (CL r * CR r) * ‖locOpX A ℓ j‖ by ring]
    have hlhs_int : inner ℂ ϕ ((∑ j ∈ IX, Op j) ψ) =
        ∫ η : ℝ, bcsBumpChiHat η * (∑' m : ℤ, bcsBumpChiHat (η + (m : ℝ)) * g η (η + (m : ℝ))) := by
      rw [sum_apply, inner_sum]
      let fj : ℤ → ℝ → ℂ := fun j η ↦ bcsBumpChiHat η *
        (Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ)) *
          inner ℂ ϕ ((∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η) ψ))
      have heval_fj : ∀ (j : ℤ) (η : ℝ),
          (evalInnerCLM ϕ ψ)
            ((bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
              (∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η)) = fj j η := fun j η ↦ by
        change inner ℂ ϕ (((bcsBumpChiHat η *
          Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
          (∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η)) ψ) = fj j η
        rw [smul_apply, inner_smul_right]; dsimp only [fj]; ring
      have hterm_j : ∀ j ∈ IX, inner ℂ ϕ (Op j ψ) = ∫ η : ℝ, fj j η := fun j hj ↦ by
        rw [show inner ℂ ϕ (Op j ψ) = (evalInnerCLM ϕ ψ) (Op j) from rfl, hOp_eq j,
          ← (evalInnerCLM ϕ ψ).integral_comp_comm (hint_outer j hj)]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (heval_fj j))
      have hint_fj : ∀ j ∈ IX, MeasureTheory.Integrable (fj j) := fun j hj ↦
        ((evalInnerCLM ϕ ψ).integrable_comp (hint_outer j hj)).congr
          (Filter.Eventually.of_forall (heval_fj j))
      rw [Finset.sum_congr rfl hterm_j, ← integral_finset_sum_aux IX hint_fj]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
        dsimp only [fj]; rw [← Finset.mul_sum, hpoisson η])
    rw [hlhs_int]
    have hpoint : ∀ η : ℝ,
        ‖bcsBumpChiHat η * (∑' m : ℤ, bcsBumpChiHat (η + (m : ℝ)) * g η (η + (m : ℝ)))‖ ≤
          (K * S_sup * ‖ϕ‖ * ‖ψ‖) * (|η| * ‖bcsBumpChiHat η‖) := fun η ↦ by
      rw [norm_mul]
      let wm : ℤ → ℝ := fun m ↦
        |((-m : ℤ) : ℝ) - η| * ‖bcsBumpChiHat (((-m : ℤ) : ℝ) - η)‖
      have hg_bd : ∀ m : ℤ,
          ‖bcsBumpChiHat (η + (m : ℝ)) * g η (η + (m : ℝ))‖ ≤
            (K * |η| * ‖ϕ‖ * ‖ψ‖) * wm m := fun m ↦ by
        rw [norm_mul]
        have harg : η + (m : ℝ) = -(((-m : ℤ) : ℝ) - η) := by simp only [Int.cast_neg]; ring
        have hg_m : ‖g η (η + (m : ℝ))‖ ≤ K * |η| * |η + (m : ℝ)| * ‖ϕ‖ * ‖ψ‖ := by
          have h1 := norm_inner_clm_le ϕ ψ
            (∑ r : Fin 4, L r η ∘L unitaryExp A (2 * Real.pi * (η + (m : ℝ)) / ℓ) ∘L R r η)
          have h2 :
              ‖∑ r : Fin 4, L r η ∘L unitaryExp A (2 * Real.pi * (η + (m : ℝ)) / ℓ) ∘L R r η‖ *
                ‖ϕ‖ * ‖ψ‖ ≤ (K * |η| * |η + (m : ℝ)|) * ‖ϕ‖ * ‖ψ‖ := by
            gcongr; exact hΦ_bound η _
          linarith
        rw [show ‖bcsBumpChiHat (η + (m : ℝ))‖ = ‖bcsBumpChiHat (((-m : ℤ) : ℝ) - η)‖ by
          rw [harg, bcsBumpChiHat_even]]
        refine (mul_le_mul_of_nonneg_left hg_m (norm_nonneg _)).trans_eq ?_
        dsimp only [wm]; rw [show |η + (m : ℝ)| = |((-m : ℤ) : ℝ) - η| by rw [harg, abs_neg]]; ring
      have hsumm_shift : Summable wm :=
        (Equiv.neg ℤ).summable_iff.mpr (summable_shift_mul_bcsBumpChiHat η)
      have hsumm_lhs : Summable (fun m : ℤ ↦ ‖bcsBumpChiHat (η + (m : ℝ)) * g η (η + (m : ℝ))‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_bd (hsumm_shift.mul_left _)
      have htsum_bound :
          ‖∑' m : ℤ, bcsBumpChiHat (η + (m : ℝ)) * g η (η + (m : ℝ))‖ ≤
            (K * |η| * ‖ϕ‖ * ‖ψ‖) * S_sup := by
        have h1 := le_trans (norm_tsum_le_tsum_norm hsumm_lhs)
          (hsumm_lhs.tsum_le_tsum hg_bd (hsumm_shift.mul_left _))
        have hneg_tsum : (∑' x : ℤ, wm x) =
            ∑' m : ℤ, |(m : ℝ) - η| * ‖bcsBumpChiHat ((m : ℝ) - η)‖ :=
          (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ |(m : ℝ) - η| * ‖bcsBumpChiHat ((m : ℝ) - η)‖)
        rw [tsum_mul_left, hneg_tsum] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (le_ciSup bddAbove_shift_tsum_bcsBumpChiHat η) (by positivity))
      refine (mul_le_mul_of_nonneg_left htsum_bound (norm_nonneg _)).trans_eq (by ring)
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_abs_mul_bcsBumpChiHat.const_mul _)
        (Filter.Eventually.of_forall hpoint)).trans_eq
        (by rw [MeasureTheory.integral_const_mul]; dsimp only [M_rhs]; ring))
  rw [← (show M_rhs = K * chiMomentConst by dsimp only [M_rhs, chiMomentConst]; ring)]
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun ψ ↦ ?_
  change ‖(∑ j ∈ IX, Op j) ψ‖ ≤ M_rhs * ‖ψ‖
  have hsq : ‖(∑ j ∈ IX, Op j) ψ‖ ^ 2 ≤ M_rhs * ‖(∑ j ∈ IX, Op j) ψ‖ * ‖ψ‖ := by
    rw [← re_inner_self_eq_norm_sq]
    exact (le_trans (le_abs_self _) (RCLike.abs_re_le_norm _)).trans (hinner_bound _ _)
  by_contra! hlt
  nlinarith [lt_of_le_of_lt (mul_nonneg hM_nonneg (norm_nonneg ψ)) hlt]

/-! ### Double-Commutator and Squared-Commutator Bounds -/

private lemma norm_sum_doubleComm_locOpX_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ham : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ‖∑ j ∈ Finset.Icc (-locSupportBound A ℓ) (locSupportBound A ℓ),
      commOp (locOpX A ℓ j) (commOp Ham (locOpX A ℓ j))‖ ≤
      (4 * Real.pi ^ 2 * chiMomentConst) * (‖commOp A (commOp Ham A)‖ / ℓ ^ 2) := by
  let U : ℝ → H →L[ℂ] H := fun η ↦ unitaryExp A (-2 * Real.pi * η / ℓ)
  let L : Fin 4 → ℝ → (H →L[ℂ] H) := fun r η ↦
    match r with | 0 => U η ∘L Ham | 1 => -U η | 2 => -Ham | 3 => 1
  let R : Fin 4 → ℝ → (H →L[ℂ] H) := fun r η ↦
    match r with | 0 => 1 | 1 => Ham | 2 => U η | 3 => Ham ∘L U η
  have hU_cont : Continuous U := continuous_unitaryExp_neg_two_pi_div A ℓ
  have hL_cont : ∀ r, Continuous (L r) := fun r ↦ by fin_cases r <;> dsimp only [L] <;> fun_prop
  have hR_cont : ∀ r, Continuous (R r) := fun r ↦ by fin_cases r <;> dsimp only [R] <;> fun_prop
  have hL_bdd : ∀ r, ∃ CL, ∀ η, ‖L r η‖ ≤ CL := fun r ↦ ⟨‖Ham‖ + 1, fun η ↦ by
    have hn := norm_unitaryExp_le_one hA (-2 * Real.pi * η / ℓ)
    fin_cases r <;> dsimp only [L]
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg Ham])
    · rw [norm_neg]; linarith [norm_nonneg Ham]
    · rw [norm_neg]; linarith
    · exact ContinuousLinearMap.norm_id_le.trans (by linarith [norm_nonneg Ham])⟩
  have hR_bdd : ∀ r, ∃ CR, ∀ η, ‖R r η‖ ≤ CR := fun r ↦ ⟨‖Ham‖ + 1, fun η ↦ by
    have hn := norm_unitaryExp_le_one hA (-2 * Real.pi * η / ℓ)
    fin_cases r <;> dsimp only [R]
    · exact ContinuousLinearMap.norm_id_le.trans (by linarith [norm_nonneg Ham])
    · linarith
    · linarith [norm_nonneg Ham]
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg Ham])⟩
  have hker_id : ∀ (η : ℝ) (M : H →L[ℂ] H),
      (∑ r : Fin 4, L r η ∘L M ∘L R r η) = commOp (U η) (commOp Ham M) := fun η M ↦ by
    simp only [Fin.sum_univ_four, L, R, commOp]
    change (U η * Ham) * (1 * M * 1) + (-U η) * (M * Ham) + (-Ham) * (M * U η) +
        1 * (M * (Ham * U η)) = U η * (Ham * M - M * Ham) - (Ham * M - M * Ham) * U η
    noncomm_ring
  have hΦ_bound : ∀ η ξ : ℝ,
      ‖∑ r : Fin 4, L r η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R r η‖ ≤
        (4 * Real.pi ^ 2 * (‖commOp A (commOp Ham A)‖ / ℓ ^ 2)) * |η| * |ξ| := fun η ξ ↦ by
    rw [hker_id]
    refine (norm_commOp_unitaryExp_double_le Ham hA _ _).trans_eq ?_
    rw [abs_neg_two_pi_div hℓ, abs_pos_two_pi_div hℓ]; ring
  have hOp_eq : ∀ j : ℤ, commOp (locOpX A ℓ j) (commOp Ham (locOpX A ℓ j)) =
      ∫ η : ℝ,
        (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
          (∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η) := fun j ↦ by
    let T_clm : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
      { toFun := fun U ↦ commOp U (commOp Ham (locOpX A ℓ j))
        map_add' := fun _ _ ↦ by dsimp only [commOp]; ext v; simp [add_apply]; abel
        map_smul' := fun _ _ ↦ by dsimp only [commOp]; ext v; simp [smul_sub]
        cont := by dsimp only [commOp]; fun_prop }
    rw [show commOp (locOpX A ℓ j) (commOp Ham (locOpX A ℓ j)) = T_clm (locOpX A ℓ j) from rfl,
      clm_locOpX_eq_integral_neg hA hℓ T_clm j]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
      dsimp only [T_clm]
      rw [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hker_id])
  convert norm_sum_fourier_kernel_le hA hℓ L R hL_cont hR_cont hL_bdd hR_bdd
    (by positivity) hΦ_bound (fun j ↦ commOp (locOpX A ℓ j) (commOp Ham (locOpX A ℓ j))) hOp_eq
    using 1; ring

private lemma norm_sum_sqComm_locOpX_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ‖∑ j ∈ Finset.Icc (-locSupportBound A ℓ) (locSupportBound A ℓ),
      commOp B (locOpX A ℓ j) ∘L commOp B (locOpX A ℓ j)‖ ≤
      (4 * Real.pi ^ 2 * chiMomentConst) * (‖commOp B A‖ ^ 2 / ℓ ^ 2) := by
  let U : ℝ → H →L[ℂ] H := fun η ↦ unitaryExp A (-2 * Real.pi * η / ℓ)
  let L : Fin 4 → ℝ → (H →L[ℂ] H) := fun r η ↦
    match r with | 0 => commOp B (U η) ∘L B | 1 => -commOp B (U η) | 2 => 0 | 3 => 0
  let R : Fin 4 → ℝ → (H →L[ℂ] H) := fun r _ ↦
    match r with | 0 => 1 | 1 => B | 2 => 0 | 3 => 0
  have hU_cont : Continuous U := continuous_unitaryExp_neg_two_pi_div A ℓ
  have hcommU_cont : Continuous (fun η : ℝ ↦ commOp B (U η)) := by
    dsimp only [commOp]
    exact ((ContinuousLinearMap.compL ℂ H H H B).continuous.comp hU_cont).sub
      (((ContinuousLinearMap.compL ℂ H H H).flip B).continuous.comp hU_cont)
  have hL_cont : ∀ r, Continuous (L r) := fun r ↦ by fin_cases r <;> dsimp only [L] <;> fun_prop
  have hR_cont : ∀ r, Continuous (R r) := fun r ↦ by fin_cases r <;> dsimp only [R] <;> fun_prop
  have hcommU_bdd : ∀ η : ℝ, ‖commOp B (U η)‖ ≤ 2 * ‖B‖ := fun η ↦ by
    dsimp only [commOp]; have hn := norm_unitaryExp_le_one hA (-2 * Real.pi * η / ℓ)
    have h1 := le_trans (norm_sub_le (B ∘L U η) (U η ∘L B))
      (add_le_add (ContinuousLinearMap.opNorm_comp_le B (U η))
        (ContinuousLinearMap.opNorm_comp_le (U η) B))
    nlinarith [norm_nonneg B, norm_nonneg (U η)]
  have hL_bdd : ∀ r, ∃ CL, ∀ η, ‖L r η‖ ≤ CL := fun r ↦ ⟨2 * ‖B‖ * ‖B‖ + 2 * ‖B‖, fun η ↦ by
    have hb := hcommU_bdd η
    fin_cases r <;> dsimp only [L]
    · exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _) (by nlinarith [norm_nonneg B])
    · rw [norm_neg]; linarith [mul_nonneg (mul_nonneg zero_le_two (norm_nonneg B)) (norm_nonneg B)]
    · rw [norm_zero]; positivity
    · rw [norm_zero]; positivity⟩
  have hR_bdd : ∀ r, ∃ CR, ∀ η, ‖R r η‖ ≤ CR := fun r ↦ ⟨‖B‖ + 1, fun _ ↦ by
    fin_cases r <;> dsimp only [R]
    · exact le_trans ContinuousLinearMap.norm_id_le (by linarith [norm_nonneg B])
    · linarith
    · rw [norm_zero]; positivity
    · rw [norm_zero]; positivity⟩
  have hker_id : ∀ (η : ℝ) (M : H →L[ℂ] H),
      (∑ r : Fin 4, L r η ∘L M ∘L R r η) = commOp B (U η) ∘L commOp B M := fun η M ↦ by
    simp only [Fin.sum_univ_four, L, R, commOp]
    change (commOp B (U η) * B) * (1 * M * 1) + (-commOp B (U η)) * (M * B) + 0 + 0 =
      commOp B (U η) * (B * M - M * B)
    noncomm_ring
  have hΦ_bound : ∀ η ξ : ℝ,
      ‖∑ r : Fin 4, L r η ∘L unitaryExp A (2 * Real.pi * ξ / ℓ) ∘L R r η‖ ≤
        (4 * Real.pi ^ 2 * (‖commOp B A‖ ^ 2 / ℓ ^ 2)) * |η| * |ξ| := fun η ξ ↦ by
    rw [hker_id]
    have hb1 := norm_commOp_unitaryExp_le hA B (-2 * Real.pi * η / ℓ)
    have hb2 := norm_commOp_unitaryExp_le hA B (2 * Real.pi * ξ / ℓ)
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity))).trans_eq ?_
    rw [abs_neg_two_pi_div hℓ, abs_pos_two_pi_div hℓ]; ring
  have hOp_eq : ∀ j : ℤ, commOp B (locOpX A ℓ j) ∘L commOp B (locOpX A ℓ j) =
      ∫ η : ℝ,
        (bcsBumpChiHat η * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (j : ℂ))) •
          (∑ r : Fin 4, L r η ∘L locOpX A ℓ j ∘L R r η) := fun j ↦ by
    rw [show commOp B (locOpX A ℓ j) ∘L commOp B (locOpX A ℓ j) =
          leftCommRightCLM B (commOp B (locOpX A ℓ j)) (locOpX A ℓ j) from rfl,
      clm_locOpX_eq_integral_neg hA hℓ _ j]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
      dsimp only [leftCommRightCLM]
      rw [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hker_id])
  convert norm_sum_fourier_kernel_le hA hℓ L R hL_cont hR_cont hL_bdd hR_bdd
    (by positivity) hΦ_bound (fun j ↦ commOp B (locOpX A ℓ j) ∘L commOp B (locOpX A ℓ j)) hOp_eq
    using 1; ring

/-! ### Main Two-Variable IMS and Pair-Field Localization Theorems (Lemma 4.3) -/

private lemma ims_one_var_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ham : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∑ j ∈ Finset.Icc (-locSupportBound A ℓ) (locSupportBound A ℓ),
      locOpX A ℓ j ∘L Ham ∘L locOpX A ℓ j - Ham =
    (1 / 2 : ℂ) • ∑ j ∈ Finset.Icc (-locSupportBound A ℓ) (locSupportBound A ℓ),
      commOp (locOpX A ℓ j) (commOp Ham (locOpX A ℓ j)) := by
  let IA := Finset.Icc (-locSupportBound A ℓ) (locSupportBound A ℓ)
  change ∑ j ∈ IA, locOpX A ℓ j ∘L Ham ∘L locOpX A ℓ j - Ham =
    (1 / 2 : ℂ) • ∑ j ∈ IA, commOp (locOpX A ℓ j) (commOp Ham (locOpX A ℓ j))
  have h2 : (2 : ℂ) • (∑ j ∈ IA, locOpX A ℓ j ∘L Ham ∘L locOpX A ℓ j - Ham) =
      ∑ j ∈ IA, commOp (locOpX A ℓ j) (commOp Ham (locOpX A ℓ j)) := by
    ext v
    have hsum1 : ∑ j ∈ IA, locOpX A ℓ j (locOpX A ℓ j (Ham v)) = Ham v := by
      have h1 := congrArg (fun T : H →L[ℂ] H ↦ T (Ham v)) (sum_locOpX_sq_eq_one hA hℓ)
      simp only [sum_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1; exact h1
    have hsum2 : ∑ j ∈ IA, Ham (locOpX A ℓ j (locOpX A ℓ j v)) = Ham v := by
      have h1 := congrArg (fun T : H →L[ℂ] H ↦ Ham (T v)) (sum_locOpX_sq_eq_one hA hℓ)
      simp only [sum_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sum] at h1
      exact h1
    change (2 : ℂ) • ((∑ j ∈ IA, locOpX A ℓ j ∘L Ham ∘L locOpX A ℓ j) v - Ham v) =
      (∑ j ∈ IA, commOp (locOpX A ℓ j) (commOp Ham (locOpX A ℓ j))) v
    simp only [sum_apply, ContinuousLinearMap.comp_apply, commOp, sub_apply, two_smul, map_sub,
      Finset.sum_sub_distrib]
    rw [hsum1, hsum2]; module
  rw [← h2, smul_smul]; norm_num

private lemma ims_one_var_error_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ham : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ‖(1 / 2 : ℂ) • ∑ j ∈ Finset.Icc (-locSupportBound A ℓ) (locSupportBound A ℓ),
        commOp (locOpX A ℓ j) (commOp Ham (locOpX A ℓ j))‖ ≤
      (locConstChi / ℓ ^ 2) *
        ‖A ∘L (Ham ∘L A - A ∘L Ham) - (Ham ∘L A - A ∘L Ham) ∘L A‖ := by
  rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat]
  refine ((mul_le_mul_of_nonneg_left (norm_sum_doubleComm_locOpX_le Ham hA hℓ) (by norm_num)).trans
    ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right locConstChi_ims_bound (by positivity)))).trans_eq ?_
  dsimp only [commOp]; ring

private lemma sum_re_eq_re_sum (s : Finset ℤ) (f : ℤ → ℂ) :
    ∑ i ∈ s, RCLike.re (f i) = RCLike.re (∑ i ∈ s, f i) :=
  (map_sum RCLike.reLm f s).symm

/-- Two-variable IMS localization estimate (`eq:IMS-general` and `eq:Eloc-bound-general`,
Lemma 4.3): for self-adjoint operators $X, Y$, bounded operator $H$, and scale $\ell > 0$,
$$
  \left|\mathrm{Re}\langle\psi, H\psi\rangle -
    \sum_{j,k} \mathrm{Re}\langle A_{jk}\psi, H A_{jk}\psi\rangle\right|
  \le \frac{C_\chi}{\ell^2}
    \bigl(\|[X,[H,X]]\| + \|[Y,[H,Y]]\|\bigr)\|\psi\|^2.
$$ -/
theorem ims_localization_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ham : H →L[ℂ] H) {X Y : H →L[ℂ] H}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) {ℓ : ℝ} (hℓ : 0 < ℓ) (ψ : H) :
    |RCLike.re (inner ℂ ψ (Ham ψ)) -
      ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
        ∑ k ∈ Finset.Icc (-locSupportBound Y ℓ) (locSupportBound Y ℓ),
          RCLike.re (inner ℂ (locOpXY X Y ℓ j k ψ) (Ham (locOpXY X Y ℓ j k ψ)))| ≤
      (locConstChi / ℓ ^ 2) *
        (‖X ∘L (Ham ∘L X - X ∘L Ham) - (Ham ∘L X - X ∘L Ham) ∘L X‖ +
         ‖Y ∘L (Ham ∘L Y - Y ∘L Ham) - (Ham ∘L Y - Y ∘L Ham) ∘L Y‖) * ‖ψ‖ ^ 2 := by
  let IX := Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ)
  let IY := Finset.Icc (-locSupportBound Y ℓ) (locSupportBound Y ℓ)
  let EX := (1 / 2 : ℂ) • ∑ j ∈ IX, commOp (locOpX X ℓ j) (commOp Ham (locOpX X ℓ j))
  let EY := (1 / 2 : ℂ) • ∑ k ∈ IY, commOp (locOpY Y ℓ k) (commOp Ham (locOpY Y ℓ k))
  let S_EX : H →L[ℂ] H := ∑ k ∈ IY, locOpY Y ℓ k ∘L EX ∘L locOpY Y ℓ k
  let DX := ‖X ∘L (Ham ∘L X - X ∘L Ham) - (Ham ∘L X - X ∘L Ham) ∘L X‖
  let DY := ‖Y ∘L (Ham ∘L Y - Y ∘L Ham) - (Ham ∘L Y - Y ∘L Ham) ∘L Y‖
  have himsX : ∑ j ∈ IX, locOpX X ℓ j ∘L Ham ∘L locOpX X ℓ j - Ham = EX :=
    ims_one_var_identity Ham hX hℓ
  have himsY : ∑ k ∈ IY, locOpY Y ℓ k ∘L Ham ∘L locOpY Y ℓ k - Ham = EY :=
    ims_one_var_identity Ham hY hℓ
  have hsum_inner :
      ∑ j ∈ IX, ∑ k ∈ IY,
        RCLike.re (inner ℂ (locOpXY X Y ℓ j k ψ) (Ham (locOpXY X Y ℓ j k ψ))) =
      RCLike.re (inner ℂ ψ ((S_EX + ∑ k ∈ IY, locOpY Y ℓ k ∘L Ham ∘L locOpY Y ℓ k) ψ)) := by
    have hterm : ∀ j k : ℤ,
        RCLike.re (inner ℂ (locOpXY X Y ℓ j k ψ) (Ham (locOpXY X Y ℓ j k ψ))) =
        RCLike.re (inner ℂ ψ
          ((locOpY Y ℓ k ∘L (locOpX X ℓ j ∘L Ham ∘L locOpX X ℓ j) ∘L locOpY Y ℓ k) ψ)) :=
      fun j k ↦ by
        have hadjX : (locOpX X ℓ j).adjoint = locOpX X ℓ j := (isSelfAdjoint_locOpX X ℓ j).star_eq
        have hadjY : (locOpY Y ℓ k).adjoint = locOpY Y ℓ k := (isSelfAdjoint_locOpY Y ℓ k).star_eq
        rw [locOpXY_apply, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
          hadjX, hadjY]; rfl
    simp_rw [hterm, sum_re_eq_re_sum]
    congr 1
    have h_in : ∀ j ∈ IX, ∑ k ∈ IY, inner ℂ ψ
        ((locOpY Y ℓ k ∘L (locOpX X ℓ j ∘L Ham ∘L locOpX X ℓ j) ∘L locOpY Y ℓ k) ψ) =
        inner ℂ ψ ((∑ k ∈ IY, locOpY Y ℓ k ∘L (locOpX X ℓ j ∘L Ham ∘L locOpX X ℓ j) ∘L
          locOpY Y ℓ k) ψ) := fun j _ ↦ by rw [← inner_sum, ← sum_apply]
    have h_out : ∑ j ∈ IX, inner ℂ ψ
        ((∑ k ∈ IY, locOpY Y ℓ k ∘L (locOpX X ℓ j ∘L Ham ∘L locOpX X ℓ j) ∘L
          locOpY Y ℓ k) ψ) =
        inner ℂ ψ ((∑ j ∈ IX, ∑ k ∈ IY, locOpY Y ℓ k ∘L (locOpX X ℓ j ∘L Ham ∘L locOpX X ℓ j) ∘L
          locOpY Y ℓ k) ψ) := by rw [← inner_sum, ← sum_apply]
    rw [Finset.sum_congr rfl h_in, h_out]
    congr 2; dsimp only [S_EX]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpull : (∑ j ∈ IX, locOpY Y ℓ k ∘L (locOpX X ℓ j ∘L Ham ∘L locOpX X ℓ j) ∘L locOpY Y ℓ k) =
        locOpY Y ℓ k ∘L (∑ j ∈ IX, locOpX X ℓ j ∘L Ham ∘L locOpX X ℓ j) ∘L locOpY Y ℓ k := by
      ext v; simp [map_sum]
    rw [hpull, sub_eq_iff_eq_add.mp himsX,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have hY_sq_ψ : ∑ k ∈ IY, ‖locOpY Y ℓ k ψ‖ ^ 2 = ‖ψ‖ ^ 2 := sum_norm_locOpX_sq hY hℓ ψ
  have hconj_EX : ‖inner ℂ ψ (S_EX ψ)‖ ≤ ‖EX‖ * ‖ψ‖ ^ 2 := by
    dsimp only [S_EX]; rw [sum_apply, inner_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, hY_sq_ψ]))
    have hadj : (locOpY Y ℓ k).adjoint = locOpY Y ℓ k := (isSelfAdjoint_locOpY Y ℓ k).star_eq
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, hadj]
    have := norm_inner_clm_le (locOpY Y ℓ k ψ) (locOpY Y ℓ k ψ) EX
    nlinarith [norm_nonneg EX, norm_nonneg (locOpY Y ℓ k ψ)]
  have hEY_ψ : ‖inner ℂ ψ (EY ψ)‖ ≤ ‖EY‖ * ‖ψ‖ ^ 2 := by
    have := norm_inner_clm_le ψ ψ EY; nlinarith [norm_nonneg EY, norm_nonneg ψ]
  have hEX_norm : ‖EX‖ ≤ (locConstChi / ℓ ^ 2) * DX := ims_one_var_error_norm Ham hX hℓ
  have hEY_norm : ‖EY‖ ≤ (locConstChi / ℓ ^ 2) * DY := ims_one_var_error_norm Ham hY hℓ
  rw [hsum_inner]
  have hdiff : RCLike.re (inner ℂ ψ (Ham ψ)) -
      RCLike.re (inner ℂ ψ ((S_EX + ∑ k ∈ IY, locOpY Y ℓ k ∘L Ham ∘L locOpY Y ℓ k) ψ)) =
      -RCLike.re (inner ℂ ψ (S_EX ψ) + inner ℂ ψ (EY ψ)) := by
    simp only [sub_eq_iff_eq_add.mp himsY, add_apply, inner_add_right, map_add]; ring
  rw [hdiff, abs_neg]
  refine ((RCLike.abs_re_le_norm _).trans (norm_add_le _ _)).trans ?_
  exact (add_le_add hconj_EX hEY_ψ).trans ((by gcongr :
    ‖EX‖ * ‖ψ‖ ^ 2 + ‖EY‖ * ‖ψ‖ ^ 2 ≤
      ((locConstChi / ℓ ^ 2) * DX) * ‖ψ‖ ^ 2 + ((locConstChi / ℓ ^ 2) * DY) * ‖ψ‖ ^ 2).trans_eq
    (by ring))

/-- Collective pair-field localization estimate (`eq:Zlocal-general`, Lemma 4.3):
$$
  \sum_{j,k} \|(X + iY - (j + ik)\ell) A_{jk}\psi\|^2
  \le C_\chi\left(\ell^2 + \frac{\|[X,Y]\|^2}{\ell^2}\right)\|\psi\|^2.
$$ -/
theorem pairField_localization_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X Y : H →L[ℂ] H} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ψ : H) :
    ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
      ∑ k ∈ Finset.Icc (-locSupportBound Y ℓ) (locSupportBound Y ℓ),
        ‖((X + Complex.I • Y -
            (((j : ℂ) + Complex.I * (k : ℂ)) * (ℓ : ℂ)) • (1 : H →L[ℂ] H))
          (locOpXY X Y ℓ j k ψ))‖ ^ 2 ≤
      locConstChi * (ℓ ^ 2 + ‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2) * ‖ψ‖ ^ 2 := by
  let IX := Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ)
  let IY := Finset.Icc (-locSupportBound Y ℓ) (locSupportBound Y ℓ)
  let X_j : ℤ → H →L[ℂ] H := fun j ↦ X - (((j : ℝ) * ℓ : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  let Y_k : ℤ → H →L[ℂ] H := fun k ↦ Y - (((k : ℝ) * ℓ : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  let Z_jk : ℤ → ℤ → H →L[ℂ] H := fun j k ↦
    X + Complex.I • Y - (((j : ℂ) + Complex.I * (k : ℂ)) * (ℓ : ℂ)) • (1 : H →L[ℂ] H)
  let C2_op : H →L[ℂ] H := ∑ j ∈ IX, commOp Y (locOpX X ℓ j) ∘L commOp Y (locOpX X ℓ j)
  have hsq2 : ∀ u v : H, ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v ↦ by
    nlinarith [norm_add_le u v, sq_nonneg (‖u‖ - ‖v‖),
      norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]
  have hpoint_sq : ∀ j k : ℤ, ‖Z_jk j k (locOpXY X Y ℓ j k ψ)‖ ^ 2 ≤
      2 * ‖X_j j (locOpX X ℓ j (locOpY Y ℓ k ψ))‖ ^ 2 +
      4 * ‖locOpX X ℓ j (Y_k k (locOpY Y ℓ k ψ))‖ ^ 2 +
      4 * ‖commOp Y (locOpX X ℓ j) (locOpY Y ℓ k ψ)‖ ^ 2 := fun j k ↦ by
    let u1 := X_j j (locOpX X ℓ j (locOpY Y ℓ k ψ))
    let u2 := locOpX X ℓ j (Y_k k (locOpY Y ℓ k ψ))
    let u3 := commOp Y (locOpX X ℓ j) (locOpY Y ℓ k ψ)
    have hvec : Z_jk j k (locOpXY X Y ℓ j k ψ) = u1 + Complex.I • (u2 + u3) := by
      dsimp only [u1, u2, u3, Z_jk, X_j, Y_k, commOp]
      rw [locOpXY_apply, ContinuousLinearMap.comp_apply]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        one_apply_eq_self, map_sub, map_smul, smul_add, smul_sub, ← mul_smul,
        Complex.ofReal_mul, Complex.ofReal_intCast]
      module
    have h1 := hsq2 u1 (Complex.I • (u2 + u3))
    rw [norm_smul, Complex.norm_I, one_mul] at h1
    have h2 := hsq2 u2 u3
    rw [hvec]; linarith
  have hY_sq_ψ : ∑ k ∈ IY, ‖locOpY Y ℓ k ψ‖ ^ 2 = ‖ψ‖ ^ 2 := sum_norm_locOpX_sq hY hℓ ψ
  have hsum1 : ∑ j ∈ IX, ∑ k ∈ IY, ‖X_j j (locOpX X ℓ j (locOpY Y ℓ k ψ))‖ ^ 2 ≤
      ℓ ^ 2 * ‖ψ‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun k _ ↦ sum_norm_sub_smul_locOpX_sq_le hX hℓ _).trans_eq ?_
    rw [← Finset.mul_sum, hY_sq_ψ]
  have hsum2 : ∑ j ∈ IX, ∑ k ∈ IY, ‖locOpX X ℓ j (Y_k k (locOpY Y ℓ k ψ))‖ ^ 2 ≤
      ℓ ^ 2 * ‖ψ‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ ↦ sum_norm_locOpX_sq hX hℓ _]
    exact sum_norm_sub_smul_locOpX_sq_le hY hℓ ψ
  have hsum3 : ∑ j ∈ IX, ∑ k ∈ IY, ‖commOp Y (locOpX X ℓ j) (locOpY Y ℓ k ψ)‖ ^ 2 ≤
      (4 * Real.pi ^ 2 * chiMomentConst) * (‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2) * ‖ψ‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hop_norm : ‖C2_op‖ ≤ (4 * Real.pi ^ 2 * chiMomentConst) *
        (‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2) := by
      have h0 := norm_sum_sqComm_locOpX_le Y hX hℓ
      rwa [show ‖commOp Y X‖ = ‖X ∘L Y - Y ∘L X‖ by
        rw [show commOp Y X = -(X ∘L Y - Y ∘L X) from (neg_sub _ _).symm, norm_neg]] at h0
    have hinner_comm : ∀ ϕ : H, ∑ j ∈ IX, ‖commOp Y (locOpX X ℓ j) ϕ‖ ^ 2 ≤ ‖C2_op‖ * ‖ϕ‖ ^ 2 :=
      fun ϕ ↦ by
        have hterm_j : ∀ j : ℤ, ‖commOp Y (locOpX X ℓ j) ϕ‖ ^ 2 =
            -RCLike.re (inner ℂ ϕ ((commOp Y (locOpX X ℓ j) ∘L commOp Y (locOpX X ℓ j)) ϕ)) :=
          fun j ↦ by
            have hadjC : (commOp Y (locOpX X ℓ j)).adjoint = -commOp Y (locOpX X ℓ j) := by
              dsimp only [commOp]
              rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
                IsSelfAdjoint.adjoint_eq hY,
                IsSelfAdjoint.adjoint_eq (isSelfAdjoint_locOpX X ℓ j), neg_sub]
            rw [← re_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, hadjC,
              neg_apply, inner_neg_right, ContinuousLinearMap.comp_apply, map_neg]
        simp_rw [hterm_j]
        rw [Finset.sum_neg_distrib, sum_re_eq_re_sum, ← inner_sum, ← sum_apply]
        linarith [le_trans (neg_le_abs _) (RCLike.abs_re_le_norm (inner ℂ ϕ (C2_op ϕ))),
          norm_inner_clm_le ϕ ϕ C2_op, show ‖C2_op‖ * ‖ϕ‖ * ‖ϕ‖ = ‖C2_op‖ * ‖ϕ‖ ^ 2 by ring]
    refine ((Finset.sum_le_sum fun k _ ↦ hinner_comm _).trans_eq
      (by rw [← Finset.mul_sum, hY_sq_ψ])).trans ?_
    exact mul_le_mul_of_nonneg_right hop_norm (sq_nonneg _)
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ IX) ↦
    Finset.sum_le_sum fun k (_ : k ∈ IY) ↦ hpoint_sq j k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  change ∑ j ∈ IX, ∑ k ∈ IY, ‖Z_jk j k (locOpXY X Y ℓ j k ψ)‖ ^ 2 ≤ _
  have hcomb : ∑ j ∈ IX, ∑ k ∈ IY, ‖Z_jk j k (locOpXY X Y ℓ j k ψ)‖ ^ 2 ≤
      6 * (ℓ ^ 2 * ‖ψ‖ ^ 2) + (16 * Real.pi ^ 2 * chiMomentConst) *
        ((‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2) * ‖ψ‖ ^ 2) := by
    linarith [hsum_le, hsum1, hsum2, hsum3]
  refine hcomb.trans ((add_le_add
    (mul_le_mul_of_nonneg_right six_le_locConstChi (by positivity))
    (mul_le_mul_of_nonneg_right locConstChi_pair_bound (by positivity))).trans_eq (by ring))

end Papers.arxiv_2609_04060
