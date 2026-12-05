module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Data.Finset.MultiIndex
public import Papers.arxiv_2609_29605.PrelimBase

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.InfiniteSum
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Borel Transform and Sharp Polydisc of Holomorphy (`arXiv:2609.29605v1`)

Formalization of the Borel transform and its sharp polydisc of holomorphy from Puyu Zeng,
*"A summation rule for the four-coupling beta function of four-dimensional nonplanar Euclidean
scalar $\varphi^{4}$ theory under factorial coefficient bounds, and a domain on which the summed
beta function is well defined"* (`arXiv:2609.29605v1`), re-exporting `PrelimBase`, under standard
Lean axioms:

- **Borel transform and open polydisc**: `borelTransform`, `polydisc`,
  `borelTransform_summable_norm`, `borelTransform_summable`,
  `borelTransform_tendstoUniformlyOn_compact`, `borelTransform_seq_tendstoUniformlyOn_compact`.
- **Holomorphy and order-2 vanishing**: `borelTransform_analyticOnNhd`,
  `borelTransform_differentiableOn`, `fderiv_borelTransform_zero`,
  `borelTransform_vanishes_order_two`.
- **Pointwise and radial bounds and boundary sharpness**: `norm_borelTransform_le`,
  `norm_borelTransform_radial_le`, `norm_borelTransform_le_sq`, `singleAxisPoleBeta`,
  `borelTransform_singleAxisPoleBeta`, `tendsto_norm_borelTransform_singleAxisPoleBeta_atTop`,
  `borelTransform_polydisc_sharp`.
-/

@[expose] public section

open Filter Finset Metric Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_29605

section MajorantTails

/-- Generating function identity $\sum_{q \ge 0} (q + 1)^3 t^q = \Lambda(t)$ for $0 \le t < 1$. -/
theorem hasSum_lambdaMajorant {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    HasSum (fun q : ℕ ↦ ((q + 1 : ℝ) ^ 3) * t ^ q) (lambdaMajorant t) := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht₀]
  have h3 := hasSum_choose_mul_geometric_of_norm_lt_one 3 hnorm
  have h2 : HasSum (fun q : ℕ ↦ ((Nat.choose (q + 2) 3 : ℕ) : ℝ) * t ^ q)
      (t * (1 / (1 - t) ^ 4)) := by
    have hstep : HasSum (fun n : ℕ ↦ ((Nat.choose (n + 1 + 2) 3 : ℕ) : ℝ) * t ^ (n + 1))
        (t * (1 / (1 - t) ^ 4)) :=
      (h3.mul_left t).congr_fun fun n ↦ by simp [add_assoc, pow_succ']; ring
    have h := (hasSum_nat_add_iff 1 (f := fun q : ℕ ↦
      ((Nat.choose (q + 2) 3 : ℕ) : ℝ) * t ^ q)).mp hstep
    simpa [show Nat.choose 2 3 = 0 by decide] using h
  have h1 : HasSum (fun q : ℕ ↦ ((Nat.choose (q + 1) 3 : ℕ) : ℝ) * t ^ q)
      (t ^ 2 * (1 / (1 - t) ^ 4)) := by
    have hstep : HasSum (fun n : ℕ ↦ ((Nat.choose (n + 2 + 1) 3 : ℕ) : ℝ) * t ^ (n + 2))
        (t ^ 2 * (1 / (1 - t) ^ 4)) :=
      (h3.mul_left (t ^ 2)).congr_fun fun n ↦ by simp [add_assoc, pow_add]; ring
    have h := (hasSum_nat_add_iff 2 (f := fun q : ℕ ↦
      ((Nat.choose (q + 1) 3 : ℕ) : ℝ) * t ^ q)).mp hstep
    have hrange0 : (∑ i ∈ Finset.range 2, ((Nat.choose (i + 1) 3 : ℕ) : ℝ) * t ^ i) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [show Nat.choose 1 3 = 0 by decide, show Nat.choose 2 3 = 0 by decide]
    rwa [hrange0, add_zero] at h
  have hcomb := (h3.add (h2.mul_left 4)).add h1
  have hsum_eq : 1 / (1 - t) ^ (3 + 1) + 4 * (t * (1 / (1 - t) ^ 4)) +
      t ^ 2 * (1 / (1 - t) ^ 4) = lambdaMajorant t := by rw [lambdaMajorant_def]; ring
  rw [hsum_eq] at hcomb
  refine hcomb.congr_fun fun q ↦ ?_
  have hc (m : ℕ) : (6 : ℝ) * ((Nat.choose m 3 : ℕ) : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    have hnat : 6 * Nat.choose m 3 = Nat.descFactorial m 3 := by
      simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose m 3).symm
    rcases lt_or_ge m 2 with hm | hm
    · rcases lt_or_ge m 1 with hm0 | hm1
      · obtain rfl : m = 0 := by omega
        norm_num
      · obtain rfl : m = 1 := by omega
        simp [show Nat.choose 1 3 = 0 by decide]
    · have hdesc : Nat.descFactorial m 3 = m * (m - 1) * (m - 2) := by
        simp [Nat.descFactorial_succ, mul_assoc]; ring
      have hcast : ((6 * Nat.choose m 3 : ℕ) : ℝ) = ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by
        exact_mod_cast (hnat.trans hdesc)
      push_cast [hm, Nat.le_of_lt (by omega : 1 < m)] at hcast
      exact hcast
  have hc3 := hc (q + 3); have hc2 := hc (q + 2); have hc1 := hc (q + 1)
  push_cast at hc3 hc2 hc1
  have hpoly : ((q + 1 : ℝ) ^ 3) =
      ((Nat.choose (q + 3) 3 : ℕ) : ℝ) + 4 * ((Nat.choose (q + 2) 3 : ℕ) : ℝ) +
        ((Nat.choose (q + 1) 3 : ℕ) : ℝ) := by linarith
  rw [hpoly]; ring

/-- Generating function identity $\sum_{q \ge 0} (q + 2) \binom{q + 5}{3} t^{q + 1} = G(t)$ for
$0 \le t < 1$. -/
theorem hasSum_gMajorant_nat {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    HasSum (fun q : ℕ ↦ ((q + 2 : ℕ) : ℝ) * (Nat.choose (q + 5) 3 : ℝ) * t ^ (q + 1))
      (gMajorant t) := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht₀]
  have h4 := hasSum_choose_mul_geometric_of_norm_lt_one 4 hnorm
  have h4_eq : 1 / (1 - t) ^ (4 + 1) = (1 / (1 - t) ^ 5 - 1) +
      ∑ i ∈ Finset.range 1, ((Nat.choose (i + 4) 4 : ℕ) : ℝ) * t ^ i := by
    rw [Finset.sum_range_one]; simp
  have hshift := (hasSum_nat_add_iff 1 (f := fun n : ℕ ↦
    ((Nat.choose (n + 4) 4 : ℕ) : ℝ) * t ^ n)).mpr (h4_eq ▸ h4)
  have h4' : HasSum (fun q : ℕ ↦ (4 : ℝ) * ((Nat.choose (q + 5) 4 : ℕ) : ℝ) * t ^ (q + 1))
      (gMajorant t) := by
    have hmul := hshift.mul_left 4
    rw [show 4 * (1 / (1 - t) ^ 5 - 1) = gMajorant t by rw [gMajorant_def, one_div, inv_pow]]
      at hmul
    exact hmul.congr_fun fun q ↦ by simp [add_assoc, mul_assoc]
  refine h4'.congr_fun fun q ↦ ?_
  congr 1
  have hnat : 4 * Nat.choose (q + 5) 4 = (q + 2) * Nat.choose (q + 5) 3 := by
    have h1 : 24 * Nat.choose (q + 5) 4 = Nat.descFactorial (q + 5) 4 := by
      simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose (q + 5) 4).symm
    have h2 : 6 * Nat.choose (q + 5) 3 = Nat.descFactorial (q + 5) 3 := by
      simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose (q + 5) 3).symm
    have h3 : Nat.descFactorial (q + 5) 4 = (q + 2) * Nat.descFactorial (q + 5) 3 := by
      rw [Nat.descFactorial_succ, show q + 5 - 3 = q + 2 by omega, mul_comm]
    nlinarith
  exact_mod_cast hnat.symm

/-- Generating function identity $\sum_{p \ge 2} p \binom{p+3}{3} t^{p-1} = G(t)$ for
$0 \le t < 1$. -/
theorem hasSum_gMajorant {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    HasSum (fun p : {p : ℕ // 2 ≤ p} ↦ (p.1 : ℝ) * (Nat.choose (p.1 + 3) 3 : ℝ) * t ^ (p.1 - 1))
      (gMajorant t) := by
  let g : {p : ℕ // 2 ≤ p} → ℝ :=
    fun p ↦ (p.1 : ℝ) * (Nat.choose (p.1 + 3) 3 : ℝ) * t ^ (p.1 - 1)
  let e : ℕ ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun q ↦ ⟨q + 2, by omega⟩, invFun := fun p ↦ p.1 - 2
      left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  exact (e.hasSum_iff (f := g)).mp
    ((hasSum_gMajorant_nat ht₀ ht₁).congr_fun fun q ↦ by dsimp [g, e])

/-- Binomial inequality $\binom{N + q + 4}{3} \le \binom{N + 4}{3} (1 + q)^3$ for $N, q \ge 0$. -/
theorem choose_add_four_le (N q : ℕ) :
    Nat.choose (N + q + 4) 3 ≤ Nat.choose (N + 4) 3 * (1 + q) ^ 3 := by
  have hc (m : ℕ) : 6 * Nat.choose (m + 2) 3 = (m + 2) * (m + 1) * m := by
    have h1 : 6 * Nat.choose (m + 2) 3 = Nat.descFactorial (m + 2) 3 := by
      simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3).symm
    have h2 : Nat.descFactorial (m + 2) 3 = (m + 2) * (m + 1) * m := by
      simp [Nat.descFactorial_succ, mul_assoc]; ring
    exact h1.trans h2
  have hL : 6 * Nat.choose (N + q + 4) 3 = (N + q + 4) * (N + q + 3) * (N + q + 2) := by
    simpa [Nat.add_assoc] using hc (N + q + 2)
  have hR : 6 * (Nat.choose (N + 4) 3 * (1 + q) ^ 3) =
      ((N + 4) * (1 + q)) * ((N + 3) * (1 + q)) * ((N + 2) * (1 + q)) := by
    have h4 : (N + 4) * (N + 3) * (N + 2) = 6 * Nat.choose (N + 4) 3 := (hc (N + 2)).symm
    calc
      6 * (Nat.choose (N + 4) 3 * (1 + q) ^ 3) = (6 * Nat.choose (N + 4) 3) * (1 + q) ^ 3 := by ring
      _ = ((N + 4) * (N + 3) * (N + 2)) * (1 + q) ^ 3 := by rw [← h4]
      _ = ((N + 4) * (1 + q)) * ((N + 3) * (1 + q)) * ((N + 2) * (1 + q)) := by ring
  have hmul : 6 * Nat.choose (N + q + 4) 3 ≤ 6 * (Nat.choose (N + 4) 3 * (1 + q) ^ 3) := by
    rw [hL, hR]; exact Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith) (by nlinarith)) (by nlinarith)
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

/-- Summability of the tail series $\sum_{p > N} \binom{p+3}{3} w^{p-1}$ for $0 \le w < 1$. -/
theorem summable_choose_add_three_mul_pow_gt (N : ℕ) {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    Summable (fun p : {p : ℕ // N < p} ↦ (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) := by
  let g : {p : ℕ // N < p} → ℝ := fun p ↦ (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)
  let e : ℕ ≃ {p : ℕ // N < p} :=
    { toFun := fun q ↦ ⟨N + 1 + q, by omega⟩, invFun := fun p ↦ p.1 - (N + 1)
      left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  have hmaj := (hasSum_lambdaMajorant hw₀ hw₁).summable.mul_left
    ((Nat.choose (N + 4) 3 : ℝ) * w ^ N)
  refine (e.summable_iff (f := g)).mp (Summable.of_nonneg_of_le
    (fun q ↦ by dsimp [g, e]; positivity) (fun q ↦ ?_) hmaj)
  dsimp [g, e]
  rw [show N + 1 + q - 1 = N + q by omega, show N + 1 + q + 3 = N + q + 4 by omega, pow_add]
  have hch : (Nat.choose (N + q + 4) 3 : ℝ) ≤ (Nat.choose (N + 4) 3 : ℝ) * ((q : ℝ) + 1) ^ 3 := by
    simpa [add_comm] using (show (Nat.choose (N + q + 4) 3 : ℝ) ≤
      (Nat.choose (N + 4) 3 : ℝ) * (1 + (q : ℝ)) ^ 3 by exact_mod_cast choose_add_four_le N q)
  have hwn : 0 ≤ w ^ N * w ^ q := mul_nonneg (pow_nonneg hw₀ N) (pow_nonneg hw₀ q)
  calc
    (Nat.choose (N + q + 4) 3 : ℝ) * (w ^ N * w ^ q)
        ≤ ((Nat.choose (N + 4) 3 : ℝ) * ((q : ℝ) + 1) ^ 3) * (w ^ N * w ^ q) :=
          mul_le_mul_of_nonneg_right hch hwn
    _ = ((Nat.choose (N + 4) 3 : ℝ) * w ^ N) * (((q + 1 : ℝ) ^ 3) * w ^ q) := by ring

/-- Tail bound $\sum_{p > N} \binom{p+3}{3} w^{p-1} \le \binom{N+4}{3} \Lambda(t) w^N$ for
$N \ge 0$ and $0 \le w \le t < 1$. -/
theorem sum_choose_add_three_mul_pow_le (N : ℕ) {w t : ℝ}
    (hw₀ : 0 ≤ w) (hwt : w ≤ t) (ht₁ : t < 1) :
    (∑' p : {p : ℕ // N < p}, (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) ≤
      (Nat.choose (N + 4) 3 : ℝ) * lambdaMajorant t * w ^ N := by
  let g : {p : ℕ // N < p} → ℝ := fun p ↦ (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)
  let e : ℕ ≃ {p : ℕ // N < p} :=
    { toFun := fun q ↦ ⟨N + 1 + q, by omega⟩, invFun := fun p ↦ p.1 - (N + 1)
      left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  have ht₀ : 0 ≤ t := hw₀.trans hwt
  have hs_w : Summable (g ∘ e) :=
    (e.summable_iff (f := g)).mpr (summable_choose_add_three_mul_pow_gt N hw₀ (hwt.trans_lt ht₁))
  have hs_t := (hasSum_lambdaMajorant ht₀ ht₁).mul_left ((Nat.choose (N + 4) 3 : ℝ) * w ^ N)
  change (∑' p : {p : ℕ // N < p}, g p) ≤ _
  rw [← e.tsum_eq g, mul_right_comm, ← hs_t.tsum_eq]
  refine hs_w.tsum_le_tsum (fun q ↦ ?_) hs_t.summable
  dsimp [g, e]
  rw [show N + 1 + q - 1 = N + q by omega, show N + 1 + q + 3 = N + q + 4 by omega, pow_add]
  have hch : (Nat.choose (N + q + 4) 3 : ℝ) ≤ (Nat.choose (N + 4) 3 : ℝ) * ((q : ℝ) + 1) ^ 3 := by
    simpa [add_comm] using (show (Nat.choose (N + q + 4) 3 : ℝ) ≤
      (Nat.choose (N + 4) 3 : ℝ) * (1 + (q : ℝ)) ^ 3 by exact_mod_cast choose_add_four_le N q)
  have hpow : w ^ q ≤ t ^ q := pow_le_pow_left₀ hw₀ hwt q
  have hqnn : (0 : ℝ) ≤ (Nat.choose (N + 4) 3 : ℝ) * ((q : ℝ) + 1) ^ 3 := by positivity
  calc
    (Nat.choose (N + q + 4) 3 : ℝ) * (w ^ N * w ^ q)
        ≤ ((Nat.choose (N + 4) 3 : ℝ) * ((q : ℝ) + 1) ^ 3) * (w ^ N * t ^ q) :=
          mul_le_mul hch (mul_le_mul_of_nonneg_left hpow (pow_nonneg hw₀ N))
            (mul_nonneg (pow_nonneg hw₀ N) (pow_nonneg hw₀ q)) hqnn
    _ = ((Nat.choose (N + 4) 3 : ℝ) * w ^ N) * (((q + 1 : ℝ) ^ 3) * t ^ q) := by ring

/-- Finite-interval tail bound $\sum_{p = N + 1}^{M} \binom{p+3}{3} w^{p-1} \le
\binom{N+4}{3} \Lambda(t) w^N$ for $0 \le w \le t < 1$. -/
theorem sum_Ioc_choose_add_three_mul_pow_le (N M : ℕ) {w t : ℝ}
    (hw₀ : 0 ≤ w) (hwt : w ≤ t) (ht₁ : t < 1) :
    (∑ p ∈ Finset.Ioc N M, (Nat.choose (p + 3) 3 : ℝ) * w ^ (p - 1)) ≤
      (Nat.choose (N + 4) 3 : ℝ) * lambdaMajorant t * w ^ N := by
  have hs := summable_choose_add_three_mul_pow_gt N hw₀ (hwt.trans_lt ht₁)
  let s : Finset {p : ℕ // N < p} :=
    (Finset.Ioc N M).attach.image fun p ↦ ⟨p.1, (Finset.mem_Ioc.mp p.2).1⟩
  have hsum_eq : (∑ p ∈ Finset.Ioc N M, (Nat.choose (p + 3) 3 : ℝ) * w ^ (p - 1)) =
      ∑ p ∈ s, (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1) :=
    Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_Ioc.mp hp).1⟩)
      (fun p hp ↦ Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun p hp ↦ by obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨q, hq, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  exact (hs.sum_le_tsum s fun _ _ ↦ by positivity).trans
    (sum_choose_add_three_mul_pow_le N hw₀ hwt ht₁)

/-- Specialization of `sum_choose_add_three_mul_pow_le` at $N = 1$:
$\sum_{p \ge 2} \binom{p+3}{3} w^{p-1} \le 10 \Lambda(t) w$ for $0 \le w \le t < 1$. -/
theorem sum_choose_add_three_mul_pow_one_le {w t : ℝ}
    (hw₀ : 0 ≤ w) (hwt : w ≤ t) (ht₁ : t < 1) :
    (∑' p : {p : ℕ // 2 ≤ p}, (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) ≤
      10 * lambdaMajorant t * w := by
  let g : {p : ℕ // 2 ≤ p} → ℝ := fun p ↦ (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)
  let e : {p : ℕ // 1 < p} ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun p ↦ ⟨p.1, by omega⟩, invFun := fun p ↦ ⟨p.1, by omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  change (∑' p : {p : ℕ // 2 ≤ p}, g p) ≤ _
  rw [← e.tsum_eq g]
  have h := sum_choose_add_three_mul_pow_le 1 hw₀ hwt ht₁; norm_num at h; exact h

end MajorantTails

section BorelTransform

/-- The Borel transform $\widehat{B}(\mathbf{z}) = \sum_{p \ge 2} \frac{b_p(\mathbf{z})}{(p - 1)!}$
of the formal beta-function series. -/
noncomputable def borelTransform (β : MultiIndex 4 → ℝ) (z : Fin 4 → ℂ) : ℂ :=
  ∑' p : {p : ℕ // 2 ≤ p}, homogPart β p.1 z / ((p.1 - 1).factorial : ℂ)

/-- Definitional unfolding of `borelTransform`. -/
theorem borelTransform_def (β : MultiIndex 4 → ℝ) (z : Fin 4 → ℂ) :
    borelTransform β z =
      ∑' p : {p : ℕ // 2 ≤ p}, homogPart β p.1 z / ((p.1 - 1).factorial : ℂ) := rfl

/-- At the origin $0 \in \mathbb{C}^4$, `borelTransform β 0 = 0`. -/
@[simp, grind =]
theorem borelTransform_zero (β : MultiIndex 4 → ℝ) : borelTransform β 0 = 0 := by
  rw [borelTransform_def]
  have hzero : (fun p : {p : ℕ // 2 ≤ p} ↦ homogPart β p.1 0 / ((p.1 - 1).factorial : ℂ)) = 0 :=
    funext fun p ↦ by rw [Pi.zero_apply, homogPart_zero_of_pos β (by omega), zero_div]
  rw [hzero]; exact tsum_zero

/-- The open polydisc $\Pi_C = \{\mathbf{z} \in \mathbb{C}^4 : \|\mathbf{z}\|_\infty < 1 / C\}$. -/
noncomputable def polydisc (C : ℝ) : Set (Fin 4 → ℂ) := Metric.ball 0 (1 / C)

/-- Definitional unfolding of `polydisc`. -/
theorem polydisc_def (C : ℝ) : polydisc C = Metric.ball 0 (1 / C) := rfl

/-- Membership characterization $\mathbf{z} \in \Pi_C \iff \|\mathbf{z}\|_\infty < 1 / C$. -/
@[simp, grind =]
theorem mem_polydisc_iff {C : ℝ} {z : Fin 4 → ℂ} : z ∈ polydisc C ↔ ‖z‖ < 1 / C :=
  mem_ball_zero_iff

/-- Coordinatewise membership characterization of `polydisc C` for $C > 0$. -/
theorem mem_polydisc_iff_forall {C : ℝ} (hC : 0 < C) {z : Fin 4 → ℂ} :
    z ∈ polydisc C ↔ ∀ i : Fin 4, ‖z i‖ < 1 / C := by
  rw [mem_polydisc_iff]
  have h1C : 0 < 1 / C := div_pos one_pos hC
  let r : ℝ≥0 := ⟨1 / C, h1C.le⟩
  have hr : (0 : ℝ≥0) < r := h1C
  rw [Pi.norm_def, show (1 / C : ℝ) = (r : ℝ) from rfl, NNReal.coe_lt_coe, Finset.sup_lt_iff hr]
  simp [← NNReal.coe_lt_coe]

/-- `polydisc C` is open in $\mathbb{C}^4$. -/
theorem isOpen_polydisc (C : ℝ) : IsOpen (polydisc C) := Metric.isOpen_ball

/-- The origin belongs to `polydisc C` when $C > 0$. -/
theorem zero_mem_polydisc {C : ℝ} (hC : 0 < C) : (0 : Fin 4 → ℂ) ∈ polydisc C :=
  mem_polydisc_iff.mpr (by simpa using div_pos one_pos hC)

private lemma summable_choose_ge_two {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦ (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) := by
  let g : {p : ℕ // 2 ≤ p} → ℝ := fun p ↦ (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)
  let e : {p : ℕ // 1 < p} ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun p ↦ ⟨p.1, by omega⟩, invFun := fun p ↦ ⟨p.1, by omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  exact (e.summable_iff (f := g)).mp
    ((summable_choose_add_three_mul_pow_gt 1 hw₀ hw₁).congr fun _ ↦ rfl)

private lemma norm_borelTerm_le_choose {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) {p : ℕ} (hp : 2 ≤ p) {z : Fin 4 → ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖homogPart β p z / ((p - 1).factorial : ℂ)‖ ≤
      r * ((Nat.choose (p + 3) 3 : ℝ) * (C * r) ^ (p - 1)) := by
  rw [norm_div, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < ((p - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ hfac_pos]
  have h1 := norm_homogPart_le hβ hp z
  have hfac_nn : 0 ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) := adm_factor_nonneg hβ hp
  have hpow : r ^ p = r * r ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  calc
    ‖homogPart β p z‖
        ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) * (Nat.choose (p + 3) 3 : ℝ) * ‖z‖ ^ p := h1
    _ ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) * (Nat.choose (p + 3) 3 : ℝ) * r ^ p := by gcongr
    _ = r * ((Nat.choose (p + 3) 3 : ℝ) * (C * r) ^ (p - 1)) * ((p - 1).factorial : ℝ) := by
        rw [hpow, mul_pow]; ring

/-- Absolute summability of the series defining `borelTransform β z` on `polydisc C`. -/
theorem borelTransform_summable_norm {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {z : Fin 4 → ℂ} (hz : z ∈ polydisc C) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦
      ‖homogPart β p.1 z / ((p.1 - 1).factorial : ℂ)‖) := by
  have hCr : C * ‖z‖ < 1 := (lt_div_iff₀' hC).mp (mem_polydisc_iff.mp hz)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ norm_borelTerm_le_choose hβ p.2 le_rfl)
    ((summable_choose_ge_two (mul_nonneg hC.le (norm_nonneg z)) hCr).mul_left ‖z‖)

/-- Summability of the series defining `borelTransform β z` on `polydisc C`. -/
theorem borelTransform_summable {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {z : Fin 4 → ℂ} (hz : z ∈ polydisc C) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦ homogPart β p.1 z / ((p.1 - 1).factorial : ℂ)) :=
  (borelTransform_summable_norm hC hβ hz).of_norm

/-- Uniform convergence of finite partial sums of `borelTransform β` on compact subsets of
`polydisc C`. -/
theorem borelTransform_tendstoUniformlyOn_compact {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {K : Set (Fin 4 → ℂ)} (hK : IsCompact K) (hKC : K ⊆ polydisc C) :
    TendstoUniformlyOn
      (fun (A : Finset {p : ℕ // 2 ≤ p}) (z : Fin 4 → ℂ) ↦
        ∑ p ∈ A, homogPart β p.1 z / ((p.1 - 1).factorial : ℂ))
      (borelTransform β) Filter.atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hCr1 : C * ‖z₀‖ < 1 := (lt_div_iff₀' hC).mp (mem_polydisc_iff.mp (hKC hz₀K))
  have hmaj := (summable_choose_ge_two (mul_nonneg hC.le (norm_nonneg z₀)) hCr1).mul_left ‖z₀‖
  exact (tendstoUniformlyOn_tsum hmaj fun p z hz ↦
    norm_borelTerm_le_choose hβ p.2 (mem_closedBall_zero_iff.mp hz)).mono
    (fun z hz ↦ mem_closedBall_zero_iff.mpr (hz₀max hz))

/-- Uniform convergence of sequential partial sums $\sum_{p=2}^N \frac{b_p(\mathbf{z})}{(p-1)!}$
of `borelTransform β` on compact subsets of `polydisc C`. -/
theorem borelTransform_seq_tendstoUniformlyOn_compact {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {K : Set (Fin 4 → ℂ)} (hK : IsCompact K) (hKC : K ⊆ polydisc C) :
    TendstoUniformlyOn
      (fun (N : ℕ) (z : Fin 4 → ℂ) ↦
        ∑ p ∈ Finset.Icc 2 N, homogPart β p z / ((p - 1).factorial : ℂ))
      (borelTransform β) Filter.atTop K := by
  let s : ℕ → Finset {p : ℕ // 2 ≤ p} :=
    fun N ↦ (Finset.Icc 2 N).attach.image fun p ↦ ⟨p.1, (Finset.mem_Icc.mp p.2).1⟩
  have hs_tend : Filter.Tendsto s Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro A; refine ⟨A.sup Subtype.val, fun N hN p hp ↦ ?_⟩
    exact Finset.mem_image.mpr
      ⟨⟨p.1, Finset.mem_Icc.mpr ⟨p.2, (Finset.le_sup hp).trans hN⟩⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hcomp : TendstoUniformlyOn (fun (N : ℕ) (z : Fin 4 → ℂ) ↦
      ∑ p ∈ s N, homogPart β p.1 z / ((p.1 - 1).factorial : ℂ))
      (borelTransform β) Filter.atTop K :=
    fun u hu ↦ hs_tend.eventually (borelTransform_tendstoUniformlyOn_compact hC hβ hK hKC u hu)
  refine hcomp.congr (Filter.Eventually.of_forall fun N z _ ↦ ?_); symm
  exact Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_Icc.mp hp).1⟩)
    (fun p hp ↦ Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun p hp ↦ by obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨q, hq, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma continuous_finset_coord_prod {d : ℕ} (m : MultiIndex d)
    (s : Finset (Fin m.degree)) :
    Continuous (fun v : Fin m.degree → Fin d → ℂ ↦ ∏ k ∈ s, v k (m.coordFun k)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact ((continuous_apply (m.coordFun a) :
      Continuous fun u : Fin d → ℂ ↦ u (m.coordFun a)).comp (continuous_apply a)).mul ih

private noncomputable def monomialCLM {d : ℕ} (m : MultiIndex d) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m.degree ↦ Fin d → ℂ) ℂ where
  toFun v := ∏ k : Fin m.degree, v k (m.coordFun k)
  map_update_add' v k x y := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self, Pi.add_apply]
    have hcongr (u : Fin d → ℂ) :
        (∏ j ∈ Finset.univ.erase k, Function.update v k u j (m.coordFun j)) =
          ∏ j ∈ Finset.univ.erase k, v j (m.coordFun j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcongr (x + y), hcongr x, hcongr y, add_mul]
  map_update_smul' v k c x := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hcongr (u : Fin d → ℂ) :
        (∏ j ∈ Finset.univ.erase k, Function.update v k u j (m.coordFun j)) =
          ∏ j ∈ Finset.univ.erase k, v j (m.coordFun j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcongr (c • x), hcongr x, mul_assoc]
  cont := continuous_finset_coord_prod m Finset.univ

private lemma norm_monomialCLM_le {d : ℕ} (m : MultiIndex d) : ‖monomialCLM m‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ ?_
  rw [one_mul]; change ‖∏ k : Fin m.degree, v k (m.coordFun k)‖ ≤ ∏ k : Fin m.degree, ‖v k‖
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦
    norm_le_pi_norm (v k) (m.coordFun k)

private lemma norm_domDomCongr_le {m n : ℕ} (e : Fin n ≃ Fin m)
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ Fin 4 → ℂ) ℂ) :
    ‖ContinuousMultilinearMap.domDomCongr e L‖ ≤ ‖L‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun v ↦ ?_
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  exact (ContinuousMultilinearMap.le_opNorm L _).trans_eq
    (congrArg (‖L‖ * ·) (e.prod_comp fun k ↦ ‖v k‖))

private lemma monomialCLM_diag {d : ℕ} (m : MultiIndex d) (z : Fin d → ℂ) :
    monomialCLM m (fun _ ↦ z) = MultiIndex.monomial z m := by
  change (∏ k : Fin m.degree, z (m.coordFun k)) = MultiIndex.monomial z m
  let e := Equiv.sigmaFiberEquiv m.coordFun
  rw [← e.prod_comp, Fintype.prod_sigma, MultiIndex.monomial_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hfiber : (∏ k : {k : Fin m.degree // m.coordFun k = j}, z (m.coordFun (e ⟨j, k⟩))) =
      ∏ _ : {k : Fin m.degree // m.coordFun k = j}, z j :=
    Finset.prod_congr rfl fun k _ ↦ by have hk : m.coordFun (e ⟨j, k⟩) = j := k.2; rw [hk]
  simpa [e, MultiIndex.card_coordFun_eq] using hfiber

private noncomputable def borelTermCLM (β : MultiIndex 4 → ℝ) (p : {p : ℕ // 2 ≤ p}) :
    ContinuousMultilinearMap ℂ (fun _ : Fin p.1 ↦ Fin 4 → ℂ) ℂ :=
  ∑ m ∈ (multiIndexDegFinset p.1).attach,
    ((β m.1 / ((p.1 - 1).factorial : ℝ) : ℝ) : ℂ) •
      (ContinuousMultilinearMap.domDomCongr
        (finCongr (mem_multiIndexDegFinset_iff.mp m.2)) (monomialCLM m.1))

private lemma borelTermCLM_diag (β : MultiIndex 4 → ℝ) (p : {p : ℕ // 2 ≤ p}) (z : Fin 4 → ℂ) :
    borelTermCLM β p (fun _ ↦ z) = homogPart β p.1 z / ((p.1 - 1).factorial : ℂ) := by
  rw [borelTermCLM, sum_apply, homogPart_def, Finset.sum_div]
  simp only [smul_apply, ContinuousMultilinearMap.domDomCongr_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_natCast]
  rw [Finset.sum_attach (multiIndexDegFinset p.1) (fun m ↦
    ((β m : ℂ) / ((p.1 - 1).factorial : ℂ)) * monomialCLM m (fun _ ↦ z))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [monomialCLM_diag]; ring

private lemma norm_borelTermCLM_le {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) (p : {p : ℕ // 2 ≤ p}) :
    ‖borelTermCLM β p‖ ≤ (Nat.choose (p.1 + 3) 3 : ℝ) * C ^ (p.1 - 1) := by
  rw [borelTermCLM]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ m ∈ (multiIndexDegFinset p.1).attach,
        ‖((β m.1 / ((p.1 - 1).factorial : ℝ) : ℝ) : ℂ) •
          (ContinuousMultilinearMap.domDomCongr
            (finCongr (mem_multiIndexDegFinset_iff.mp m.2)) (monomialCLM m.1))‖
        ≤ ∑ _ ∈ (multiIndexDegFinset p.1).attach, C ^ (p.1 - 1) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have hnorm_dom : ‖ContinuousMultilinearMap.domDomCongr
              (finCongr (mem_multiIndexDegFinset_iff.mp m.2)) (monomialCLM m.1)‖ ≤ 1 :=
            (norm_domDomCongr_le _ _).trans (norm_monomialCLM_le m.1)
          have hfac_pos : (0 : ℝ) < ((p.1 - 1).factorial : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hcoeff : |β m.1 / ((p.1 - 1).factorial : ℝ)| ≤ C ^ (p.1 - 1) := by
            rw [abs_div, abs_of_pos hfac_pos, div_le_iff₀' hfac_pos]
            have hm_deg : MultiIndex.degree m.1 = p.1 := mem_multiIndexDegFinset_iff.mp m.2
            simpa [hm_deg] using hβ m.1 (hm_deg.symm ▸ p.2)
          calc
            |β m.1 / ((p.1 - 1).factorial : ℝ)| *
                ‖ContinuousMultilinearMap.domDomCongr
                  (finCongr (mem_multiIndexDegFinset_iff.mp m.2)) (monomialCLM m.1)‖
                ≤ C ^ (p.1 - 1) * 1 := mul_le_mul hcoeff hnorm_dom (norm_nonneg _)
                  ((abs_nonneg _).trans hcoeff)
            _ = C ^ (p.1 - 1) := mul_one _
    _ = (Nat.choose (p.1 + 3) 3 : ℝ) * C ^ (p.1 - 1) := by
          rw [Finset.sum_const, Finset.card_attach, card_multiIndexDegFinset, nsmul_eq_mul]

private noncomputable def borelTermSeries (β : MultiIndex 4 → ℝ) (p : {p : ℕ // 2 ≤ p}) :
    FormalMultilinearSeries ℂ (Fin 4 → ℂ) ℂ
  | k => if h : k = p.1 then
      ContinuousMultilinearMap.domDomCongr (finCongr h).symm (borelTermCLM β p) else 0

private lemma borelTermSeries_hasFPowerSeriesOnBall (β : MultiIndex 4 → ℝ)
    (p : {p : ℕ // 2 ≤ p}) {r : ℝ≥0} (hr : 0 < r) :
    HasFPowerSeriesOnBall
      (fun z ↦ homogPart β p.1 z / ((p.1 - 1).factorial : ℂ))
      (borelTermSeries β p) 0 r := by
  have hrad : (r : ℝ≥0∞) ≤ (borelTermSeries β p).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    refine summable_of_ne_finset_zero (s := {p.1}) fun k hk ↦ ?_
    simp [borelTermSeries, Finset.mem_singleton.not.mp hk]
  refine ⟨hrad, ENNReal.coe_pos.mpr hr, fun {y} _ ↦ ?_⟩
  rw [zero_add, ← borelTermCLM_diag]
  refine (hasSum_ite_eq p.1 (borelTermCLM β p (fun _ ↦ y))).congr_fun fun k ↦ ?_
  by_cases hk : k = p.1
  · subst hk; simp [borelTermSeries]
  · simp [borelTermSeries, hk]

private lemma borelTransform_hasFPowerSeriesOnBall {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {r : ℝ≥0}
    (hr₀ : 0 < r) (hrC : (r : ℝ) < 1 / C) :
    HasFPowerSeriesOnBall (borelTransform β)
      (fun k ↦ ∑' p : {p : ℕ // 2 ≤ p}, borelTermSeries β p k) 0 r := by
  have hCr : C * (r : ℝ) < 1 := (lt_div_iff₀' hC).mp hrC
  have hsub : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ ‖borelTermCLM β p‖ * (r : ℝ) ^ p.1) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
      ((summable_choose_ge_two (mul_nonneg hC.le r.2) hCr).mul_left (r : ℝ))
    have hpow : (r : ℝ) ^ p.1 = (r : ℝ) * (r : ℝ) ^ (p.1 - 1) := by
      conv_lhs => rw [show p.1 = (p.1 - 1) + 1 by omega, pow_succ']
    calc
      ‖borelTermCLM β p‖ * (r : ℝ) ^ p.1
          ≤ ((Nat.choose (p.1 + 3) 3 : ℝ) * C ^ (p.1 - 1)) * (r : ℝ) ^ p.1 :=
            mul_le_mul_of_nonneg_right (norm_borelTermCLM_le hβ p) (by positivity)
      _ = (r : ℝ) * ((Nat.choose (p.1 + 3) 3 : ℝ) * (C * (r : ℝ)) ^ (p.1 - 1)) := by
            rw [hpow, mul_pow]; ring
  let ι : {p : ℕ // 2 ≤ p} → ℕ × {p : ℕ // 2 ≤ p} := fun p ↦ (p.1, p)
  have hι : Function.Injective ι := fun _ _ h ↦ (Prod.mk.inj h).2
  let F : ℕ × {p : ℕ // 2 ≤ p} → ℝ :=
    fun ki ↦ if ki.1 = ki.2.1 then ‖borelTermCLM β ki.2‖ * (r : ℝ) ^ ki.2.1 else 0
  have hF : Summable F := by
    refine (hι.summable_iff fun ki hki ↦ ?_).mp (hsub.congr fun p ↦ by simp [F, ι])
    simp only [F]; split_ifs with h
    · exact absurd ⟨ki.2, Prod.ext h.symm rfl⟩ hki
    · rfl
  have hprod : Summable (fun ki : ℕ × {p : ℕ // 2 ≤ p} ↦
      ‖borelTermSeries β ki.2 ki.1‖ * (r : ℝ) ^ ki.1) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ki ↦ ?_) hF
    dsimp [F, borelTermSeries]; split_ifs with h
    · rw [congrArg (fun k : ℕ ↦ (r : ℝ) ^ k) h]
      exact mul_le_mul_of_nonneg_right (norm_domDomCongr_le _ _) (by positivity)
    · simp
  exact TauCeti.hasFPowerSeriesOnBall_tsum hr₀
    (fun p ↦ borelTermSeries_hasFPowerSeriesOnBall β p hr₀) hprod

/-- Complex analyticity of `borelTransform β` on `polydisc C`. -/
theorem borelTransform_analyticOnNhd {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    AnalyticOnNhd ℂ (borelTransform β) (polydisc C) := by
  intro z hz; rw [mem_polydisc_iff] at hz
  let rVal : ℝ := (‖z‖ + 1 / C) / 2
  have hr₀ : 0 < rVal := by have h1C : 0 < 1 / C := div_pos one_pos hC; dsimp [rVal]; positivity
  let r : ℝ≥0 := ⟨rVal, hr₀.le⟩
  have hrC : (r : ℝ) < 1 / C := by change rVal < 1 / C; dsimp [rVal]; linarith
  have hfps := borelTransform_hasFPowerSeriesOnBall hC hβ hr₀ hrC
  have hmem : z ∈ Metric.eball (0 : Fin 4 → ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]
    change ‖z‖ < rVal; dsimp [rVal]; linarith
  exact DifferentiableOn.analyticAt_of_finiteDimensional hfps.differentiableOn
    (Metric.isOpen_eball.mem_nhds hmem)

/-- Complex differentiability of `borelTransform β` on `polydisc C`. -/
theorem borelTransform_differentiableOn {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    DifferentiableOn ℂ (borelTransform β) (polydisc C) :=
  (borelTransform_analyticOnNhd hC hβ).differentiableOn

/-- Vanishing of the first Fréchet derivative of `borelTransform β` at $0 \in \mathbb{C}^4$. -/
theorem fderiv_borelTransform_zero {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    fderiv ℂ (borelTransform β) 0 = 0 := by
  let rVal : ℝ := 1 / (2 * C)
  have hr₀ : 0 < rVal := by dsimp [rVal]; positivity
  let r : ℝ≥0 := ⟨rVal, hr₀.le⟩
  have hrC : (r : ℝ) < 1 / C := by
    change rVal < 1 / C; dsimp [rVal]; rw [div_lt_div_iff₀ (by positivity) hC]; linarith
  rw [(borelTransform_hasFPowerSeriesOnBall hC hβ hr₀ hrC).hasFPowerSeriesAt.hasFDerivAt.fderiv]
  have hp1 : (∑' p : {p : ℕ // 2 ≤ p}, borelTermSeries β p 1) = 0 := by
    have hzero : (fun p : {p : ℕ // 2 ≤ p} ↦ borelTermSeries β p 1) = 0 :=
      funext fun p ↦ by simp [borelTermSeries, show (1 : ℕ) ≠ p.1 by omega]
    rw [hzero]; exact tsum_zero
  rw [hp1, map_zero]

/-- Pointwise Borel transform bound on `polydisc C`:
$\|\widehat{B}(\mathbf{z})\| \le \frac{1}{C} \left(\prod_{i=0}^{3} \frac{1}{1 - C \|z_i\|} -
1 - C \|\mathbf{z}\|_1\right)$. -/
theorem norm_borelTransform_le {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {z : Fin 4 → ℂ} (hz : z ∈ polydisc C) :
    ‖borelTransform β z‖ ≤
      (1 / C) * ((∏ i : Fin 4, (1 - C * ‖z i‖)⁻¹) - 1 - C * l1Norm z) := by
  let y : Fin 4 → ℝ := fun i ↦ ‖z i‖
  have hy : ∀ i, 0 ≤ y i := fun i ↦ norm_nonneg (z i)
  have hynorm : ‖y‖ < 1 / C := by
    have heq : ‖y‖ = ‖z‖ := by simp [y, Pi.norm_def]
    rwa [heq, ← mem_polydisc_iff]
  have hg := hasSum_completeHomog_mul_pow hy hC.le ((lt_div_iff₀ hC).mp hynorm)
  let g : ℕ → ℝ := fun p ↦ Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p * C ^ p
  have hsplit : ∑ i ∈ Finset.range 2, g i + ∑' q : ℕ, g (q + 2) =
      ∏ i : Fin 4, (1 - y i * C)⁻¹ := by
    rw [← hg.tsum_eq]; exact hg.summable.sum_add_tsum_nat_add 2
  have hrange2 : ∑ i ∈ Finset.range 2, g i = 1 + C * l1Norm z := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [g, Finset.completeHomog_zero, pow_zero, mul_one, Finset.completeHomog_one,
      pow_one, l1Norm_def, y]; ring
  let f : {p : ℕ // 2 ≤ p} → ℝ :=
    fun p ↦ C ^ (p.1 - 1) * Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p.1
  let e : ℕ ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun q ↦ ⟨q + 2, by omega⟩, invFun := fun p ↦ p.1 - 2
      left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  have hfe (q : ℕ) : (f ∘ e) q = C⁻¹ * g (q + 2) := by
    dsimp [f, e, g]; rw [pow_succ']; field_simp [hC.ne']; ring
  have htsum_tail : (∑' p : {p : ℕ // 2 ≤ p}, f p) = C⁻¹ * ∑' q : ℕ, g (q + 2) := by
    rw [← e.tsum_eq f, ← tsum_mul_left]; exact tsum_congr hfe
  have hmaj_sum : Summable f :=
    (e.summable_iff (f := f)).mp
      (((summable_nat_add_iff 2).mpr hg.summable).mul_left C⁻¹ |>.congr fun q ↦ (hfe q).symm)
  have hle : ‖borelTransform β z‖ ≤ ∑' p : {p : ℕ // 2 ≤ p}, f p := by
    refine (norm_tsum_le_tsum_norm (borelTransform_summable_norm hC hβ hz)).trans ?_
    refine (borelTransform_summable_norm hC hβ hz).tsum_le_tsum (fun p ↦ ?_) hmaj_sum
    rw [norm_div, Complex.norm_natCast,
      div_le_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos _) : (0 : ℝ) < _), ← mul_assoc]
    exact norm_homogPart_le_completeHomog hβ p.2 z
  rw [htsum_tail] at hle
  have htail_eq : (∑' q : ℕ, g (q + 2)) = (∏ i : Fin 4, (1 - C * ‖z i‖)⁻¹) - 1 - C * l1Norm z := by
    have hprod_eq : (∏ i : Fin 4, (1 - y i * C)⁻¹) = ∏ i : Fin 4, (1 - C * ‖z i‖)⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦ by dsimp [y]; rw [mul_comm]
    linarith
  rw [htail_eq, ← one_div] at hle; exact hle

private lemma norm_borelTransform_le_of_mul_le {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (z : Fin 4 → ℂ) {t : ℝ} (ht₁ : t < 1) (hzt : C * ‖z‖ ≤ t) :
    ‖borelTransform β z‖ ≤ 10 * lambdaMajorant t * C * ‖z‖ ^ 2 := by
  have hz_poly : z ∈ polydisc C := by
    rw [mem_polydisc_iff, lt_div_iff₀' hC]; exact hzt.trans_lt ht₁
  let w : ℝ := C * ‖z‖
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hmaj := (summable_choose_ge_two hw₀ (hzt.trans_lt ht₁)).mul_left ‖z‖
  have hle : ‖borelTransform β z‖ ≤
      ∑' p : {p : ℕ // 2 ≤ p}, ‖z‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) :=
    (norm_tsum_le_tsum_norm (borelTransform_summable_norm hC hβ hz_poly)).trans
      ((borelTransform_summable_norm hC hβ hz_poly).tsum_le_tsum
        (fun p ↦ norm_borelTerm_le_choose hβ p.2 le_rfl) hmaj)
  rw [tsum_mul_left] at hle
  calc
    ‖borelTransform β z‖
        ≤ ‖z‖ * ∑' p : {p : ℕ // 2 ≤ p}, (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1) := hle
    _ ≤ ‖z‖ * (10 * lambdaMajorant t * w) :=
        mul_le_mul_of_nonneg_left (sum_choose_add_three_mul_pow_one_le hw₀ hzt ht₁) (norm_nonneg z)
    _ = 10 * lambdaMajorant t * C * ‖z‖ ^ 2 := by dsimp [w]; ring

/-- Radial Borel transform bound: for $\mathbf{c} \in \mathbb{R}^4$, $\tau \in \mathbb{C}$, and
$0 \le t < 1$ with $C \|\mathbf{c}\|_\infty |\tau| \le t$,
$\|\widehat{B}(\tau \mathbf{c})\| \le 10 \Lambda(t) C \|\mathbf{c}\|_\infty^2 |\tau|^2$. -/
theorem norm_borelTransform_radial_le {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) (τ : ℂ) {t : ℝ} (_ : 0 ≤ t) (ht₁ : t < 1)
    (hτ : C * ‖c‖ * ‖τ‖ ≤ t) :
    ‖borelTransform β (τ • ofRealPi c)‖ ≤
      10 * lambdaMajorant t * C * ‖c‖ ^ 2 * ‖τ‖ ^ 2 := by
  have hznorm : ‖τ • ofRealPi c‖ = ‖c‖ * ‖τ‖ := by rw [norm_smul, norm_ofRealPi, mul_comm]
  have h := norm_borelTransform_le_of_mul_le hC hβ (τ • ofRealPi c) ht₁
    (by rw [hznorm, ← mul_assoc]; exact hτ)
  rw [hznorm] at h; linarith [show (‖c‖ * ‖τ‖) ^ 2 = ‖c‖ ^ 2 * ‖τ‖ ^ 2 by ring]

/-- Quadratic vanishing bound $\|\widehat{B}(\mathbf{z})\| \le 520 C \|\mathbf{z}\|_\infty^2$ on
$\|\mathbf{z}\|_\infty \le \frac{1}{2C}$. -/
theorem norm_borelTransform_le_sq {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {z : Fin 4 → ℂ} (hz : ‖z‖ ≤ 1 / (2 * C)) :
    ‖borelTransform β z‖ ≤ 520 * C * ‖z‖ ^ 2 := by
  have hzt : C * ‖z‖ ≤ 1 / 2 := by rw [← le_div_iff₀' hC]; exact hz.trans_eq (by ring)
  have h := norm_borelTransform_le_of_mul_le hC hβ z (by norm_num : (1 / 2 : ℝ) < 1) hzt
  rw [show lambdaMajorant (1 / 2) = 52 by norm_num [lambdaMajorant_def]] at h; linarith

/-- `borelTransform β` vanishes to order $2$ at the origin: $\widehat{B}(0) = 0$,
$D\widehat{B}(0) = 0$, and $\widehat{B}(\mathbf{z}) = O(\|\mathbf{z}\|^2)$ as $\mathbf{z} \to 0$. -/
theorem borelTransform_vanishes_order_two {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    borelTransform β 0 = 0 ∧ fderiv ℂ (borelTransform β) 0 = 0 ∧
      (borelTransform β =O[𝓝 (0 : Fin 4 → ℂ)] fun z ↦ ‖z‖ ^ 2) := by
  refine ⟨borelTransform_zero β, fderiv_borelTransform_zero hC hβ,
    Asymptotics.isBigO_iff.mpr ⟨520 * C, ?_⟩⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : Fin 4 → ℂ) (by positivity : 0 < 1 / (2 * C))]
    with z hz
  rw [mem_closedBall_zero_iff] at hz
  simpa [Real.norm_of_nonneg (sq_nonneg ‖z‖)] using norm_borelTransform_le_sq hC hβ hz

/-- Explicit admissible coefficient family $\beta(\mathbf{m}) = (p - 1)! \, C^{p - 1}$ when
$\mathbf{m} = p e_0$ ($p \ge 2$) and $0$ otherwise, realizing a simple pole at $z_0 = 1 / C$. -/
def singleAxisPoleBeta (C : ℝ) (m : MultiIndex 4) : ℝ :=
  if 2 ≤ m.degree ∧ m = Pi.single 0 m.degree then
    ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1)
  else 0

/-- Definitional unfolding of `singleAxisPoleBeta`. -/
theorem singleAxisPoleBeta_def (C : ℝ) (m : MultiIndex 4) :
    singleAxisPoleBeta C m =
      if 2 ≤ m.degree ∧ m = Pi.single 0 m.degree then
        ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1)
      else 0 := rfl

/-- Evaluation of `singleAxisPoleBeta C` on $p e_0$ for $p \ge 2$. -/
@[simp, grind =]
theorem singleAxisPoleBeta_single (C : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    singleAxisPoleBeta C (Pi.single 0 p) = ((p - 1).factorial : ℝ) * C ^ (p - 1) := by
  simp [singleAxisPoleBeta_def, hp]

/-- `singleAxisPoleBeta C` is admissible for any $C \ge 0$. -/
theorem isAdmissibleCoeff_singleAxisPoleBeta {C : ℝ} (hC : 0 ≤ C) :
    IsAdmissibleCoeff C (singleAxisPoleBeta C) := fun m _ ↦ by
  rw [singleAxisPoleBeta_def]; split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · simp only [abs_zero]; positivity

/-- Exact evaluation of `borelTransform (singleAxisPoleBeta C) z` on `polydisc C`:
$\widehat{B}(\mathbf{z}) = \frac{C z_0^2}{1 - C z_0}$. -/
theorem borelTransform_singleAxisPoleBeta {C : ℝ} (hC : 0 < C)
    {z : Fin 4 → ℂ} (hz : z ∈ polydisc C) :
    borelTransform (singleAxisPoleBeta C) z = (C : ℂ) * z 0 ^ 2 / (1 - (C : ℂ) * z 0) := by
  rw [borelTransform_def]
  have hterm (p : {p : ℕ // 2 ≤ p}) :
      homogPart (singleAxisPoleBeta C) p.1 z / ((p.1 - 1).factorial : ℂ) =
        ((C : ℂ) * z 0 ^ 2) * ((C : ℂ) * z 0) ^ (p.1 - 2) := by
    rw [homogPart_def, Finset.sum_eq_single (Pi.single 0 p.1)]
    · rw [singleAxisPoleBeta_single C p.2, MultiIndex.monomial_single]
      have hfac_ne : ((p.1 - 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpowC : (C : ℂ) ^ (p.1 - 1) = (C : ℂ) * (C : ℂ) ^ (p.1 - 2) := by
        conv_lhs => rw [show p.1 - 1 = (p.1 - 2) + 1 by omega, pow_succ']
      have hpowz : z 0 ^ p.1 = z 0 ^ 2 * z 0 ^ (p.1 - 2) := by
        rw [← pow_add, show 2 + (p.1 - 2) = p.1 by omega]
      push_cast; rw [hpowC, hpowz]; field_simp [hfac_ne]; ring
    · intro m hm hne
      have hm_deg : MultiIndex.degree m = p.1 := mem_multiIndexDegFinset_iff.mp hm
      have hnot : ¬ (2 ≤ MultiIndex.degree m ∧ m = Pi.single 0 (MultiIndex.degree m)) := by
        rintro ⟨_, h⟩; apply hne; simpa [hm_deg] using h
      simp [singleAxisPoleBeta_def, hnot]
    · intro hmem
      exact absurd (mem_multiIndexDegFinset_iff.mpr (MultiIndex.degree_single 0 p.1)) hmem
  simp_rw [hterm]
  let g : {p : ℕ // 2 ≤ p} → ℂ := fun p ↦ ((C : ℂ) * z 0 ^ 2) * ((C : ℂ) * z 0) ^ (p.1 - 2)
  let e : ℕ ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun q ↦ ⟨q + 2, by omega⟩, invFun := fun p ↦ p.1 - 2
      left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  have hnorm : ‖(C : ℂ) * z 0‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le, ← lt_div_iff₀' hC]
    exact (mem_polydisc_iff_forall hC).mp hz 0
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left ((C : ℂ) * z 0 ^ 2)
  change (∑' p : {p : ℕ // 2 ≤ p}, g p) = _
  rw [← e.tsum_eq g, div_eq_mul_inv, ← hgeom.tsum_eq]; exact tsum_congr fun q ↦ by simp [g, e]

private lemma norm_smul_single0 {r C : ℝ} (hr₀ : 0 ≤ r) (hC : 0 < C) :
    ‖(((r / C : ℝ) : ℂ) • Pi.single 0 (1 : ℂ) : Fin 4 → ℂ)‖ = r / C := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr₀ hC.le)]
  have hunit : ‖(Pi.single 0 (1 : ℂ) : Fin 4 → ℂ)‖ = 1 :=
    le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by by_cases hi : i = 0 <;> simp [hi])
      (by simpa using norm_le_pi_norm (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) 0)
  rw [hunit, mul_one]

/-- Radial blow-up of `borelTransform (singleAxisPoleBeta C)` as $\mathbf{z}$ approaches the
boundary point $(1 / C) e_0$ from inside `polydisc C`. -/
theorem tendsto_norm_borelTransform_singleAxisPoleBeta_atTop {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto
      (fun r : ℝ ↦ ‖borelTransform (singleAxisPoleBeta C)
        (((r / C : ℝ) : ℂ) • Pi.single 0 (1 : ℂ))‖)
      (𝓝[<] 1) Filter.atTop := by
  have hev : (fun r : ℝ ↦ ‖borelTransform (singleAxisPoleBeta C)
      (((r / C : ℝ) : ℂ) • Pi.single 0 (1 : ℂ))‖) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ r ^ 2 / (C * (1 - r)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    let z : Fin 4 → ℂ := ((r / C : ℝ) : ℂ) • Pi.single 0 (1 : ℂ)
    have hz_poly : z ∈ polydisc C := by
      rw [mem_polydisc_iff, norm_smul_single0 hr.1.le hC]; exact div_lt_div_of_pos_right hr.2 hC
    rw [borelTransform_singleAxisPoleBeta hC hz_poly, show z 0 = ((r / C : ℝ) : ℂ) by simp [z]]
    have hval : (C : ℂ) * ((r / C : ℝ) : ℂ) ^ 2 / (1 - (C : ℂ) * ((r / C : ℝ) : ℂ)) =
        ((r ^ 2 / (C * (1 - r)) : ℝ) : ℂ) := by push_cast; field_simp [hC.ne']
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg r)
      (mul_nonneg hC.le (sub_nonneg.mpr hr.2.le)))]
  rw [tendsto_congr' hev]
  have hnum : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (nhds 1) := by
    simpa using (continuous_pow 2).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hden0 : Filter.Tendsto (fun r : ℝ ↦ C * (1 - r)) (𝓝[<] 1) (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ C * (1 - r)) (𝓝 1) (nhds (C * (1 - 1))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto
    simpa using h1.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hden_pos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < C * (1 - r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr; exact mul_pos hC (sub_pos.mpr hr)
  simpa [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_one
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hden0, hden_pos⟩))

/-- Sharpness of the polydisc radius $1/C$: `singleAxisPoleBeta C` is admissible, has Borel
transform $\frac{C z_0^2}{1 - C z_0}$ on `polydisc C`, and admits no continuous (hence no
complex-differentiable or analytic) extension across the boundary point $(1/C) e_0$. -/
theorem borelTransform_polydisc_sharp {C : ℝ} (hC : 0 < C) :
    IsAdmissibleCoeff C (singleAxisPoleBeta C) ∧
      (∀ z ∈ polydisc C,
        borelTransform (singleAxisPoleBeta C) z = (C : ℂ) * z 0 ^ 2 / (1 - (C : ℂ) * z 0)) ∧
      ¬ ∃ f : (Fin 4 → ℂ) → ℂ,
        ContinuousAt f (((1 / C : ℝ) : ℂ) • Pi.single 0 (1 : ℂ)) ∧
          Set.EqOn f (borelTransform (singleAxisPoleBeta C)) (polydisc C) := by
  refine ⟨isAdmissibleCoeff_singleAxisPoleBeta hC.le,
    fun z hz ↦ borelTransform_singleAxisPoleBeta hC hz, ?_⟩
  rintro ⟨f, hf_cont, hf_eq⟩
  let w₀ : Fin 4 → ℂ := ((1 / C : ℝ) : ℂ) • Pi.single 0 (1 : ℂ)
  let γ : ℝ → Fin 4 → ℂ := fun r ↦ ((r / C : ℝ) : ℂ) • Pi.single 0 (1 : ℂ)
  have hγ_tend : Filter.Tendsto γ (𝓝[<] 1) (nhds w₀) :=
    ((Complex.continuous_ofReal.comp (continuous_id.div_const C)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).smul_const (Pi.single 0 (1 : ℂ))
  have hnorm_lim : Filter.Tendsto (fun r : ℝ ↦ ‖f (γ r)‖) (𝓝[<] 1) (nhds ‖f w₀‖) :=
    (hf_cont.norm.tendsto).comp hγ_tend
  have hev_eq : (fun r : ℝ ↦ ‖f (γ r)‖) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ ‖borelTransform (singleAxisPoleBeta C) (γ r)‖ := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    have hmem : γ r ∈ polydisc C := by
      rw [mem_polydisc_iff, norm_smul_single0 hr.1.le hC]; exact div_lt_div_of_pos_right hr.2 hC
    rw [hf_eq hmem]
  exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim
    ((tendsto_norm_borelTransform_singleAxisPoleBeta_atTop hC).congr' hev_eq.symm)

end BorelTransform

end Papers.arxiv_2609_29605
