module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles", arXiv:2607.22211,
   https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Saturation, Learning-Profile Optimization, and Monotone Evaluation Cost

Formalization of the exponential saturation model, closed-form sojourn under saturation, worked
bottleneck example, $m \to \infty$ limit, non-monotone learning profiles and optimal memory depth,
bias--variance profile model, adaptive-depth comparison, and evaluation-cost monotonicity.

## Main declarations

- **Saturation**: `satProb`, `tailProd`, `satTransientTerm`, `satTailWeight`, `satSojournSeries`,
  `satSaving`, `satSojournSeries_eq`, `satTransientTerm_le`, `satTailWeight_le`,
  `satTailWeight_lift_le_exp`, `sum_satProb_range_eq`, `satTailWeight_le_exp`,
  `tendsto_satTailWeight_zero`, `tendsto_satSojournSeries`, `inv_lt_tsum_tailProd`,
  `satSojournSeries_not_tendsto_inv_pInf`, `satSaving_nonneg`, `satSaving_mono`.
- **Example & limits**: `bottleneckQ`, `bottleneckP`, `bottleneck_table_bounds`,
  `tendsto_sum_inv_one_sub_pow`, `inv_satProb_eq`, `tendsto_inv_satProb`.
- **Non-monotone profiles**: `profileLift`, `profileSurvProd`, `profileExitTime`,
  `profileExitTime_eq_tsum`, `profileExitTime_succ_sub`, `profileExitTime_succ_lt_iff`,
  `profileExitTime_succ_eq_iff`, `profileExitTime_succ_gt_iff`, `firstPeakDepth`,
  `IsSinglePeakedUnimodal`, `firstPeakDepth_isGlobalMin`, `firstPeakDepth_isStrictGlobalMin`,
  `profileExitTime_antitoneOn_of_monotoneOn`, `firstPeakDepth_eq_top_of_strictMonoOn`,
  `exists_monotone_firstPeakDepth_ne_top`, `rawBiasVarProfile`, `biasVarProfile`,
  `biasVarProfile_unimodal_of_lt`, `biasVarProfile_antitoneOn_of_le`,
  `biasVarProfile_eq_satProb_of_zero`, `nmExample_firstPeakDepth`,
  `sum_profileExitTime_adaptive_le`, `sum_profileExitTime_adaptive_lt_of_no_common_min`,
  `sum_profileExitTime_adaptive_lt_of_unique_mins`,
  `exists_biasVar_tied_peak_equal_adaptive_vs_fixed`.
- **Evaluation cost**: `evalCost`, `evalCost_one`, `evalCost_mono`, `evalCost_strictMono`,
  `evalCost_one_le`.

## Source correspondence & errata

Source `paper-FINAL-for-SubmissionArxiv.tex`: `def:sat` (1248–1255),
`prop:sojourn-sat` (1263–1312), `ex:bottleneck` (1320–1361), `thm:limit` (1389–1401),
`cor:bottleneck` (1408–1426), `thm:nm-margin` (1697–1738), `cor:nm-recover` (1740–1747),
`prop:nm-biasvar` (1758–1785), `tab:nm-example` (1787–1820), `cor:nm-adaptive` (1830–1848),
`thm:monoeval` (1998–2006).

1. `prop:sojourn-sat` (a) (1279–1280): `satSojournSeries p m → ∑' s, tailProd p s`, not `1 / pInf`,
   when `p 0 < pInf` and `p 0 < 1` (`satSojournSeries_not_tendsto_inv_pInf`).
2. `cor:nm-recover` (1740–1747): weak monotonicity yields
   `AntitoneOn (profileExitTime ρ M) (Set.Ici 1)`, whereas `firstPeakDepth ρ = ⊤` needs
   strict monotonicity (`exists_monotone_firstPeakDepth_ne_top`).
3. `cor:nm-adaptive` (1830–1848): strict dominance needs no common minimizer
   (`sum_profileExitTime_adaptive_lt_of_no_common_min`); unequal peak depths allow equality under
   tied peaks (`exists_biasVar_tied_peak_equal_adaptive_vs_fixed`).

Verification note (`ex:bottleneck`, 1344): `1 - (1 - 1 / 100) ^ 100 ∈ (0.633, 0.635)` (matching the
source table's `1.58` reciprocal up to its Poisson `0.632` approximation for `pInf`).
-/

@[expose] public section

namespace Papers.arxiv_2607_22211

open Filter Topology

noncomputable section

section PrivateHelpers

private lemma summable_and_tsum_prod_stabilize {g : ℕ → ℝ} {n : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hg : ∀ k : ℕ, g (n + k) = r) :
    Summable (fun s : ℕ ↦ ∏ i ∈ Finset.range s, g i) ∧
      (∑' s : ℕ, ∏ i ∈ Finset.range s, g i) =
        (∑ s ∈ Finset.range n, ∏ i ∈ Finset.range s, g i) +
          (∏ i ∈ Finset.range n, g i) / (1 - r) := by
  let f : ℕ → ℝ := fun s ↦ ∏ i ∈ Finset.range s, g i
  have htail : ∀ k : ℕ, f (n + k) = f n * r ^ k := fun k ↦ by
    dsimp [f]; rw [Finset.prod_range_add]; congr 1
    simp_rw [hg, Finset.prod_const, Finset.card_range]
  have hsum : Summable f := (summable_nat_add_iff n).mp <| by
    simpa [Nat.add_comm, htail] using (summable_geometric_of_lt_one hr0 hr1).mul_left (f n)
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add n]; congr 1
  simp_rw [Nat.add_comm _ n, htail, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  dsimp only [f]

private lemma exp_mem_Icc_of_nonneg_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ}
    (hn : 0 < n) : (∑ m ∈ Finset.range n, x ^ m / m.factorial) ≤ Real.exp x ∧ Real.exp x ≤
      (∑ m ∈ Finset.range n, x ^ m / m.factorial) + x ^ n * (n + 1) / (n.factorial * n) :=
  ⟨Real.sum_le_exp_of_nonneg hx0 n, Real.exp_bound' hx0 hx1 hn⟩

private lemma nat_le_of_succ_le {f : ℕ → ℝ} {a : ℕ} (h : ∀ k, a ≤ k → f k ≤ f (k + 1))
    {x y : ℕ} (hx : a ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction d with | zero => rfl | succ d ih => exact (ih (by omega)).trans (h (x + d) (by omega))

private lemma nat_ge_of_succ_le {f : ℕ → ℝ} {a : ℕ} (h : ∀ k, a ≤ k → f (k + 1) ≤ f k)
    {x y : ℕ} (hx : a ≤ x) (hxy : x ≤ y) : f y ≤ f x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction d with | zero => rfl | succ d ih => exact (h (x + d) (by omega)).trans (ih (by omega))

private lemma nat_lt_of_succ_lt {f : ℕ → ℝ} {a : ℕ} (h : ∀ k, a ≤ k → f k < f (k + 1))
    {x y : ℕ} (hx : a ≤ x) (hxy : x < y) : f x < f y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hxy
  induction d with
  | zero => exact h x hx
  | succ d ih => exact (ih (by omega)).trans (h (x + d + 1) (by omega))

private lemma nat_gt_of_succ_lt_Icc {f : ℕ → ℝ} {a b : ℕ} (h : ∀ k, a ≤ k → k < b → f (k + 1) < f k)
    {x y : ℕ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x < y) : f y < f x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hxy
  induction d with
  | zero => exact h x hx (by omega)
  | succ d ih => exact (h (x + d + 1) (by omega) (by omega)).trans (ih (by omega) (by omega))

end PrivateHelpers

section SaturationModel

/-- Exponential saturation model `qInf - (qInf - q0) * Real.exp (-c * m)` (`def:sat`). -/
def satProb (q0 qInf c : ℝ) (m : ℕ) : ℝ := qInf - (qInf - q0) * Real.exp (-c * m)
lemma satProb_def (q0 qInf c : ℝ) (m : ℕ) :
    satProb q0 qInf c m = qInf - (qInf - q0) * Real.exp (-c * m) := rfl
@[simp] lemma satProb_zero (q0 qInf c : ℝ) : satProb q0 qInf c 0 = q0 := by simp [satProb_def]
@[simp] lemma satProb_self (q c : ℝ) (m : ℕ) : satProb q q c m = q := by simp [satProb_def]
@[simp] lemma satProb_rate_zero (q0 qInf : ℝ) (m : ℕ) : satProb q0 qInf 0 m = q0 := by
  rw [satProb_def, neg_zero, zero_mul, Real.exp_zero, mul_one, sub_sub_cancel]

lemma satProb_ge {q0 qInf c : ℝ} (hq : q0 ≤ qInf) (hc : 0 ≤ c) (m : ℕ) :
    q0 ≤ satProb q0 qInf c m := by
  rw [satProb_def]
  have := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Nat.cast_nonneg m))
  nlinarith [sub_nonneg.mpr hq]

lemma satProb_pos {q0 qInf c : ℝ} (hq0 : 0 < q0) (hq : q0 ≤ qInf) (hc : 0 ≤ c) (m : ℕ) :
    0 < satProb q0 qInf c m := hq0.trans_le (satProb_ge hq hc m)

lemma satProb_le {q0 qInf c : ℝ} (hq : q0 ≤ qInf) (m : ℕ) : satProb q0 qInf c m ≤ qInf := by
  rw [satProb_def]; linarith [mul_nonneg (sub_nonneg.mpr hq) (Real.exp_nonneg (-c * m))]

lemma satProb_mono {q0 qInf c : ℝ} (hq : q0 ≤ qInf) (hc : 0 ≤ c) : Monotone (satProb q0 qInf c) :=
  fun m n hmn ↦ by
    rw [satProb_def, satProb_def]
    have hexp : Real.exp (-c * n) ≤ Real.exp (-c * m) :=
      Real.exp_le_exp.mpr (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; nlinarith)
    nlinarith [sub_nonneg.mpr hq]

lemma satProb_strictMono {q0 qInf c : ℝ} (hq : q0 < qInf) (hc : 0 < c) :
    StrictMono (satProb q0 qInf c) := fun m n hmn ↦ by
  rw [satProb_def, satProb_def]
  have hexp : Real.exp (-c * n) < Real.exp (-c * m) :=
    Real.exp_lt_exp.mpr (by have : (m : ℝ) < n := Nat.cast_lt.mpr hmn; nlinarith)
  nlinarith [sub_pos.mpr hq]

/-- As `m → ∞` with `c > 0`, `satProb q0 qInf c m` converges to `qInf`. -/
theorem tendsto_satProb_atTop (q0 qInf : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (satProb q0 qInf c) atTop (𝓝 qInf) := by
  have hfun : satProb q0 qInf c = fun m : ℕ ↦ qInf - (qInf - q0) * Real.exp (-c * m) := rfl
  have hbot := Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hc) tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun m : ℕ ↦ (qInf - q0) * Real.exp (-c * m)) atTop (𝓝 ((qInf - q0) * 0)) :=
    (tendsto_const_nhds (x := qInf - q0)).mul (Real.tendsto_exp_comp_nhds_zero.mpr hbot)
  rw [mul_zero] at hmul; have hsub := (tendsto_const_nhds (x := qInf)).sub hmul
  rwa [sub_zero, ← hfun] at hsub

end SaturationModel

section SojournSaturation

/-- Survival product `∏_{j=0}^{s-1} (1 - p j)`. -/
def tailProd (p : ℕ → ℝ) (s : ℕ) : ℝ := ∏ j ∈ Finset.range s, (1 - p j)
lemma tailProd_def (p : ℕ → ℝ) (s : ℕ) : tailProd p s = ∏ j ∈ Finset.range s, (1 - p j) := rfl
@[simp] lemma tailProd_zero (p : ℕ → ℝ) : tailProd p 0 = 1 := by simp [tailProd_def]
@[simp] lemma tailProd_succ (p : ℕ → ℝ) (s : ℕ) :
    tailProd p (s + 1) = tailProd p s * (1 - p s) := by simp [tailProd_def, Finset.prod_range_succ]

/-- Transient sojourn sum `A_k(m) = ∑_{s=0}^{m-1} ∏_{j=0}^{s-1} (1 - p j)`. -/
def satTransientTerm (p : ℕ → ℝ) (m : ℕ) : ℝ := ∑ s ∈ Finset.range m, tailProd p s
lemma satTransientTerm_def (p : ℕ → ℝ) (m : ℕ) :
    satTransientTerm p m = ∑ s ∈ Finset.range m, tailProd p s := rfl
@[simp] lemma satTransientTerm_zero (p : ℕ → ℝ) : satTransientTerm p 0 = 0 := by
  simp [satTransientTerm_def]
lemma satTransientTerm_succ (p : ℕ → ℝ) (m : ℕ) :
    satTransientTerm p (m + 1) = satTransientTerm p m + tailProd p m := by
  simp [satTransientTerm_def, Finset.sum_range_succ]

/-- Tail weight `B_k(m) = ∏_{j=0}^{m-1} (1 - p j)`. -/
def satTailWeight (p : ℕ → ℝ) (m : ℕ) : ℝ := tailProd p m
lemma satTailWeight_def (p : ℕ → ℝ) (m : ℕ) : satTailWeight p m = tailProd p m := rfl
@[simp] lemma satTailWeight_zero (p : ℕ → ℝ) : satTailWeight p 0 = 1 := by simp [satTailWeight_def]
lemma satTailWeight_succ (p : ℕ → ℝ) (m : ℕ) :
    satTailWeight p (m + 1) = satTailWeight p m * (1 - p m) := by simp [satTailWeight_def]

/-- Expected sojourn series `∑' s : ℕ, ∏ j ∈ Finset.range s, (1 - p (min j m))`. -/
def satSojournSeries (p : ℕ → ℝ) (m : ℕ) : ℝ := ∑' s : ℕ, ∏ j ∈ Finset.range s, (1 - p (min j m))
lemma satSojournSeries_def (p : ℕ → ℝ) (m : ℕ) :
    satSojournSeries p m = ∑' s : ℕ, ∏ j ∈ Finset.range s, (1 - p (min j m)) := rfl

/-- Sojourn saving `Δ_k(m) = 1 / p 0 - satSojournSeries p m`. -/
def satSaving (p : ℕ → ℝ) (m : ℕ) : ℝ := 1 / p 0 - satSojournSeries p m
lemma satSaving_def (p : ℕ → ℝ) (m : ℕ) : satSaving p m = 1 / p 0 - satSojournSeries p m := rfl

private lemma tailProd_eq_satSojournTerm {p : ℕ → ℝ} {m s : ℕ} (hs : s ≤ m) :
    (∏ j ∈ Finset.range s, (1 - p (min j m))) = tailProd p s := by
  rw [tailProd_def]
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Nat.min_eq_left ((Finset.mem_range.mp hj).le.trans hs)]

private lemma tailProd_nonneg_of_le_one {p : ℕ → ℝ} {s : ℕ} (hp : ∀ j < s, p j ≤ 1) :
    0 ≤ tailProd p s := by
  rw [tailProd_def]
  exact Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hp j (Finset.mem_range.mp hj))

lemma summable_satSojournSeries {p : ℕ → ℝ} {m : ℕ} (hp_pos : 0 < p m) (hp_le : p m ≤ 1) :
    Summable (fun s : ℕ ↦ ∏ j ∈ Finset.range s, (1 - p (min j m))) :=
  (summable_and_tsum_prod_stabilize (n := m) (r := 1 - p m) (sub_nonneg.mpr hp_le)
    (sub_lt_self 1 hp_pos) fun k ↦ by rw [Nat.min_eq_right (Nat.le_add_right m k)]).1

/-- Closed-form sojourn (`prop:sojourn-sat`). -/
theorem satSojournSeries_eq {p : ℕ → ℝ} {m : ℕ} (hp_pos : 0 < p m) (hp_le : p m ≤ 1) :
    satSojournSeries p m = satTransientTerm p m + satTailWeight p m / p m := by
  have hsplit := summable_and_tsum_prod_stabilize (g := fun j ↦ 1 - p (min j m))
    (n := m) (r := 1 - p m) (sub_nonneg.mpr hp_le) (sub_lt_self 1 hp_pos) fun k ↦ by
      rw [Nat.min_eq_right (Nat.le_add_right m k)]
  rw [satSojournSeries_def, hsplit.2, satTransientTerm_def, satTailWeight_def,
    Finset.sum_congr rfl fun s hs ↦ tailProd_eq_satSojournTerm (Finset.mem_range.mp hs).le,
    tailProd_eq_satSojournTerm le_rfl, sub_sub_cancel]

/-- At `m = 0`, `satSojournSeries p 0 = 1 / p 0` when `0 < p 0 ≤ 1`. -/
theorem satSojournSeries_zero {p : ℕ → ℝ} (hp_pos : 0 < p 0) (hp_le : p 0 ≤ 1) :
    satSojournSeries p 0 = 1 / p 0 := by
  rw [satSojournSeries_eq hp_pos hp_le, satTransientTerm_zero, satTailWeight_zero, zero_add]

/-- Upper bound `satTransientTerm p m ≤ m` when `0 ≤ p j ≤ 1` for `j < m`. -/
theorem satTransientTerm_le {p : ℕ → ℝ} {m : ℕ} (hp : ∀ j < m, 0 ≤ p j ∧ p j ≤ 1) :
    satTransientTerm p m ≤ m := by
  rw [satTransientTerm_def]
  calc ∑ s ∈ Finset.range m, tailProd p s ≤ ∑ _s ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun s hs ↦ by
          rw [tailProd_def]
          exact Finset.prod_le_one₀ (fun j hj ↦ sub_nonneg.mpr
            (hp j ((Finset.mem_range.mp hj).trans (Finset.mem_range.mp hs))).2)
            (fun j hj ↦ sub_le_self 1
              (hp j ((Finset.mem_range.mp hj).trans (Finset.mem_range.mp hs))).1)
    _ = m := by simp

/-- Geometric upper bound `satTailWeight p m ≤ (1 - p 0) ^ m`. -/
theorem satTailWeight_le {p : ℕ → ℝ} {m : ℕ} (hp : ∀ j < m, p 0 ≤ p j ∧ p j ≤ 1) :
    satTailWeight p m ≤ (1 - p 0) ^ m := by
  rw [satTailWeight_def, tailProd_def]
  exact (Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr (hp j (Finset.mem_range.mp hj)).2)
    fun j hj ↦ sub_le_sub_left (hp j (Finset.mem_range.mp hj)).1 1).trans_eq (by simp)

/-- Explicit exponential decay bound for `M`-fold lifts `p j = 1 - (1 - q j) ^ M`. -/
theorem satTailWeight_lift_le_exp (M : ℕ) {q : ℕ → ℝ} {m : ℕ} (hq : ∀ j < m, q j ≤ 1) :
    satTailWeight (fun j ↦ 1 - (1 - q j) ^ M) m ≤
      Real.exp (-(M : ℝ) * ∑ j ∈ Finset.range m, q j) := by
  rw [satTailWeight_def, tailProd_def]
  have hterm : ∀ j ∈ Finset.range m,
      0 ≤ 1 - (1 - (1 - q j) ^ M) ∧ 1 - (1 - (1 - q j) ^ M) ≤ Real.exp (-(M : ℝ) * q j) :=
    fun j hj ↦ by
      have hq1 : 0 ≤ 1 - q j := sub_nonneg.mpr (hq j (Finset.mem_range.mp hj))
      have hexp : (Real.exp (-q j)) ^ M = Real.exp (-(M : ℝ) * q j) := by
        rw [← Real.exp_nat_mul]; ring_nf
      simp only [sub_sub_cancel]
      exact ⟨pow_nonneg hq1 M,
        (pow_le_pow_left₀ hq1 (by linarith [Real.add_one_le_exp (-q j)]) M).trans_eq hexp⟩
  calc ∏ j ∈ Finset.range m, (1 - (1 - (1 - q j) ^ M))
      ≤ ∏ j ∈ Finset.range m, Real.exp (-(M : ℝ) * q j) :=
        Finset.prod_le_prod₀ (fun j hj ↦ (hterm j hj).1) fun j hj ↦ (hterm j hj).2
    _ = Real.exp (-(M : ℝ) * ∑ j ∈ Finset.range m, q j) := by rw [← Real.exp_sum, ← Finset.mul_sum]

/-- Closed-form finite sum of `satProb q0 qInf c j` over `j ∈ Finset.range m`. -/
theorem sum_satProb_range_eq (q0 qInf : ℝ) {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    ∑ j ∈ Finset.range m, satProb q0 qInf c j =
      (m : ℝ) * qInf - (qInf - q0) * (1 - Real.exp (-c * m)) / (1 - Real.exp (-c)) := by
  have hr_ne : Real.exp (-c) ≠ 1 := by rw [ne_eq, Real.exp_eq_one_iff]; exact neg_ne_zero.mpr hc
  have hgeom : (∑ j ∈ Finset.range m, Real.exp (-c) ^ j) =
      (1 - Real.exp (-c * m)) / (1 - Real.exp (-c)) := by
    rw [geom_sum_eq hr_ne, ← Real.exp_nat_mul,
      show Real.exp (↑m * -c) - 1 = -(1 - Real.exp (-c * ↑m)) by ring_nf,
      show Real.exp (-c) - 1 = -(1 - Real.exp (-c)) by ring, neg_div_neg_eq]
  calc ∑ j ∈ Finset.range m, satProb q0 qInf c j
      = ∑ j ∈ Finset.range m, (qInf - (qInf - q0) * Real.exp (-c) ^ j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [satProb_def, ← Real.exp_nat_mul]; ring_nf
    _ = (∑ _j ∈ Finset.range m, qInf) - (qInf - q0) * ∑ j ∈ Finset.range m, Real.exp (-c) ^ j := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (m : ℝ) * qInf - (qInf - q0) * (1 - Real.exp (-c * m)) / (1 - Real.exp (-c)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hgeom, mul_div_assoc']

/-- Explicit exponential decay bound for `satTailWeight` under `satProb`. -/
theorem satTailWeight_le_exp (M : ℕ) {q0 qInf c : ℝ} (hq : q0 ≤ qInf) (hq1 : qInf ≤ 1)
    (hc : 0 < c) (m : ℕ) : satTailWeight (fun j ↦ 1 - (1 - satProb q0 qInf c j) ^ M) m ≤
      Real.exp (-(M : ℝ) * m * qInf +
        M * (qInf - q0) * (1 - Real.exp (-c * m)) / (1 - Real.exp (-c))) := by
  refine (satTailWeight_lift_le_exp M fun j _ ↦ (satProb_le hq j).trans hq1).trans_eq ?_
  rw [sum_satProb_range_eq q0 qInf hc.ne' m]; congr 1; ring

/-- Exponential convergence `satTailWeight p m → 0` as `m → ∞`. -/
theorem tendsto_satTailWeight_zero {p : ℕ → ℝ} (hp0 : 0 < p 0) (hp : ∀ j, p 0 ≤ p j ∧ p j ≤ 1) :
    Tendsto (satTailWeight p) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (hp 0).2) (sub_lt_self 1 hp0))
    (fun _ ↦ tailProd_nonneg_of_le_one fun j _ ↦ (hp j).2) (fun _ ↦ satTailWeight_le fun j _ ↦ hp j)

lemma summable_tailProd {p : ℕ → ℝ} (hp0 : 0 < p 0) (hp : ∀ j, p 0 ≤ p j ∧ p j ≤ 1) :
    Summable (tailProd p) :=
  Summable.of_nonneg_of_le (fun _ ↦ tailProd_nonneg_of_le_one fun j _ ↦ (hp j).2)
    (fun _ ↦ satTailWeight_le fun j _ ↦ hp j)
    (summable_geometric_of_lt_one (sub_nonneg.mpr (hp 0).2) (sub_lt_self 1 hp0))

/-- Sharp repaired convergence of `satSojournSeries p m` as `m → ∞` (`prop:sojourn-sat` (a)). -/
theorem tendsto_satSojournSeries {p : ℕ → ℝ} (hp0 : 0 < p 0) (hp : ∀ j, p 0 ≤ p j ∧ p j ≤ 1) :
    Tendsto (satSojournSeries p) atTop (𝓝 (∑' s : ℕ, tailProd p s)) := by
  have hA : Tendsto (satTransientTerm p) atTop (𝓝 (∑' s : ℕ, tailProd p s)) := by
    rw [show satTransientTerm p = fun m ↦ ∑ s ∈ Finset.range m, tailProd p s from rfl]
    exact (summable_tailProd hp0 hp).hasSum.tendsto_sum_nat
  have hBdiv : Tendsto (fun m ↦ satTailWeight p m / p m) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_satTailWeight_zero hp0 hp).div_const (p 0))
      (fun m ↦ div_nonneg (tailProd_nonneg_of_le_one fun j _ ↦ (hp j).2) (hp0.trans_le (hp m).1).le)
      (fun m ↦ div_le_div_of_nonneg_left (tailProd_nonneg_of_le_one fun j _ ↦ (hp j).2)
        hp0 (hp m).1)
  have hEq : satSojournSeries p = fun m ↦ satTransientTerm p m + satTailWeight p m / p m := by
    ext m; exact satSojournSeries_eq (hp0.trans_le (hp m).1) (hp m).2
  rw [hEq]; simpa using hA.add hBdiv

private lemma geom_le_tailProd {p : ℕ → ℝ} {pInf : ℝ} (hp_le : ∀ j, p j ≤ pInf) (hpInf1 : pInf ≤ 1)
    (s : ℕ) : (1 - pInf) ^ s ≤ tailProd p s := by
  rw [tailProd_def]
  exact (by simp : (1 - pInf) ^ s = ∏ _j ∈ Finset.range s, (1 - pInf)).trans_le
    (Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hpInf1) fun j _ ↦ sub_le_sub_left (hp_le j) 1)

/-- Lower bound comparing `∑' s, tailProd p s` to `1 / pInf`. -/
theorem inv_le_tsum_tailProd {p : ℕ → ℝ} {pInf : ℝ} (hp0 : 0 < p 0) (hp_ge : ∀ j, p 0 ≤ p j)
    (hp_le : ∀ j, p j ≤ pInf) (hpInf1 : pInf ≤ 1) : 1 / pInf ≤ ∑' s : ℕ, tailProd p s := by
  have hpInf0 : 0 < pInf := hp0.trans_le (hp_le 0)
  rw [← sub_sub_cancel 1 pInf, one_div,
    ← tsum_geometric_of_lt_one (sub_nonneg.mpr hpInf1) (sub_lt_self 1 hpInf0)]
  exact (summable_geometric_of_lt_one (sub_nonneg.mpr hpInf1) (sub_lt_self 1 hpInf0)).tsum_le_tsum
    (geom_le_tailProd hp_le hpInf1)
    (summable_tailProd hp0 fun j ↦ ⟨hp_ge j, (hp_le j).trans hpInf1⟩)

/-- Strict gap `1 / pInf < ∑' s, tailProd p s` whenever `p 0 < pInf`. -/
theorem inv_lt_tsum_tailProd {p : ℕ → ℝ} {pInf : ℝ} (hp0 : 0 < p 0) (hlt : p 0 < pInf)
    (hp_ge : ∀ j, p 0 ≤ p j) (hp_le : ∀ j, p j ≤ pInf) (hpInf1 : pInf ≤ 1) :
    1 / pInf < ∑' s : ℕ, tailProd p s := by
  have hpInf0 : 0 < pInf := hp0.trans hlt
  have h1 : (1 - pInf) ^ 1 < tailProd p 1 := by simp [tailProd_def, hlt]
  rw [← sub_sub_cancel 1 pInf, one_div,
    ← tsum_geometric_of_lt_one (sub_nonneg.mpr hpInf1) (sub_lt_self 1 hpInf0)]
  exact (summable_geometric_of_lt_one (sub_nonneg.mpr hpInf1) (sub_lt_self 1 hpInf0)).tsum_lt_tsum
    (geom_le_tailProd hp_le hpInf1) h1
    (summable_tailProd hp0 fun j ↦ ⟨hp_ge j, (hp_le j).trans hpInf1⟩)

/-- Counterexample refuting `satSojournSeries p m → 1 / pInf` in `prop:sojourn-sat` (a). -/
theorem satSojournSeries_not_tendsto_inv_pInf :
    let p : ℕ → ℝ := fun j ↦ 1 - (1 - satProb (1 / 10) (9 / 10) 1 j) ^ 1
    ¬ Tendsto (satSojournSeries p) atTop (𝓝 (1 / (9 / 10 : ℝ))) := by
  intro p hlim
  have hp_eq : p = satProb (1 / 10) (9 / 10) 1 := by ext j; simp [p]
  have hp_pos : 0 < p 0 := by rw [hp_eq, satProb_zero]; norm_num
  have hp_bounds : ∀ j, p 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ by
    rw [hp_eq]
    exact ⟨by simpa using satProb_ge (by norm_num : (1 / 10 : ℝ) ≤ 9 / 10) zero_le_one j,
      (satProb_le (by norm_num : (1 / 10 : ℝ) ≤ 9 / 10) j).trans (by norm_num : (9 / 10 : ℝ) ≤ 1)⟩
  have heq := tendsto_nhds_unique (tendsto_satSojournSeries hp_pos hp_bounds) hlim
  have hlt := inv_lt_tsum_tailProd (pInf := 9 / 10) hp_pos (by rw [hp_eq, satProb_zero]; norm_num)
    (fun j ↦ (hp_bounds j).1) (fun j ↦ by rw [hp_eq]; exact satProb_le (by norm_num) j)
    (by norm_num)
  linarith

/-- Antitonicity of `satSojournSeries p` in `m`. -/
theorem satSojournSeries_antitone {p : ℕ → ℝ} (hp0 : 0 < p 0) (hmono : Monotone p)
    (hp1 : ∀ j, p j ≤ 1) : Antitone (satSojournSeries p) := fun m n hmn ↦ by
  have hm_sum := summable_satSojournSeries (hp0.trans_le (hmono (Nat.zero_le m))) (hp1 m)
  have hn_sum := summable_satSojournSeries (hp0.trans_le (hmono (Nat.zero_le n))) (hp1 n)
  exact hn_sum.tsum_le_tsum (fun _ ↦ Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hp1 (min j n)))
    fun j _ ↦ sub_le_sub_left (hmono (min_le_min_left j hmn)) 1) hm_sum

/-- Nonnegativity of `satSaving p m` (`prop:sojourn-sat` (c)). -/
theorem satSaving_nonneg {p : ℕ → ℝ} (hp0 : 0 < p 0) (hmono : Monotone p) (hp1 : ∀ j, p j ≤ 1)
    (m : ℕ) : 0 ≤ satSaving p m := by
  rw [satSaving_def, ← satSojournSeries_zero hp0 (hp1 0)]
  exact sub_nonneg.mpr (satSojournSeries_antitone hp0 hmono hp1 (Nat.zero_le m))

/-- Monotonicity of `satSaving p` in memory depth `m` (`prop:sojourn-sat` (c)). -/
theorem satSaving_mono {p : ℕ → ℝ} (hp0 : 0 < p 0) (hmono : Monotone p) (hp1 : ∀ j, p j ≤ 1) :
    Monotone (satSaving p) := fun _ _ hmn ↦ by
  rw [satSaving_def, satSaving_def]
  exact sub_le_sub_left (satSojournSeries_antitone hp0 hmono hp1 hmn) (1 / p 0)

end SojournSaturation

section WorkedExample

/-- Single-proposal escape probability in `ex:bottleneck`. -/
def bottleneckQ (m : ℕ) : ℝ := satProb (1 / 1000) (1 / 100) (1 / 2) m
lemma bottleneckQ_def (m : ℕ) : bottleneckQ m = satProb (1 / 1000) (1 / 100) (1 / 2) m := rfl
/-- Per-round escape probability `1 - (1 - bottleneckQ m) ^ 100` in `ex:bottleneck`. -/
def bottleneckP (m : ℕ) : ℝ := 1 - (1 - bottleneckQ m) ^ 100
lemma bottleneckP_def (m : ℕ) : bottleneckP m = 1 - (1 - bottleneckQ m) ^ 100 := rfl
/-- Asymptotic single-proposal escape probability `1 / 100` in `ex:bottleneck`. -/
def bottleneckQInf : ℝ := 1 / 100
lemma bottleneckQInf_def : bottleneckQInf = 1 / 100 := rfl
/-- Asymptotic per-round escape probability `1 - (1 - 1 / 100) ^ 100` in `ex:bottleneck`. -/
def bottleneckPInf : ℝ := 1 - (1 - bottleneckQInf) ^ 100
lemma bottleneckPInf_def : bottleneckPInf = 1 - (1 - bottleneckQInf) ^ 100 := rfl

private lemma exp_half_bounds :
    (16484 / 10000 : ℝ) < Real.exp (1 / 2) ∧ Real.exp (1 / 2) < 16488 / 10000 := by
  have hb := exp_mem_Icc_of_nonneg_le_one (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (n := 5) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, (1 / 2 : ℝ) ^ m / m.factorial) = 633 / 384 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hrem : (1 / 2 : ℝ) ^ 5 * ((5 : ℕ) + 1) / ((5 : ℕ).factorial * (5 : ℕ)) = 1 / 3200 := by
    norm_num [Nat.factorial]
  rw [hsum, hrem] at hb; exact ⟨by linarith, by linarith⟩

private lemma one_sub_pow_100_inv {q qLo qHi aLo aHi pLo pHi rLo rHi : ℝ}
    (hq1 : qLo ≤ q) (hq2 : q ≤ qHi) (hq3 : qHi ≤ 1 := by norm_num)
    (ha1 : aLo ≤ (1 - qHi) ^ 10 := by norm_num) (ha2 : (1 - qLo) ^ 10 ≤ aHi := by norm_num)
    (ha0 : 0 ≤ aLo := by norm_num) (hp0 : 0 < pLo := by norm_num)
    (hp1 : pLo < 1 - aHi ^ 10 := by norm_num) (hp2 : 1 - aLo ^ 10 < pHi := by norm_num)
    (hr1 : rLo < 1 / pHi := by norm_num) (hr2 : 1 / pLo < rHi := by norm_num) :
    pLo < 1 - (1 - q) ^ 100 ∧ 1 - (1 - q) ^ 100 < pHi ∧
      rLo < 1 / (1 - (1 - q) ^ 100) ∧ 1 / (1 - (1 - q) ^ 100) < rHi := by
  have h1 : 0 ≤ 1 - qHi := sub_nonneg.mpr hq3
  have h2 : 1 - qHi ≤ 1 - q := sub_le_sub_left hq2 1
  have h3 : 1 - q ≤ 1 - qLo := sub_le_sub_left hq1 1
  have h100_lo : aLo ^ 10 ≤ (1 - q) ^ 100 := by
    simpa [← pow_mul] using pow_le_pow_left₀ ha0 (ha1.trans (pow_le_pow_left₀ h1 h2 10)) 10
  have h100_hi : (1 - q) ^ 100 ≤ aHi ^ 10 := by
    simpa [← pow_mul] using pow_le_pow_left₀ (pow_nonneg (h1.trans h2) 10)
      ((pow_le_pow_left₀ (h1.trans h2) h3 10).trans ha2) 10
  have hp : pLo < 1 - (1 - q) ^ 100 ∧ 1 - (1 - q) ^ 100 < pHi := ⟨by linarith, by linarith⟩
  exact ⟨hp.1, hp.2, hr1.trans (one_div_lt_one_div_of_lt (hp0.trans hp.1) hp.2),
    (one_div_lt_one_div_of_lt hp0 hp.1).trans hr2⟩

private lemma bottleneck_step_bounds (m : ℕ) (qLo qHi aLo aHi pLo pHi rLo rHi : ℝ)
    (hq_lo : qLo < 1 / 100 - (9 / 1000) * (16484 / 10000 : ℝ)⁻¹ ^ m := by norm_num)
    (hq_hi : 1 / 100 - (9 / 1000) * (16488 / 10000 : ℝ)⁻¹ ^ m < qHi := by norm_num)
    (hq3 : qHi ≤ 1 := by norm_num) (ha0 : 0 ≤ aLo := by norm_num)
    (ha1 : aLo ≤ (1 - qHi) ^ 10 := by norm_num) (ha2 : (1 - qLo) ^ 10 ≤ aHi := by norm_num)
    (hp0 : 0 < pLo := by norm_num) (hp1 : pLo < 1 - aHi ^ 10 := by norm_num)
    (hp2 : 1 - aLo ^ 10 < pHi := by norm_num) (hr1 : rLo < 1 / pHi := by norm_num)
    (hr2 : 1 / pLo < rHi := by norm_num) :
    qLo < bottleneckQ m ∧ bottleneckQ m < qHi ∧ pLo < bottleneckP m ∧ bottleneckP m < pHi ∧
      rLo < 1 / bottleneckP m ∧ 1 / bottleneckP m < rHi := by
  obtain ⟨he_lo, he_hi⟩ := exp_half_bounds
  have hexp_eq : Real.exp (-(1 / 2 : ℝ) * m) = (Real.exp (1 / 2))⁻¹ ^ m := by
    rw [show -(1 / 2 : ℝ) * m = -(m * (1 / 2)) by ring, Real.exp_neg, Real.exp_nat_mul, inv_pow]
  have hpow_lo := pow_le_pow_left₀ (by norm_num) (inv_anti₀ (Real.exp_pos (1 / 2)) he_hi.le) m
  have hpow_hi := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg _))
    (inv_anti₀ (by norm_num : (0 : ℝ) < 16484 / 10000) he_lo.le) m
  have hq : qLo < bottleneckQ m ∧ bottleneckQ m < qHi := by
    rw [bottleneckQ_def, satProb_def, hexp_eq]; norm_num only; exact ⟨by linarith, by linarith⟩
  have hpr := one_sub_pow_100_inv hq.1.le hq.2.le hq3 ha1 ha2 ha0 hp0 hp1 hp2 hr1 hr2
  rw [← bottleneckP_def] at hpr; exact ⟨hq.1, hq.2, hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2⟩

/-- Tight verified bounds matching `ex:bottleneck` at `m = 0, 1, 2, 4, 8` and `∞`. -/
theorem bottleneck_table_bounds :
    (bottleneckQ 0 = 1 / 1000 ∧ 9520 / 100000 < bottleneckP 0 ∧ bottleneckP 0 < 9522 / 100000 ∧
      1050 / 100 < 1 / bottleneckP 0 ∧ 1 / bottleneckP 0 < 1051 / 100) ∧
    (4540 / 1000000 < bottleneckQ 1 ∧ bottleneckQ 1 < 4542 / 1000000 ∧
      365 / 1000 < bottleneckP 1 ∧ bottleneckP 1 < 366 / 1000 ∧
      273 / 100 < 1 / bottleneckP 1 ∧ 1 / bottleneckP 1 < 274 / 100) ∧
    (6687 / 1000000 < bottleneckQ 2 ∧ bottleneckQ 2 < 6691 / 1000000 ∧
      488 / 1000 < bottleneckP 2 ∧ bottleneckP 2 < 490 / 1000 ∧
      204 / 100 < 1 / bottleneckP 2 ∧ 1 / bottleneckP 2 < 205 / 100) ∧
    (8781 / 1000000 < bottleneckQ 4 ∧ bottleneckQ 4 < 8783 / 1000000 ∧
      585 / 1000 < bottleneckP 4 ∧ bottleneckP 4 < 587 / 1000 ∧
      170 / 100 < 1 / bottleneckP 4 ∧ 1 / bottleneckP 4 < 171 / 100) ∧
    (9834 / 1000000 < bottleneckQ 8 ∧ bottleneckQ 8 < 9836 / 1000000 ∧
      627 / 1000 < bottleneckP 8 ∧ bottleneckP 8 < 628 / 1000 ∧
      159 / 100 < 1 / bottleneckP 8 ∧ 1 / bottleneckP 8 < 160 / 100) ∧
    (633 / 1000 < bottleneckPInf ∧ bottleneckPInf < 635 / 1000 ∧
      157 / 100 < 1 / bottleneckPInf ∧ 1 / bottleneckPInf < 158 / 100) ∧
    (66 / 10 < (1 / bottleneckP 0) / (1 / bottleneckPInf) ∧
      (1 / bottleneckP 0) / (1 / bottleneckPInf) < 67 / 10) ∧
    ((bottleneckQ 0)⁻¹ = 1000 ∧ bottleneckQInf⁻¹ = 100) := by
  have hq0_eq : bottleneckQ 0 = 1 / 1000 := by simp [bottleneckQ_def]
  have hp0 := one_sub_pow_100_inv (q := bottleneckQ 0) (qLo := 1 / 1000) (qHi := 1 / 1000)
    (aLo := 990044 / 1000000) (aHi := 990045 / 1000000) (pLo := 9520 / 100000)
    (pHi := 9522 / 100000) (rLo := 1050 / 100) (rHi := 1051 / 100) (by rw [hq0_eq]) (by rw [hq0_eq])
  have hr1 := bottleneck_step_bounds 1 (4540 / 1000000) (4542 / 1000000) (95549 / 100000)
    (95552 / 100000) (365 / 1000) (366 / 1000) (273 / 100) (274 / 100)
  have hr2 := bottleneck_step_bounds 2 (6687 / 1000000) (6691 / 1000000) (93505 / 100000)
    (93511 / 100000) (488 / 1000) (490 / 1000) (204 / 100) (205 / 100)
  have hr4 := bottleneck_step_bounds 4 (8781 / 1000000) (8783 / 1000000) (91556 / 100000)
    (91559 / 100000) (585 / 1000) (587 / 1000) (170 / 100) (171 / 100)
  have hr8 := bottleneck_step_bounds 8 (9834 / 1000000) (9836 / 1000000) (90588 / 100000)
    (90591 / 100000) (627 / 1000) (628 / 1000) (159 / 100) (160 / 100)
  have hpInf := one_sub_pow_100_inv (q := bottleneckQInf) (qLo := 1 / 100) (qHi := 1 / 100)
    (aLo := 90438 / 100000) (aHi := 90439 / 100000) (pLo := 633 / 1000) (pHi := 635 / 1000)
    (rLo := 157 / 100) (rHi := 158 / 100) (by rw [bottleneckQInf_def]) (by rw [bottleneckQInf_def])
  rw [← bottleneckP_def] at hp0; rw [← bottleneckPInf_def] at hpInf
  have hspeed_lo : 66 / 10 < (1 / bottleneckP 0) / (1 / bottleneckPInf) := by
    rw [one_div, one_div, div_inv_eq_mul, inv_mul_eq_div, lt_div_iff₀ (by linarith)]; nlinarith
  have hspeed_hi : (1 / bottleneckP 0) / (1 / bottleneckPInf) < 67 / 10 := by
    rw [one_div, one_div, div_inv_eq_mul, inv_mul_eq_div, div_lt_iff₀ (by linarith)]; nlinarith
  exact ⟨⟨hq0_eq, hp0⟩, hr1, hr2, hr4, hr8, hpInf, ⟨hspeed_lo, hspeed_hi⟩,
    ⟨by rw [hq0_eq]; norm_num, by rw [bottleneckQInf_def]; norm_num⟩⟩

end WorkedExample

section SaturationLimitAndBottleneck

/-- Convergence of `∑ k ∈ s, 1 / (1 - (1 - q k m) ^ M)` as `m → ∞` (`thm:limit`). -/
theorem tendsto_sum_inv_one_sub_pow {ι : Type*} (s : Finset ι) {M : ℕ} (hM : 1 ≤ M)
    {q : ι → ℕ → ℝ} {qInf : ι → ℝ} (hqInf : ∀ k ∈ s, 0 < qInf k ∧ qInf k ≤ 1)
    (hlim : ∀ k ∈ s, Tendsto (q k) atTop (𝓝 (qInf k))) : Tendsto (fun m ↦
      ∑ k ∈ s, 1 / (1 - (1 - q k m) ^ M)) atTop (𝓝 (∑ k ∈ s, 1 / (1 - (1 - qInf k) ^ M))) := by
  refine tendsto_finsetSum s fun k hk ↦ ?_
  have hden : Tendsto (fun m ↦ 1 - (1 - q k m) ^ M) atTop (𝓝 (1 - (1 - qInf k) ^ M)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hlim k hk)).pow M)
  have hne : 1 - (1 - qInf k) ^ M ≠ 0 := by
    linarith [pow_lt_one₀ (n := M) (sub_nonneg.mpr (hqInf k hk).2) (sub_lt_self 1 (hqInf k hk).1)
      (Nat.ne_of_gt hM)]
  exact tendsto_const_nhds.div hden hne

/-- Exact algebraic rearrangement of `(satProb q0 qInf c m)⁻¹` (`cor:bottleneck`). -/
theorem inv_satProb_eq (q0 qInf c : ℝ) (m : ℕ) :
    (satProb q0 qInf c m)⁻¹ = Real.exp (c * m) / (qInf * (Real.exp (c * m) - 1) + q0) := by
  have hmul : Real.exp (c * m) * Real.exp (-c * m) = 1 := by rw [← Real.exp_add]; simp
  have hsat : satProb q0 qInf c m = (qInf * (Real.exp (c * m) - 1) + q0) / Real.exp (c * m) := by
    rw [satProb_def, eq_div_iff (Real.exp_ne_zero _)]
    calc (qInf - (qInf - q0) * Real.exp (-c * m)) * Real.exp (c * m)
        = qInf * Real.exp (c * m) - (qInf - q0) * (Real.exp (c * m) * Real.exp (-c * m)) := by ring
      _ = qInf * (Real.exp (c * m) - 1) + q0 := by rw [hmul]; ring
  rw [hsat, inv_div]

/-- Convergence `(satProb q0 qInf c m)⁻¹ → qInf⁻¹` as `m → ∞` (`cor:bottleneck`). -/
theorem tendsto_inv_satProb (q0 : ℝ) {qInf c : ℝ} (hqInf : qInf ≠ 0) (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ (satProb q0 qInf c m)⁻¹) atTop (𝓝 qInf⁻¹) :=
  (tendsto_satProb_atTop q0 qInf hc).inv₀ hqInf

end SaturationLimitAndBottleneck

section NonMonotoneProfiles

/-- `M`-fold per-round escape probability lift `1 - (1 - ρ j) ^ M`. -/
def profileLift (M : ℕ) (ρ : ℕ → ℝ) (j : ℕ) : ℝ := 1 - (1 - ρ j) ^ M
lemma profileLift_def (M : ℕ) (ρ : ℕ → ℝ) (j : ℕ) : profileLift M ρ j = 1 - (1 - ρ j) ^ M := rfl
@[simp] lemma profileLift_zero_budget (ρ : ℕ → ℝ) (j : ℕ) : profileLift 0 ρ j = 0 := by
  simp [profileLift_def]
@[simp] lemma profileLift_one_budget (ρ : ℕ → ℝ) (j : ℕ) : profileLift 1 ρ j = ρ j := by
  simp [profileLift_def]

private lemma profileLift_pos {M : ℕ} (hM : 1 ≤ M) {ρ : ℕ → ℝ} {j : ℕ}
    (hj0 : 0 < ρ j) (hj1 : ρ j ≤ 1) : 0 < profileLift M ρ j := by
  rw [profileLift_def]
  linarith [pow_lt_one₀ (n := M) (sub_nonneg.mpr hj1) (sub_lt_self 1 hj0) (Nat.ne_of_gt hM)]

private lemma profileLift_lt_one {M : ℕ} {ρ : ℕ → ℝ} {j : ℕ} (hj1 : ρ j < 1) :
    profileLift M ρ j < 1 := by rw [profileLift_def]; linarith [pow_pos (sub_pos.mpr hj1) M]

private lemma profileLift_lt_iff {M : ℕ} (hM : 1 ≤ M) {ρ : ℕ → ℝ} {i j : ℕ}
    (hi1 : ρ i ≤ 1) (hj1 : ρ j ≤ 1) : profileLift M ρ i < profileLift M ρ j ↔ ρ i < ρ j := by
  rw [profileLift_def, profileLift_def, sub_lt_sub_iff_left,
    pow_lt_pow_iff_left₀ (sub_nonneg.mpr hj1) (sub_nonneg.mpr hi1) (Nat.ne_of_gt hM)]
  constructor <;> intro h <;> linarith

/-- Cumulative survival product `Π_k(s) = ∏_{j=1}^s (1 - profileLift M ρ j)`. -/
def profileSurvProd (ρ : ℕ → ℝ) (M s : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 s, (1 - profileLift M ρ j)
lemma profileSurvProd_def (ρ : ℕ → ℝ) (M s : ℕ) :
    profileSurvProd ρ M s = ∏ j ∈ Finset.Icc 1 s, (1 - profileLift M ρ j) := rfl
@[simp] lemma profileSurvProd_zero (ρ : ℕ → ℝ) (M : ℕ) : profileSurvProd ρ M 0 = 1 := by
  simp [profileSurvProd_def]
lemma profileSurvProd_succ (ρ : ℕ → ℝ) (M s : ℕ) :
    profileSurvProd ρ M (s + 1) = profileSurvProd ρ M s * (1 - profileLift M ρ (s + 1)) := by
  rw [profileSurvProd_def, profileSurvProd_def, Finset.prod_Icc_succ_top (by omega)]

private lemma profileSurvProd_pos {M : ℕ} {ρ : ℕ → ℝ} {s : ℕ}
    (hs : ∀ j, 1 ≤ j → j ≤ s → ρ j < 1) : 0 < profileSurvProd ρ M s := by
  rw [profileSurvProd_def]; exact Finset.prod_pos fun j hj ↦ by
    have hmem := Finset.mem_Icc.mp hj
    simpa [profileLift_def] using pow_pos (sub_pos.mpr (hs j hmem.1 hmem.2)) M

private lemma profileSurvProd_nonneg {M : ℕ} {ρ : ℕ → ℝ} {s : ℕ}
    (hs : ∀ j, 1 ≤ j → j ≤ s → ρ j ≤ 1) : 0 ≤ profileSurvProd ρ M s := by
  rw [profileSurvProd_def]; exact Finset.prod_nonneg fun j hj ↦ by
    have hmem := Finset.mem_Icc.mp hj
    simpa [profileLift_def] using pow_nonneg (sub_nonneg.mpr (hs j hmem.1 hmem.2)) M

/-- Closed-form level exit time `T_k(m)` for memory depth `m ≥ 1`. -/
def profileExitTime (ρ : ℕ → ℝ) (M m : ℕ) : ℝ :=
  (∑ s ∈ Finset.range (m - 1), profileSurvProd ρ M s) +
    profileSurvProd ρ M (m - 1) / profileLift M ρ m
lemma profileExitTime_def (ρ : ℕ → ℝ) (M m : ℕ) : profileExitTime ρ M m =
    (∑ s ∈ Finset.range (m - 1), profileSurvProd ρ M s) +
      profileSurvProd ρ M (m - 1) / profileLift M ρ m := rfl
@[simp] lemma profileExitTime_one (ρ : ℕ → ℝ) (M : ℕ) :
    profileExitTime ρ M 1 = 1 / profileLift M ρ 1 := by simp [profileExitTime_def]

private lemma prod_range_shift_eq_Icc (f : ℕ → ℝ) (s : ℕ) :
    (∏ i ∈ Finset.range s, f (i + 1)) = ∏ j ∈ Finset.Icc 1 s, f j := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (by omega)]

/-- Series representation of `profileExitTime ρ M m` for `m ≥ 1`. -/
theorem profileExitTime_eq_tsum {ρ : ℕ → ℝ} {M m : ℕ} (hm : 1 ≤ m)
    (hr_pos : 0 < profileLift M ρ m) (hr_le : profileLift M ρ m ≤ 1) :
    profileExitTime ρ M m =
      ∑' s : ℕ, ∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m)) := by
  have hsplit := summable_and_tsum_prod_stabilize
    (g := fun i ↦ 1 - profileLift M ρ (min (i + 1) m)) (n := m - 1) (r := 1 - profileLift M ρ m)
    (sub_nonneg.mpr hr_le) (sub_lt_self 1 hr_pos) fun k ↦ by rw [Nat.min_eq_right (by omega)]
  rw [hsplit.2, profileExitTime_def, sub_sub_cancel]
  have hprefix : ∀ s ≤ m - 1,
      (∏ i ∈ Finset.range s, (1 - profileLift M ρ (min (i + 1) m))) = profileSurvProd ρ M s := by
    intro s hs; rw [profileSurvProd_def, ← prod_range_shift_eq_Icc]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Nat.min_eq_left (by have := Finset.mem_range.mp hi; omega)]
  congr 1
  · exact (Finset.sum_congr rfl fun s hs ↦ hprefix s (Finset.mem_range.mp hs).le).symm
  · rw [hprefix (m - 1) le_rfl]

/-- Marginal difference formula `T_k(m + 1) - T_k(m)` for `m ≥ 1` (`eq:nm-margin`). -/
theorem profileExitTime_succ_sub (ρ : ℕ → ℝ) (M : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    profileExitTime ρ M (m + 1) - profileExitTime ρ M m = profileSurvProd ρ M (m - 1) *
      (1 - 1 / profileLift M ρ m + (1 - profileLift M ρ m) / profileLift M ρ (m + 1)) := by
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [profileExitTime_def, profileExitTime_def, Nat.add_sub_cancel]
  have h1 : (∑ s ∈ Finset.range m, profileSurvProd ρ M s) =
      (∑ s ∈ Finset.range (m - 1), profileSurvProd ρ M s) + profileSurvProd ρ M (m - 1) := by
    conv_lhs => rw [← hm_sub, Finset.sum_range_succ]
  have h2 : profileSurvProd ρ M m = profileSurvProd ρ M (m - 1) * (1 - profileLift M ρ m) := by
    conv_lhs => rw [← hm_sub, profileSurvProd_succ, hm_sub]
  rw [h1, h2]; ring

private lemma margin_bracket_sign {b b' : ℝ} (hb0 : 0 < b) (hb'0 : 0 < b') :
    1 - 1 / b + (1 - b) / b' = (1 - b) * (b - b') / (b * b') := by field_simp; ring

private lemma profileExitTime_succ_sub_factor {ρ : ℕ → ℝ} {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m)
    (hpos : ∀ j, 1 ≤ j → j ≤ m + 1 → 0 < ρ j) (hlt1 : ∀ j, 1 ≤ j → j ≤ m → ρ j < 1)
    (hle1 : ρ (m + 1) ≤ 1) : ∃ C > 0, profileExitTime ρ M (m + 1) - profileExitTime ρ M m =
      C * (profileLift M ρ m - profileLift M ρ (m + 1)) := by
  have hpi := profileSurvProd_pos (M := M) (s := m - 1) fun j hj1 hj2 ↦ hlt1 j hj1 (by omega)
  have hb0 := profileLift_pos hM (hpos m hm (by omega)) (hlt1 m hm le_rfl).le
  have h1m : 0 < 1 - profileLift M ρ m := sub_pos.mpr (profileLift_lt_one (hlt1 m hm le_rfl))
  have hb'0 := profileLift_pos hM (hpos (m + 1) (by omega) le_rfl) hle1
  refine ⟨profileSurvProd ρ M (m - 1) * (1 - profileLift M ρ m) /
    (profileLift M ρ m * profileLift M ρ (m + 1)),
    div_pos (mul_pos hpi h1m) (mul_pos hb0 hb'0), ?_⟩
  rw [profileExitTime_succ_sub ρ M hm, margin_bracket_sign hb0 hb'0]; ring

/-- Sign law (`eq:nm-signlaw`, decrease): `T_k(m + 1) < T_k(m)` iff `ρ m < ρ (m + 1)`. -/
theorem profileExitTime_succ_lt_iff {ρ : ℕ → ℝ} {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m)
    (hpos : ∀ j, 1 ≤ j → j ≤ m + 1 → 0 < ρ j) (hlt1 : ∀ j, 1 ≤ j → j ≤ m → ρ j < 1)
    (hle1 : ρ (m + 1) ≤ 1) :
    profileExitTime ρ M (m + 1) < profileExitTime ρ M m ↔ ρ m < ρ (m + 1) := by
  obtain ⟨C, hC, hEq⟩ := profileExitTime_succ_sub_factor hM hm hpos hlt1 hle1
  have hmul : C * (profileLift M ρ m - profileLift M ρ (m + 1)) < 0 ↔
      profileLift M ρ m < profileLift M ρ (m + 1) :=
    ⟨fun h ↦ sub_neg.mp (by nlinarith), fun h ↦ mul_neg_of_pos_of_neg hC (sub_neg.mpr h)⟩
  rw [← sub_lt_zero, hEq]; exact hmul.trans (profileLift_lt_iff hM (hlt1 m hm le_rfl).le hle1)

/-- Sign law (`eq:nm-signlaw`, tie): `T_k(m + 1) = T_k(m)` iff `ρ m = ρ (m + 1)`. -/
theorem profileExitTime_succ_eq_iff {ρ : ℕ → ℝ} {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m)
    (hpos : ∀ j, 1 ≤ j → j ≤ m + 1 → 0 < ρ j) (hlt1 : ∀ j, 1 ≤ j → j ≤ m → ρ j < 1)
    (hle1 : ρ (m + 1) ≤ 1) :
    profileExitTime ρ M (m + 1) = profileExitTime ρ M m ↔ ρ m = ρ (m + 1) := by
  obtain ⟨C, hC, hEq⟩ := profileExitTime_succ_sub_factor hM hm hpos hlt1 hle1
  rw [← sub_eq_zero, hEq, mul_eq_zero, or_iff_right hC.ne', sub_eq_zero, profileLift_def,
    profileLift_def, sub_right_inj,
    pow_left_inj₀ (sub_nonneg.mpr (hlt1 m hm le_rfl).le) (sub_nonneg.mpr hle1) (Nat.ne_of_gt hM)]
  constructor <;> intro h <;> linarith

/-- Sign law (`eq:nm-signlaw`, increase): `T_k(m) < T_k(m + 1)` iff `ρ (m + 1) < ρ m`. -/
theorem profileExitTime_succ_gt_iff {ρ : ℕ → ℝ} {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m)
    (hpos : ∀ j, 1 ≤ j → j ≤ m + 1 → 0 < ρ j) (hlt1 : ∀ j, 1 ≤ j → j ≤ m → ρ j < 1)
    (hle1 : ρ (m + 1) ≤ 1) :
    profileExitTime ρ M m < profileExitTime ρ M (m + 1) ↔ ρ (m + 1) < ρ m := by
  obtain ⟨C, hC, hEq⟩ := profileExitTime_succ_sub_factor hM hm hpos hlt1 hle1
  have hmul : 0 < C * (profileLift M ρ m - profileLift M ρ (m + 1)) ↔
      profileLift M ρ (m + 1) < profileLift M ρ m :=
    ⟨fun h ↦ sub_pos.mp (by nlinarith), fun h ↦ mul_pos hC (sub_pos.mpr h)⟩
  rw [← sub_pos, hEq]; exact hmul.trans (profileLift_lt_iff hM hle1 (hlt1 m hm le_rfl).le)

/-- First peak depth `m_k^\star = \min\{m \ge 1 : \rho(m+1) \le \rho(m)\}` in `WithTop ℕ`. -/
def firstPeakDepth (ρ : ℕ → ℝ) : WithTop ℕ :=
  ⨅ m ∈ {m : ℕ | 1 ≤ m ∧ ρ (m + 1) ≤ ρ m}, (m : WithTop ℕ)
lemma firstPeakDepth_def (ρ : ℕ → ℝ) :
    firstPeakDepth ρ = ⨅ m ∈ {m : ℕ | 1 ≤ m ∧ ρ (m + 1) ≤ ρ m}, (m : WithTop ℕ) := rfl

/-- Single-peaked unimodality of a learning profile `ρ` on `[1, ∞)`. -/
def IsSinglePeakedUnimodal (ρ : ℕ → ℝ) : Prop := ∃ m₀ : ℕ, 1 ≤ m₀ ∧
  (∀ m : ℕ, 1 ≤ m → m < m₀ → ρ m < ρ (m + 1)) ∧ (∀ m : ℕ, m₀ ≤ m → ρ (m + 1) ≤ ρ m)

lemma firstPeakDepth_eq_coe_iff {ρ : ℕ → ℝ} {m₀ : ℕ} : firstPeakDepth ρ = (m₀ : WithTop ℕ) ↔
    1 ≤ m₀ ∧ ρ (m₀ + 1) ≤ ρ m₀ ∧ ∀ m : ℕ, 1 ≤ m → m < m₀ → ρ m < ρ (m + 1) := by
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ ρ (m + 1) ≤ ρ m}
  constructor
  · intro h
    by_cases hS : S.Nonempty
    · have hs : sInf S = m₀ := WithTop.coe_inj.mp ((ENat.natCast_sInf hS).trans h)
      have hmem : m₀ ∈ S := hs ▸ Nat.sInf_mem hS
      refine ⟨hmem.1, hmem.2, fun m hm1 hm_lt ↦ ?_⟩
      by_contra hle; exact absurd (hs ▸ Nat.sInf_le ⟨hm1, not_lt.mp hle⟩) (not_le_of_gt hm_lt)
    · have htop : firstPeakDepth ρ = ⊤ := by
        rw [firstPeakDepth_def]; exact iInf_eq_top.mpr fun m ↦ iInf_eq_top.mpr fun hm ↦
          False.elim ((Set.not_nonempty_iff_eq_empty.mp hS).subset hm)
      exact absurd (htop.symm.trans h) WithTop.top_ne_coe
  · rintro ⟨hm₀, hle, hlt⟩; rw [firstPeakDepth_def]
    refine le_antisymm (iInf₂_le m₀ ⟨hm₀, hle⟩) (le_iInf₂ fun m ⟨hm1, hmle⟩ ↦ Nat.cast_le.mpr ?_)
    by_contra hltm; exact absurd hmle (not_le_of_gt (hlt m hm1 (Nat.lt_of_not_le hltm)))

lemma firstPeakDepth_eq_top_iff {ρ : ℕ → ℝ} :
    firstPeakDepth ρ = ⊤ ↔ ∀ m : ℕ, 1 ≤ m → ρ m < ρ (m + 1) := by
  constructor
  · intro h m hm1; by_contra hle
    have hm : firstPeakDepth ρ ≤ (m : WithTop ℕ) := by
      rw [firstPeakDepth_def]; exact iInf₂_le m ⟨hm1, not_lt.mp hle⟩
    rw [h] at hm; exact WithTop.coe_ne_top (top_le_iff.mp hm)
  · intro h; rw [firstPeakDepth_def]
    exact iInf_eq_top.mpr fun m ↦ iInf_eq_top.mpr fun ⟨hm1, hle⟩ ↦
      False.elim (not_lt_of_ge hle (h m hm1))

lemma firstPeakDepth_of_isSinglePeakedUnimodal {ρ : ℕ → ℝ} {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hinc : ∀ m : ℕ, 1 ≤ m → m < m₀ → ρ m < ρ (m + 1))
    (hdec : ∀ m : ℕ, m₀ ≤ m → ρ (m + 1) ≤ ρ m) : firstPeakDepth ρ = (m₀ : WithTop ℕ) :=
  firstPeakDepth_eq_coe_iff.mpr ⟨hm₀, hdec m₀ le_rfl, hinc⟩

private lemma profileExitTime_le_of_antitone {ρ : ℕ → ℝ} {M a x y : ℕ} (hM : 1 ≤ M)
    (hρ : ∀ j, 1 ≤ j → 0 < ρ j ∧ ρ j < 1) (ha : 1 ≤ a)
    (hdec : ∀ m : ℕ, a ≤ m → ρ (m + 1) ≤ ρ m) (hx : a ≤ x) (hxy : x ≤ y) :
    profileExitTime ρ M x ≤ profileExitTime ρ M y := by
  refine nat_le_of_succ_le (fun k hk ↦ ?_) hx hxy
  rcases eq_or_lt_of_le (hdec k hk) with heq' | hlt'
  · exact ((profileExitTime_succ_eq_iff hM (ha.trans hk) (fun j hj _ ↦ (hρ j hj).1)
      (fun j hj _ ↦ (hρ j hj).2) (hρ (k + 1) (by omega)).2.le).mpr heq'.symm).symm.le
  · exact ((profileExitTime_succ_gt_iff hM (ha.trans hk) (fun j hj _ ↦ (hρ j hj).1)
      (fun j hj _ ↦ (hρ j hj).2) (hρ (k + 1) (by omega)).2.le).mpr hlt').le

private lemma profileExitTime_gt_of_strictMono {ρ : ℕ → ℝ} {M m₀ m : ℕ} (hM : 1 ≤ M)
    (hρ : ∀ j, 1 ≤ j → 0 < ρ j ∧ ρ j < 1)
    (hinc : ∀ k : ℕ, 1 ≤ k → k < m₀ → ρ k < ρ (k + 1)) (hm : 1 ≤ m) (hlt : m < m₀) :
    profileExitTime ρ M m₀ < profileExitTime ρ M m :=
  nat_gt_of_succ_lt_Icc (fun k hk1 hkb ↦ (profileExitTime_succ_lt_iff hM hk1
    (fun j hj _ ↦ (hρ j hj).1) (fun j hj _ ↦ (hρ j hj).2)
    (hρ (k + 1) (by omega)).2.le).mpr (hinc k hk1 hkb)) hm le_rfl hlt

/-- Global minimality of `firstPeakDepth ρ` for `profileExitTime ρ M` (`thm:nm-margin`). -/
theorem firstPeakDepth_isGlobalMin {ρ : ℕ → ℝ} {M m₀ : ℕ} (hM : 1 ≤ M)
    (hρ : ∀ j, 1 ≤ j → 0 < ρ j ∧ ρ j < 1) (hu : IsSinglePeakedUnimodal ρ)
    (hpk : firstPeakDepth ρ = (m₀ : WithTop ℕ)) :
    1 ≤ m₀ ∧ ∀ m : ℕ, 1 ≤ m → profileExitTime ρ M m₀ ≤ profileExitTime ρ M m := by
  obtain ⟨m₁, hm₁, hinc, hdec⟩ := hu
  obtain rfl : m₀ = m₁ := WithTop.coe_inj.mp
    (hpk.symm.trans (firstPeakDepth_of_isSinglePeakedUnimodal hm₁ hinc hdec))
  refine ⟨hm₁, fun m hm ↦ ?_⟩
  rcases lt_trichotomy m m₀ with hlt | rfl | hgt
  · exact (profileExitTime_gt_of_strictMono hM hρ hinc hm hlt).le
  · rfl
  · exact profileExitTime_le_of_antitone hM hρ hm₁ hdec le_rfl hgt.le

/-- Strict global minimality when `ρ` strictly decreases at `m₀` (`ρ (m₀ + 1) < ρ m₀`). -/
theorem firstPeakDepth_isStrictGlobalMin {ρ : ℕ → ℝ} {M m₀ : ℕ} (hM : 1 ≤ M)
    (hρ : ∀ j, 1 ≤ j → 0 < ρ j ∧ ρ j < 1) (hm₀ : 1 ≤ m₀)
    (hinc : ∀ m : ℕ, 1 ≤ m → m < m₀ → ρ m < ρ (m + 1)) (hdrop : ρ (m₀ + 1) < ρ m₀)
    (hdec : ∀ m : ℕ, m₀ ≤ m → ρ (m + 1) ≤ ρ m) :
    ∀ m : ℕ, 1 ≤ m → m ≠ m₀ → profileExitTime ρ M m₀ < profileExitTime ρ M m := by
  intro m hm hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact profileExitTime_gt_of_strictMono hM hρ hinc hm hlt
  · have hstep : profileExitTime ρ M m₀ < profileExitTime ρ M (m₀ + 1) :=
      (profileExitTime_succ_gt_iff hM hm₀ (fun j hj _ ↦ (hρ j hj).1)
        (fun j hj _ ↦ (hρ j hj).2) (hρ (m₀ + 1) (by omega)).2.le).mpr hdrop
    exact hstep.trans_le (profileExitTime_le_of_antitone hM hρ (by omega)
      (fun k hk ↦ hdec k (by omega)) le_rfl hgt)

/-- Antitonicity of `profileExitTime ρ M` under monotone learning (`cor:nm-recover`). -/
theorem profileExitTime_antitoneOn_of_monotoneOn {ρ : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hρ : ∀ j, 1 ≤ j → 0 < ρ j ∧ ρ j ≤ 1) (hmono : ∀ j, 1 ≤ j → ρ j ≤ ρ (j + 1)) :
    AntitoneOn (profileExitTime ρ M) (Set.Ici 1) := by
  intro x (hx : 1 ≤ x) y _ hxy
  refine nat_ge_of_succ_le (fun m hm ↦ ?_) hx hxy
  rw [← sub_nonpos, profileExitTime_succ_sub ρ M hm]
  refine mul_nonpos_of_nonneg_of_nonpos (profileSurvProd_nonneg fun j hj _ ↦ (hρ j hj).2) ?_
  by_cases hm1 : ρ m = 1
  · simp [profileLift_def, hm1, Nat.ne_of_gt hM]
  · have hmlt : ρ m < 1 := lt_of_le_of_ne (hρ m hm).2 hm1
    have hb0 := profileLift_pos hM (hρ m hm).1 (hρ m hm).2
    have hb'0 := profileLift_pos hM (hρ (m + 1) (by omega)).1 (hρ (m + 1) (by omega)).2
    rw [margin_bracket_sign hb0 hb'0]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos hb0 hb'0).le
    have hble : profileLift M ρ m ≤ profileLift M ρ (m + 1) := by
      rcases eq_or_lt_of_le (hmono m hm) with heq | hlt
      · simp [profileLift_def, heq]
      · exact ((profileLift_lt_iff hM (hρ m hm).2 (hρ (m + 1) (by omega)).2).mpr hlt).le
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (profileLift_lt_one hmlt).le)
      (sub_nonpos.mpr hble)

/-- Strictly increasing profiles have `firstPeakDepth ρ = ⊤` (`cor:nm-recover`). -/
theorem firstPeakDepth_eq_top_of_strictMonoOn {ρ : ℕ → ℝ} (hinc : ∀ j, 1 ≤ j → ρ j < ρ (j + 1)) :
    firstPeakDepth ρ = ⊤ := firstPeakDepth_eq_top_iff.mpr hinc

/-- Counterexample showing weak monotonicity does not force `firstPeakDepth ρ = ⊤`. -/
theorem exists_monotone_firstPeakDepth_ne_top :
    ∃ ρ : ℕ → ℝ, (∀ j, 1 ≤ j → 0 < ρ j ∧ ρ j < 1) ∧
      (∀ j, 1 ≤ j → ρ j ≤ ρ (j + 1)) ∧ firstPeakDepth ρ ≠ ⊤ := by
  refine ⟨fun _ ↦ 1 / 2, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ ↦ le_rfl, ?_⟩
  rw [firstPeakDepth_eq_coe_iff.mpr ⟨le_rfl, le_rfl, fun m hm1 hm_lt ↦ by omega⟩]
  exact WithTop.coe_ne_top

/-- Unclamped bias--variance learning profile `q0 + g * (1 - exp (-c * j)) - d * (j - 1)`. -/
def rawBiasVarProfile (q0 g c d : ℝ) (j : ℕ) : ℝ :=
  q0 + g * (1 - Real.exp (-c * j)) - d * ((j : ℝ) - 1)
lemma rawBiasVarProfile_def (q0 g c d : ℝ) (j : ℕ) :
    rawBiasVarProfile q0 g c d j = q0 + g * (1 - Real.exp (-c * j)) - d * ((j : ℝ) - 1) := rfl

/-- Clamped bias--variance learning profile (`eq:biasvar`). -/
def biasVarProfile (ρMin q0 g c d : ℝ) (j : ℕ) : ℝ :=
  max ρMin (min (1 - ρMin) (rawBiasVarProfile q0 g c d j))
lemma biasVarProfile_def (ρMin q0 g c d : ℝ) (j : ℕ) : biasVarProfile ρMin q0 g c d j =
    max ρMin (min (1 - ρMin) (rawBiasVarProfile q0 g c d j)) := rfl

private lemma rawBiasVar_succ_sub (q0 g c d : ℝ) (m : ℕ) :
    rawBiasVarProfile q0 g c d (m + 1) - rawBiasVarProfile q0 g c d m =
      g * Real.exp (-c * m) * (1 - Real.exp (-c)) - d := by
  rw [rawBiasVarProfile_def, rawBiasVarProfile_def]
  have hexp : Real.exp (-c * ((m + 1 : ℕ) : ℝ)) = Real.exp (-c * m) * Real.exp (-c) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp]; push_cast; ring

private lemma rawBiasVar_lt_succ_of_le {q0 g c d : ℝ} (hg : 0 < g) (hc : 0 < c) (hd : 0 < d)
    {m : ℕ} (hy : ((m + 1 : ℕ) : ℝ) ≤ c⁻¹ * Real.log (g * c / d)) :
    rawBiasVarProfile q0 g c d m < rawBiasVarProfile q0 g c d (m + 1) := by
  have h1 : c * Real.exp (-c) < 1 - Real.exp (-c) := by
    have := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hc.ne') (Real.exp_pos (-c))
    rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; linarith
  have hmul : Real.exp (-c * m) * Real.exp (-c) = Real.exp (-c * ((m + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hle : c * ((m + 1 : ℕ) : ℝ) ≤ Real.log (g * c / d) := by
    have := mul_le_mul_of_nonneg_left hy hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  have hexp : Real.exp (c * ((m + 1 : ℕ) : ℝ)) ≤ g * c / d := by
    simpa [Real.exp_log (div_pos (mul_pos hg hc) hd)] using Real.exp_le_exp.mpr hle
  have hcy : d ≤ g * c * Real.exp (-c * ((m + 1 : ℕ) : ℝ)) := by
    rw [show -c * ((m + 1 : ℕ) : ℝ) = -(c * ((m + 1 : ℕ) : ℝ)) by ring, Real.exp_neg]
    calc d = g * c * (g * c / d)⁻¹ := by field_simp
      _ ≤ g * c * (Real.exp (c * ((m + 1 : ℕ) : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hexp) (by positivity)
  have hlt := mul_lt_mul_of_pos_left h1 (mul_pos hg (Real.exp_pos (-c * m)))
  have hstep : d ≤ g * Real.exp (-c * m) * (c * Real.exp (-c)) :=
    hcy.trans_eq (by rw [← hmul]; ring)
  rw [← sub_pos, rawBiasVar_succ_sub]; linarith

private lemma rawBiasVar_succ_lt_of_exp_le {q0 g c d : ℝ} (hg : 0 < g) (hc : 0 < c) {m : ℕ}
    (hle : g * c * Real.exp (-c * m) ≤ d) :
    rawBiasVarProfile q0 g c d (m + 1) < rawBiasVarProfile q0 g c d m := by
  have hlt := mul_lt_mul_of_pos_left
    (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hc.ne')] : 1 - Real.exp (-c) < c)
    (mul_pos hg (Real.exp_pos (-c * m)))
  rw [← sub_lt_zero, rawBiasVar_succ_sub]
  linarith [show g * Real.exp (-c * m) * c = g * c * Real.exp (-c * m) by ring]

private lemma rawBiasVar_succ_lt_of_ge {q0 g c d : ℝ} (hg : 0 < g) (hc : 0 < c) (hd : 0 < d)
    {m : ℕ} (hx : c⁻¹ * Real.log (g * c / d) ≤ m) :
    rawBiasVarProfile q0 g c d (m + 1) < rawBiasVarProfile q0 g c d m := by
  refine rawBiasVar_succ_lt_of_exp_le hg hc ?_
  have hle : Real.log (g * c / d) ≤ c * m := by
    have := mul_le_mul_of_nonneg_left hx hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  have hexp : g * c / d ≤ Real.exp (c * m) := by
    simpa [Real.exp_log (div_pos (mul_pos hg hc) hd)] using Real.exp_le_exp.mpr hle
  rw [show -c * (m : ℝ) = -(c * m) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  calc g * c = (g * c / d) * d := by field_simp
    _ ≤ Real.exp (c * m) * d := mul_le_mul_of_nonneg_right hexp hd.le
    _ = d * Real.exp (c * m) := mul_comm _ _

private lemma biasVarProfile_eq_max {ρMin q0 g c d : ℝ} (hqg : q0 + g < 1 - ρMin)
    (hg : 0 < g) (hd : 0 ≤ d) {j : ℕ} (hj : 1 ≤ j) : rawBiasVarProfile q0 g c d j < 1 - ρMin ∧
      biasVarProfile ρMin q0 g c d j = max ρMin (rawBiasVarProfile q0 g c d j) := by
  have hlt : rawBiasVarProfile q0 g c d j < 1 - ρMin := by
    rw [rawBiasVarProfile_def]
    have h1 : 1 - Real.exp (-c * j) < 1 := by linarith [Real.exp_pos (-c * (j : ℝ))]
    have h2 : 0 ≤ d * ((j : ℝ) - 1) :=
      mul_nonneg hd (by linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj])
    nlinarith
  exact ⟨hlt, by rw [biasVarProfile_def, min_eq_right hlt.le]⟩

private lemma biasVarProfile_one_gt {q0 g c d ρMin : ℝ} (hq0 : ρMin < q0) (hg : 0 < g)
    (hc : 0 < c) : ρMin < rawBiasVarProfile q0 g c d 1 := by
  rw [rawBiasVarProfile_def]
  have hexp : Real.exp (-c * ((1 : ℕ) : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by simpa using neg_lt_zero.mpr hc)
  simp only [Nat.cast_one, sub_self, mul_zero, sub_zero, mul_one] at hexp ⊢; nlinarith

private lemma biasVarProfile_mem_Ioo {ρMin q0 g c d : ℝ} (hρMin : 0 < ρMin) (hq0 : ρMin < q0)
    (hqg : q0 + g < 1 - ρMin) (hg : 0 < g) (hd : 0 ≤ d) {j : ℕ} (hj : 1 ≤ j) :
    0 < biasVarProfile ρMin q0 g c d j ∧ biasVarProfile ρMin q0 g c d j < 1 := by
  obtain ⟨hlt, heq⟩ := biasVarProfile_eq_max hqg hg hd hj
  rw [heq]; exact ⟨lt_of_lt_of_le hρMin (le_max_left _ _), max_lt (by linarith) (by linarith)⟩

private lemma biasVarProfile_unimodal_transfer {ρMin q0 g c d : ℝ} (hq0 : ρMin < q0)
    (hqg : q0 + g < 1 - ρMin) (hg : 0 < g) (hc : 0 < c) (hd : 0 ≤ d) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hinc : ∀ m : ℕ, 1 ≤ m → m < m₀ →
      rawBiasVarProfile q0 g c d m < rawBiasVarProfile q0 g c d (m + 1))
    (hdec : ∀ m : ℕ, m₀ ≤ m → rawBiasVarProfile q0 g c d (m + 1) ≤ rawBiasVarProfile q0 g c d m) :
    IsSinglePeakedUnimodal (biasVarProfile ρMin q0 g c d) ∧
      firstPeakDepth (biasVarProfile ρMin q0 g c d) = (m₀ : WithTop ℕ) := by
  have hraw_gt : ∀ j : ℕ, 1 ≤ j → j ≤ m₀ → ρMin < rawBiasVarProfile q0 g c d j := by
    intro j hj1 hj2; induction j with
    | zero => omega
    | succ k ih => cases k with
      | zero => exact biasVarProfile_one_gt hq0 hg hc
      | succ k => exact (ih (by omega) (by omega)).trans (hinc (k + 1) (by omega) (by omega))
  have hclamp : ∀ j : ℕ, 1 ≤ j → j ≤ m₀ →
      biasVarProfile ρMin q0 g c d j = rawBiasVarProfile q0 g c d j := fun j hj1 hj2 ↦ by
    rw [(biasVarProfile_eq_max hqg hg hd hj1).2, max_eq_right (hraw_gt j hj1 hj2).le]
  have hinc' : ∀ m : ℕ, 1 ≤ m → m < m₀ →
      biasVarProfile ρMin q0 g c d m < biasVarProfile ρMin q0 g c d (m + 1) := fun m hm1 hlt ↦ by
    rw [hclamp m hm1 hlt.le, hclamp (m + 1) (by omega) hlt]; exact hinc m hm1 hlt
  have hdec' : ∀ m : ℕ, m₀ ≤ m →
      biasVarProfile ρMin q0 g c d (m + 1) ≤ biasVarProfile ρMin q0 g c d m := fun m hm ↦ by
    rw [(biasVarProfile_eq_max hqg hg hd (by omega : 1 ≤ m + 1)).2,
      (biasVarProfile_eq_max hqg hg hd (hm₀.trans hm)).2]
    exact max_le_max_left ρMin (hdec m hm)
  exact ⟨⟨m₀, hm₀, hinc', hdec'⟩, firstPeakDepth_of_isSinglePeakedUnimodal hm₀ hinc' hdec'⟩

/-- Bias--variance profile (`prop:nm-biasvar` (a)): when `0 < d < g * c`, `biasVarProfile` is
unimodal with `firstPeakDepth ∈ {Nat.floor jStar, Nat.ceil jStar}`. -/
theorem biasVarProfile_unimodal_of_lt {ρMin q0 g c d : ℝ} (hq0 : ρMin < q0)
    (hqg : q0 + g < 1 - ρMin) (hg : 0 < g) (hc : 0 < c) (hd0 : 0 < d) (hdgc : d < g * c) :
    let jStar : ℝ := c⁻¹ * Real.log (g * c / d)
    IsSinglePeakedUnimodal (biasVarProfile ρMin q0 g c d) ∧
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ firstPeakDepth (biasVarProfile ρMin q0 g c d) = (m₀ : WithTop ℕ) ∧
        (m₀ = Nat.floor jStar ∨ m₀ = Nat.ceil jStar) := by
  intro jStar
  have hjStar_pos : 0 < jStar := mul_pos (inv_pos.mpr hc) (Real.log_pos ((one_lt_div hd0).mpr hdgc))
  by_cases hjle1 : jStar ≤ 1
  · have hceil : Nat.ceil jStar = 1 :=
      (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using hjStar_pos, by simpa using hjle1⟩
    have htr := biasVarProfile_unimodal_transfer hq0 hqg hg hc hd0.le (m₀ := 1) le_rfl
      (fun _ _ hm_lt ↦ by omega)
      (fun m hm ↦ (rawBiasVar_succ_lt_of_ge hg hc hd0 (hjle1.trans (by exact_mod_cast hm))).le)
    exact ⟨htr.1, 1, le_rfl, htr.2, Or.inr hceil.symm⟩
  · have hjgt1 : 1 < jStar := lt_of_not_ge hjle1
    let n : ℕ := Nat.floor jStar
    have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hjgt1.le)
    have hn_le : (n : ℝ) ≤ jStar := Nat.floor_le hjStar_pos.le
    have hlt_n1 : jStar < (n + 1 : ℕ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one jStar
    by_cases hcmp : rawBiasVarProfile q0 g c d (n + 1) ≤ rawBiasVarProfile q0 g c d n
    · have htr := biasVarProfile_unimodal_transfer hq0 hqg hg hc hd0.le hn1
        (fun m _ hm_lt ↦ rawBiasVar_lt_succ_of_le hg hc hd0 ((Nat.cast_le.mpr hm_lt).trans hn_le))
        (fun m hm ↦ by
          rcases eq_or_lt_of_le hm with rfl | hgt
          · exact hcmp
          · exact (rawBiasVar_succ_lt_of_ge hg hc hd0 (hlt_n1.le.trans (by exact_mod_cast hgt))).le)
      exact ⟨htr.1, n, hn1, htr.2, Or.inl rfl⟩
    · have hlt_raw := lt_of_not_ge hcmp
      have hn_lt_j : (n : ℝ) < jStar := by
        rcases eq_or_lt_of_le hn_le with heq | hlt
        · exact absurd (rawBiasVar_succ_lt_of_ge hg hc hd0 heq.symm.le) (not_lt_of_gt hlt_raw)
        · exact hlt
      have hceil : Nat.ceil jStar = n + 1 :=
        (Nat.ceil_eq_iff (by omega)).mpr ⟨by exact_mod_cast hn_lt_j, by exact_mod_cast hlt_n1.le⟩
      have htr := biasVarProfile_unimodal_transfer hq0 hqg hg hc hd0.le (by omega : 1 ≤ n + 1)
        (fun m _ hm_lt ↦ by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm_lt) with rfl | hlt
          · exact hlt_raw
          · exact rawBiasVar_lt_succ_of_le hg hc hd0 ((Nat.cast_le.mpr hlt).trans hn_le))
        (fun m hm ↦
          (rawBiasVar_succ_lt_of_ge hg hc hd0 (hlt_n1.le.trans (by exact_mod_cast hm))).le)
      exact ⟨htr.1, n + 1, by omega, htr.2, Or.inr hceil.symm⟩

/-- When `g * c ≤ d`, `biasVarProfile` is antitone on `1 ≤ j` (`prop:nm-biasvar` (b)). -/
theorem biasVarProfile_antitoneOn_of_le {ρMin q0 g c d : ℝ} (hqg : q0 + g < 1 - ρMin) (hg : 0 < g)
    (hc : 0 < c) (hd : g * c ≤ d) : AntitoneOn (biasVarProfile ρMin q0 g c d) (Set.Ici 1) := by
  have hd0 : 0 ≤ d := (mul_pos hg hc).le.trans hd
  intro x (hx : 1 ≤ x) y _ hxy
  refine nat_ge_of_succ_le (fun m hm ↦ ?_) hx hxy
  rw [(biasVarProfile_eq_max hqg hg hd0 (by omega : 1 ≤ m + 1)).2,
    (biasVarProfile_eq_max hqg hg hd0 hm).2]
  refine max_le_max_left ρMin (rawBiasVar_succ_lt_of_exp_le hg hc ?_).le
  have hexp := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg m))
  nlinarith [mul_pos hg hc]

/-- When `g * c ≤ d`, `firstPeakDepth (biasVarProfile ρMin q0 g c d) = 1` (`prop:nm-biasvar` (b)).
-/
theorem biasVarProfile_firstPeakDepth_of_le {ρMin q0 g c d : ℝ} (hqg : q0 + g < 1 - ρMin)
    (hg : 0 < g) (hc : 0 < c) (hd : g * c ≤ d) :
    firstPeakDepth (biasVarProfile ρMin q0 g c d) = ((1 : ℕ) : WithTop ℕ) :=
  firstPeakDepth_eq_coe_iff.mpr
    ⟨le_rfl, biasVarProfile_antitoneOn_of_le hqg hg hc hd (by simp : (1 : ℕ) ∈ Set.Ici 1)
      (by simp : (2 : ℕ) ∈ Set.Ici 1) (by norm_num), fun m hm1 hm_lt ↦ by omega⟩

/-- When `d = 0`, `biasVarProfile` reduces to `satProb q0 (q0 + g) c` (`prop:nm-biasvar` (c)). -/
theorem biasVarProfile_eq_satProb_of_zero {ρMin q0 g c : ℝ} (hq0 : ρMin < q0)
    (hqg : q0 + g < 1 - ρMin) (hg : 0 < g) (hc : 0 ≤ c) (j : ℕ) :
    biasVarProfile ρMin q0 g c 0 j = satProb q0 (q0 + g) c j := by
  have hraw : rawBiasVarProfile q0 g c 0 j = satProb q0 (q0 + g) c j := by
    rw [rawBiasVarProfile_def, satProb_def]; ring
  rw [biasVarProfile_def, hraw, min_eq_right ((satProb_le (by linarith) j).trans hqg.le),
    max_eq_right (hq0.le.trans (satProb_ge (by linarith) hc j))]

/-- When `d = 0` and `c > 0`, `firstPeakDepth (biasVarProfile ρMin q0 g c 0) = ⊤`. -/
theorem biasVarProfile_firstPeakDepth_of_zero {ρMin q0 g c : ℝ} (hq0 : ρMin < q0)
    (hqg : q0 + g < 1 - ρMin) (hg : 0 < g) (hc : 0 < c) :
    firstPeakDepth (biasVarProfile ρMin q0 g c 0) = ⊤ :=
  firstPeakDepth_eq_top_of_strictMonoOn fun j _ ↦ by
    rw [biasVarProfile_eq_satProb_of_zero hq0 hqg hg hc.le j,
      biasVarProfile_eq_satProb_of_zero hq0 hqg hg hc.le (j + 1)]
    exact satProb_strictMono (by linarith) hc (Nat.lt_succ_self j)

private lemma exp_055_bounds :
    (1732 / 1000 : ℝ) < Real.exp (11 / 20) ∧ Real.exp (11 / 20) < 1734 / 1000 := by
  have hb := exp_mem_Icc_of_nonneg_le_one (x := (11 / 20 : ℝ)) (by norm_num) (by norm_num)
    (n := 5) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, (11 / 20 : ℝ) ^ m / m.factorial) =
      1 + 11 / 20 + (11 / 20) ^ 2 / 2 + (11 / 20) ^ 3 / 6 + (11 / 20) ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb; norm_num [Nat.factorial] at hb; exact ⟨by linarith, by linarith⟩

private lemma one_sub_pow_8_Ioo {r lo hi : ℝ} (hr1 : r < 1) (hhi1 : hi ≤ 1)
    (hlo : lo < r) (hhi : r < hi) : (1 - hi) ^ 8 < (1 - r) ^ 8 ∧ (1 - r) ^ 8 < (1 - lo) ^ 8 :=
  ⟨pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hhi1) (by norm_num),
    pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hr1.le) (by norm_num)⟩

private lemma nmExample_T3_bnds {ρ₁ ρ₂ ρ₃ : ℝ}
    (h1 : 2713 / 100000 < ρ₁ ∧ ρ₁ < 2717 / 100000) (h2 : 3433 / 100000 < ρ₂ ∧ ρ₂ < 3438 / 100000)
    (h3 : 3637 / 100000 < ρ₃ ∧ ρ₃ < 3641 / 100000)
    (hm1 : 0 < ρ₁ ∧ ρ₁ < 1) (hm2 : 0 < ρ₂ ∧ ρ₂ < 1) (hm3 : 0 < ρ₃ ∧ ρ₃ < 1) :
    416 / 100 < 1 + (1 - ρ₁) ^ 8 + (1 - ρ₁) ^ 8 * (1 - ρ₂) ^ 8 / (1 - (1 - ρ₃) ^ 8) ∧
      1 + (1 - ρ₁) ^ 8 + (1 - ρ₁) ^ 8 * (1 - ρ₂) ^ 8 / (1 - (1 - ρ₃) ^ 8) < 417 / 100 := by
  let x1 : ℝ := (1 - ρ₁) ^ 8; let x2 : ℝ := (1 - ρ₂) ^ 8; let x3 : ℝ := (1 - ρ₃) ^ 8
  have hx1 := one_sub_pow_8_Ioo hm1.2 (by norm_num) h1.1 h1.2
  have hx2 := one_sub_pow_8_Ioo hm2.2 (by norm_num) h2.1 h2.2
  have hx3 := one_sub_pow_8_Ioo hm3.2 (by norm_num) h3.1 h3.2
  have hden_pos : 0 < 1 - x3 := by
    linarith [pow_lt_one₀ (sub_nonneg.mpr hm3.2.le) (sub_lt_self 1 hm3.1) (by norm_num : 8 ≠ 0)]
  change 416 / 100 < 1 + x1 + x1 * x2 / (1 - x3) ∧ 1 + x1 + x1 * x2 / (1 - x3) < 417 / 100
  constructor
  · have hdiv := div_lt_div_of_pos_right
      (mul_lt_mul' hx1.1.le hx2.1 (by norm_num) (pow_pos (sub_pos.mpr hm1.2) 8)) hden_pos
    have hden : (1 - 2717 / 100000 : ℝ) ^ 8 * (1 - 3438 / 100000) ^ 8 /
        (1 - (1 - 3641 / 100000) ^ 8) <
        (1 - 2717 / 100000 : ℝ) ^ 8 * (1 - 3438 / 100000) ^ 8 / (1 - x3) :=
      div_lt_div_of_pos_left (by norm_num) hden_pos (by linarith [hx3.1])
    linarith [show (416 / 100 : ℝ) < 1 + (1 - 2717 / 100000) ^ 8 +
      (1 - 2717 / 100000) ^ 8 * (1 - 3438 / 100000) ^ 8 / (1 - (1 - 3641 / 100000) ^ 8) by
      norm_num]
  · have hdiv := div_lt_div_of_pos_right
      (mul_lt_mul' hx1.2.le hx2.2 (pow_nonneg (sub_nonneg.mpr hm2.2.le) 8) (by norm_num)) hden_pos
    have hden : (1 - 2713 / 100000 : ℝ) ^ 8 * (1 - 3433 / 100000) ^ 8 / (1 - x3) <
        (1 - 2713 / 100000 : ℝ) ^ 8 * (1 - 3433 / 100000) ^ 8 /
        (1 - (1 - 3637 / 100000) ^ 8) :=
      div_lt_div_of_pos_left (by norm_num)
        (by norm_num : (0 : ℝ) < 1 - (1 - 3637 / 100000) ^ 8) (by linarith [hx3.2])
    linarith [show 1 + (1 - 2713 / 100000 : ℝ) ^ 8 +
      (1 - 2713 / 100000) ^ 8 * (1 - 3433 / 100000) ^ 8 / (1 - (1 - 3637 / 100000) ^ 8) <
      417 / 100 by norm_num]

/-- Verification of `tab:nm-example`: `M = 8, q0 = 0.006, g = 0.05, c = 0.55, d = 0.005` has
`firstPeakDepth = 3`, strict global minimum of `profileExitTime` at `3`, and `4.16 < T(3) < 4.17`.
-/
theorem nmExample_firstPeakDepth {ρMin : ℝ} (hρMin : 0 < ρMin) (hq0 : ρMin < 6 / 1000) :
    let ρ := biasVarProfile ρMin (6 / 1000) (5 / 100) (55 / 100) (5 / 1000)
    firstPeakDepth ρ = (3 : WithTop ℕ) ∧ IsSinglePeakedUnimodal ρ ∧
      (∀ m : ℕ, 1 ≤ m → m ≠ 3 → profileExitTime ρ 8 3 < profileExitTime ρ 8 m) ∧
      (416 / 100 < profileExitTime ρ 8 3 ∧ profileExitTime ρ 8 3 < 417 / 100) := by
  intro ρ
  let u : ℝ := Real.exp (11 / 20)
  obtain ⟨hu_lo, hu_hi⟩ := exp_055_bounds
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_inv_lo : (1734 / 1000 : ℝ)⁻¹ < u⁻¹ := inv_strictAnti₀ hu_pos hu_hi
  have hu_inv_hi : u⁻¹ < (1732 / 1000 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hu_lo
  have hpow_eq : ∀ k : ℕ, Real.exp (-(55 / 100 : ℝ) * k) = u⁻¹ ^ k := fun k ↦ by
    rw [show -(55 / 100 : ℝ) * k = -(k * (11 / 20)) by ring, Real.exp_neg, Real.exp_nat_mul,
      inv_pow]
  have hdiff_eq : ∀ k : ℕ, rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) (k + 1) -
      rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) k =
      (5 / 100) * (u⁻¹ ^ k * (1 - u⁻¹)) - 5 / 1000 := fun k ↦ by
    rw [rawBiasVarProfile_def, rawBiasVarProfile_def, hpow_eq k, hpow_eq (k + 1), pow_succ]
    push_cast; ring
  have h12 : rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) 1 <
      rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) 2 := by
    rw [← sub_pos, hdiff_eq 1, pow_one]; nlinarith
  have h23 : rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) 2 <
      rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) 3 := by
    rw [← sub_pos, hdiff_eq 2]; have := pow_le_pow_left₀ (by norm_num) hu_inv_lo.le 2; nlinarith
  have h34 : rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) 4 <
      rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) 3 := by
    rw [← sub_lt_zero, hdiff_eq 3]
    have := pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) hu_inv_hi.le 3; nlinarith
  have hjStar_lt4 : (55 / 100 : ℝ)⁻¹ * Real.log ((5 / 100) * (55 / 100) / (5 / 1000)) < 4 := by
    have hlog : Real.log ((5 / 100) * (55 / 100) / (5 / 1000)) < ((4 : ℕ) : ℝ) * (11 / 20) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num), Real.exp_nat_mul]
      have := pow_lt_pow_left₀ hu_lo (by norm_num) (by norm_num : 4 ≠ 0)
      linarith [show (5 / 100 : ℝ) * (55 / 100) / (5 / 1000) < (1732 / 1000) ^ 4 by norm_num]
    linarith [mul_lt_mul_of_pos_left hlog (show (0 : ℝ) < (55 / 100)⁻¹ by norm_num)]
  have hinc : ∀ m : ℕ, 1 ≤ m → m < 3 →
      rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) m <
        rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) (m + 1) :=
    fun m _ hm_lt ↦ by rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl <;> assumption
  have hdec : ∀ m : ℕ, 3 ≤ m →
      rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) (m + 1) ≤
        rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) m := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact h34.le
    · exact (rawBiasVar_succ_lt_of_ge (by norm_num) (by norm_num) (by norm_num)
        (hjStar_lt4.le.trans (by exact_mod_cast hgt))).le
  have htr := biasVarProfile_unimodal_transfer hq0 (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (m₀ := 3) (by omega) hinc hdec
  have hraw3 := (biasVarProfile_one_gt hq0 (by norm_num) (by norm_num)).trans (h12.trans h23)
  have hraw4 : ρMin < rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) 4 := by
    rw [rawBiasVarProfile_def, hpow_eq 4]
    have := pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) hu_inv_hi.le 4; nlinarith
  have hρ_eq : ∀ j, 1 ≤ j → j ≤ 4 →
      ρ j = rawBiasVarProfile (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) j := fun j hj1 hj4 ↦ by
    rw [show ρ j = biasVarProfile ρMin (6 / 1000) (5 / 100) (55 / 100) (5 / 1000) j from rfl,
      (biasVarProfile_eq_max (by linarith) (by norm_num) (by norm_num) hj1).2, max_eq_right]
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
    · exact (biasVarProfile_one_gt hq0 (by norm_num) (by norm_num)).le
    · exact ((biasVarProfile_one_gt hq0 (by norm_num) (by norm_num)).trans h12).le
    · exact hraw3.le
    · exact hraw4.le
  have hρ_mem : ∀ j, 1 ≤ j → 0 < ρ j ∧ ρ j < 1 := fun j hj ↦
    biasVarProfile_mem_Ioo hρMin hq0 (by linarith) (by norm_num) (by norm_num) hj
  obtain ⟨m₀, hm₀, hinc_ρ, hdec_ρ⟩ := htr.1
  obtain rfl : m₀ = 3 := WithTop.coe_inj.mp
    ((firstPeakDepth_of_isSinglePeakedUnimodal hm₀ hinc_ρ hdec_ρ).symm.trans htr.2)
  have hdrop : ρ 4 < ρ 3 := by
    rw [hρ_eq 4 (by norm_num) le_rfl, hρ_eq 3 (by norm_num) (by norm_num)]; exact h34
  have h1_bnds : (2713 / 100000 : ℝ) < ρ 1 ∧ ρ 1 < 2717 / 100000 := by
    rw [hρ_eq 1 le_rfl (by norm_num), rawBiasVarProfile_def, hpow_eq 1, pow_one]
    push_cast; exact ⟨by nlinarith, by nlinarith⟩
  have h2_bnds : (3433 / 100000 : ℝ) < ρ 2 ∧ ρ 2 < 3438 / 100000 := by
    rw [hρ_eq 2 (by norm_num) (by norm_num), rawBiasVarProfile_def, hpow_eq 2]
    have := pow_le_pow_left₀ (by norm_num) hu_inv_lo.le 2
    have := pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) hu_inv_hi.le 2
    push_cast; exact ⟨by nlinarith, by nlinarith⟩
  have h3_bnds : (3637 / 100000 : ℝ) < ρ 3 ∧ ρ 3 < 3641 / 100000 := by
    rw [hρ_eq 3 (by norm_num) (by norm_num), rawBiasVarProfile_def, hpow_eq 3]
    have := pow_le_pow_left₀ (by norm_num) hu_inv_lo.le 3
    have := pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) hu_inv_hi.le 3
    push_cast; exact ⟨by nlinarith, by nlinarith⟩
  have hT3_eq : profileExitTime ρ 8 3 =
      1 + (1 - ρ 1) ^ 8 + (1 - ρ 1) ^ 8 * (1 - ρ 2) ^ 8 / (1 - (1 - ρ 3) ^ 8) := by
    simp only [profileExitTime_def, Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, profileSurvProd_zero, profileSurvProd_succ, profileLift_def, one_mul,
      sub_sub_cancel]
  have hT3_bnds := nmExample_T3_bnds h1_bnds h2_bnds h3_bnds (hρ_mem 1 le_rfl)
    (hρ_mem 2 (by norm_num)) (hρ_mem 3 (by norm_num))
  rw [← hT3_eq] at hT3_bnds
  exact ⟨htr.2, htr.1, firstPeakDepth_isStrictGlobalMin (by norm_num : 1 ≤ 8) hρ_mem (by omega)
    hinc_ρ hdrop hdec_ρ, hT3_bnds⟩

/-- Weak adaptive-depth dominance (`cor:nm-adaptive`). -/
theorem sum_profileExitTime_adaptive_le {ι : Type*} (s : Finset ι) (M : ℕ) (ρ : ι → ℕ → ℝ)
    (m : ι → ℕ) (hm : ∀ k ∈ s, 1 ≤ m k ∧ ∀ n : ℕ, 1 ≤ n →
      profileExitTime (ρ k) M (m k) ≤ profileExitTime (ρ k) M n) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    ∑ k ∈ s, profileExitTime (ρ k) M (m k) ≤ ∑ k ∈ s, profileExitTime (ρ k) M m₀ :=
  Finset.sum_le_sum fun k hk ↦ (hm k hk).2 m₀ hm₀

/-- Strict adaptive-depth dominance when no fixed depth minimizes all levels simultaneously
(`cor:nm-adaptive`). -/
theorem sum_profileExitTime_adaptive_lt_of_no_common_min {ι : Type*} (s : Finset ι) (M : ℕ)
    (ρ : ι → ℕ → ℝ) (m : ι → ℕ) (hm : ∀ k ∈ s, 1 ≤ m k ∧ ∀ n : ℕ, 1 ≤ n →
      profileExitTime (ρ k) M (m k) ≤ profileExitTime (ρ k) M n)
    (hno : ¬ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ k ∈ s, ∀ n : ℕ, 1 ≤ n →
      profileExitTime (ρ k) M m₀ ≤ profileExitTime (ρ k) M n) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    ∑ k ∈ s, profileExitTime (ρ k) M (m k) < ∑ k ∈ s, profileExitTime (ρ k) M m₀ := by
  have hex : ∃ k ∈ s, profileExitTime (ρ k) M (m k) < profileExitTime (ρ k) M m₀ := by
    by_contra hnot; push Not at hnot
    exact hno ⟨m₀, hm₀, fun k hk n hn ↦ (hnot k hk).trans ((hm k hk).2 n hn)⟩
  obtain ⟨k₀, hk₀, hlt⟩ := hex
  exact Finset.sum_lt_sum (fun k hk ↦ (hm k hk).2 m₀ hm₀) ⟨k₀, hk₀, hlt⟩

/-- Strict adaptive-depth dominance when minimizers are unique and not all equal
(`cor:nm-adaptive`). -/
theorem sum_profileExitTime_adaptive_lt_of_unique_mins {ι : Type*} (s : Finset ι) (M : ℕ)
    (ρ : ι → ℕ → ℝ) (m : ι → ℕ) (huniq : ∀ k ∈ s, 1 ≤ m k ∧ ∀ n : ℕ, 1 ≤ n → n ≠ m k →
      profileExitTime (ρ k) M (m k) < profileExitTime (ρ k) M n)
    {k₁ k₂ : ι} (hk₁ : k₁ ∈ s) (hk₂ : k₂ ∈ s) (hne : m k₁ ≠ m k₂) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    ∑ k ∈ s, profileExitTime (ρ k) M (m k) < ∑ k ∈ s, profileExitTime (ρ k) M m₀ :=
  sum_profileExitTime_adaptive_lt_of_no_common_min s M ρ m
    (fun k hk ↦ ⟨(huniq k hk).1, fun n hn ↦ by
      rcases eq_or_ne n (m k) with rfl | hne'; · rfl
      exact ((huniq k hk).2 n hn hne').le⟩)
    (fun ⟨m', hm', hmin⟩ ↦ by
      have h1 : m' = m k₁ := by
        by_contra hne1; linarith [hmin k₁ hk₁ (m k₁) (huniq k₁ hk₁).1, (huniq k₁ hk₁).2 m' hm' hne1]
      have h2 : m' = m k₂ := by
        by_contra hne2; linarith [hmin k₂ hk₂ (m k₂) (huniq k₂ hk₂).1, (huniq k₂ hk₂).2 m' hm' hne2]
      exact hne (h1.symm.trans h2)) hm₀

private lemma exp_one_bounds : (8 / 3 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 87 / 32 := by
  have hb := exp_mem_Icc_of_nonneg_le_one (x := (1 : ℝ)) zero_le_one le_rfl (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / m.factorial) = 8 / 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hrem : (1 : ℝ) ^ 4 * ((4 : ℕ) + 1) / ((4 : ℕ).factorial * (4 : ℕ)) = 5 / 96 := by
    norm_num [Nat.factorial]
  rw [hsum, hrem] at hb; exact ⟨hb.1, by linarith [hb.2]⟩

private lemma biasVar_unit_clamped {d : ℝ} {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hdec : ∀ m : ℕ, m₀ ≤ m →
      rawBiasVarProfile (1 / 100) 1 1 d (m + 1) ≤ rawBiasVarProfile (1 / 100) 1 1 d m)
    (hle : ∀ j : ℕ, 1 ≤ j →
      rawBiasVarProfile (1 / 100) 1 1 d j ≤ rawBiasVarProfile (1 / 100) 1 1 d m₀)
    (htop : rawBiasVarProfile (1 / 100) 1 1 d m₀ < 1 - 1 / 1000) :
    let ρ := biasVarProfile (1 / 1000) (1 / 100) 1 1 d
    (∀ j : ℕ, 1 ≤ j → ρ j = max (1 / 1000) (rawBiasVarProfile (1 / 100) 1 1 d j)) ∧
      (∀ j : ℕ, 1 ≤ j → 0 < ρ j ∧ ρ j < 1) ∧ (∀ m : ℕ, m₀ ≤ m → ρ (m + 1) ≤ ρ m) := by
  intro ρ
  have hρ_eq : ∀ j : ℕ, 1 ≤ j → ρ j = max (1 / 1000) (rawBiasVarProfile (1 / 100) 1 1 d j) :=
    fun j hj ↦ by rw [show ρ j = biasVarProfile _ _ _ _ _ j from rfl, biasVarProfile_def,
      min_eq_right ((hle j hj).trans htop.le)]
  refine ⟨hρ_eq, fun j hj ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hρ_eq j hj]; exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) ((hle j hj).trans_lt (by linarith))⟩
  · rw [hρ_eq (m + 1) (by omega), hρ_eq m (hm₀.trans hm)]; exact max_le_max_left _ (hdec m hm)

/-- Two-level counterexample showing unequal first-peak depths `m₁* = 1 ≠ 2 = m₂*` can still yield
exact equality between adaptive and optimal fixed-depth total exit times (`cor:nm-adaptive`). -/
theorem exists_biasVar_tied_peak_equal_adaptive_vs_fixed :
    let ρ₁ := biasVarProfile (1 / 1000) (1 / 100) 1 1 (Real.exp (-1) - Real.exp (-2))
    let ρ₂ := biasVarProfile (1 / 1000) (1 / 100) 1 1 (3 / 20)
    firstPeakDepth ρ₁ = (1 : WithTop ℕ) ∧ firstPeakDepth ρ₂ = (2 : WithTop ℕ) ∧
      (1 : WithTop ℕ) ≠ (2 : WithTop ℕ) ∧ ∀ {M : ℕ}, 1 ≤ M →
        profileExitTime ρ₁ M 1 + profileExitTime ρ₂ M 2 =
          profileExitTime ρ₁ M 2 + profileExitTime ρ₂ M 2 ∧
        ∀ m : ℕ, 1 ≤ m → profileExitTime ρ₁ M 2 + profileExitTime ρ₂ M 2 ≤
          profileExitTime ρ₁ M m + profileExitTime ρ₂ M m := by
  intro ρ₁ ρ₂
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have he1_lo : (32 / 87 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]; exact (inv_anti₀ (Real.exp_pos 1) he_hi).trans_eq' (by norm_num)
  have he1_hi : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) he_lo).trans_eq (by norm_num)
  have he2_hi : Real.exp (-2) ≤ 9 / 64 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
    exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) he_lo 2)).trans_eq (by norm_num)
  have hd1_gt : Real.exp (-2) < Real.exp (-1) - Real.exp (-2) := by
    have hmul := mul_lt_mul_of_pos_right (by linarith : (2 : ℝ) < Real.exp 1) (Real.exp_pos (-2))
    have hexp_eq : Real.exp 1 * Real.exp (-2) = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    rw [hexp_eq] at hmul; linarith
  have hraw1_eq : rawBiasVarProfile (1 / 100) 1 1 (Real.exp (-1) - Real.exp (-2)) 2 =
      rawBiasVarProfile (1 / 100) 1 1 (Real.exp (-1) - Real.exp (-2)) 1 := by
    rw [rawBiasVarProfile_def, rawBiasVarProfile_def, show -(1 : ℝ) * (2 : ℕ) = -2 by norm_num,
      show -(1 : ℝ) * (1 : ℕ) = -1 by norm_num]; push_cast; ring
  have hraw1_dec : ∀ m : ℕ, 1 ≤ m →
      rawBiasVarProfile (1 / 100) 1 1 (Real.exp (-1) - Real.exp (-2)) (m + 1) ≤
        rawBiasVarProfile (1 / 100) 1 1 (Real.exp (-1) - Real.exp (-2)) m := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact hraw1_eq.le
    · refine (rawBiasVar_succ_lt_of_exp_le zero_lt_one zero_lt_one ?_).le
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      have hexp : Real.exp (-(1 : ℝ) * m) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      linarith
  have hraw1_le1 : ∀ j : ℕ, 1 ≤ j →
      rawBiasVarProfile (1 / 100) 1 1 (Real.exp (-1) - Real.exp (-2)) j ≤
        rawBiasVarProfile (1 / 100) 1 1 (Real.exp (-1) - Real.exp (-2)) 1 := fun j hj ↦
    nat_ge_of_succ_le hraw1_dec le_rfl hj
  have hraw1_top : rawBiasVarProfile (1 / 100) 1 1 (Real.exp (-1) - Real.exp (-2)) 1 <
      1 - 1 / 1000 := by rw [rawBiasVarProfile_def]; push_cast; linarith
  obtain ⟨hρ1_eq, hρ1_mem, hρ1_dec⟩ := biasVar_unit_clamped le_rfl hraw1_dec hraw1_le1 hraw1_top
  have hρ1_12 : ρ₁ 1 = ρ₁ 2 := by
    dsimp only [ρ₁]; rw [hρ1_eq 1 le_rfl, hρ1_eq 2 (by omega), hraw1_eq]
  have hpk1 : firstPeakDepth ρ₁ = (1 : WithTop ℕ) :=
    firstPeakDepth_of_isSinglePeakedUnimodal (m₀ := 1) le_rfl (fun _ _ hm_lt ↦ by omega) hρ1_dec
  have hraw2_12 : rawBiasVarProfile (1 / 100) 1 1 (3 / 20) 1 <
      rawBiasVarProfile (1 / 100) 1 1 (3 / 20) 2 := by
    rw [rawBiasVarProfile_def, rawBiasVarProfile_def, show -(1 : ℝ) * (2 : ℕ) = -2 by norm_num,
      show -(1 : ℝ) * (1 : ℕ) = -1 by norm_num]; push_cast; linarith
  have hraw2_dec : ∀ m : ℕ, 2 ≤ m →
      rawBiasVarProfile (1 / 100) 1 1 (3 / 20) (m + 1) ≤
        rawBiasVarProfile (1 / 100) 1 1 (3 / 20) m := fun m hm ↦ by
    refine (rawBiasVar_succ_lt_of_exp_le zero_lt_one zero_lt_one ?_).le
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hexp : Real.exp (-(1 : ℝ) * m) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hraw2_le2 : ∀ j : ℕ, 1 ≤ j →
      rawBiasVarProfile (1 / 100) 1 1 (3 / 20) j ≤
        rawBiasVarProfile (1 / 100) 1 1 (3 / 20) 2 := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | hgt
    · exact hraw2_12.le
    · exact nat_ge_of_succ_le hraw2_dec le_rfl hgt
  have hraw2_top : rawBiasVarProfile (1 / 100) 1 1 (3 / 20) 2 < 1 - 1 / 1000 := by
    rw [rawBiasVarProfile_def]; have := Real.exp_pos (-2 : ℝ); push_cast; linarith
  obtain ⟨hρ2_eq, hρ2_mem, hρ2_dec⟩ :=
    biasVar_unit_clamped (by omega : 1 ≤ 2) hraw2_dec hraw2_le2 hraw2_top
  have hraw2_1gt : (1 / 1000 : ℝ) < rawBiasVarProfile (1 / 100) 1 1 (3 / 20) 1 := by
    rw [rawBiasVarProfile_def]; push_cast; linarith
  have hρ2_12 : ρ₂ 1 < ρ₂ 2 := by
    dsimp only [ρ₂]; rw [hρ2_eq 1 le_rfl, hρ2_eq 2 (by omega), max_eq_right hraw2_1gt.le,
      max_eq_right (hraw2_1gt.trans hraw2_12).le]; exact hraw2_12
  have hpk2 : firstPeakDepth ρ₂ = (2 : WithTop ℕ) :=
    firstPeakDepth_of_isSinglePeakedUnimodal (m₀ := 2) (by omega)
      (fun m hm1 hm_lt ↦ by
        obtain rfl : m = 1 := by omega
        exact hρ2_12) hρ2_dec
  refine ⟨hpk1, hpk2, by decide, fun {M} hM ↦ ?_⟩
  have hT1_12 : profileExitTime ρ₁ M 1 = profileExitTime ρ₁ M 2 :=
    ((profileExitTime_succ_eq_iff hM le_rfl (fun j hj _ ↦ (hρ1_mem j hj).1)
      (fun j hj _ ↦ (hρ1_mem j hj).2) (hρ1_mem 2 (by omega)).2.le).mpr hρ1_12).symm
  have hmin1 := (firstPeakDepth_isGlobalMin hM hρ1_mem
    ⟨(1 : ℕ), le_rfl, fun _ hm1 hm_lt ↦ by omega, hρ1_dec⟩ hpk1).2
  have hmin2 := (firstPeakDepth_isGlobalMin hM hρ2_mem
    ⟨(2 : ℕ), by omega, fun m hm1 hm_lt ↦ by
      obtain rfl : m = 1 := by omega
      exact hρ2_12, hρ2_dec⟩ hpk2).2
  exact ⟨by linarith, fun m hm ↦ by linarith [hmin1 m hm, hmin2 m hm]⟩

end NonMonotoneProfiles

section MonotoneEvalCost

/-- Expected evaluation cost `M / (1 - (1 - q) ^ M)` per level escape (`thm:monoeval`). -/
def evalCost (q : ℝ) (M : ℕ) : ℝ := (M : ℝ) / (1 - (1 - q) ^ M)
lemma evalCost_def (q : ℝ) (M : ℕ) : evalCost q M = (M : ℝ) / (1 - (1 - q) ^ M) := rfl
@[simp] lemma evalCost_zero (q : ℝ) : evalCost q 0 = 0 := by simp [evalCost_def]
@[simp] lemma evalCost_one (q : ℝ) : evalCost q 1 = 1 / q := by simp [evalCost_def]

private lemma evalCost_succ_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    ((1 - q) ^ M * (1 + M * q) ≤ 1 ↔ evalCost q M ≤ evalCost q (M + 1)) ∧
      ((1 - q) ^ M * (1 + M * q) < 1 ↔ evalCost q M < evalCost q (M + 1)) := by
  have ha0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have ha1 : 1 - q < 1 := sub_lt_self 1 hq0
  have hd1 : 0 < 1 - (1 - q) ^ M := by linarith [pow_lt_one₀ (n := M) ha0 ha1 (Nat.ne_of_gt hM)]
  have hd2 : 0 < 1 - (1 - q) ^ (M + 1) := by
    linarith [pow_lt_one₀ (n := M + 1) ha0 ha1 (Nat.succ_ne_zero M)]
  have halg : (M : ℝ) * (1 - (1 - q) ^ (M + 1)) - ((M : ℝ) + 1) * (1 - (1 - q) ^ M) =
      (1 - q) ^ M * (1 + M * q) - 1 := by rw [pow_succ]; ring
  rw [evalCost_def, evalCost_def, div_le_div_iff₀ hd1 hd2, div_lt_div_iff₀ hd1 hd2]; push_cast
  exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- Non-decreasing evaluation cost on `1 ≤ M` for `0 < q ≤ 1` (`thm:monoeval`). -/
theorem evalCost_mono {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    MonotoneOn (evalCost q) (Set.Ici 1) := by
  intro x (hx : 1 ≤ x) y _ hxy
  refine nat_le_of_succ_le (fun M hM ↦ (evalCost_succ_iff hq0 hq1 hM).1.mp ?_) hx hxy
  have h1 : (1 - q) ^ M ≤ Real.exp (-(M : ℝ) * q) := by
    have hexp : (Real.exp (-q)) ^ M = Real.exp (-(M : ℝ) * q) := by rw [← Real.exp_nat_mul]; ring_nf
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hq1)
      (by linarith [Real.add_one_le_exp (-q)]) M).trans_eq hexp
  have h2 : 1 + (M : ℝ) * q ≤ Real.exp ((M : ℝ) * q) := by
    linarith [Real.add_one_le_exp ((M : ℝ) * q)]
  calc (1 - q) ^ M * (1 + M * q) ≤ Real.exp (-(M : ℝ) * q) * Real.exp ((M : ℝ) * q) :=
      mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Strict monotonicity of evaluation cost on `1 ≤ M` for `0 < q < 1` (`thm:monoeval`). -/
theorem evalCost_strictMono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (evalCost q) (Set.Ici 1) := by
  intro x (hx : 1 ≤ x) y _ hxy
  refine nat_lt_of_succ_lt (fun M hM ↦ (evalCost_succ_iff hq0 hq1.le hM).2.mp ?_) hx hxy
  have h1 : (1 - q) ^ M ≤ Real.exp (-(M : ℝ) * q) := by
    have hexp : (Real.exp (-q)) ^ M = Real.exp (-(M : ℝ) * q) := by rw [← Real.exp_nat_mul]; ring_nf
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hq1.le)
      (by linarith [Real.add_one_le_exp (-q)]) M).trans_eq hexp
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : 1 + (M : ℝ) * q < Real.exp ((M : ℝ) * q) := by
    linarith [Real.add_one_lt_exp (mul_pos hMpos hq0).ne']
  calc (1 - q) ^ M * (1 + M * q) < Real.exp (-(M : ℝ) * q) * Real.exp ((M : ℝ) * q) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2 (by positivity) (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Sequential evaluation (`M = 1`) minimizes evaluation cost on `1 ≤ M` (`thm:monoeval`). -/
theorem evalCost_one_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    1 / q ≤ evalCost q M := by
  simpa [evalCost_one] using evalCost_mono hq0 hq1 (le_rfl : 1 ≤ 1) hM hM

end MonotoneEvalCost

end

end Papers.arxiv_2607_22211
