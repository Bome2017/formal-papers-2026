module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
public import PaperLib.NumberTheory.LSeries.Classical
public import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Units
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Core Definitions for Sylow Subgroup Gaussian Limit Theorems

Defines the arithmetic functions, iterated logarithms, Kubilius cutoffs, residue-class witness
counts, occupancy counts, explicit prime-sum centers, limiting covariance matrix $\Sigma_K$,
uniform integer measure, and independent Bernoulli/geometric prime models for the formalization of
`arXiv:2611.13753v1`. All statements build on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Asymptotics Topology unitInterval BigOperators ENNReal

namespace Real

/-- Iterated natural logarithm $\log_j t$, defined recursively by $\log_0 t = t$ and
$\log_{j+1} t = \log(\log_j t)$. -/
noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, t => t
  | j + 1, t => Real.log (iterLog j t)

@[simp] lemma iterLog_zero (t : ℝ) : iterLog 0 t = t := rfl
@[simp] lemma iterLog_succ (j : ℕ) (t : ℝ) : iterLog (j + 1) t = Real.log (iterLog j t) := rfl
@[simp] lemma iterLog_one (t : ℝ) : iterLog 1 t = Real.log t := rfl
lemma iterLog_two (t : ℝ) : iterLog 2 t = Real.log (Real.log t) := rfl
lemma iterLog_three (t : ℝ) : iterLog 3 t = Real.log (Real.log (Real.log t)) := rfl
lemma iterLog_four (t : ℝ) : iterLog 4 t = Real.log (Real.log (Real.log (Real.log t))) := rfl

lemma iterLog_two_pos_of_exp_exp_lt {x : ℝ} (hx : Real.exp (Real.exp 1) < x) :
    0 < iterLog 2 x := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have h1 : Real.exp 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]; exact hx
  rw [iterLog_two]
  have h2 : Real.exp 0 < Real.log (Real.log x) := by
    rw [Real.exp_zero, Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)]
    exact h1
  linarith [Real.exp_zero]

lemma iterLog_three_pos_of_exp_exp_exp_lt {x : ℝ}
    (hx : Real.exp (Real.exp (Real.exp 1)) < x) : 0 < iterLog 3 x := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have h1 : Real.exp (Real.exp 1) < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]; exact hx
  exact iterLog_two_pos_of_exp_exp_lt h1

lemma iterLog_four_pos_of_exp4_lt {x : ℝ}
    (hx : Real.exp (Real.exp (Real.exp (Real.exp 1))) < x) : 0 < iterLog 4 x := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have h1 : Real.exp (Real.exp (Real.exp 1)) < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]; exact hx
  exact iterLog_three_pos_of_exp_exp_exp_lt h1

lemma tendsto_iterLog_atTop : ∀ j : ℕ, Tendsto (iterLog j) atTop atTop
  | 0 => tendsto_id
  | j + 1 => Real.tendsto_log_atTop.comp (tendsto_iterLog_atTop j)

end Real

namespace ArithmeticFunction
open scoped omega

/-- The number $W(n) = \omega(\varphi(n)/\lambda(n))$ of non-cyclic Sylow subgroups of
$(\mathbb{Z}/n\mathbb{Z})^\times$. -/
noncomputable def nonCyclicSylowCount (n : ℕ) : ℕ :=
  ω (n.totient / carmichael n)

lemma nonCyclicSylowCount_def (n : ℕ) :
    nonCyclicSylowCount n = ω (n.totient / carmichael n) := rfl

/-- The number $C(n) = \omega(\gcd(\varphi(n), \psi(n)))$ of distinct prime divisors common to
Euler's totient $\varphi(n)$ and Dedekind's $\psi(n)$. -/
noncomputable def commonTotientDedekindPrimes (n : ℕ) : ℕ :=
  ω (Nat.gcd n.totient (dedekindPsi n))

lemma commonTotientDedekindPrimes_def (n : ℕ) :
    commonTotientDedekindPrimes n = ω (Nat.gcd n.totient (dedekindPsi n)) := rfl

/-- The sum-of-divisors variant $C_\sigma(n) = \omega(\gcd(\varphi(n), \sigma(n)))$. -/
noncomputable def commonTotientSigmaPrimes (n : ℕ) : ℕ :=
  ω (Nat.gcd n.totient (sigma 1 n))

lemma commonTotientSigmaPrimes_def (n : ℕ) :
    commonTotientSigmaPrimes n = ω (Nat.gcd n.totient (sigma 1 n)) := rfl

/-- The number $E_r(n)$ of primes $q$ whose full Sylow $q$-subgroup in
$(\mathbb{Z}/n\mathbb{Z})^\times$ is isomorphic to $(\mathbb{Z}/q\mathbb{Z})^r$. -/
noncomputable def elemAbelianSylowCount (r n : ℕ) : ℕ :=
  let := Classical.decPred (fun q : ℕ ↦
    ∃ S : Sylow q (ZMod n)ˣ, Nonempty (↥S ≃* (Fin r → Multiplicative (ZMod q))))
  (n.totient.primeFactors.filter (fun q ↦
    ∃ S : Sylow q (ZMod n)ˣ, Nonempty (↥S ≃* (Fin r → Multiplicative (ZMod q))))).card

lemma elemAbelianSylowCount_def (r n : ℕ) :
    elemAbelianSylowCount r n =
      let := Classical.decPred (fun q : ℕ ↦
        ∃ S : Sylow q (ZMod n)ˣ, Nonempty (↥S ≃* (Fin r → Multiplicative (ZMod q))))
      (n.totient.primeFactors.filter (fun q ↦
        ∃ S : Sylow q (ZMod n)ˣ, Nonempty (↥S ≃* (Fin r → Multiplicative (ZMod q))))).card := rfl

lemma elemAbelianSylowCount_zero (r : ℕ) : elemAbelianSylowCount r 0 = 0 := by
  classical
  simp [elemAbelianSylowCount_def]

lemma elemAbelianSylowCount_one (r : ℕ) : elemAbelianSylowCount r 1 = 0 := by
  classical
  simp [elemAbelianSylowCount_def]

/-- Characterization of the primes counted by `elemAbelianSylowCount r n` when `1 ≤ r` and
`1 ≤ n`: every such prime necessarily divides `φ(n)`. -/
theorem mem_primeFactors_totient_of_sylow_iso_elemAbelian {r n q : ℕ} (hr : 1 ≤ r)
    (hn : 1 ≤ n) (hq : q.Prime) (S : Sylow q (ZMod n)ˣ)
    (hiso : Nonempty (↥S ≃* (Fin r → Multiplicative (ZMod q)))) :
    q ∈ n.totient.primeFactors := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  obtain ⟨e⟩ := hiso
  have hcard : Nat.card ↥S = q ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdvd_card : Nat.card ↥S ∣ Nat.card (ZMod n)ˣ :=
    Subgroup.card_subgroup_dvd_card S.toSubgroup
  rw [hcard, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hdvd_card
  have hq_dvd_qr : q ∣ q ^ r := dvd_pow_self q (Nat.pos_iff_ne_zero.mp hr)
  exact Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_qr.trans hdvd_card, (Nat.totient_pos.mpr hn).ne'⟩

/-- Input-prime cutoff $y(x) = x^{1/\log_3 x}$. -/
noncomputable def cutoffY (x : ℝ) : ℝ := x ^ (1 / Real.iterLog 3 x)

lemma cutoffY_def (x : ℝ) : cutoffY x = x ^ (1 / Real.iterLog 3 x) := rfl

/-- Output-prime cutoff $Q(x) = (\log_2 x)^5$. -/
noncomputable def cutoffQ (x : ℝ) : ℝ := (Real.iterLog 2 x) ^ 5

lemma cutoffQ_def (x : ℝ) : cutoffQ x = (Real.iterLog 2 x) ^ 5 := rfl

/-- Small-output cutoff $z(x) = \log_2 x / (\log_3 x)^2$. -/
noncomputable def cutoffZ (x : ℝ) : ℝ := Real.iterLog 2 x / (Real.iterLog 3 x) ^ 2

lemma cutoffZ_def (x : ℝ) : cutoffZ x = Real.iterLog 2 x / (Real.iterLog 3 x) ^ 2 := rfl

lemma cutoffQ_pos_of_exp_exp_lt {x : ℝ} (hx : Real.exp (Real.exp 1) < x) : 0 < cutoffQ x :=
  pow_pos (Real.iterLog_two_pos_of_exp_exp_lt hx) 5

lemma cutoffZ_pos_of_exp3_lt {x : ℝ} (hx : Real.exp (Real.exp (Real.exp 1)) < x) :
    0 < cutoffZ x := by
  have hexp1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr hexp1
  have hexp3 : Real.exp (Real.exp 1) < Real.exp (Real.exp (Real.exp 1)) :=
    Real.exp_lt_exp.mpr hexp2
  exact div_pos (Real.iterLog_two_pos_of_exp_exp_lt (lt_trans hexp3 hx))
    (sq_pos_of_pos (Real.iterLog_three_pos_of_exp_exp_exp_lt hx))

lemma cutoffY_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < cutoffY x := Real.rpow_pos_of_pos hx _

lemma cutoffY_le_self {x : ℝ} (hx : 1 ≤ x) (hx3 : 1 ≤ Real.iterLog 3 x) : cutoffY x ≤ x := by
  rw [cutoffY_def]
  exact Real.rpow_le_self_of_one_le hx (div_le_one_of_le₀ (by linarith) (by linarith))

lemma log_cutoffY_eq {x : ℝ} (hx : 0 < x) :
    Real.log (cutoffY x) = Real.log x / Real.iterLog 3 x := by
  rw [cutoffY_def, Real.log_rpow hx]
  ring

lemma log_log_cutoffY_eq {x : ℝ} (hx : Real.exp (Real.exp (Real.exp 1)) < x) :
    Real.iterLog 2 (cutoffY x) = Real.iterLog 2 x - Real.iterLog 4 x := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have hl3 : 0 < Real.iterLog 3 x := Real.iterLog_three_pos_of_exp_exp_exp_lt hx
  have hlx : 0 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    exact lt_trans (Real.exp_lt_exp.mpr (lt_trans (Real.exp_pos 1) (by
      have := Real.add_one_lt_exp one_ne_zero
      exact Real.exp_lt_exp.mpr (by linarith)))) hx
  rw [Real.iterLog_two, log_cutoffY_eq hx0, Real.log_div hlx.ne' hl3.ne',
    Real.iterLog_two, Real.iterLog_four, Real.iterLog_three]

/-- For sufficiently large $x$, $2 < y(x) < x$ and $Q(x)^4 < y(x)$. -/
theorem eventually_cutoff_ranges :
    ∀ᶠ x : ℝ in atTop, 2 < cutoffY x ∧ cutoffY x < x ∧ (cutoffQ x) ^ 4 < cutoffY x := by
  have hexp1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr hexp1
  have hexp3 : Real.exp (Real.exp 1) < Real.exp (Real.exp (Real.exp 1)) :=
    Real.exp_lt_exp.mpr hexp2
  have hlog_ratio :
      Tendsto (fun x : ℝ ↦ Real.log x / Real.iterLog 3 x - 20 * Real.iterLog 3 x)
        atTop atTop := by
    have hpow : Tendsto (fun t : ℝ ↦ Real.exp (Real.exp t) / t - 20 * t) atTop atTop := by
      have hpoly : ∀ t : ℝ, 20 ≤ t → 30 * t ≤ Real.exp (Real.exp t) / t - 20 * t := by
        intro t ht
        have ht0 : 0 < t := by linarith
        have he1 : t ^ 2 / 2 ≤ Real.exp t := by
          have hs := Real.sum_le_exp_of_nonneg ht0.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at hs
          linarith [sq_nonneg t]
        have he2 : (Real.exp t) ^ 2 / 2 ≤ Real.exp (Real.exp t) := by
          have hs := Real.sum_le_exp_of_nonneg (Real.exp_pos t).le 3
          simp [Finset.sum_range_succ, Nat.factorial] at hs
          linarith [Real.exp_pos t]
        have he3 : t ^ 4 / 8 ≤ Real.exp (Real.exp t) := by
          have hsq : (t ^ 2 / 2) ^ 2 ≤ (Real.exp t) ^ 2 := by nlinarith [sq_nonneg t]
          linarith
        have hdiv : t ^ 3 / 8 ≤ Real.exp (Real.exp t) / t := by
          rw [le_div_iff₀ ht0]
          linarith
        have hquad : 50 * t ≤ t ^ 3 / 8 := by
          have h2 : 400 ≤ t ^ 2 := by nlinarith
          nlinarith
        linarith
      refine tendsto_atTop_mono' atTop ?_
        ((tendsto_id (α := ℝ)).const_mul_atTop (r := (30 : ℝ)) (by norm_num))
      filter_upwards [eventually_ge_atTop 20] with t ht
      exact hpoly t ht
    refine (hpow.comp (Real.tendsto_iterLog_atTop 3)).congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx
    have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
    have hl1 : Real.exp (Real.exp 1) < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
    have hl1pos : 0 < Real.log x := lt_trans (Real.exp_pos _) hl1
    have hl2 : Real.exp 1 < Real.iterLog 2 x := by
      rw [Real.iterLog_two, Real.lt_log_iff_exp_lt hl1pos]; exact hl1
    have hl2pos : 0 < Real.iterLog 2 x := lt_trans (Real.exp_pos _) hl2
    have hl3eq : Real.iterLog 3 x = Real.log (Real.iterLog 2 x) := Real.iterLog_succ 2 x
    change Real.exp (Real.exp (Real.iterLog 3 x)) / Real.iterLog 3 x - 20 * Real.iterLog 3 x =
      Real.log x / Real.iterLog 3 x - 20 * Real.iterLog 3 x
    rw [hl3eq, Real.exp_log hl2pos, Real.iterLog_two, Real.exp_log hl1pos]
  filter_upwards [hlog_ratio.eventually_gt_atTop (Real.log 2),
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 1,
    eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hcmp hl3 hx
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have hl2 : 0 < Real.iterLog 2 x := Real.iterLog_two_pos_of_exp_exp_lt (lt_trans hexp3 hx)
  have hQpos : 0 < (cutoffQ x) ^ 4 := pow_pos (pow_pos hl2 5) 4
  have hlogQ4 : Real.log ((cutoffQ x) ^ 4) = 20 * Real.iterLog 3 x := by
    rw [cutoffQ_def, ← pow_mul, Real.log_pow, Real.iterLog_three, Real.iterLog_succ]
    norm_num
  have hlogY : Real.log (cutoffY x) = Real.log x / Real.iterLog 3 x := log_cutoffY_eq hx0
  have h2ltY : 2 < cutoffY x := by
    rw [← Real.log_lt_log_iff zero_lt_two (cutoffY_pos_of_pos hx0), hlogY]
    have : 0 < Real.iterLog 3 x := by linarith
    linarith
  have hYltX : cutoffY x < x := by
    rw [cutoffY_def]
    exact Real.rpow_lt_self_of_one_lt (by linarith) (div_lt_one (by linarith) |>.mpr hl3)
  have hQ4ltY : (cutoffQ x) ^ 4 < cutoffY x := by
    rw [← Real.log_lt_log_iff hQpos (cutoffY_pos_of_pos hx0), hlogQ4, hlogY]
    linarith [Real.log_pos one_lt_two]
  exact ⟨h2ltY, hYltX, hQ4ltY⟩

/-- Number $N_{q,+}(n)$ of prime divisors $p \mid n$ satisfying $p \equiv 1 \pmod q$. -/
def posClassWitnessCount (q n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])).card

lemma posClassWitnessCount_def (q n : ℕ) :
    posClassWitnessCount q n = (n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])).card := rfl

/-- Number $N_{q,-}(n)$ of prime divisors $p \mid n$ satisfying $p \equiv -1 \pmod q$. -/
def negClassWitnessCount (q n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)])).card

lemma negClassWitnessCount_def (q n : ℕ) :
    negClassWitnessCount q n =
      (n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)])).card := rfl

lemma posClassWitnessCount_eq_zero_of_lt {q n : ℕ} (hq : n + 2 ≤ q) :
    posClassWitnessCount q n = 0 := by
  rw [posClassWitnessCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hmod
  have hp_gt : 1 < p := (Nat.mem_primeFactors.mp hp).1.one_lt
  have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
    (Nat.mem_primeFactors.mp hp).2.1
  have hdvd : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp_gt.le).mp hmod.symm
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_gt
  have hqle : q ≤ p - 1 := Nat.le_of_dvd hp1_pos hdvd
  omega

lemma negClassWitnessCount_eq_zero_of_lt {q n : ℕ} (hq : n + 2 ≤ q) :
    negClassWitnessCount q n = 0 := by
  rw [negClassWitnessCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hmod
  have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
    (Nat.mem_primeFactors.mp hp).2.1
  have hdvd : (q : ℤ) ∣ (p : ℤ) + 1 := by
    have := Int.modEq_iff_dvd.mp hmod.symm
    simpa [sub_eq_add_neg, add_comm] using this
  have hqdvd : q ∣ p + 1 := Int.natCast_dvd_natCast.mp hdvd
  have hqle : q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hqdvd
  omega

/-- Index set $\mathcal{H} = \{2, 3, \dots, K + 1, \cap\}$ encoded as `Fin K ⊕ Unit`, where
`.inl i` denotes threshold $k = i + 2$ ($2 \le k \le K + 1$) and `.inr ()` denotes the two-sided
$\cap$-condition. -/
def occupancyIndicator {K : ℕ} (h : Fin K ⊕ Unit) (q n : ℕ) : ℕ :=
  match h with
  | Sum.inl i => if i.1 + 2 ≤ posClassWitnessCount q n then 1 else 0
  | Sum.inr () => if 1 ≤ posClassWitnessCount q n ∧ 1 ≤ negClassWitnessCount q n then 1 else 0

lemma occupancyIndicator_inl {K : ℕ} (i : Fin K) (q n : ℕ) :
    occupancyIndicator (Sum.inl i) q n =
      if i.1 + 2 ≤ posClassWitnessCount q n then 1 else 0 := rfl

lemma occupancyIndicator_inr {K : ℕ} (q n : ℕ) :
    occupancyIndicator (Sum.inr () : Fin K ⊕ Unit) q n =
      if 1 ≤ posClassWitnessCount q n ∧ 1 ≤ negClassWitnessCount q n then 1 else 0 := rfl

/-- Full arithmetic occupancy count $\mathcal{C}_h(n) = \sum_{q \ge 5} \mathbf{1}_{\dots}(n)$. -/
def occupancyCount (K : ℕ) (h : Fin K ⊕ Unit) (n : ℕ) : ℕ :=
  ∑ q ∈ (Nat.primesLE (n + 1)).filter (5 ≤ ·), occupancyIndicator h q n

lemma occupancyCount_def (K : ℕ) (h : Fin K ⊕ Unit) (n : ℕ) :
    occupancyCount K h n =
      ∑ q ∈ (Nat.primesLE (n + 1)).filter (5 ≤ ·), occupancyIndicator h q n := rfl

/-- Truncated arithmetic occupancy count $\mathcal{C}_h(n; y, Q)$ restricted to input primes
$p \le y$ and output primes $5 \le q \le Q$. -/
noncomputable def truncOccupancyCount (K : ℕ) (y Q : ℝ) (h : Fin K ⊕ Unit) (n : ℕ) : ℕ :=
  let := Classical.dec
  let nY : ℕ := ∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p
  ∑ q ∈ (Nat.primesLE ⌊Q⌋₊).filter (5 ≤ ·), occupancyIndicator h q nY

lemma truncOccupancyCount_def (K : ℕ) (y Q : ℝ) (h : Fin K ⊕ Unit) (n : ℕ) :
    truncOccupancyCount K y Q h n =
      let := Classical.dec
      let nY : ℕ := ∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p
      ∑ q ∈ (Nat.primesLE ⌊Q⌋₊).filter (5 ≤ ·), occupancyIndicator h q nY := rfl

/-- Output-truncated arithmetic occupancy count $\mathcal{C}_h(n; \infty, Q)$ restricted to output
primes $5 \le q \le Q$. -/
noncomputable def outputTruncOccupancyCount (K : ℕ) (Q : ℝ) (h : Fin K ⊕ Unit) (n : ℕ) : ℕ :=
  ∑ q ∈ (Nat.primesLE ⌊Q⌋₊).filter (5 ≤ ·), occupancyIndicator h q n

lemma outputTruncOccupancyCount_def (K : ℕ) (Q : ℝ) (h : Fin K ⊕ Unit) (n : ℕ) :
    outputTruncOccupancyCount K Q h n =
      ∑ q ∈ (Nat.primesLE ⌊Q⌋₊).filter (5 ≤ ·), occupancyIndicator h q n := rfl

/-- Explicit prime-sum center $A_W(x)$ from `eq:centers`. -/
noncomputable def centerW (x : ℝ) : ℝ :=
  ∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
    1 - (1 + Real.iterLog 2 x / ((q : ℝ) - 1)) * Real.exp (-Real.iterLog 2 x / ((q : ℝ) - 1))
  else 0

/-- Explicit prime-sum center $A_C(x)$ from `eq:centers`. -/
noncomputable def centerC (x : ℝ) : ℝ :=
  ∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
    (1 - Real.exp (-Real.iterLog 2 x / ((q : ℝ) - 1))) ^ 2
  else 0

/-- Explicit prime-sum center $B_r(x)$ from `eq:centers` ($r \ge 2$). -/
noncomputable def centerB (r : ℕ) (x : ℝ) : ℝ :=
  (r.factorial : ℝ)⁻¹ * ∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
    (Real.iterLog 2 x / ((q : ℝ) - 1)) ^ r * Real.exp (-Real.iterLog 2 x / ((q : ℝ) - 1))
  else 0

lemma centerW_def (x : ℝ) : centerW x = ∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
    1 - (1 + Real.iterLog 2 x / ((q : ℝ) - 1)) * Real.exp (-Real.iterLog 2 x / ((q : ℝ) - 1))
  else 0 := rfl

lemma centerC_def (x : ℝ) : centerC x = ∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
    (1 - Real.exp (-Real.iterLog 2 x / ((q : ℝ) - 1))) ^ 2
  else 0 := rfl

lemma centerB_def (r : ℕ) (x : ℝ) : centerB r x = (r.factorial : ℝ)⁻¹ * ∑' q : ℕ,
    if q.Prime ∧ 5 ≤ q then
      (Real.iterLog 2 x / ((q : ℝ) - 1)) ^ r * Real.exp (-Real.iterLog 2 x / ((q : ℝ) - 1))
    else 0 := rfl

/-- Limiting covariance matrix $\Sigma_K$ (`eq:covmatrix`) on `Fin (K + 1)`.
Indices $0, 1, 2, \dots, K$ correspond to $W, C, E_2, \dots, E_K$, respectively. -/
noncomputable def sylowLimitCovarianceMatrix (K : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j ↦
    let r : ℕ := i.1
    let s : ℕ := j.1
    if r = 0 ∧ s = 0 then 1 / 2
    else if r = 1 ∧ s = 1 then 6 * Real.log (9 / 8)
    else if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) then Real.log (9 / 8)
    else if r = 0 ∧ 2 ≤ s then ((s : ℝ) + 1) / (2 ^ s * (s : ℝ) * ((s : ℝ) - 1))
    else if s = 0 ∧ 2 ≤ r then ((r : ℝ) + 1) / (2 ^ r * (r : ℝ) * ((r : ℝ) - 1))
    else if r = 1 ∧ 2 ≤ s then
      ((2 : ℝ) ^ (1 - (s : ℤ)) - (3 : ℝ) ^ (1 - (s : ℤ))) / ((s : ℝ) * ((s : ℝ) - 1))
    else if s = 1 ∧ 2 ≤ r then
      ((2 : ℝ) ^ (1 - (r : ℤ)) - (3 : ℝ) ^ (1 - (r : ℤ))) / ((r : ℝ) * ((r : ℝ) - 1))
    else
      (if r = s then ((r : ℝ) * ((r : ℝ) - 1))⁻¹ else 0) -
        ((r + s - 2).factorial : ℝ) /
          (2 ^ (r + s - 1) * (r.factorial : ℝ) * (s.factorial : ℝ))

private lemma sylowLimitCovEntry_symm (r s : ℕ) :
    (if r = 0 ∧ s = 0 then (1 : ℝ) / 2
     else if r = 1 ∧ s = 1 then 6 * Real.log (9 / 8)
     else if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) then Real.log (9 / 8)
     else if r = 0 ∧ 2 ≤ s then ((s : ℝ) + 1) / (2 ^ s * (s : ℝ) * ((s : ℝ) - 1))
     else if s = 0 ∧ 2 ≤ r then ((r : ℝ) + 1) / (2 ^ r * (r : ℝ) * ((r : ℝ) - 1))
     else if r = 1 ∧ 2 ≤ s then
       ((2 : ℝ) ^ (1 - (s : ℤ)) - (3 : ℝ) ^ (1 - (s : ℤ))) / ((s : ℝ) * ((s : ℝ) - 1))
     else if s = 1 ∧ 2 ≤ r then
       ((2 : ℝ) ^ (1 - (r : ℤ)) - (3 : ℝ) ^ (1 - (r : ℤ))) / ((r : ℝ) * ((r : ℝ) - 1))
     else
       (if r = s then ((r : ℝ) * ((r : ℝ) - 1))⁻¹ else 0) -
         ((r + s - 2).factorial : ℝ) /
           (2 ^ (r + s - 1) * (r.factorial : ℝ) * (s.factorial : ℝ))) =
    (if s = 0 ∧ r = 0 then (1 : ℝ) / 2
     else if s = 1 ∧ r = 1 then 6 * Real.log (9 / 8)
     else if (s = 0 ∧ r = 1) ∨ (s = 1 ∧ r = 0) then Real.log (9 / 8)
     else if s = 0 ∧ 2 ≤ r then ((r : ℝ) + 1) / (2 ^ r * (r : ℝ) * ((r : ℝ) - 1))
     else if r = 0 ∧ 2 ≤ s then ((s : ℝ) + 1) / (2 ^ s * (s : ℝ) * ((s : ℝ) - 1))
     else if s = 1 ∧ 2 ≤ r then
       ((2 : ℝ) ^ (1 - (r : ℤ)) - (3 : ℝ) ^ (1 - (r : ℤ))) / ((r : ℝ) * ((r : ℝ) - 1))
     else if r = 1 ∧ 2 ≤ s then
       ((2 : ℝ) ^ (1 - (s : ℤ)) - (3 : ℝ) ^ (1 - (s : ℤ))) / ((s : ℝ) * ((s : ℝ) - 1))
     else
       (if s = r then ((s : ℝ) * ((s : ℝ) - 1))⁻¹ else 0) -
         ((s + r - 2).factorial : ℝ) /
           (2 ^ (s + r - 1) * (s.factorial : ℝ) * (r.factorial : ℝ))) := by
  rcases Nat.lt_trichotomy r 1 with hr0 | hr1 | hr2 <;>
    rcases Nat.lt_trichotomy s 1 with hs0 | hs1 | hs2
  · have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst hr; subst hs; rfl
  · have hr : r = 0 := by omega
    subst hr; subst hs1; simp
  · have hr : r = 0 := by omega
    have hs0' : s ≠ 0 := by omega
    have hs1' : s ≠ 1 := by omega
    have hs2' : 2 ≤ s := by omega
    subst hr
    simp only [hs0', hs1', hs2', and_false, false_and, or_self, and_true, ↓reduceIte]
  · have hs : s = 0 := by omega
    subst hs; subst hr1; simp
  · subst hr1; subst hs1; rfl
  · have hs0' : s ≠ 0 := by omega
    have hs1' : s ≠ 1 := by omega
    have hs2' : 2 ≤ s := by omega
    subst hr1
    simp only [hs0', hs1', hs2', and_false, false_and, or_self,
      and_true, Nat.not_le_of_lt Nat.one_lt_two, ↓reduceIte]
  · have hr0' : r ≠ 0 := by omega
    have hr1' : r ≠ 1 := by omega
    have hr2' : 2 ≤ r := by omega
    have hs : s = 0 := by omega
    subst hs
    simp only [hr0', hr1', hr2', and_false, false_and, or_self, and_true, ↓reduceIte]
  · have hr0' : r ≠ 0 := by omega
    have hr1' : r ≠ 1 := by omega
    have hr2' : 2 ≤ r := by omega
    subst hs1
    simp only [hr0', hr1', hr2', and_false, false_and, or_self,
      and_true, Nat.not_le_of_lt Nat.one_lt_two, ↓reduceIte]
  · have hr0' : r ≠ 0 := by omega
    have hr1' : r ≠ 1 := by omega
    have hs0' : s ≠ 0 := by omega
    have hs1' : s ≠ 1 := by omega
    simp only [hr0', hr1', hs0', hs1', false_and, and_false, or_self, ↓reduceIte]
    by_cases hrs : r = s
    · subst hrs; rfl
    · simp only [hrs, Ne.symm hrs, ↓reduceIte]
      rw [add_comm r s]
      ring

lemma sylowLimitCovarianceMatrix_isSymm (K : ℕ) :
    (sylowLimitCovarianceMatrix K).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sylowLimitCovarianceMatrix, Matrix.of_apply]
  exact sylowLimitCovEntry_symm j.1 i.1

lemma sylowLimitCovarianceMatrix_def (K : ℕ) :
    sylowLimitCovarianceMatrix K =
      Matrix.of fun i j ↦
        let r : ℕ := i.1
        let s : ℕ := j.1
        if r = 0 ∧ s = 0 then 1 / 2
        else if r = 1 ∧ s = 1 then 6 * Real.log (9 / 8)
        else if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) then Real.log (9 / 8)
        else if r = 0 ∧ 2 ≤ s then ((s : ℝ) + 1) / (2 ^ s * (s : ℝ) * ((s : ℝ) - 1))
        else if s = 0 ∧ 2 ≤ r then ((r : ℝ) + 1) / (2 ^ r * (r : ℝ) * ((r : ℝ) - 1))
        else if r = 1 ∧ 2 ≤ s then
          ((2 : ℝ) ^ (1 - (s : ℤ)) - (3 : ℝ) ^ (1 - (s : ℤ))) / ((s : ℝ) * ((s : ℝ) - 1))
        else if s = 1 ∧ 2 ≤ r then
          ((2 : ℝ) ^ (1 - (r : ℤ)) - (3 : ℝ) ^ (1 - (r : ℤ))) / ((r : ℝ) * ((r : ℝ) - 1))
        else
          (if r = s then ((r : ℝ) * ((r : ℝ) - 1))⁻¹ else 0) -
            ((r + s - 2).factorial : ℝ) /
              (2 ^ (r + s - 1) * (r.factorial : ℝ) * (s.factorial : ℝ)) := rfl

/-- Reciprocal prime sum $\Lambda_{d,a}(X) = \sum_{p \le X,\, p \equiv a \pmod d} 1/p$. -/
noncomputable def reciprocalPrimeClassSum (d : ℕ) (a : ℤ) (X : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesMod d a X, (1 / (p : ℝ))

lemma reciprocalPrimeClassSum_def (d : ℕ) (a : ℤ) (X : ℝ) :
    reciprocalPrimeClassSum d a X = ∑ p ∈ Nat.primesMod d a X, (1 / (p : ℝ)) := rfl

end ArithmeticFunction

namespace ProbabilityTheory
open ArithmeticFunction

/-- Uniform probability measure $\mathbb{P}_x$ on $\{1, \dots, \lfloor x \rfloor\}$ (padded to
$\{1\}$ when $x < 1$ so `IsProbabilityMeasure` holds unconditionally for all `x : ℝ`). -/
noncomputable def unifIntMeasure (x : ℝ) : Measure ℕ :=
  Measure.uniformOfFinset (Finset.Icc 1 (max 1 ⌊x⌋₊))

lemma unifIntMeasure_eq_uniformOfFinset_Icc {x : ℝ} (hx : 1 ≤ x) :
    unifIntMeasure x = Measure.uniformOfFinset (Finset.Icc 1 ⌊x⌋₊) := by
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  simp [unifIntMeasure, Nat.max_eq_right h1]

instance instIsProbabilityMeasureUnifIntMeasure (x : ℝ) :
    IsProbabilityMeasure (unifIntMeasure x) := by
  refine ⟨?_⟩
  rw [unifIntMeasure, Measure.uniformOfFinset_apply]
  have hcard : (Finset.Icc 1 (max 1 ⌊x⌋₊)).card = max 1 ⌊x⌋₊ := by simp
  have hne : ((max 1 ⌊x⌋₊ : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have htop : ((max 1 ⌊x⌋₊ : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [Set.mem_univ, Finset.filter_true, hcard]
  exact ENNReal.div_self hne htop

lemma measureReal_unifIntMeasure_singleton {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    (unifIntMeasure x).real {n} = if n ∈ Finset.Icc 1 ⌊x⌋₊ then ((⌊x⌋₊ : ℝ))⁻¹ else 0 := by
  rw [unifIntMeasure_eq_uniformOfFinset_Icc hx, Measure.real_def,
    Measure.uniformOfFinset_apply_singleton]
  split_ifs with hn
  · simp [Nat.card_Icc]
  · simp

lemma measureReal_unifIntMeasure {x : ℝ} (hx : 1 ≤ x) (A : Set ℕ) :
    let := Classical.decPred (· ∈ A)
    (unifIntMeasure x).real A =
      (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) / (⌊x⌋₊ : ℝ) := by
  classical
  rw [unifIntMeasure_eq_uniformOfFinset_Icc hx, Measure.real_def, Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.card_Icc]
  simp

lemma uniformOfFinset_eq_smul_sum_dirac (s : Finset ℕ) :
    Measure.uniformOfFinset s =
      ((s.card : ℝ≥0∞)⁻¹) • Measure.sum (fun p : s ↦ Measure.dirac p.1) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.uniformOfFinset_apply_singleton, smul_apply,
    Measure.sum_apply _ (measurableSet_singleton k), tsum_fintype, smul_eq_mul]
  by_cases hk : k ∈ s
  · simp only [hk, ↓reduceIte]
    have hsum : (∑ p : s, Measure.dirac p.1 {k}) = 1 := by
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hbk
        have hne : k ≠ b.1 := fun h ↦ hbk (Subtype.ext h.symm)
        simp [Measure.dirac_apply' _ (measurableSet_singleton k), hne]
      · intro h; exact absurd (Finset.mem_univ (⟨k, hk⟩ : s)) h
    rw [hsum, mul_one]
  · simp only [hk, ↓reduceIte]
    have hsum : (∑ p : s, Measure.dirac p.1 {k}) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : k ≠ b.1 := fun h ↦ hk (h ▸ b.2)
      simp [Measure.dirac_apply' _ (measurableSet_singleton k), hne]
    rw [hsum, mul_zero]

lemma integral_unifIntMeasure {x : ℝ} (hx : 1 ≤ x) (f : ℕ → ℝ) :
    ∫ n, f n ∂unifIntMeasure x = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / (⌊x⌋₊ : ℝ) := by
  rw [unifIntMeasure_eq_uniformOfFinset_Icc hx, uniformOfFinset_eq_smul_sum_dirac,
    integral_smul_measure]
  have hc : ∀ p : Finset.Icc 1 ⌊x⌋₊, (1 : ℝ≥0∞) ≠ ∞ := fun _ ↦ by simp
  have hsum : Summable fun p : Finset.Icc 1 ⌊x⌋₊ ↦ (1 : ℝ≥0∞).toReal * ‖f p.1‖ :=
    Summable.of_finite
  have hmeas : Measure.sum (fun p : Finset.Icc 1 ⌊x⌋₊ ↦ Measure.dirac p.1) =
      Measure.sum (fun p : Finset.Icc 1 ⌊x⌋₊ ↦ (1 : ℝ≥0∞) • Measure.dirac p.1) := by
    simp
  rw [hmeas, integral_sum_dirac_eq_tsum hc hsum, tsum_fintype]
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, one_mul, inv_mul_eq_div]
  congr 1
  exact Finset.sum_coe_sort (Finset.Icc 1 ⌊x⌋₊) f

lemma integrable_unifIntMeasure (x : ℝ) (f : ℕ → ℝ) :
    Integrable f (unifIntMeasure x) := by
  rw [unifIntMeasure, uniformOfFinset_eq_smul_sum_dirac]
  have hmeas : Measure.sum (fun p : Finset.Icc 1 (max 1 ⌊x⌋₊) ↦ Measure.dirac p.1) =
      Measure.sum (fun p : Finset.Icc 1 (max 1 ⌊x⌋₊) ↦ (1 : ℝ≥0∞) • Measure.dirac p.1) := by
    simp
  rw [hmeas]
  refine (integrable_sum_dirac (fun _ ↦ by simp) Summable.of_finite).smul_measure ?_
  have hcard : (Finset.Icc 1 (max 1 ⌊x⌋₊)).card = max 1 ⌊x⌋₊ := by simp
  exact ENNReal.inv_ne_top.mpr (by rw [hcard]; positivity)

/-- Helper unit-interval element `1 / p` for a prime `p`. -/
noncomputable def primeInvUnitInterval (p : ℕ) : I :=
  ⟨1 / (p : ℝ),
    div_nonneg zero_le_one (Nat.cast_nonneg p),
    by
      rcases p with _ | p
      · simp
      · exact div_le_one_of_le₀
          (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p)) (Nat.cast_nonneg _)⟩

/-- Independent Bernoulli product probability measure $\mathbb{P}_B$ over primes $p \le y$ with
$\mathbb{P}_B(B_p = \mathrm{true}) = 1/p$. -/
noncomputable def bernoulliPrimeMeasure (y : ℝ) :
    Measure (↥(Nat.primesLE ⌊y⌋₊) → Bool) :=
  Measure.pi fun p ↦ bernoulliMeasure true false (primeInvUnitInterval p.1)

instance instIsProbabilityMeasureBernoulliPrimeMeasure (y : ℝ) :
    IsProbabilityMeasure (bernoulliPrimeMeasure y) := by
  unfold bernoulliPrimeMeasure
  infer_instance

/-- Helper unit-interval element `1 - 1 / p` for the geometric prime-valuation model. -/
noncomputable def primeOneSubInvUnitInterval (p : ℕ) : I :=
  σ (primeInvUnitInterval p)

/-- Independent geometric product probability measure over primes $p \le y$ with
$\mathbb{P}(G_p = a) = (1 - 1/p) p^{-a}$. -/
noncomputable def geomPrimeMeasure (y : ℝ) :
    Measure (↥(Nat.primesLE ⌊y⌋₊) → ℕ) :=
  Measure.pi fun p ↦ geometricMeasure (primeOneSubInvUnitInterval p.1)

instance instIsProbabilityMeasureGeomPrimeMeasure (y : ℝ) :
    IsProbabilityMeasure (geomPrimeMeasure y) := by
  unfold geomPrimeMeasure
  infer_instance

/-- Vector of prime valuations `(v_p(n) : p ≤ y)`. -/
noncomputable def primeValVec (y : ℝ) (n : ℕ) : ↥(Nat.primesLE ⌊y⌋₊) → ℕ :=
  fun p ↦ n.factorization p.1

/-- Random-model class count $K_{q,+} = \sum_{p \le y, p \equiv 1 \pmod q} B_p$. -/
noncomputable def modelClassCountPlus (y : ℝ) (q : ℕ) (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) : ℕ :=
  (Finset.univ.filter fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦ p.1 ≡ 1 [MOD q] ∧ ω p = true).card

/-- Random-model class count $K_{q,-} = \sum_{p \le y, p \equiv -1 \pmod q} B_p$. -/
noncomputable def modelClassCountMinus (y : ℝ) (q : ℕ) (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) : ℕ :=
  (Finset.univ.filter fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦
    (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ ω p = true).card

/-- Random-model threshold/two-sided indicator $X_{h,q}$ for $h \in \mathcal{H}$. -/
noncomputable def modelThresholdInd {K : ℕ} (y : ℝ) (h : Fin K ⊕ Unit) (q : ℕ)
    (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) : ℝ :=
  match h with
  | Sum.inl i => if i.1 + 2 ≤ modelClassCountPlus y q ω then 1 else 0
  | Sum.inr () => if 1 ≤ modelClassCountPlus y q ω ∧ 1 ≤ modelClassCountMinus y q ω then 1 else 0

/-- Random-model per-prime coordinate indicator $Z_{i,q}$ for $0 \le i \le K$. -/
noncomputable def modelCoordInd (K : ℕ) (y : ℝ) (i : Fin (K + 1)) (q : ℕ)
    (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) : ℝ :=
  if i.1 = 0 then
    if 2 ≤ modelClassCountPlus y q ω then 1 else 0
  else if i.1 = 1 then
    if 1 ≤ modelClassCountPlus y q ω ∧ 1 ≤ modelClassCountMinus y q ω then 1 else 0
  else
    if modelClassCountPlus y q ω = i.1 then 1 else 0

/-- Random-model sum $Z_i = \sum_{5 \le q \le Q} Z_{i,q}$. -/
noncomputable def modelCoordSum (K : ℕ) (x : ℝ) (i : Fin (K + 1))
    (ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) : ℝ :=
  ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·), modelCoordInd K (cutoffY x) i q ω

/-- Random-model vector $Z = (Z_0, \dots, Z_K)$. -/
noncomputable def modelCoordVec (K : ℕ) (x : ℝ)
    (ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) : Fin (K + 1) → ℝ :=
  fun i ↦ modelCoordSum K x i ω

/-- Full arithmetic vector $T(n) = (W(n), C(n), E_2(n), \dots, E_K(n))$. -/
noncomputable def arithCoordVec (K : ℕ) (n : ℕ) : Fin (K + 1) → ℝ :=
  fun i ↦
    if i.1 = 0 then (nonCyclicSylowCount n : ℝ)
    else if i.1 = 1 then (commonTotientDedekindPrimes n : ℝ)
    else (elemAbelianSylowCount i.1 n : ℝ)

/-- Truncated arithmetic vector $\widehat{T}(n)$ using inputs $p \le y$ and outputs
$5 \le q \le Q$. -/
noncomputable def truncArithCoordVec (K : ℕ) (x : ℝ) (n : ℕ) : Fin (K + 1) → ℝ :=
  fun i ↦
    if h0 : i.1 = 0 then
      if hk : 0 < K then
        (truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inl ⟨0, hk⟩) n : ℝ)
      else 0
    else if h1 : i.1 = 1 then
      (truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inr ()) n : ℝ)
    else
      if h2 : 2 ≤ i.1 then
        (truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
            (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
          (truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
            (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ)
      else 0

/-- Explicit center vector $(A_W(x), A_C(x), B_2(x), \dots, B_K(x))$. -/
noncomputable def centerVec (K : ℕ) (x : ℝ) : Fin (K + 1) → ℝ :=
  fun i ↦
    if i.1 = 0 then centerW x
    else if i.1 = 1 then centerC x
    else centerB i.1 x

lemma primeInvUnitInterval_def (p : ℕ) :
    (primeInvUnitInterval p : ℝ) = 1 / (p : ℝ) := rfl

lemma primeOneSubInvUnitInterval_def (p : ℕ) :
    primeOneSubInvUnitInterval p = σ (primeInvUnitInterval p) := rfl

lemma primeOneSubInvUnitInterval_coe (p : ℕ) :
    (primeOneSubInvUnitInterval p : ℝ) = 1 - 1 / (p : ℝ) := by
  rw [primeOneSubInvUnitInterval_def, unitInterval.coe_symm_eq, primeInvUnitInterval_def]

lemma bernoulliPrimeMeasure_def (y : ℝ) :
    bernoulliPrimeMeasure y =
      Measure.pi fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦
        bernoulliMeasure true false (primeInvUnitInterval p.1) := rfl

lemma geomPrimeMeasure_def (y : ℝ) :
    geomPrimeMeasure y =
      Measure.pi fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦
        geometricMeasure (primeOneSubInvUnitInterval p.1) := rfl

lemma primeValVec_def (y : ℝ) (n : ℕ) :
    primeValVec y n = fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦ n.factorization p.1 := rfl

lemma primeValVec_apply (y : ℝ) (n : ℕ) (p : ↥(Nat.primesLE ⌊y⌋₊)) :
    primeValVec y n p = n.factorization p.1 := rfl

lemma modelClassCountPlus_def (y : ℝ) (q : ℕ) (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) :
    modelClassCountPlus y q ω =
      (Finset.univ.filter fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦
        p.1 ≡ 1 [MOD q] ∧ ω p = true).card := rfl

lemma modelClassCountMinus_def (y : ℝ) (q : ℕ) (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) :
    modelClassCountMinus y q ω =
      (Finset.univ.filter fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦
        (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ ω p = true).card := rfl

lemma modelThresholdInd_def {K : ℕ} (y : ℝ) (h : Fin K ⊕ Unit) (q : ℕ)
    (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) :
    modelThresholdInd y h q ω =
      match h with
      | Sum.inl i => if i.1 + 2 ≤ modelClassCountPlus y q ω then 1 else 0
      | Sum.inr () =>
          if 1 ≤ modelClassCountPlus y q ω ∧ 1 ≤ modelClassCountMinus y q ω then 1 else 0 :=
  rfl

lemma modelCoordInd_def (K : ℕ) (y : ℝ) (i : Fin (K + 1)) (q : ℕ)
    (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) :
    modelCoordInd K y i q ω =
      if i.1 = 0 then
        if 2 ≤ modelClassCountPlus y q ω then 1 else 0
      else if i.1 = 1 then
        if 1 ≤ modelClassCountPlus y q ω ∧ 1 ≤ modelClassCountMinus y q ω then 1 else 0
      else
        if modelClassCountPlus y q ω = i.1 then 1 else 0 := rfl

lemma modelCoordSum_def (K : ℕ) (x : ℝ) (i : Fin (K + 1))
    (ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) :
    modelCoordSum K x i ω =
      ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·),
        modelCoordInd K (cutoffY x) i q ω := rfl

lemma modelCoordVec_def (K : ℕ) (x : ℝ)
    (ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) :
    modelCoordVec K x ω = fun i ↦ modelCoordSum K x i ω := rfl

lemma modelCoordVec_apply (K : ℕ) (x : ℝ)
    (ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) (i : Fin (K + 1)) :
    modelCoordVec K x ω i = modelCoordSum K x i ω := rfl

lemma arithCoordVec_def (K : ℕ) (n : ℕ) :
    arithCoordVec K n = fun i ↦
      if i.1 = 0 then (nonCyclicSylowCount n : ℝ)
      else if i.1 = 1 then (commonTotientDedekindPrimes n : ℝ)
      else (elemAbelianSylowCount i.1 n : ℝ) := rfl

lemma truncArithCoordVec_def (K : ℕ) (x : ℝ) (n : ℕ) :
    truncArithCoordVec K x n = fun i ↦
      if h0 : i.1 = 0 then
        if hk : 0 < K then
          (truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inl ⟨0, hk⟩) n : ℝ)
        else 0
      else if h1 : i.1 = 1 then
        (truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inr ()) n : ℝ)
      else
        if h2 : 2 ≤ i.1 then
          (truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
            (truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ)
        else 0 := rfl

lemma centerVec_def (K : ℕ) (x : ℝ) :
    centerVec K x = fun i ↦
      if i.1 = 0 then centerW x
      else if i.1 = 1 then centerC x
      else centerB i.1 x := rfl

end ProbabilityTheory

end

