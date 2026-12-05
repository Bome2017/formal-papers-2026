module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanshan Jia, Ramesh Johari, Nian Si, Zeyu
   Zheng, "Experimentation for Different Scheduling Policies on Queues: Mixed Differences-in-Q
   Estimators Based on Little's Law", arXiv:2605.29641 (v2), https://arxiv.org/abs/2605.29641.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.Queueing.LittlesLaw
public import Papers.arxiv_2605_29641.Policies
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Reachability

/-!
# Supermarket Markov Chain, Stationary and Sample-Path Little's Law, and GTE Equivalence

Uniformized Markov chain dynamics for the `N`-server parallel queue with routed Poisson arrivals
and exponential service completions, irreducibility, exact quadratic and cubic Lyapunov drift
identities, Foster-Lyapunov positive recurrence and stationary moment integrability, stationary
Little's Law, response-time versus queue-length GTE equivalence, exact `M/M/1` random-routing
costs, strict positivity of GTE (`2 ≤ N`, `2 ≤ d₁` vs. `d₂ = 1`), and continuous-time sample-path
and PASTA Little's Law (`arXiv:2605.29641v2`).

## Source correspondence

* `paper.tex` §3 (`\label{Problem Setting}`, `\label{fig:exp1}`,
  `\label{def GTE}`, `\label{def GTE queue}`, Proposition 1 `\label{prob:little'slaw}`),
  §4.1 (`\label{naive est.}`, strict positivity of GTE), Appendix A (`\label{The Little's Law}`,
  `\label{little;law}`), and Appendix B (`\label{app:proofs}`, `\label{eq:prop1proof}`).
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29641

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Uniformized parallel-server supermarket Markov chain -/

/-- Total uniformization event rate `N * λ + ∑_i μ_i` of the `N`-server parallel queue. -/
def uniformizationRate {N : ℕ} (lam : ℝ) (μ : Fin N → ℝ) : ℝ := (N : ℝ) * lam + ∑ i : Fin N, μ i
/-- Unapplied equation for `uniformizationRate`. -/
theorem uniformizationRate_def {N : ℕ} :
    @uniformizationRate N = fun lam μ ↦ (N : ℝ) * lam + ∑ i : Fin N, μ i := by rfl
/-- Evaluation formula for `uniformizationRate`. -/
@[grind =] theorem uniformizationRate_apply {N : ℕ} (lam : ℝ) (μ : Fin N → ℝ) :
    uniformizationRate lam μ = (N : ℝ) * lam + ∑ i : Fin N, μ i := by rfl

/-- Under unit homogeneous service rates, `uniformizationRate` equals `N * (λ + 1)`. -/
@[simp, grind =] theorem uniformizationRate_unit {N : ℕ} (lam : ℝ) :
    uniformizationRate lam (fun _ : Fin N ↦ (1 : ℝ)) = (N : ℝ) * (lam + 1) := by
  rw [uniformizationRate_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

/-- Positivity of `uniformizationRate` when `0 < N`, `0 ≤ λ`, and all service rates are positive. -/
theorem uniformizationRate_pos {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 ≤ lam) {μ : Fin N → ℝ}
    (hμ : ∀ i, 0 < μ i) : 0 < uniformizationRate lam μ := by
  rw [uniformizationRate_apply]
  have hsum : 0 < ∑ i : Fin N, μ i :=
    Finset.sum_pos (fun i _ ↦ hμ i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  linarith [mul_nonneg (Nat.cast_nonneg N) hlam]

/-- Queue configuration obtained by adding one arriving task to server `i`. -/
def incrServer {N : ℕ} (q : Fin N → ℕ) (i : Fin N) : Fin N → ℕ := q + Pi.single i 1
/-- Unapplied equation for `incrServer`. -/
theorem incrServer_def {N : ℕ} : @incrServer N = fun q i ↦ q + Pi.single i 1 := by rfl
/-- Coordinate evaluation formula for `incrServer`. -/
@[grind =] theorem incrServer_apply {N : ℕ} (q : Fin N → ℕ) (i j : Fin N) :
    incrServer q i j = q j + (Pi.single i 1 : Fin N → ℕ) j := by rfl
/-- Incrementing server `i` increases coordinate `i` by `1`. -/
@[simp, grind =] theorem incrServer_same {N : ℕ} (q : Fin N → ℕ) (i : Fin N) :
    incrServer q i i = q i + 1 := by simp [incrServer_apply]
/-- Incrementing server `i` leaves every coordinate `j ≠ i` unchanged. -/
@[simp, grind =] theorem incrServer_ne {N : ℕ} (q : Fin N → ℕ) {i j : Fin N} (h : j ≠ i) :
    incrServer q i j = q j := by simp [incrServer_apply, Pi.single_eq_of_ne h]

/-- Queue configuration obtained by removing one departing task from server `i`. -/
def decrServer {N : ℕ} (q : Fin N → ℕ) (i : Fin N) : Fin N → ℕ := q - Pi.single i 1
/-- Unapplied equation for `decrServer`. -/
theorem decrServer_def {N : ℕ} : @decrServer N = fun q i ↦ q - Pi.single i 1 := by rfl
/-- Coordinate evaluation formula for `decrServer`. -/
@[grind =] theorem decrServer_apply {N : ℕ} (q : Fin N → ℕ) (i j : Fin N) :
    decrServer q i j = q j - (Pi.single i 1 : Fin N → ℕ) j := by rfl
/-- Decrementing server `i` subtracts `1` from coordinate `i`. -/
@[simp, grind =] theorem decrServer_same {N : ℕ} (q : Fin N → ℕ) (i : Fin N) :
    decrServer q i i = q i - 1 := by simp [decrServer_apply]
/-- Decrementing server `i` leaves every coordinate `j ≠ i` unchanged. -/
@[simp, grind =] theorem decrServer_ne {N : ℕ} (q : Fin N → ℕ) {i j : Fin N} (h : j ≠ i) :
    decrServer q i j = q j := by simp [decrServer_apply, Pi.single_eq_of_ne h]

private theorem finset_sum_measure_apply {S ι : Type*} [MeasurableSpace S] (s : Finset ι)
    (ν : ι → Measure S) (A : Set S) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  induction s using Finset.cons_induction <;> simp [*]

/-- Uniformized discrete-time transition kernel of the `N`-server parallel queue with Poisson
arrival rate `N * λ`, exponential server rates `μ_i`, and state-dependent routing policy `ρ`,
falling back to `Measure.dirac q` outside the nonnegative positive-rate simplex regime. -/
def supermarketKernel (N : ℕ) (lam : ℝ) (μ : Fin N → ℝ)
    (ρ : (Fin N → ℕ) → Fin N → ℝ) : Kernel (Fin N → ℕ) (Fin N → ℕ) where
  toFun q := by
    classical
    exact if 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ 0 < uniformizationRate lam μ ∧ IsRoutingPolicy ρ then
      (∑ i : Fin N, ENNReal.ofReal (((N : ℝ) * lam * ρ q i) / uniformizationRate lam μ) •
        Measure.dirac (incrServer q i)) +
      (∑ i : Fin N, ENNReal.ofReal (μ i / uniformizationRate lam μ) •
        if 1 ≤ q i then Measure.dirac (decrServer q i) else Measure.dirac q)
    else Measure.dirac q
  measurable' := measurable_of_countable _

/-- Transition measure of `supermarketKernel` under valid nonnegative rate and routing
parameters. -/
theorem supermarketKernel_apply_of_valid {N : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {ρ : (Fin N → ℕ) → Fin N → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ i, 0 ≤ μ i)
    (hU : 0 < uniformizationRate lam μ) (hρ : IsRoutingPolicy ρ) (q : Fin N → ℕ) :
    supermarketKernel N lam μ ρ q =
      (∑ i : Fin N, ENNReal.ofReal (((N : ℝ) * lam * ρ q i) / uniformizationRate lam μ) •
        Measure.dirac (incrServer q i)) +
      (∑ i : Fin N, ENNReal.ofReal (μ i / uniformizationRate lam μ) •
        if 1 ≤ q i then Measure.dirac (decrServer q i) else Measure.dirac q) := by
  classical
  change (if 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ 0 < uniformizationRate lam μ ∧ IsRoutingPolicy ρ then _
    else Measure.dirac q) = _
  rw [ite_eq_left ⟨hlam, hμ, hU, hρ⟩]

/-- Fallback transition measure `Measure.dirac q` of `supermarketKernel` outside valid rates. -/
theorem supermarketKernel_apply_of_not_valid {N : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {ρ : (Fin N → ℕ) → Fin N → ℝ}
    (h : ¬ (0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ 0 < uniformizationRate lam μ ∧ IsRoutingPolicy ρ))
    (q : Fin N → ℕ) : supermarketKernel N lam μ ρ q = Measure.dirac q := by
  classical
  change (if 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ 0 < uniformizationRate lam μ ∧ IsRoutingPolicy ρ then _
    else Measure.dirac q) = Measure.dirac q
  rw [ite_eq_right h]

/-- Unconditional Markov-kernel instance for `supermarketKernel`. -/
instance instIsMarkovKernelSupermarketKernel (N : ℕ) (lam : ℝ) (μ : Fin N → ℝ)
    (ρ : (Fin N → ℕ) → Fin N → ℝ) : IsMarkovKernel (supermarketKernel N lam μ ρ) := by
  refine ⟨fun q ↦ ⟨?_⟩⟩
  by_cases h : 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ 0 < uniformizationRate lam μ ∧ IsRoutingPolicy ρ
  · rcases h with ⟨hlam, hμ, hU, hρ⟩
    have hρ' := isRoutingPolicy_iff.mp hρ
    have hdir (i : Fin N) :
        (if 1 ≤ q i then Measure.dirac (decrServer q i) else Measure.dirac q) Set.univ = 1 := by
      split_ifs <;> simp
    rw [supermarketKernel_apply_of_valid hlam hμ hU hρ q, add_apply, finset_sum_measure_apply,
      finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, hdir]
    have ha (i : Fin N) : 0 ≤ ((N : ℝ) * lam * ρ q i) / uniformizationRate lam μ :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hlam) (hρ'.1 q i)) hU.le
    have hb (i : Fin N) : 0 ≤ μ i / uniformizationRate lam μ := div_nonneg (hμ i) hU.le
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ha i,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hb i,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ ha i) (Finset.sum_nonneg fun i _ ↦ hb i)]
    have hsum : (∑ i : Fin N, ((N : ℝ) * lam * ρ q i) / uniformizationRate lam μ) +
        (∑ i : Fin N, μ i / uniformizationRate lam μ) = 1 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hρ'.2 q, mul_one, ← add_mul]
      rw [← uniformizationRate_apply, mul_inv_cancel₀ hU.ne']
    rw [hsum, ENNReal.ofReal_one]
  · simp [supermarketKernel_apply_of_not_valid h q]

private theorem integrable_finset_sum_smul_dirac {S ι : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (s : Finset ι) (w : ι → ℝ) (x : ι → S) (f : S → ℝ) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) ∧
      (∫ y, f y ∂∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
        ∑ i ∈ s, max (w i) 0 * f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : Integrable f (ENNReal.ofReal (w a) • Measure.dirac (x a)) :=
      (integrable_dirac (a := x a) (f := f) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    exact ⟨h1.add_measure ih.1, by rw [integral_add_measure h1 ih.1, ih.2, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal', smul_eq_mul]⟩

/-- Every real function on `Fin N → ℕ` is Bochner-integrable against the finitely supported
one-step transition measure `supermarketKernel N lam μ ρ q`. -/
theorem integrable_supermarketKernel (N : ℕ) (lam : ℝ) (μ : Fin N → ℝ)
    (ρ : (Fin N → ℕ) → Fin N → ℝ) (q : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) :
    Integrable f (supermarketKernel N lam μ ρ q) := by
  by_cases h : 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ 0 < uniformizationRate lam μ ∧ IsRoutingPolicy ρ
  · rcases h with ⟨hlam, hμ, hU, hρ⟩
    rw [supermarketKernel_apply_of_valid hlam hμ hU hρ q]
    let x₂ : Fin N → Fin N → ℕ := fun i ↦ if 1 ≤ q i then decrServer q i else q
    have h1 := (integrable_finset_sum_smul_dirac Finset.univ
      (fun i ↦ ((N : ℝ) * lam * ρ q i) / uniformizationRate lam μ) (incrServer q) f).1
    have h2 : Integrable f (∑ i : Fin N, ENNReal.ofReal (μ i / uniformizationRate lam μ) •
        if 1 ≤ q i then Measure.dirac (decrServer q i) else Measure.dirac q) := by
      convert (integrable_finset_sum_smul_dirac Finset.univ
        (fun i ↦ μ i / uniformizationRate lam μ) x₂ f).1 with i
      dsimp only [x₂]; split_ifs <;> rfl
    exact h1.add_measure h2
  · rw [supermarketKernel_apply_of_not_valid h q]
    exact integrable_dirac (a := q) (f := f) eNorm_lt_top

/-- Exact one-step Bochner integral formula for `supermarketKernel` under valid parameters. -/
theorem integral_supermarketKernel {N : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {ρ : (Fin N → ℕ) → Fin N → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ i, 0 ≤ μ i)
    (hU : 0 < uniformizationRate lam μ) (hρ : IsRoutingPolicy ρ) (q : Fin N → ℕ)
    (f : (Fin N → ℕ) → ℝ) :
    ∫ q', f q' ∂supermarketKernel N lam μ ρ q =
      (∑ i : Fin N, (((N : ℝ) * lam * ρ q i) / uniformizationRate lam μ) * f (incrServer q i)) +
      (∑ i : Fin N, (μ i / uniformizationRate lam μ) *
        if 1 ≤ q i then f (decrServer q i) else f q) := by
  rw [supermarketKernel_apply_of_valid hlam hμ hU hρ]
  have hρ' := isRoutingPolicy_iff.mp hρ
  let x₂ : Fin N → Fin N → ℕ := fun i ↦ if 1 ≤ q i then decrServer q i else q
  have heq₂ : (∑ i : Fin N, ENNReal.ofReal (μ i / uniformizationRate lam μ) •
      if 1 ≤ q i then Measure.dirac (decrServer q i) else Measure.dirac q) =
      ∑ i : Fin N, ENNReal.ofReal (μ i / uniformizationRate lam μ) • Measure.dirac (x₂ i) :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [x₂]; split_ifs <;> rfl
  rw [heq₂]
  have h1 := integrable_finset_sum_smul_dirac Finset.univ
    (fun i ↦ ((N : ℝ) * lam * ρ q i) / uniformizationRate lam μ) (incrServer q) f
  have h2 := integrable_finset_sum_smul_dirac Finset.univ
    (fun i ↦ μ i / uniformizationRate lam μ) x₂ f
  rw [integral_add_measure h1.1 h2.1, h1.2, h2.2]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [max_eq_left (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hlam) (hρ'.1 q i))
        hU.le)]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [max_eq_left (div_nonneg (hμ i) hU.le)]; dsimp only [x₂]; split_ifs <;> rfl

private theorem summable_and_tsum_supermarketKernel (N : ℕ) (lam : ℝ) (μ : Fin N → ℝ)
    (ρ : (Fin N → ℕ) → Fin N → ℝ) (q : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) :
    Summable (fun y ↦ (supermarketKernel N lam μ ρ q).real {y} * f y) ∧
      (∑' y, (supermarketKernel N lam μ ρ q).real {y} * f y) =
        ∫ y, f y ∂supermarketKernel N lam μ ρ q := by
  classical
  set κq := supermarketKernel N lam μ ρ q
  let supp : Finset (Fin N → ℕ) :=
    insert q (Finset.univ.image (incrServer q) ∪ Finset.univ.image (decrServer q))
  have hzero : ∀ y ∉ supp, κq {y} = 0 := fun y hy ↦ by
    have hyq : y ≠ q := fun h ↦ hy (h ▸ Finset.mem_insert_self q _)
    have hyi (i : Fin N) : y ≠ incrServer q i := fun h ↦ hy (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)))
    have hyd (i : Fin N) : y ≠ decrServer q i := fun h ↦ hy (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)))
    by_cases hv : 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ 0 < uniformizationRate lam μ ∧ IsRoutingPolicy ρ
    · rcases hv with ⟨hlam, hμ, hU, hρ⟩
      rw [show κq = supermarketKernel N lam μ ρ q from rfl,
        supermarketKernel_apply_of_valid hlam hμ hU hρ q, add_apply,
        finset_sum_measure_apply, finset_sum_measure_apply]
      rw [Finset.sum_eq_zero fun i _ ↦ by simp [smul_apply, hyi i],
        Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp [smul_apply, hyd i, hyq], add_zero]
    · simp [κq, supermarketKernel_apply_of_not_valid hv q, hyq]
  refine ⟨summable_of_ne_finset_zero (s := supp) fun y hy ↦ by
    rw [Measure.real_def, hzero y hy, ENNReal.toReal_zero, zero_mul], ?_⟩
  have hfin (y : Fin N → ℕ) : κq {y} = ENNReal.ofReal (κq.real {y}) := by
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top κq {y})]
  have hκq_eq : κq = ∑ y ∈ supp, ENNReal.ofReal (κq.real {y}) • Measure.dirac y := by
    ext A hA
    rw [finset_sum_measure_apply, ← Measure.tsum_indicator_apply_singleton κq A hA,
      tsum_eq_sum (s := supp)]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← hfin y, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      by_cases hyA : y ∈ A <;> simp [hyA]
    · intro y hy; simp [hzero y hy]
  rw [tsum_eq_sum (s := supp) fun y hy ↦ by
    rw [Measure.real_def, hzero y hy, ENNReal.toReal_zero, zero_mul]]
  conv_rhs => rw [hκq_eq]
  rw [(integrable_finset_sum_smul_dirac supp (fun y ↦ κq.real {y}) (fun y ↦ y) f).2]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [max_eq_left (by simp only [Measure.real_def]; positivity)]

/-! ### 2. Irreducibility on `Fin N → ℕ` -/

/-- When `0 < N`, `0 < λ`, all service rates `μ_i` are strictly positive, and the routing policy
`ρ` assigns strictly positive probability to every server in every state, `supermarketKernel` is
irreducible with respect to `Measure.count`. -/
theorem isIrreducible_supermarketKernel {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam)
    {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ)
    (hρ_pos : ∀ q i, 0 < ρ q i) :
    (supermarketKernel N lam μ ρ).IsIrreducible Measure.count := by
  set κ := supermarketKernel N lam μ ρ
  have hU : 0 < uniformizationRate lam μ := uniformizationRate_pos hN hlam.le hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h_incr (q : Fin N → ℕ) (i : Fin N) : κ.Reaches q (incrServer q i) := by
    refine Kernel.reaches_of_pos ?_
    rw [supermarketKernel_apply_of_valid hlam.le hμ0 hU hρ q, add_apply]
    refine lt_of_lt_of_le ?_ le_self_add
    rw [finset_sum_measure_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
    exact ENNReal.ofReal_pos.mpr (div_pos (mul_pos (mul_pos hN_pos hlam) (hρ_pos q i)) hU)
  have h_decr (q : Fin N → ℕ) (i : Fin N) (hqi : 1 ≤ q i) : κ.Reaches q (decrServer q i) := by
    refine Kernel.reaches_of_pos ?_
    rw [supermarketKernel_apply_of_valid hlam.le hμ0 hU hρ q, add_apply]
    refine lt_of_lt_of_le ?_ le_add_self
    rw [finset_sum_measure_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    rw [smul_apply, smul_eq_mul, ite_eq_left hqi,
      Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
    exact ENNReal.ofReal_pos.mpr (div_pos (hμ i) hU)
  have h_zero : ∀ n : ℕ, ∀ q : Fin N → ℕ, ∑ j : Fin N, q j = n →
      κ.Reaches q 0 ∧ κ.Reaches 0 q := by
    intro n; induction n with
    | zero =>
      intro q hq0
      have hq : q = 0 := funext fun j ↦ Finset.sum_eq_zero_iff.mp hq0 j (Finset.mem_univ j)
      rw [hq]; exact ⟨Kernel.Reaches.refl 0, Kernel.Reaches.refl 0⟩
    | succ m ih =>
      intro q hqm
      obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin N)), q i ≠ 0 := by
        by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
      have hqi : 1 ≤ q i := Nat.one_le_iff_ne_zero.mpr hi
      have hsub : ∑ j : Fin N, decrServer q i j = m := by
        have hsum : (∑ j : Fin N, decrServer q i j) + 1 = ∑ j : Fin N, q j := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
            ← Finset.sum_erase_add _ q (Finset.mem_univ i),
            Finset.sum_congr rfl fun j hj ↦ decrServer_ne q (Finset.ne_of_mem_erase hj),
            decrServer_same]; omega
        omega
      have hrestore : incrServer (decrServer q i) i = q := by
        ext j; by_cases hj : j = i
        · subst hj; simp only [incrServer_same, decrServer_same]; omega
        · simp only [incrServer_ne _ hj, decrServer_ne _ hj]
      refine ⟨(h_decr q i hqi).trans (ih (decrServer q i) hsub).1, ?_⟩
      rw [← hrestore]; exact (ih (decrServer q i) hsub).2.trans (h_incr (decrServer q i) i)
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  exact fun x y ↦ (h_zero _ x rfl).1.trans (h_zero _ y rfl).2

/-! ### 3. Exact generator drift identity and stationary Little's Law -/

private theorem sum_incrServer_sub {N : ℕ} (g : Fin N → ℕ → ℝ) (q : Fin N → ℕ) (i : Fin N) :
    (∑ j : Fin N, g j (incrServer q i j)) - ∑ j : Fin N, g j (q j) =
      g i (q i + 1) - g i (q i) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j ↦ g j (q j)) (Finset.mem_univ i),
    Finset.sum_congr rfl fun j hj ↦ by rw [incrServer_ne q (Finset.ne_of_mem_erase hj)],
    incrServer_same]; ring

private theorem sum_decrServer_sub {N : ℕ} (g : Fin N → ℕ → ℝ) (q : Fin N → ℕ) (i : Fin N) :
    (∑ j : Fin N, g j (decrServer q i j)) - ∑ j : Fin N, g j (q j) =
      g i (q i - 1) - g i (q i) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j ↦ g j (q j)) (Finset.mem_univ i),
    Finset.sum_congr rfl fun j hj ↦ by rw [decrServer_ne q (Finset.ne_of_mem_erase hj)],
    decrServer_same]; ring

private theorem drift_supermarketKernel {N : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {ρ : (Fin N → ℕ) → Fin N → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ i, 0 ≤ μ i)
    (hU : 0 < uniformizationRate lam μ) (hρ : IsRoutingPolicy ρ) (q : Fin N → ℕ)
    (f : (Fin N → ℕ) → ℝ) :
    (∫ q', f q' ∂supermarketKernel N lam μ ρ q) - f q =
      (∑ i : Fin N, (((N : ℝ) * lam * ρ q i) / uniformizationRate lam μ) *
        (f (incrServer q i) - f q)) +
      (∑ i : Fin N, (μ i / uniformizationRate lam μ) *
        ((if 1 ≤ q i then f (decrServer q i) else f q) - f q)) := by
  have hconst : f q = ∫ _, f q ∂supermarketKernel N lam μ ρ q := by
    rw [integral_const, probReal_univ, one_smul]
  conv_lhs => rw [show (∫ q', f q' ∂supermarketKernel N lam μ ρ q) - f q =
    ∫ q', (f q' - f q) ∂supermarketKernel N lam μ ρ q by
    rw [integral_sub (integrable_supermarketKernel _ _ _ _ _ _) (integrable_const _), ← hconst]]
  rw [integral_supermarketKernel hlam hμ hU hρ q]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl

/-- Service-rate-weighted quadratic queue Lyapunov function
`∑_i μ_i⁻¹ * q_i * (q_i + 1) / 2`. -/
def quadraticQueueLyapunov {N : ℕ} (μ : Fin N → ℝ) (q : Fin N → ℕ) : ℝ :=
  ∑ i : Fin N, (μ i)⁻¹ * ((q i : ℝ) * ((q i : ℝ) + 1) / 2)
/-- Unapplied equation for `quadraticQueueLyapunov`. -/
theorem quadraticQueueLyapunov_def {N : ℕ} (μ : Fin N → ℝ) :
    quadraticQueueLyapunov μ =
      fun q ↦ ∑ i : Fin N, (μ i)⁻¹ * ((q i : ℝ) * ((q i : ℝ) + 1) / 2) := by rfl
/-- Evaluation formula for `quadraticQueueLyapunov`. -/
@[grind =] theorem quadraticQueueLyapunov_apply {N : ℕ} (μ : Fin N → ℝ) (q : Fin N → ℕ) :
    quadraticQueueLyapunov μ q =
      ∑ i : Fin N, (μ i)⁻¹ * ((q i : ℝ) * ((q i : ℝ) + 1) / 2) := by rfl

/-- Nonnegativity of `quadraticQueueLyapunov` for nonnegative service rates. -/
theorem quadraticQueueLyapunov_nonneg {N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (q : Fin N → ℕ) : 0 ≤ quadraticQueueLyapunov μ q := by
  rw [quadraticQueueLyapunov_apply]; exact Finset.sum_nonneg fun i _ ↦ by have := hμ i; positivity

private theorem quadraticQueueLyapunov_incrServer_sub {N : ℕ} (μ : Fin N → ℝ) (q : Fin N → ℕ)
    (i : Fin N) :
    quadraticQueueLyapunov μ (incrServer q i) - quadraticQueueLyapunov μ q =
      serverResponseCost μ q i := by
  rw [quadraticQueueLyapunov_apply, quadraticQueueLyapunov_apply,
    sum_incrServer_sub (fun j n ↦ (μ j)⁻¹ * ((n : ℝ) * ((n : ℝ) + 1) / 2)),
    Nat.cast_add, Nat.cast_one, serverResponseCost_apply]; ring

private theorem quadraticQueueLyapunov_decrServer_sub {N : ℕ} (μ : Fin N → ℝ) (q : Fin N → ℕ)
    (i : Fin N) :
    (if 1 ≤ q i then quadraticQueueLyapunov μ (decrServer q i)
      else quadraticQueueLyapunov μ q) - quadraticQueueLyapunov μ q = -(μ i)⁻¹ * (q i : ℝ) := by
  by_cases hqi : 1 ≤ q i
  · rw [ite_eq_left hqi, quadraticQueueLyapunov_apply, quadraticQueueLyapunov_apply,
      sum_decrServer_sub (fun j n ↦ (μ j)⁻¹ * ((n : ℝ) * ((n : ℝ) + 1) / 2)),
      Nat.cast_sub hqi, Nat.cast_one]; ring
  · have hq0 : q i = 0 := by omega
    rw [ite_eq_right hqi, sub_self, hq0, Nat.cast_zero, mul_zero]

/-- Exact one-step generator drift identity for `quadraticQueueLyapunov` under heterogeneous
positive service rates `μ_i > 0` and any routing policy `ρ`. -/
theorem drift_quadraticQueueLyapunov {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 ≤ lam)
    {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ)
    (q : Fin N → ℕ) :
    (∫ q', quadraticQueueLyapunov μ q' ∂supermarketKernel N lam μ ρ q) -
        quadraticQueueLyapunov μ q =
      ((N : ℝ) / uniformizationRate lam μ) *
        (lam * policyResponseCost μ ρ q - avgQueueCost q) := by
  have hU : 0 < uniformizationRate lam μ := uniformizationRate_pos hN hlam hμ
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [drift_supermarketKernel hlam (fun i ↦ (hμ i).le) hU hρ q]
  have h1 : (∑ i : Fin N, (((N : ℝ) * lam * ρ q i) / uniformizationRate lam μ) *
      (quadraticQueueLyapunov μ (incrServer q i) - quadraticQueueLyapunov μ q)) =
      (((N : ℝ) * lam) / uniformizationRate lam μ) * policyResponseCost μ ρ q := by
    simp_rw [quadraticQueueLyapunov_incrServer_sub, div_mul_eq_mul_div, mul_assoc]
    rw [policyResponseCost_apply]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have h2 : (∑ i : Fin N, (μ i / uniformizationRate lam μ) *
      ((if 1 ≤ q i then quadraticQueueLyapunov μ (decrServer q i)
        else quadraticQueueLyapunov μ q) - quadraticQueueLyapunov μ q)) =
      -((N : ℝ) / uniformizationRate lam μ) * avgQueueCost q := by
    have hterm (i : Fin N) : (μ i / uniformizationRate lam μ) *
        ((if 1 ≤ q i then quadraticQueueLyapunov μ (decrServer q i)
          else quadraticQueueLyapunov μ q) - quadraticQueueLyapunov μ q) =
        -(1 / uniformizationRate lam μ) * (q i : ℝ) := by
      rw [quadraticQueueLyapunov_decrServer_sub]; field_simp [(hμ i).ne', hU.ne']
    simp_rw [hterm, ← Finset.mul_sum]; rw [avgQueueCost_apply]; field_simp [hN0, hU.ne']
  rw [h1, h2]; ring

private theorem inv_mul_coord_le_quadraticQueueLyapunov {N : ℕ} {μ : Fin N → ℝ}
    (hμ : ∀ i, 0 < μ i) (q : Fin N → ℕ) (i : Fin N) :
    (μ i)⁻¹ * (q i : ℝ) ≤ quadraticQueueLyapunov μ q := by
  have hnat : (q i : ℝ) ≤ (q i : ℝ) * ((q i : ℝ) + 1) / 2 := by
    rcases q i with _ | m
    · norm_num
    · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast; nlinarith
  have hsingle : (μ i)⁻¹ * ((q i : ℝ) * ((q i : ℝ) + 1) / 2) ≤ quadraticQueueLyapunov μ q := by
    rw [quadraticQueueLyapunov_apply]
    exact Finset.single_le_sum
      (f := fun j : Fin N ↦ (μ j)⁻¹ * ((q j : ℝ) * ((q j : ℝ) + 1) / 2))
      (fun j _ ↦ by have := (hμ j).le; positivity) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_left hnat (inv_nonneg.mpr (hμ i).le)).trans hsingle

/-- Integrability of `quadraticQueueLyapunov μ` (`μ_i > 0`) under any measure `π` implies
integrability of `avgQueueCost`. -/
theorem integrable_avgQueueCost_of_quadratic {N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i)
    {π : Measure (Fin N → ℕ)} (hint : Integrable (quadraticQueueLyapunov μ) π) :
    Integrable avgQueueCost π := by
  refine (hint.const_mul ((1 / (N : ℝ)) * ∑ i : Fin N, μ i)).mono'
    Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (avgQueueCost_nonneg q), avgQueueCost_apply, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    (q i : ℝ) = μ i * ((μ i)⁻¹ * (q i : ℝ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (hμ i).ne', one_mul]
    _ ≤ μ i * quadraticQueueLyapunov μ q :=
      mul_le_mul_of_nonneg_left (inv_mul_coord_le_quadraticQueueLyapunov hμ q i) (hμ i).le

/-- Integrability of `quadraticQueueLyapunov μ` (`μ_i > 0`) under any finite measure `π` implies
integrability of `policyResponseCost μ ρ` for every routing policy `ρ`. -/
theorem integrable_policyResponseCost_of_quadratic {N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i)
    {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ)
    {π : Measure (Fin N → ℕ)} [IsFiniteMeasure π]
    (hint : Integrable (quadraticQueueLyapunov μ) π) :
    Integrable (policyResponseCost μ ρ) π := by
  have hρ' := isRoutingPolicy_iff.mp hρ
  refine ((hint.const_mul (N : ℝ)).add (integrable_const (∑ i : Fin N, (μ i)⁻¹))).mono'
    Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
  have hnn : 0 ≤ policyResponseCost μ ρ q := by
    rw [policyResponseCost_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ'.1 q i) (serverResponseCost_pos q (hμ i)).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, policyResponseCost_apply]
  have hterm (i : Fin N) :
      ρ q i * serverResponseCost μ q i ≤ quadraticQueueLyapunov μ q + (μ i)⁻¹ := by
    have hρ1 : ρ q i ≤ 1 := by
      rw [← hρ'.2 q]; exact Finset.single_le_sum (fun j _ ↦ hρ'.1 q j) (Finset.mem_univ i)
    have hqi := inv_mul_coord_le_quadraticQueueLyapunov hμ q i
    have hle := mul_le_mul_of_nonneg_right hρ1 (serverResponseCost_pos q (hμ i)).le
    rw [one_mul, serverResponseCost_apply] at hle
    rw [serverResponseCost_apply]; linarith
  calc
    ∑ i : Fin N, ρ q i * serverResponseCost μ q i
        ≤ ∑ i : Fin N, (quadraticQueueLyapunov μ q + (μ i)⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (N : ℝ) * quadraticQueueLyapunov μ q + ∑ i : Fin N, (μ i)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]

/-- Stationary Little's Law for the `N`-server supermarket Markov chain: under any finite
invariant measure `π` for which `quadraticQueueLyapunov μ` is integrable, the stationary
per-server queue length equals `λ` times the stationary expected response time. -/
theorem stationaryQueueCost_eq_mul_stationaryResponseCost {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam : 0 ≤ lam) {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) {ρ : (Fin N → ℕ) → Fin N → ℝ}
    (hρ : IsRoutingPolicy ρ) {π : Measure (Fin N → ℕ)} [IsFiniteMeasure π]
    (hπ : (supermarketKernel N lam μ ρ).Invariant π)
    (hint : Integrable (quadraticQueueLyapunov μ) π) :
    ∫ q, avgQueueCost q ∂π = lam * ∫ q, policyResponseCost μ ρ q ∂π := by
  have hzero := Kernel.integral_sub_eq_zero_of_invariant (supermarketKernel N lam μ ρ) hπ hint
  simp_rw [drift_quadraticQueueLyapunov hN hlam hμ hρ] at hzero
  rw [integral_const_mul, integral_sub
    ((integrable_policyResponseCost_of_quadratic hμ hρ hint).const_mul lam)
    (integrable_avgQueueCost_of_quadratic hμ hint), integral_const_mul] at hzero
  have hfac : (N : ℝ) / uniformizationRate lam μ ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (uniformizationRate_pos hN hlam hμ).ne'
  linarith [(mul_eq_zero.mp hzero).resolve_left hfac]

/-! ### 4. Foster-Lyapunov positive recurrence and cubic moment integrability -/

/-- Under unit homogeneous service rates, `0 < λ < 1`, strictly positive routing probabilities,
and order-statistic first-moment dominance over `avgQueueCost`, every state of `supermarketKernel`
is positive recurrent. -/
theorem isPositiveRecurrent_supermarketKernel {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ)
    (hρ_pos : ∀ q i, 0 < ρ q i)
    (hdom : ∀ q, (∑ i : Fin N, ρ q i * (q i : ℝ)) ≤ avgQueueCost q) (q₀ : Fin N → ℕ) :
    (supermarketKernel N lam (fun _ ↦ 1) ρ).IsPositiveRecurrent q₀ := by
  let μ₁ : Fin N → ℝ := fun _ ↦ 1
  have hμ₁ : ∀ i : Fin N, 0 < μ₁ i := fun _ ↦ zero_lt_one
  have hirr : (supermarketKernel N lam μ₁ ρ).IsIrreducible Measure.count :=
    isIrreducible_supermarketKernel hN hlam0 hμ₁ hρ hρ_pos
  let B : ℕ := Nat.ceil ((N : ℝ) * (lam + 1) / (1 - lam))
  let A : Set (Fin N → ℕ) := {q | ∑ i : Fin N, q i ≤ B}
  have hA_fin : A.Finite :=
    (Set.Finite.pi fun _ : Fin N ↦ Set.finite_Iic B).subset fun q hq i _ ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hq
  have hlam_pos : 0 < lam + 1 := by linarith
  have h1lam_pos : 0 < 1 - lam := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine Kernel.isPositiveRecurrent_of_foster_real (supermarketKernel N lam μ₁ ρ)
    A hA_fin ⟨0, by simp [A]⟩ (1 / (lam + 1)) (by positivity) (quadraticQueueLyapunov μ₁)
    (quadraticQueueLyapunov_nonneg fun _ ↦ zero_le_one) (fun q hqA ↦ ?_)
    (fun q _ ↦ (summable_and_tsum_supermarketKernel N lam μ₁ ρ q _).1) q₀
  have hst := summable_and_tsum_supermarketKernel N lam μ₁ ρ q (quadraticQueueLyapunov μ₁)
  refine ⟨hst.1, ?_⟩
  rw [hst.2]
  have hdr := drift_quadraticQueueLyapunov hN hlam0.le hμ₁ hρ q
  have hU : (N : ℝ) / uniformizationRate lam μ₁ = 1 / (lam + 1) := by
    rw [uniformizationRate_unit]; field_simp [hN_pos.ne', hlam_pos.ne']
  rw [hU] at hdr
  have hresp : policyResponseCost μ₁ ρ q ≤ avgQueueCost q + 1 := by
    rw [policyResponseCost_unit_eq_sum_add_one hρ q]; linarith [hdom q]
  have hB_le : (N : ℝ) * (lam + 1) / (1 - lam) ≤ ∑ i : Fin N, (q i : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (not_le.mp hqA).le)
  have havg_ge : (lam + 1) / (1 - lam) ≤ avgQueueCost q := by
    rw [avgQueueCost_apply, one_div_mul_eq_div, div_le_div_iff₀ h1lam_pos hN_pos]
    linarith [(div_le_iff₀ h1lam_pos).mp hB_le]
  have hnum : lam * policyResponseCost μ₁ ρ q - avgQueueCost q ≤ -1 := by
    have := (div_le_iff₀ h1lam_pos).mp havg_ge; nlinarith
  linarith [mul_le_mul_of_nonneg_left hnum (show (0 : ℝ) ≤ 1 / (lam + 1) by positivity)]

/-- Existence and uniqueness of the stationary probability measure of `supermarketKernel` under
unit service rates, `0 < λ < 1`, positive routing, and first-moment dominance. -/
theorem existsUnique_stationary_supermarketKernel {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ)
    (hρ_pos : ∀ q i, 0 < ρ q i)
    (hdom : ∀ q, (∑ i : Fin N, ρ q i * (q i : ℝ)) ≤ avgQueueCost q) :
    ∃! π : Measure (Fin N → ℕ),
      IsProbabilityMeasure π ∧ (supermarketKernel N lam (fun _ ↦ 1) ρ).Invariant π := by
  have hirr : (supermarketKernel N lam (fun _ ↦ 1) ρ).IsIrreducible Measure.count :=
    isIrreducible_supermarketKernel hN hlam0 (fun _ ↦ zero_lt_one) hρ hρ_pos
  have hpos := isPositiveRecurrent_supermarketKernel hN hlam0 hlam1 hρ hρ_pos hdom 0
  exact ⟨(supermarketKernel N lam (fun _ ↦ 1) ρ).excursionProbMeasure 0,
    ⟨hpos.isProbabilityMeasure_excursionProbMeasure, hpos.invariant_excursionProbMeasure⟩,
    fun π ⟨hprob, hinv⟩ ↦ by have := hprob; exact hinv.eq_excursionProbMeasure 0⟩

/-- Cubic queue Lyapunov function `∑_i q_i * (q_i + 1) * (q_i + 2) / 3`. -/
def cubicQueueLyapunov {N : ℕ} (q : Fin N → ℕ) : ℝ :=
  ∑ i : Fin N, (q i : ℝ) * ((q i : ℝ) + 1) * ((q i : ℝ) + 2) / 3
/-- Unapplied equation for `cubicQueueLyapunov`. -/
theorem cubicQueueLyapunov_def {N : ℕ} :
    @cubicQueueLyapunov N =
      fun q ↦ ∑ i : Fin N, (q i : ℝ) * ((q i : ℝ) + 1) * ((q i : ℝ) + 2) / 3 := by rfl
/-- Evaluation formula for `cubicQueueLyapunov`. -/
@[grind =] theorem cubicQueueLyapunov_apply {N : ℕ} (q : Fin N → ℕ) :
    cubicQueueLyapunov q =
      ∑ i : Fin N, (q i : ℝ) * ((q i : ℝ) + 1) * ((q i : ℝ) + 2) / 3 := by rfl

/-- Nonnegativity of `cubicQueueLyapunov`. -/
theorem cubicQueueLyapunov_nonneg {N : ℕ} (q : Fin N → ℕ) : 0 ≤ cubicQueueLyapunov q := by
  rw [cubicQueueLyapunov_apply]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private theorem cubicQueueLyapunov_incrServer_sub {N : ℕ} (q : Fin N → ℕ) (i : Fin N) :
    cubicQueueLyapunov (incrServer q i) - cubicQueueLyapunov q =
      (q i : ℝ) ^ 2 + 3 * (q i : ℝ) + 2 := by
  rw [cubicQueueLyapunov_apply, cubicQueueLyapunov_apply,
    sum_incrServer_sub (fun _ n ↦ (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 3),
    Nat.cast_add, Nat.cast_one]; ring

private theorem cubicQueueLyapunov_decrServer_sub {N : ℕ} (q : Fin N → ℕ) (i : Fin N) :
    (if 1 ≤ q i then cubicQueueLyapunov (decrServer q i) else cubicQueueLyapunov q) -
        cubicQueueLyapunov q = -((q i : ℝ) ^ 2 + (q i : ℝ)) := by
  by_cases hqi : 1 ≤ q i
  · rw [ite_eq_left hqi, cubicQueueLyapunov_apply, cubicQueueLyapunov_apply,
      sum_decrServer_sub (fun _ n ↦ (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 3),
      Nat.cast_sub hqi, Nat.cast_one]; ring
  · have hq0 : q i = 0 := by omega
    rw [ite_eq_right hqi, sub_self, hq0, Nat.cast_zero]; ring

/-- Exact one-step drift identity for `cubicQueueLyapunov` under unit service rates. -/
theorem drift_cubicQueueLyapunov_unit {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 ≤ lam)
    {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ) (q : Fin N → ℕ) :
    (∫ q', cubicQueueLyapunov q' ∂supermarketKernel N lam (fun _ ↦ 1) ρ q) -
        cubicQueueLyapunov q =
      (1 / (lam + 1)) *
        (lam * ((∑ i : Fin N, ρ q i * (q i : ℝ) ^ 2) +
          3 * (∑ i : Fin N, ρ q i * (q i : ℝ)) + 2) -
          (1 / (N : ℝ)) * ∑ i : Fin N, ((q i : ℝ) ^ 2 + (q i : ℝ))) := by
  have hU : 0 < uniformizationRate lam (fun _ : Fin N ↦ (1 : ℝ)) :=
    uniformizationRate_pos hN hlam fun _ ↦ zero_lt_one
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hlam1 : lam + 1 ≠ 0 := by linarith
  have hρ' := isRoutingPolicy_iff.mp hρ
  rw [drift_supermarketKernel hlam (fun _ ↦ zero_le_one) hU hρ q]
  have h1 : (∑ i : Fin N,
      (((N : ℝ) * lam * ρ q i) / uniformizationRate lam (fun _ : Fin N ↦ (1 : ℝ))) *
      (cubicQueueLyapunov (incrServer q i) - cubicQueueLyapunov q)) =
      (lam / (lam + 1)) * ((∑ i : Fin N, ρ q i * (q i : ℝ) ^ 2) +
        3 * (∑ i : Fin N, ρ q i * (q i : ℝ)) + 2) := by
    simp_rw [cubicQueueLyapunov_incrServer_sub, uniformizationRate_unit]
    have hcoeff (i : Fin N) :
        ((N : ℝ) * lam * ρ q i) / ((N : ℝ) * (lam + 1)) = (lam / (lam + 1)) * ρ q i := by
      field_simp [hN0, hlam1]
    simp_rw [hcoeff, mul_assoc, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hm3 : (∑ i : Fin N, ρ q i * (3 * (q i : ℝ))) = 3 * ∑ i : Fin N, ρ q i * (q i : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hm2 : (∑ i : Fin N, ρ q i * 2) = 2 := by rw [← Finset.sum_mul, hρ'.2 q, one_mul]
    rw [hm3, hm2]; ring
  have h2 : (∑ i : Fin N, ((1 : ℝ) / uniformizationRate lam (fun _ : Fin N ↦ (1 : ℝ))) *
      ((if 1 ≤ q i then cubicQueueLyapunov (decrServer q i) else cubicQueueLyapunov q) -
        cubicQueueLyapunov q)) =
      -(1 / ((N : ℝ) * (lam + 1))) * ∑ i : Fin N, ((q i : ℝ) ^ 2 + (q i : ℝ)) := by
    simp_rw [cubicQueueLyapunov_decrServer_sub, uniformizationRate_unit, ← Finset.mul_sum,
      Finset.sum_neg_distrib]; ring
  rw [h1, h2]; field_simp [hN0, hlam1]; ring

/-- Cubic Foster-Lyapunov stationary moment theorem: under unit service rates, `0 ≤ λ < 1`, and
order-statistic second-moment dominance `∑_i ρ(q)_i * q_i^2 ≤ (1 / N) * ∑_i q_i^2`, every finite
invariant measure `π` integrates `quadraticQueueLyapunov 1`, `avgQueueCost`, and
`policyResponseCost 1 ρ`. -/
theorem integrable_quadraticQueueLyapunov_of_stationary {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ)
    (hsq : ∀ q,
      (∑ i : Fin N, ρ q i * (q i : ℝ) ^ 2) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (q i : ℝ) ^ 2)
    {π : Measure (Fin N → ℕ)} [IsFiniteMeasure π]
    (hπ : (supermarketKernel N lam (fun _ ↦ 1) ρ).Invariant π) :
    Integrable (quadraticQueueLyapunov (fun _ ↦ 1)) π ∧
      Integrable avgQueueCost π ∧
      Integrable (policyResponseCost (fun _ ↦ 1) ρ) π := by
  let μ₁ : Fin N → ℝ := fun _ ↦ 1
  set κ := supermarketKernel N lam μ₁ ρ
  have hρ' := isRoutingPolicy_iff.mp hρ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1lam : 0 < 1 - lam := by linarith
  have hlam_pos : 0 < lam + 1 := by linarith
  let α : ℝ := (1 - lam) / (2 * (N : ℝ))
  have hα_pos : 0 < α := div_pos h1lam (by positivity)
  let K : ℝ := (1 / (lam + 1)) * (2 * lam + (N : ℝ) * ((3 * lam) ^ 2 / (4 * α)))
  have hK_nn : 0 ≤ K := by positivity
  let c₀ : ℝ := (1 - lam) / (2 * (N : ℝ) * (lam + 1))
  have hc₀_pos : 0 < c₀ := div_pos h1lam (by positivity)
  have hquad_le_sq (q : Fin N → ℕ) :
      quadraticQueueLyapunov μ₁ q ≤ ∑ i : Fin N, (q i : ℝ) ^ 2 := by
    rw [quadraticQueueLyapunov_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [μ₁, inv_one, one_mul]
    rcases q i with _ | m
    · norm_num
    · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast; nlinarith
  have hreal_drift (q : Fin N → ℕ) :
      c₀ * quadraticQueueLyapunov μ₁ q + ∫ q', cubicQueueLyapunov q' ∂κ q ≤
        cubicQueueLyapunov q + K := by
    have hdr := drift_cubicQueueLyapunov_unit hN hlam0 hρ q
    have hlin_sum : ∑ i : Fin N, ρ q i * (q i : ℝ) ≤ ∑ i : Fin N, (q i : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hρ1 : ρ q i ≤ 1 := by
          rw [← hρ'.2 q]; exact Finset.single_le_sum (fun j _ ↦ hρ'.1 q j) (Finset.mem_univ i)
        simpa using mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg (q i))
    have hcomp_sq (i : Fin N) :
        3 * lam * (q i : ℝ) ≤ α * (q i : ℝ) ^ 2 + (3 * lam) ^ 2 / (4 * α) := by
      have hsq0 : 0 ≤ α * ((q i : ℝ) - (3 * lam) / (2 * α)) ^ 2 := by positivity
      have hexp : α * ((q i : ℝ) - (3 * lam) / (2 * α)) ^ 2 =
          α * (q i : ℝ) ^ 2 + (3 * lam) ^ 2 / (4 * α) - 3 * lam * (q i : ℝ) := by
        field_simp [hα_pos.ne']; ring
      linarith
    have h3sum : 3 * lam * (∑ i : Fin N, ρ q i * (q i : ℝ)) ≤
        α * (∑ i : Fin N, (q i : ℝ) ^ 2) + (N : ℝ) * ((3 * lam) ^ 2 / (4 * α)) := by
      calc
        3 * lam * (∑ i : Fin N, ρ q i * (q i : ℝ))
            ≤ 3 * lam * ∑ i : Fin N, (q i : ℝ) :=
              mul_le_mul_of_nonneg_left hlin_sum (by positivity)
        _ = ∑ i : Fin N, 3 * lam * (q i : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin N, (α * (q i : ℝ) ^ 2 + (3 * lam) ^ 2 / (4 * α)) :=
              Finset.sum_le_sum fun i _ ↦ hcomp_sq i
        _ = α * (∑ i : Fin N, (q i : ℝ) ^ 2) + (N : ℝ) * ((3 * lam) ^ 2 / (4 * α)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    set S₂ : ℝ := ∑ i : Fin N, (q i : ℝ) ^ 2
    have hinner : lam * ((∑ i : Fin N, ρ q i * (q i : ℝ) ^ 2) +
          3 * (∑ i : Fin N, ρ q i * (q i : ℝ)) + 2) -
          (1 / (N : ℝ)) * ∑ i : Fin N, ((q i : ℝ) ^ 2 + (q i : ℝ)) ≤
        -((1 - lam) / (2 * (N : ℝ))) * S₂ +
          (2 * lam + (N : ℝ) * ((3 * lam) ^ 2 / (4 * α))) := by
      have hsq_lam := mul_le_mul_of_nonneg_left (hsq q) hlam0
      rw [Finset.sum_add_distrib]
      have hdiv_nn : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (q i : ℝ) := by positivity
      have hcomb : lam * ((1 / (N : ℝ)) * S₂) + α * S₂ - (1 / (N : ℝ)) * S₂ =
          -((1 - lam) / (2 * (N : ℝ))) * S₂ := by
        dsimp only [α]; field_simp [hN_pos.ne']; ring
      linarith
    have hm := mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ 1 / (lam + 1) by positivity)
    have hc₀_eq : (1 / (lam + 1)) * (-((1 - lam) / (2 * (N : ℝ))) * S₂) = -c₀ * S₂ := by
      dsimp only [c₀]; field_simp [hN_pos.ne', hlam_pos.ne']
    have hq_le := mul_le_mul_of_nonneg_left (hquad_le_sq q) hc₀_pos.le
    dsimp only [K]; linarith
  have hfoster := Kernel.lintegral_ofReal_le_of_foster_invariant κ hπ
    (f := fun q ↦ c₀ * quadraticQueueLyapunov μ₁ q) (c := fun _ ↦ K) (V := cubicQueueLyapunov)
    Measurable.of_discrete Measurable.of_discrete fun q ↦ by
      have hnn_f : 0 ≤ c₀ * quadraticQueueLyapunov μ₁ q :=
        mul_nonneg hc₀_pos.le (quadraticQueueLyapunov_nonneg (fun _ ↦ zero_le_one) q)
      rw [Kernel.transitionOp_apply,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_supermarketKernel _ _ _ _ _ _)
          (Eventually.of_forall cubicQueueLyapunov_nonneg),
        ← ENNReal.ofReal_add hnn_f (integral_nonneg cubicQueueLyapunov_nonneg),
        ← ENNReal.ofReal_add (cubicQueueLyapunov_nonneg q) hK_nn]
      exact ENNReal.ofReal_le_ofReal (hreal_drift q)
  have hfin_c : (∫⁻ q, ENNReal.ofReal (c₀ * quadraticQueueLyapunov μ₁ q) ∂π) < ∞ :=
    lt_of_le_of_lt hfoster (by
      rw [MeasureTheory.lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top π Set.univ))
  have hfin_V : (∫⁻ q, ENNReal.ofReal (quadraticQueueLyapunov μ₁ q) ∂π) < ∞ := by
    have hmul : (∫⁻ q, ENNReal.ofReal (c₀ * quadraticQueueLyapunov μ₁ q) ∂π) =
        ENNReal.ofReal c₀ * ∫⁻ q, ENNReal.ofReal (quadraticQueueLyapunov μ₁ q) ∂π := by
      simp_rw [ENNReal.ofReal_mul hc₀_pos.le]; exact lintegral_const_mul _ Measurable.of_discrete
    rw [hmul] at hfin_c
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₀_pos).ne'] at hfin_c
    exact lt_irrefl ∞ hfin_c
  have hint_V : Integrable (quadraticQueueLyapunov μ₁) π :=
    ⟨Measurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall (quadraticQueueLyapunov_nonneg fun _ ↦ zero_le_one))).mpr hfin_V⟩
  exact ⟨hint_V, integrable_avgQueueCost_of_quadratic (fun _ ↦ zero_lt_one) hint_V,
    integrable_policyResponseCost_of_quadratic (fun _ ↦ zero_lt_one) hρ hint_V⟩

/-! ### 5. Stationary distribution, GTE equivalence, `M/M/1` benchmark, and GTE positivity -/

/-- Canonical stationary distribution of the unit-rate `N`-server supermarket Markov chain when
`0 < N`, `0 < λ < 1`, `ρ` is strictly positive, and first-moment dominance holds (falling back to
`Measure.dirac 0` outside the positive-recurrent regime). -/
def stationarySupermarketDist (N : ℕ) (lam : ℝ) (ρ : (Fin N → ℕ) → Fin N → ℝ) :
    Measure (Fin N → ℕ) := by
  classical
  exact if h : 0 < N ∧ 0 < lam ∧ lam < 1 ∧ IsRoutingPolicy ρ ∧ (∀ q i, 0 < ρ q i) ∧
      (∀ q, (∑ i : Fin N, ρ q i * (q i : ℝ)) ≤ avgQueueCost q) then
    Classical.choose
      (existsUnique_stationary_supermarketKernel h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2)
  else Measure.dirac 0

/-- `stationarySupermarketDist N lam ρ` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureStationarySupermarketDist (N : ℕ) (lam : ℝ)
    (ρ : (Fin N → ℕ) → Fin N → ℝ) :
    IsProbabilityMeasure (stationarySupermarketDist N lam ρ) := by
  classical
  dsimp only [stationarySupermarketDist]; split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_stationary_supermarketKernel h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2)).1.1
  · infer_instance

/-- Invariance of `stationarySupermarketDist` under `supermarketKernel N lam (fun _ ↦ 1) ρ`. -/
theorem stationarySupermarketDist_spec {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ)
    (hρ_pos : ∀ q i, 0 < ρ q i)
    (hdom : ∀ q, (∑ i : Fin N, ρ q i * (q i : ℝ)) ≤ avgQueueCost q) :
    (supermarketKernel N lam (fun _ ↦ 1) ρ).Invariant (stationarySupermarketDist N lam ρ) := by
  classical
  dsimp only [stationarySupermarketDist]; split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_stationary_supermarketKernel h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2)).1.2
  · exact False.elim (h ⟨hN, hlam0, hlam1, hρ, hρ_pos, hdom⟩)

/-- Uniqueness of `stationarySupermarketDist` among invariant probability measures. -/
theorem stationarySupermarketDist_unique {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ)
    (hρ_pos : ∀ q i, 0 < ρ q i)
    (hdom : ∀ q, (∑ i : Fin N, ρ q i * (q i : ℝ)) ≤ avgQueueCost q)
    {π : Measure (Fin N → ℕ)} [hprob : IsProbabilityMeasure π]
    (hinv : (supermarketKernel N lam (fun _ ↦ 1) ρ).Invariant π) :
    π = stationarySupermarketDist N lam ρ := by
  classical
  dsimp only [stationarySupermarketDist]; split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_stationary_supermarketKernel h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2)).2 π ⟨hprob, hinv⟩
  · exact False.elim (h ⟨hN, hlam0, hlam1, hρ, hρ_pos, hdom⟩)

/-- Stationary expected response-time cost `𝔼_{q ∼ π}[policyResponseCost 1 ρ q]` under unit
homogeneous service rates. -/
def stationaryResponseCost (N : ℕ) (lam : ℝ) (ρ : (Fin N → ℕ) → Fin N → ℝ) : ℝ :=
  ∫ q, policyResponseCost (fun _ ↦ 1) ρ q ∂stationarySupermarketDist N lam ρ
/-- Unapplied equation for `stationaryResponseCost`. -/
theorem stationaryResponseCost_def : stationaryResponseCost =
    fun N lam ρ ↦ ∫ q, policyResponseCost (fun _ ↦ 1) ρ q ∂stationarySupermarketDist N lam ρ := by
  rfl
/-- Evaluation formula for `stationaryResponseCost`. -/
@[grind =] theorem stationaryResponseCost_apply (N : ℕ) (lam : ℝ)
    (ρ : (Fin N → ℕ) → Fin N → ℝ) :
    stationaryResponseCost N lam ρ =
      ∫ q, policyResponseCost (fun _ ↦ 1) ρ q ∂stationarySupermarketDist N lam ρ := by rfl

/-- Stationary expected per-server queue-length cost `𝔼_{q ∼ π}[avgQueueCost q]` under unit
homogeneous service rates. -/
def stationaryQueueCost (N : ℕ) (lam : ℝ) (ρ : (Fin N → ℕ) → Fin N → ℝ) : ℝ :=
  ∫ q, avgQueueCost q ∂stationarySupermarketDist N lam ρ
/-- Unapplied equation for `stationaryQueueCost`. -/
theorem stationaryQueueCost_def : stationaryQueueCost =
    fun N lam ρ ↦ ∫ q, avgQueueCost q ∂stationarySupermarketDist N lam ρ := by rfl
/-- Evaluation formula for `stationaryQueueCost`. -/
@[grind =] theorem stationaryQueueCost_apply (N : ℕ) (lam : ℝ)
    (ρ : (Fin N → ℕ) → Fin N → ℝ) :
    stationaryQueueCost N lam ρ =
      ∫ q, avgQueueCost q ∂stationarySupermarketDist N lam ρ := by rfl

/-- Unconditional stationary Little's Law `C_q(λ) = λ * C_w(λ)` for any positive-recurrent
unit-rate policy satisfying first- and second-moment order-statistic dominance. -/
theorem stationaryQueueCost_eq_mul_stationaryResponseCost_unit {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {ρ : (Fin N → ℕ) → Fin N → ℝ} (hρ : IsRoutingPolicy ρ)
    (hρ_pos : ∀ q i, 0 < ρ q i)
    (hdom : ∀ q, (∑ i : Fin N, ρ q i * (q i : ℝ)) ≤ avgQueueCost q)
    (hsq : ∀ q,
      (∑ i : Fin N, ρ q i * (q i : ℝ) ^ 2) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (q i : ℝ) ^ 2) :
    stationaryQueueCost N lam ρ = lam * stationaryResponseCost N lam ρ := by
  have hinv := stationarySupermarketDist_spec hN hlam0 hlam1 hρ hρ_pos hdom
  have hint := (integrable_quadraticQueueLyapunov_of_stationary hN hlam0.le hlam1 hρ hsq hinv).1
  rw [stationaryQueueCost_apply, stationaryResponseCost_apply]
  exact stationaryQueueCost_eq_mul_stationaryResponseCost hN hlam0.le (fun _ ↦ zero_lt_one)
    hρ hinv hint

/-- Unconditional stationary Little's Law `C_q(λ) = λ * C_w(λ)` for `powerOfDRouting N d` across
the entire stability interval `0 < λ < 1`. -/
theorem stationaryQueueCost_powerOfD_eq {N d : ℕ} [NeZero d] (hN : 0 < N) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    stationaryQueueCost N lam (powerOfDRouting N d) =
      lam * stationaryResponseCost N lam (powerOfDRouting N d) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  exact stationaryQueueCost_eq_mul_stationaryResponseCost_unit hN hlam0 hlam1
    (isRoutingPolicy_powerOfDRouting N d) (powerOfDRouting_pos N d)
    sum_powerOfDRouting_mul_queue_le sum_powerOfDRouting_mul_queue_sq_le

/-- Equivalence of stationary response-time GTE and arrival-rate-rescaled stationary queue-length
GTE between any two positive-recurrent unit-rate scheduling policies satisfying first- and
second-moment dominance. -/
theorem gteResponse_stationary_eq_gteQueue {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {ρ₀ ρ₁ : (Fin N → ℕ) → Fin N → ℝ}
    (hρ₀ : IsRoutingPolicy ρ₀) (hρ₀_pos : ∀ q i, 0 < ρ₀ q i)
    (hdom₀ : ∀ q, (∑ i : Fin N, ρ₀ q i * (q i : ℝ)) ≤ avgQueueCost q)
    (hsq₀ : ∀ q,
      (∑ i : Fin N, ρ₀ q i * (q i : ℝ) ^ 2) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (q i : ℝ) ^ 2)
    (hρ₁ : IsRoutingPolicy ρ₁) (hρ₁_pos : ∀ q i, 0 < ρ₁ q i)
    (hdom₁ : ∀ q, (∑ i : Fin N, ρ₁ q i * (q i : ℝ)) ≤ avgQueueCost q)
    (hsq₁ : ∀ q,
      (∑ i : Fin N, ρ₁ q i * (q i : ℝ) ^ 2) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (q i : ℝ) ^ 2) :
    gteResponse (stationaryResponseCost N lam ρ₀) (stationaryResponseCost N lam ρ₁) =
      gteQueue lam (stationaryQueueCost N lam ρ₀) (stationaryQueueCost N lam ρ₁) :=
  gteResponse_eq_gteQueue_of_littlesLaw hlam0.ne'
    (stationaryQueueCost_eq_mul_stationaryResponseCost_unit hN hlam0 hlam1 hρ₀ hρ₀_pos hdom₀ hsq₀)
    (stationaryQueueCost_eq_mul_stationaryResponseCost_unit hN hlam0 hlam1 hρ₁ hρ₁_pos hdom₁ hsq₁)

/-- Equivalence of the stationary response-time global treatment effect and the stationary
queue-length global treatment effect between `powerOfDRouting N d₁` and `powerOfDRouting N d₂`
for `0 < N` and `0 < λ < 1`. -/
theorem gteResponse_powerOfD_eq_gteQueue {N d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (hN : 0 < N)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    gteResponse (stationaryResponseCost N lam (powerOfDRouting N d₁))
        (stationaryResponseCost N lam (powerOfDRouting N d₂)) =
      gteQueue lam (stationaryQueueCost N lam (powerOfDRouting N d₁))
        (stationaryQueueCost N lam (powerOfDRouting N d₂)) :=
  gteResponse_eq_gteQueue_of_littlesLaw hlam0.ne'
    (stationaryQueueCost_powerOfD_eq hN hlam0 hlam1)
    (stationaryQueueCost_powerOfD_eq hN hlam0 hlam1)

/-- Under uniform random routing (`d = 1`) and unit service rates on `N > 0` servers,
`policyResponseCost 1 (powerOfDRouting N 1) q = avgQueueCost q + 1`. -/
theorem policyResponseCost_powerOfD_one {N : ℕ} (hN : 0 < N) (q : Fin N → ℕ) :
    policyResponseCost (fun _ ↦ 1) (powerOfDRouting N 1) q = avgQueueCost q + 1 := by
  let _ : NeZero N := ⟨hN.ne'⟩
  rw [policyResponseCost_unit_eq_sum_add_one (isRoutingPolicy_powerOfDRouting N 1) q]
  simp_rw [powerOfDRouting_one N q, ← Finset.mul_sum, ← avgQueueCost_apply]

/-- Exact `M/M/1` stationary response-time cost `1 / (1 - λ)` under uniform random routing
(`powerOfDRouting N 1`) for `0 < N` and `0 < λ < 1`. -/
theorem stationaryResponseCost_powerOfD_one {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    stationaryResponseCost N lam (powerOfDRouting N 1) = 1 / (1 - lam) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have hinv := stationarySupermarketDist_spec hN hlam0 hlam1
    (isRoutingPolicy_powerOfDRouting N 1) (powerOfDRouting_pos N 1)
    sum_powerOfDRouting_mul_queue_le
  have hint := integrable_quadraticQueueLyapunov_of_stationary hN hlam0.le hlam1
    (isRoutingPolicy_powerOfDRouting N 1) sum_powerOfDRouting_mul_queue_sq_le hinv
  have hrel : stationaryResponseCost N lam (powerOfDRouting N 1) =
      stationaryQueueCost N lam (powerOfDRouting N 1) + 1 := by
    rw [stationaryResponseCost_apply, stationaryQueueCost_apply]
    simp_rw [policyResponseCost_powerOfD_one hN]
    rw [integral_add hint.2.1 (integrable_const 1), integral_const, probReal_univ, one_smul]
  have hll := stationaryQueueCost_powerOfD_eq (d := 1) hN hlam0 hlam1
  exact eq_div_of_mul_eq (by linarith : 1 - lam ≠ 0) (by linarith)

/-- Exact `M/M/1` stationary per-server queue-length cost `λ / (1 - λ)` under uniform random
routing (`powerOfDRouting N 1`) for `0 < N` and `0 < λ < 1`. -/
theorem stationaryQueueCost_powerOfD_one {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    stationaryQueueCost N lam (powerOfDRouting N 1) = lam / (1 - lam) := by
  rw [stationaryQueueCost_powerOfD_eq hN hlam0 hlam1,
    stationaryResponseCost_powerOfD_one hN hlam0 hlam1, mul_one_div]

/-- For `2 ≤ N`, `2 ≤ d`, and `0 < λ < 1`, the stationary response-time cost under
`powerOfDRouting N d` is strictly less than the random-routing benchmark `1 / (1 - λ)`. -/
theorem stationaryResponseCost_powerOfD_lt_one_div {N d : ℕ} [NeZero d] (hN : 2 ≤ N)
    (hd : 2 ≤ d) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    stationaryResponseCost N lam (powerOfDRouting N d) < 1 / (1 - lam) := by
  have hN0 : 0 < N := by omega
  let _ : NeZero N := ⟨hN0.ne'⟩
  set ρ := powerOfDRouting N d
  set π := stationarySupermarketDist N lam ρ
  have hpol := isRoutingPolicy_powerOfDRouting N d
  have hirr : (supermarketKernel N lam (fun _ ↦ 1) ρ).IsIrreducible Measure.count :=
    isIrreducible_supermarketKernel hN0 hlam0 (fun _ ↦ zero_lt_one) hpol (powerOfDRouting_pos N d)
  have hinv := stationarySupermarketDist_spec hN0 hlam0 hlam1 hpol
    (powerOfDRouting_pos N d) sum_powerOfDRouting_mul_queue_le
  have hint := integrable_quadraticQueueLyapunov_of_stationary hN0 hlam0.le hlam1 hpol
    sum_powerOfDRouting_mul_queue_sq_le hinv
  let Δ : (Fin N → ℕ) → ℝ := fun q ↦ (avgQueueCost q + 1) - policyResponseCost (fun _ ↦ 1) ρ q
  have hΔ_nn : ∀ q, 0 ≤ Δ q := fun q ↦ by
    dsimp only [Δ]; rw [policyResponseCost_unit_eq_sum_add_one hpol q]
    linarith [sum_powerOfDRouting_mul_queue_le (N := N) (d := d) q]
  have hint_Δ : Integrable Δ π := (hint.2.1.add (integrable_const 1)).sub hint.2.2
  let q₀ : Fin N → ℕ := Pi.single ⟨0, hN0⟩ 1
  have hΔ_pos : 0 < Δ q₀ := by
    dsimp only [Δ, q₀]; rw [policyResponseCost_unit_eq_sum_add_one hpol]
    linarith [sum_powerOfDRouting_mul_single_one_lt_avgQueueCost hN hd ⟨0, hN0⟩]
  have hπ_pos : 0 < π.real {q₀} :=
    ENNReal.toReal_pos (hinv.apply_singleton_pos_of_isIrreducible q₀).ne' (measure_ne_top π {q₀})
  have hint_pos : 0 < ∫ q, Δ q ∂π := by
    have hcongr : EqOn Δ (fun _ ↦ Δ q₀) ({q₀} : Set (Fin N → ℕ)) :=
      fun x hx ↦ congrArg Δ (Set.mem_singleton_iff.mp hx)
    have hset : ∫ q in ({q₀} : Set (Fin N → ℕ)), Δ q ∂π = π.real {q₀} * Δ q₀ := by
      rw [setIntegral_congr_fun (measurableSet_singleton q₀) hcongr, setIntegral_const, smul_eq_mul]
    exact lt_of_lt_of_le (by positivity)
      (hset ▸ setIntegral_le_integral hint_Δ (Eventually.of_forall hΔ_nn))
  have hint_eval : ∫ q, Δ q ∂π =
      (stationaryQueueCost N lam ρ + 1) - stationaryResponseCost N lam ρ := by
    have hint_add : Integrable (fun q ↦ avgQueueCost q + 1) π := hint.2.1.add (integrable_const 1)
    dsimp only [Δ, π, ρ] at hint_add ⊢
    rw [integral_sub hint_add hint.2.2, integral_add hint.2.1 (integrable_const 1),
      integral_const, probReal_univ, one_smul, ← stationaryQueueCost_apply,
      ← stationaryResponseCost_apply]
  have hll := stationaryQueueCost_powerOfD_eq (N := N) (d := d) hN0 hlam0 hlam1
  exact (lt_div_iff₀ (by linarith : 0 < 1 - lam)).mpr (by linarith)

/-- Strict positivity of the response-time global treatment effect when comparing a multi-choice
control policy (`2 ≤ d₁`) against random assignment (`d₂ = 1`) on `2 ≤ N` servers (`0 < λ < 1`). -/
theorem gteResponse_powerOfD_one_pos {N d₁ : ℕ} [NeZero d₁] (hN : 2 ≤ N) (hd₁ : 2 ≤ d₁)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    0 < gteResponse (stationaryResponseCost N lam (powerOfDRouting N d₁))
      (stationaryResponseCost N lam (powerOfDRouting N 1)) := by
  rw [gteResponse_apply, stationaryResponseCost_powerOfD_one (by omega) hlam0 hlam1, sub_pos]
  exact stationaryResponseCost_powerOfD_lt_one_div hN hd₁ hlam0 hlam1

/-- Strict positivity of the queue-length global treatment effect when comparing `powerOfDRouting`
with `2 ≤ d₁` against `d₂ = 1` on `2 ≤ N` servers (`0 < λ < 1`). -/
theorem gteQueue_powerOfD_one_pos {N d₁ : ℕ} [NeZero d₁] (hN : 2 ≤ N) (hd₁ : 2 ≤ d₁)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    0 < gteQueue lam (stationaryQueueCost N lam (powerOfDRouting N d₁))
      (stationaryQueueCost N lam (powerOfDRouting N 1)) := by
  rw [← gteResponse_powerOfD_eq_gteQueue (by omega) hlam0 hlam1]
  exact gteResponse_powerOfD_one_pos hN hd₁ hlam0 hlam1

/-! ### 6. Continuous-time finite-horizon and PASTA sample-path Little's Law -/

/-- Finite-horizon empty-boundary Little's Law normalized per server across `N` parallel servers:
`(1 / N) * timeAvgQueueLength s t d T = (empiricalArrivalRate s T / N) * meanResponseTime s t d`. -/
theorem perServer_timeAvgQueueLength_eq {ι : Type*} (N : ℕ) (s : Finset ι) (t d : ι → ℝ)
    {T : ℝ} (hT : 0 < T) (hs : s.Nonempty)
    (hmem : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ d i ∧ d i ≤ T) :
    (1 / (N : ℝ)) * timeAvgQueueLength s t d T =
      (empiricalArrivalRate s T / (N : ℝ)) * meanResponseTime s t d := by
  rw [timeAvgQueueLength_eq_empiricalArrivalRate_mul_meanResponseTime s t d hT hs hmem]; ring

/-- Continuous-horizon arrival-rate-normalized cumulative sample-path performance functional
`(1 / (T * N * λ)) * ∑_{j < arrivalCount t T} f_j`. -/
def arrivalRateNormalizedSum (t : ℕ → ℝ) (N : ℕ) (lam : ℝ) (f : ℕ → ℝ) (T : ℝ) : ℝ :=
  (1 / (T * (N : ℝ) * lam)) * ∑ j ∈ Finset.range (arrivalCount t T), f j
/-- Unapplied equation for `arrivalRateNormalizedSum`. -/
theorem arrivalRateNormalizedSum_def : arrivalRateNormalizedSum = fun t (N : ℕ) lam f T ↦
    (1 / (T * (N : ℝ) * lam)) * ∑ j ∈ Finset.range (arrivalCount t T), f j := by rfl
/-- Evaluation formula for `arrivalRateNormalizedSum`. -/
@[grind =] theorem arrivalRateNormalizedSum_apply (t : ℕ → ℝ) (N : ℕ) (lam : ℝ) (f : ℕ → ℝ)
    (T : ℝ) :
    arrivalRateNormalizedSum t N lam f T =
      (1 / (T * (N : ℝ) * lam)) * ∑ j ∈ Finset.range (arrivalCount t T), f j := by rfl

/-- Asymptotic sample-path convergence of arrival-rate-normalized response-time and per-server
queue-length sums under arrival rate `N * λ` and PASTA arrival-versus-time queue-average
equivalence, establishing `C_q = λ * C_w` along the sample path. -/
theorem tendsto_arrivalRateNormalizedSum_response_and_queue {ι₀ : Type*} {N : ℕ} (hN : 0 < N)
    {lam : ℝ} (hlam : 0 < lam) (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ) (t d : ℕ → ℝ)
    (htd₀ : ∀ j ∈ s₀, t₀ j ≤ d₀ j) (ht_strict : StrictMono t)
    (ht_nonneg : ∀ n, 0 ≤ t n) (ht_top : Tendsto t atTop atTop) (htd : ∀ n, t n ≤ d n)
    {Cw : ℝ} (hΛ : Tendsto (fun T ↦ (arrivalCount t T : ℝ) / T) atTop (nhds ((N : ℝ) * lam)))
    (hW : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (d k - t k))
      atTop (nhds Cw))
    (hpasta : Tendsto (fun T ↦
      arrivalAvgQueueLength s₀ t₀ d₀ t d (arrivalCount t T) -
        timeAvgPathQueueLength s₀ t₀ d₀ t d T) atTop (nhds 0)) :
    Tendsto (arrivalRateNormalizedSum t N lam (fun j ↦ d j - t j)) atTop (nhds Cw) ∧
      Tendsto (arrivalRateNormalizedSum t N lam
        (fun j ↦ (1 / (N : ℝ)) * pathQueueLength s₀ t₀ d₀ t d (t j)))
        atTop (nhds (lam * Cw)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNlam0 : (N : ℝ) * lam ≠ 0 := mul_ne_zero hN0 hlam.ne'
  have hcount : Tendsto (arrivalCount t) atTop atTop :=
    tendsto_arrivalCount_atTop ht_strict.monotone ht_top
  have hratio : Tendsto (fun T ↦ ((arrivalCount t T : ℝ) / T) / ((N : ℝ) * lam))
      atTop (nhds 1) := by simpa [div_self hNlam0] using hΛ.div_const ((N : ℝ) * lam)
  have hresp : Tendsto (arrivalRateNormalizedSum t N lam (fun j ↦ d j - t j))
      atTop (nhds Cw) := by
    have hprod : Tendsto (fun T ↦ (((arrivalCount t T : ℝ) / T) / ((N : ℝ) * lam)) *
        ((1 / (arrivalCount t T : ℝ)) * ∑ j ∈ Finset.range (arrivalCount t T), (d j - t j)))
        atTop (nhds (1 * Cw)) := hratio.mul (hW.comp hcount)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hcount.eventually_ge_atTop 1] with T hT hNT
    have hNT0 : (arrivalCount t T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [arrivalRateNormalizedSum_apply]; field_simp [hT.ne', hN0, hlam.ne', hNT0]
  have harr_q := tendsto_arrivalAvg_eq_mul_of_pasta_atTop s₀ t₀ d₀ t d htd₀ ht_strict
    ht_nonneg ht_top htd hΛ hW hpasta
  have hqueue : Tendsto (arrivalRateNormalizedSum t N lam
      (fun j ↦ (1 / (N : ℝ)) * pathQueueLength s₀ t₀ d₀ t d (t j)))
      atTop (nhds (lam * Cw)) := by
    have hprod : Tendsto (fun T ↦ (((arrivalCount t T : ℝ) / T) / ((N : ℝ) * lam)) *
        ((1 / (N : ℝ)) * arrivalAvgQueueLength s₀ t₀ d₀ t d (arrivalCount t T)))
        atTop (nhds (1 * ((1 / (N : ℝ)) * (((N : ℝ) * lam) * Cw)))) :=
      hratio.mul ((harr_q.comp hcount).const_mul (1 / (N : ℝ)))
    have hlim_eq : 1 * ((1 / (N : ℝ)) * (((N : ℝ) * lam) * Cw)) = lam * Cw := by field_simp [hN0]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hcount.eventually_ge_atTop 1] with T hT hNT
    have hNT0 : (arrivalCount t T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [arrivalRateNormalizedSum_apply, arrivalAvgQueueLength_def, ← Finset.mul_sum]
    field_simp [hT.ne', hN0, hlam.ne', hNT0]
  exact ⟨hresp, hqueue⟩

/-- Two-regime sample-path GTE equivalence: when control (`false`) and treatment (`true`) queueing
trajectories on `N > 0` servers satisfy Poisson arrival rate `N * λ` (`0 < λ`), mean response-time
convergence to `Cw a`, and PASTA queue-average agreement, their arrival-rate-normalized response
sums converge to `Cw a`, any limits `Cq a` of their per-server queue sums satisfy
`Cq a = λ * Cw a`, and `gteResponse (Cw false) (Cw true) = gteQueue lam (Cq false) (Cq true)`. -/
theorem tendsto_samplePath_gteResponse_eq_gteQueue {ι₀ : Type*} {N : ℕ} (hN : 0 < N)
    {lam : ℝ} (hlam : 0 < lam) (s₀ : Bool → Finset ι₀) (t₀ d₀ : Bool → ι₀ → ℝ)
    (t d : Bool → ℕ → ℝ) {Cw Cq : Bool → ℝ}
    (htd₀ : ∀ a, ∀ j ∈ s₀ a, t₀ a j ≤ d₀ a j) (ht_strict : ∀ a, StrictMono (t a))
    (ht_nonneg : ∀ a n, 0 ≤ t a n) (ht_top : ∀ a, Tendsto (t a) atTop atTop)
    (htd : ∀ a n, t a n ≤ d a n)
    (hΛ : ∀ a, Tendsto (fun T ↦ (arrivalCount (t a) T : ℝ) / T) atTop (nhds ((N : ℝ) * lam)))
    (hW : ∀ a, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (d a k - t a k))
      atTop (nhds (Cw a)))
    (hpasta : ∀ a, Tendsto (fun T ↦
      arrivalAvgQueueLength (s₀ a) (t₀ a) (d₀ a) (t a) (d a) (arrivalCount (t a) T) -
        timeAvgPathQueueLength (s₀ a) (t₀ a) (d₀ a) (t a) (d a) T) atTop (nhds 0))
    (hCq : ∀ a, Tendsto (arrivalRateNormalizedSum (t a) N lam
      (fun j ↦ (1 / (N : ℝ)) * pathQueueLength (s₀ a) (t₀ a) (d₀ a) (t a) (d a) (t a j)))
      atTop (nhds (Cq a))) :
    (∀ a, Tendsto (arrivalRateNormalizedSum (t a) N lam (fun j ↦ d a j - t a j))
      atTop (nhds (Cw a))) ∧
      (∀ a, Cq a = lam * Cw a) ∧
      gteResponse (Cw false) (Cw true) = gteQueue lam (Cq false) (Cq true) := by
  have hboth (a : Bool) := tendsto_arrivalRateNormalizedSum_response_and_queue hN hlam (s₀ a)
    (t₀ a) (d₀ a) (t a) (d a) (htd₀ a) (ht_strict a) (ht_nonneg a) (ht_top a) (htd a)
    (hΛ a) (hW a) (hpasta a)
  have hll (a : Bool) : Cq a = lam * Cw a := tendsto_nhds_unique (hCq a) (hboth a).2
  exact ⟨fun a ↦ (hboth a).1, hll,
    gteResponse_eq_gteQueue_of_littlesLaw hlam.ne' (hll false) (hll true)⟩

end Papers.arxiv_2605_29641
