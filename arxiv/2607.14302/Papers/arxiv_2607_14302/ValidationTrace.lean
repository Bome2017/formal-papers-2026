module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang, "Exact Online Rank Recycling
   in Floyd's Uniform Subset Sampler", arXiv:2607.14302, https://arxiv.org/abs/2607.14302.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang,
"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler",
arXiv:2607.14302 (v1), https://arxiv.org/abs/2607.14302.
Original paper copyright (c) 2026 Yingqi Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2607.14302/README.md.
-/

public import Papers.arxiv_2607_14302.EntropyAccounting

/-!
# Finite-State Validation, Section 7 Erratum Repair, and Large-Instance Entropy Trace

This module formalizes Section 7 (`\label{sec:evaluation}`, Table 2) and Appendix B
(`\label{app:numerics}`, Equations 24–26) of Yingqi Zhang, *"Exact Online Rank Recycling in Floyd's
Uniform Subset Sampler"* (`arXiv:2607.14302v1`), under standard Lean axioms:

1. **Exact finite-state validation ($M_0 = n!$, $0 \le m \le n$)**: divisibility
   $P(n, k) \mid n!$, residual modulus $m!(n - m)!$, full product bijection
   `factorialValidationEquiv`, and the three validation properties for all $n \le 8, m \le n$.
2. **Section 7 ($n = 6, m = 3$) residual-modulus counterexample and sharp repairs**: disproof of the
   parenthetical $n = 6, m = 3$ residual-modulus claim under $M_0 = 6! = 720$ (where the residual
   space is $[36]$, not $[6]$), together with sharp repairs for both $M_0 = 720$ and
   $M_0 = P(6, 3) = 120$.
3. **Appendix B and Table 2 — No-rejection byte-refill trace and entropy balance**: general
   per-round and telescoping accepted-branch entropy balance identities, the executable byte-refill
   trace recurrence `noRejectionByteTrace`, unconditional kernel verification of the 10,000-round
   motivating trace ($M_{\mathrm{final}} = 1{,}963{,}181{,}278{,}250{,}000$, $3{,}449$ bytes), and
   Table 2 output-only and output-plus-pool efficiency metrics.

## Main declarations

* Validation (`M₀ = n!`): `descFactorial_dvd_factorial`, `descFactorial_min_dvd_factorial`,
  `residualModulus_factorial_eq`, `factorialValidationEquiv`,
  `card_divisibleFloydSample_eq_factorial_mul`, `divisibleFloydSample_pair_injective`,
  `divisibleFloydSample_modulus_eq`, `finiteStateValidation_le_eight`.
* Section 7 erratum & repairs (`n = 6, m = 3`): `erratum_six_three_factorial_residual_ne_six`,
  `divisibleFloydSample_six_three_multiplicity`, `existsUnique_divisibleFloydSample_six_three_720`,
  `card_divisibleFloydSample_six_three_120`, `existsUnique_divisibleFloydSample_six_three_120`.
* Appendix B & Table 2 trace balance and efficiency: `accBranchLoss_round_eq`,
  `sum_accBranchLoss_eq_trace_balance`, `logb_two_256`,
  `sum_neg_logb_one_sub_rejRate_eq_byte_trace_balance`, `bytesNeeded`, `noRejectionByteTrace`,
  `noRejectionByteTrace_balance`, `largeTrace_recurrence_eval`, `largeTrace_accBranchLoss_balance`,
  `outputOnlyEfficiency`, `outputPlusPoolEfficiency`, `outputPlusPoolEfficiency_eq_one_sub_loss`,
  `largeTrace_outputPlusPoolEfficiency`.

## Source correspondence

* Section 7 (`\label{sec:evaluation}`), Items 1–3 and Table 2 (`\label{tab:large}`).
* Appendix B (`\label{app:numerics}`), Equations (24)–(26).

## Formalization notes

* `main.tex:603-604` states for $n = 6, m = 3$ under $M_0 = n! = 720$ that each of the 20 subsets
  is paired once with every residual value in $[6]$; the actual residual modulus under $M_0 = 6!$
  is $3! \cdot 3! = 36 \ne 6$, while $[6]$ corresponds to $M_0 = P(6, 3) = 120$.
-/

public section

namespace Papers.arxiv_2607_14302

/-! ### 1. Exact finite-state validation ($M_0 = n!$, $0 \le m \le n$) -/

/-- For $k \le n$, the falling factorial $P(n, k)$ divides $n!$, with cofactor $(n - k)!$. -/
theorem descFactorial_dvd_factorial {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k ∣ n.factorial := by
  refine ⟨(n - k).factorial, ?_⟩
  rw [descFactorial_eq_choose_mul_factorial, Nat.choose_mul_factorial_mul_factorial hk]

/-- For $m \le n$ and $k = \min(m, n - m)$, the falling factorial $P(n, k)$ divides $n!$. -/
theorem descFactorial_min_dvd_factorial {n m : ℕ} (hm : m ≤ n) :
    n.descFactorial (min m (n - m)) ∣ n.factorial :=
  descFactorial_dvd_factorial ((Nat.min_le_left m (n - m)).trans hm)

/-- Under initial modulus $M_0 = n!$ with $m \le n$, the final residual modulus
$\min(m, n - m)! \, n! / P(n, \min(m, n - m))$ simplifies to $m!(n - m)!$. -/
theorem residualModulus_factorial_eq {n m : ℕ} (hm : m ≤ n) :
    (min m (n - m)).factorial * n.factorial / n.descFactorial (min m (n - m)) =
      m.factorial * (n - m).factorial := by
  set k := min m (n - m)
  have hk : k ≤ n := (Nat.min_le_left m (n - m)).trans hm
  have hfact : n.factorial = n.descFactorial k * (n - k).factorial := by
    rw [descFactorial_eq_choose_mul_factorial, Nat.choose_mul_factorial_mul_factorial hk]
  have hdiv : k.factorial * n.factorial / n.descFactorial k = k.factorial * (n - k).factorial := by
    rw [hfact]
    have hmul : k.factorial * (n.descFactorial k * (n - k).factorial) =
        (k.factorial * (n - k).factorial) * n.descFactorial k := by ring
    rw [hmul, Nat.mul_div_cancel _ (Nat.descFactorial_pos.mpr hk)]
  rw [hdiv]
  rcases min_cases m (n - m) with ⟨h, _⟩ | ⟨h, _⟩
  · simp [k, h]
  · have hnk : n - k = m := by
      change n - min m (n - m) = m
      rw [h, Nat.sub_sub_self hm]
    have hk_eq : k = n - m := h
    rw [hnk, hk_eq, Nat.mul_comm]

/-- Exact finite-state validation bijection for $M_0 = n!$ ($m \le n$):
`divisibleFloydSample n m · n!` establishes a bijection between $[n!]$ and
$\binom{[n]}{m} \times [m!(n - m)!]$. -/
def factorialValidationEquiv (n m : ℕ) (hm : m ≤ n) :
    Fin n.factorial ≃ kSubsets n m × Fin (m.factorial * (n - m).factorial) :=
  (divisibleFloydSampleEquiv n m n.factorial hm (descFactorial_min_dvd_factorial hm)).trans
    (Equiv.prodCongr (Equiv.refl _) (finCongr (residualModulus_factorial_eq hm)))

/-- First component of `factorialValidationEquiv`: the output $m$-subset on $z_0 \in [n!]$ is
`(divisibleFloydSample n m z₀.val n!).1`. -/
@[simp, grind =]
theorem factorialValidationEquiv_apply_fst (n m : ℕ) (hm : m ≤ n) (z₀ : Fin n.factorial) :
    ((factorialValidationEquiv n m hm z₀).1 : Finset ℕ) =
      (divisibleFloydSample n m z₀.val n.factorial).1 := by
  simp [factorialValidationEquiv]

/-- Second component of `factorialValidationEquiv`: the final residual value on $z_0 \in [n!]$ is
`(divisibleFloydSample n m z₀.val n!).2.1`. -/
@[simp, grind =]
theorem factorialValidationEquiv_apply_snd (n m : ℕ) (hm : m ≤ n) (z₀ : Fin n.factorial) :
    ((factorialValidationEquiv n m hm z₀).2 : ℕ) =
      (divisibleFloydSample n m z₀.val n.factorial).2.1 := by
  simp [factorialValidationEquiv]

/-- Combined evaluation of `factorialValidationEquiv` giving both output subset and residual
state value. -/
theorem factorialValidationEquiv_apply (n m : ℕ) (hm : m ≤ n) (z₀ : Fin n.factorial) :
    ((factorialValidationEquiv n m hm z₀).1 : Finset ℕ) =
        (divisibleFloydSample n m z₀.val n.factorial).1 ∧
      ((factorialValidationEquiv n m hm z₀).2 : ℕ) =
        (divisibleFloydSample n m z₀.val n.factorial).2.1 :=
  ⟨factorialValidationEquiv_apply_fst n m hm z₀, factorialValidationEquiv_apply_snd n m hm z₀⟩

/-- Validation Property 1: under $M_0 = n!$, every $m$-subset $S \in \binom{[n]}{m}$ occurs
exactly $m!(n - m)!$ times across $z \in [n!]$. -/
theorem card_divisibleFloydSample_eq_factorial_mul {n m : ℕ} (hm : m ≤ n)
    {S : Finset ℕ} (hS : S ∈ kSubsets n m) :
    ((Finset.range n.factorial).filter
      (fun z ↦ (divisibleFloydSample n m z n.factorial).1 = S)).card =
      m.factorial * (n - m).factorial := by
  rw [card_divisibleFloydSample_eq_of_dvd hm (descFactorial_min_dvd_factorial hm) hS,
    residualModulus_factorial_eq hm]

/-- Validation Property 2: under $M_0 = n!$, every output--residual-value pair across $z \in [n!]$
is unique. -/
theorem divisibleFloydSample_pair_injective {n m : ℕ} (hm : m ≤ n) {z₁ z₂ : ℕ}
    (hz₁ : z₁ < n.factorial) (hz₂ : z₂ < n.factorial)
    (hS : (divisibleFloydSample n m z₁ n.factorial).1 =
      (divisibleFloydSample n m z₂ n.factorial).1)
    (hZ : (divisibleFloydSample n m z₁ n.factorial).2.1 =
      (divisibleFloydSample n m z₂ n.factorial).2.1) :
    z₁ = z₂ :=
  divisibleFloydSample_pair_injective_of_dvd hm (descFactorial_min_dvd_factorial hm) hz₁ hz₂ hS hZ

/-- Validation Property 3: under $M_0 = n!$, the final residual modulus equals $m!(n - m)!$. -/
theorem divisibleFloydSample_modulus_eq {n m : ℕ} (hm : m ≤ n) (z₀ : ℕ) :
    (divisibleFloydSample n m z₀ n.factorial).2.2 = m.factorial * (n - m).factorial := by
  rw [divisibleFloydSample_modulus_eq_of_dvd n m z₀ n.factorial hm
      (descFactorial_min_dvd_factorial hm),
    residualModulus_factorial_eq hm]

/-- Full Cartesian-product uniqueness and surjectivity for `divisibleFloydSample` under any
divisible initial modulus $M_0$: every pair $(S, w)$ with $S \in \binom{[n]}{m}$ and
$w < \min(m, n - m)! \, M_0 / P(n, \min(m, n - m))$ is attained by a unique initial state
$z < M_0$. -/
theorem existsUnique_divisibleFloydSample_of_dvd {n m M₀ : ℕ} (hm : m ≤ n)
    (hdvd : n.descFactorial (min m (n - m)) ∣ M₀) {S : Finset ℕ} (hS : S ∈ kSubsets n m)
    {w : ℕ} (hw : w < (min m (n - m)).factorial * M₀ / n.descFactorial (min m (n - m))) :
    ∃! z, z < M₀ ∧ (divisibleFloydSample n m z M₀).1 = S ∧
      (divisibleFloydSample n m z M₀).2.1 = w := by
  let e := divisibleFloydSampleEquiv n m M₀ hm hdvd
  let z₀ : Fin M₀ := e.symm (⟨S, hS⟩, ⟨w, hw⟩)
  have hfst : (divisibleFloydSample n m z₀.val M₀).1 = S := by
    have h1 : ((e z₀).1 : Finset ℕ) = S := by simp [z₀]
    rwa [divisibleFloydSampleEquiv_apply_fst] at h1
  have hsnd : (divisibleFloydSample n m z₀.val M₀).2.1 = w := by
    have h2 : ((e z₀).2 : ℕ) = w := by simp [z₀]
    rwa [divisibleFloydSampleEquiv_apply_snd] at h2
  refine ⟨z₀.val, ⟨z₀.isLt, hfst, hsnd⟩, ?_⟩
  rintro z ⟨hz, hS', hw'⟩
  exact divisibleFloydSample_pair_injective_of_dvd hm hdvd hz z₀.isLt
    (hS'.trans hfst.symm) (hw'.trans hsnd.symm)

/-- Finite-state validation over all $n \le 8$ and $0 \le m \le n$ with initial modulus
$M_0 = n!$: all three Cartesian-product properties hold simultaneously. -/
theorem finiteStateValidation_le_eight :
    ∀ n ≤ 8, ∀ m ≤ n,
      (∀ S ∈ kSubsets n m,
        ((Finset.range n.factorial).filter
          (fun z ↦ (divisibleFloydSample n m z n.factorial).1 = S)).card =
          m.factorial * (n - m).factorial) ∧
      (∀ z₁ < n.factorial, ∀ z₂ < n.factorial,
        (divisibleFloydSample n m z₁ n.factorial).1 =
          (divisibleFloydSample n m z₂ n.factorial).1 →
        (divisibleFloydSample n m z₁ n.factorial).2.1 =
          (divisibleFloydSample n m z₂ n.factorial).2.1 →
        z₁ = z₂) ∧
      (∀ z < n.factorial,
        (divisibleFloydSample n m z n.factorial).2.2 = m.factorial * (n - m).factorial) := by
  intro n _ m hm
  exact ⟨fun _ hS ↦ card_divisibleFloydSample_eq_factorial_mul hm hS,
    fun _ hz₁ _ hz₂ hS hZ ↦ divisibleFloydSample_pair_injective hm hz₁ hz₂ hS hZ,
    fun z _ ↦ divisibleFloydSample_modulus_eq hm z⟩

/-! ### 2. Section 7 ($n = 6, m = 3$) counterexample and sharp repairs -/

/-- Counterexample refuting the parenthetical statement for $n = 6, m = 3$ under $M_0 = 6! = 720$:
the final residual modulus is $3! \cdot 3! = 36 \ne 6$, an explicit initial state $z < 6!$ achieves
residual value $6 \not< 6$, and every $3$-subset of $[6]$ occurs $36 \ne 6$ times across
$z \in [6!]$. -/
theorem erratum_six_three_factorial_residual_ne_six :
    ((divisibleFloydSample 6 3 0 (6 : ℕ).factorial).2.2 = 36 ∧
      (divisibleFloydSample 6 3 0 (6 : ℕ).factorial).2.2 ≠ 6) ∧
    ¬ (∀ z < (6 : ℕ).factorial, (divisibleFloydSample 6 3 z (6 : ℕ).factorial).2.1 < 6) ∧
    (∀ S ∈ kSubsets 6 3,
      ((Finset.range (6 : ℕ).factorial).filter
        (fun z ↦ (divisibleFloydSample 6 3 z (6 : ℕ).factorial).1 = S)).card ≠ 6) := by
  have hmod : (divisibleFloydSample 6 3 0 (6 : ℕ).factorial).2.2 = 36 := by
    rw [divisibleFloydSample_modulus_eq (by omega : 3 ≤ 6) 0]
    decide
  refine ⟨⟨hmod, by omega⟩, ?_, ?_⟩
  · intro hall
    let e := factorialValidationEquiv 6 3 (by omega)
    let S₀ : kSubsets 6 3 :=
      ⟨Finset.range 3, mem_kSubsets.mpr ⟨Finset.range_mono (by omega), Finset.card_range 3⟩⟩
    let w₀ : Fin ((3 : ℕ).factorial * (6 - 3).factorial) := ⟨6, by decide⟩
    let z₀ : Fin (6 : ℕ).factorial := e.symm (S₀, w₀)
    have hlt := hall z₀.val z₀.isLt
    have heq : (divisibleFloydSample 6 3 z₀.val (6 : ℕ).factorial).2.1 = 6 := by
      have h1 := (factorialValidationEquiv_apply_snd 6 3 (by omega) z₀).symm
      simpa [e, z₀, w₀] using h1
    omega
  · intro S hS
    have hcard :
        ((Finset.range (6 : ℕ).factorial).filter
          (fun z ↦ (divisibleFloydSample 6 3 z (6 : ℕ).factorial).1 = S)).card = 36 := by
      rw [card_divisibleFloydSample_eq_factorial_mul (by omega : 3 ≤ 6) hS]; decide
    omega

/-- Sharp repair for $n = 6, m = 3, M_0 = 6! = 720$: every $3$-subset of $[6]$ occurs exactly
$3! \cdot 3! = 36$ times across $z \in [720]$. -/
theorem divisibleFloydSample_six_three_multiplicity {S : Finset ℕ} (hS : S ∈ kSubsets 6 3) :
    ((Finset.range 720).filter (fun z ↦ (divisibleFloydSample 6 3 z 720).1 = S)).card = 36 := by
  have h720 : (6 : ℕ).factorial = 720 := by decide
  rw [← h720, card_divisibleFloydSample_eq_factorial_mul (by omega : 3 ≤ 6) hS]; decide

/-- Sharp repair for $n = 6, m = 3, M_0 = 6! = 720$: every pair $(S, w)$ with
$S \in \binom{[6]}{3}$ and residual value $w \in [36]$ is attained by a unique $z \in [720]$. -/
theorem existsUnique_divisibleFloydSample_six_three_720 {S : Finset ℕ} (hS : S ∈ kSubsets 6 3)
    {w : ℕ} (hw : w < 36) :
    ∃! z, z < 720 ∧ (divisibleFloydSample 6 3 z 720).1 = S ∧
      (divisibleFloydSample 6 3 z 720).2.1 = w := by
  have hdvd : (6 : ℕ).descFactorial (min 3 (6 - 3)) ∣ 720 := ⟨6, by decide⟩
  have hres : (min 3 (6 - 3)).factorial * 720 / (6 : ℕ).descFactorial (min 3 (6 - 3)) = 36 := by
    decide
  exact existsUnique_divisibleFloydSample_of_dvd (by omega : 3 ≤ 6) hdvd hS (hres.symm ▸ hw)

/-- Sharp repair for $n = 6, m = 3, M_0 = P(6, 3) = 120$: every $3$-subset of $[6]$ occurs exactly
$3! = 6$ times across $z \in [120]$. -/
theorem card_divisibleFloydSample_six_three_120 {S : Finset ℕ} (hS : S ∈ kSubsets 6 3) :
    ((Finset.range 120).filter (fun z ↦ (divisibleFloydSample 6 3 z 120).1 = S)).card = 6 := by
  have hdvd : (6 : ℕ).descFactorial (min 3 (6 - 3)) ∣ 120 := ⟨1, by decide⟩
  rw [card_divisibleFloydSample_eq_of_dvd (by omega : 3 ≤ 6) hdvd hS]; decide

/-- Sharp repair for $n = 6, m = 3, M_0 = P(6, 3) = 120$: every pair $(S, w)$ with
$S \in \binom{[6]}{3}$ and residual value $w \in [6]$ is attained by a unique $z \in [120]$. -/
theorem existsUnique_divisibleFloydSample_six_three_120 {S : Finset ℕ} (hS : S ∈ kSubsets 6 3)
    {w : ℕ} (hw : w < 6) :
    ∃! z, z < 120 ∧ (divisibleFloydSample 6 3 z 120).1 = S ∧
      (divisibleFloydSample 6 3 z 120).2.1 = w := by
  have hdvd : (6 : ℕ).descFactorial (min 3 (6 - 3)) ∣ 120 := ⟨1, by decide⟩
  have hres : (min 3 (6 - 3)).factorial * 120 / (6 : ℕ).descFactorial (min 3 (6 - 3)) = 6 := by
    decide
  exact existsUnique_divisibleFloydSample_of_dvd (by omega : 3 ≤ 6) hdvd hS (hres.symm ▸ hw)

/-! ### 3. General no-rejection trace entropy balance -/

/-- Per-round accepted-branch loss identity: appending $b$ symbols of radix $A$ to
$M_{\mathrm{prev}}$ and splitting on the accepted branch with quotient $q > 0$ for range
$n - k + r$ followed by rank recycling $M_{\mathrm{next}} = r q$ gives
$\ell_{\mathrm{acc}} = b \log_2 A + (\log_2 M_{\mathrm{prev}} - \log_2 M_{\mathrm{next}}) -
\log_2 \frac{n - k + r}{r}$. -/
theorem accBranchLoss_round_eq {n k A b M_prev M_next q r : ℕ}
    (hk : k ≤ n) (hA : 0 < A) (hM_prev : 0 < M_prev) (hq : 0 < q) (hr : 1 ≤ r)
    (hM_next : M_next = r * q) :
    accBranchLoss (A ^ b * M_prev) q (n - k + r) =
      (b : ℝ) * Real.logb 2 A + (Real.logb 2 M_prev - Real.logb 2 M_next) -
        Real.logb 2 ((n - k + r : ℝ) / (r : ℝ)) := by
  have hApow_ne : (A : ℝ) ^ b ≠ 0 := pow_ne_zero b (Nat.cast_ne_zero.mpr hA.ne')
  have hMprev_ne : (M_prev : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_prev.ne'
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : ((n - k + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast_N : (n - k + r : ℝ) = ((n - k + r : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hk]
  rw [accBranchLoss_def, hM_next, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
    Real.logb_mul hApow_ne hMprev_ne, Real.logb_pow, Real.logb_mul hq_ne hN_ne,
    Real.logb_mul hr_ne hq_ne, hcast_N, Real.logb_div hN_ne hr_ne]
  ring

/-- Multi-round telescoping accepted-branch entropy balance over rounds $r = 1, \ldots, k$:
the sum of accepted-branch losses equals the refilled source entropy plus initial pool entropy
minus final pool entropy minus subset entropy $\log_2 \binom{n}{k}$. -/
theorem sum_accBranchLoss_eq_trace_balance {n k A : ℕ} (hk : k ≤ n) (hA : 0 < A)
    {b M q : ℕ → ℕ} (hM0 : 0 < M 0)
    (hMr : ∀ r ∈ Finset.Icc 1 k, M r = r * q r)
    (hq : ∀ r ∈ Finset.Icc 1 k, 0 < q r) :
    ∑ r ∈ Finset.Icc 1 k, accBranchLoss (A ^ b r * M (r - 1)) (q r) (n - k + r) =
      ((∑ r ∈ Finset.Icc 1 k, b r : ℕ) : ℝ) * Real.logb 2 A +
        Real.logb 2 (M 0) - Real.logb 2 (M k) - subsetEntropy n k := by
  have hM_prev_pos : ∀ r ∈ Finset.Icc 1 k, 0 < M (r - 1) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · simpa using hM0
    · have hmem : r - 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hMr (r - 1) hmem]
      exact Nat.mul_pos (by omega) (hq (r - 1) hmem)
  have hterm :
      ∑ r ∈ Finset.Icc 1 k, accBranchLoss (A ^ b r * M (r - 1)) (q r) (n - k + r) =
        ∑ r ∈ Finset.Icc 1 k,
          ((b r : ℝ) * Real.logb 2 A + (Real.logb 2 (M (r - 1)) - Real.logb 2 (M r)) -
            Real.logb 2 ((n - k + r : ℝ) / (r : ℝ))) :=
    Finset.sum_congr rfl fun r hr ↦
      accBranchLoss_round_eq hk hA (hM_prev_pos r hr) (hq r hr) (Finset.mem_Icc.mp hr).1 (hMr r hr)
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, sum_logb_floydRatio_eq_subsetEntropy hk]
  have htele :
      ∑ r ∈ Finset.Icc 1 k, (Real.logb 2 (M (r - 1)) - Real.logb 2 (M r)) =
        Real.logb 2 (M 0) - Real.logb 2 (M k) := by
    rw [sum_Icc_one_eq_sum_range (fun r ↦ Real.logb 2 (M (r - 1)) - Real.logb 2 (M r)) k]
    have hcongr :
        (∑ i ∈ Finset.range k, (Real.logb 2 (M (i + 1 - 1)) - Real.logb 2 (M (i + 1)))) =
          ∑ i ∈ Finset.range k, (Real.logb 2 (M i) - Real.logb 2 (M (i + 1))) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hcongr, Finset.sum_range_sub' (fun i ↦ Real.logb 2 (M i)) k]
  rw [htele]
  ring

/-- Base-2 logarithm of one byte ($256 = 2^8$): $\log_2 256 = 8$. -/
@[simp, grind =]
theorem logb_two_256 : Real.logb 2 (256 : ℝ) = 8 := by
  have h : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Byte-refill trace entropy balance: starting from $b_0$ initial source bytes ($M_0 = 256^{b_0}$)
and appending $b_r$ bytes in round $r = 1, \ldots, k$, the accumulated accepted-branch loss
$-\sum_{r=1}^k \log_2(1 - \varepsilon_r)$ equals
$8 (b_0 + \sum_{r=1}^k b_r) - \log_2 \binom{n}{k} - \log_2 M_k$. -/
theorem sum_neg_logb_one_sub_rejRate_eq_byte_trace_balance {n k b₀ : ℕ} (hk : k ≤ n)
    {b M q s : ℕ → ℕ} (hM0 : M 0 = 256 ^ b₀)
    (hsplit : ∀ r ∈ Finset.Icc 1 k, 256 ^ b r * M (r - 1) = q r * (n - k + r) + s r)
    (hMr : ∀ r ∈ Finset.Icc 1 k, M r = r * q r)
    (hq : ∀ r ∈ Finset.Icc 1 k, 0 < q r) :
    -∑ r ∈ Finset.Icc 1 k,
      Real.logb 2 (1 - splitRejRate (s r) (256 ^ b r * M (r - 1))) =
      8 * ((b₀ + ∑ r ∈ Finset.Icc 1 k, b r : ℕ) : ℝ) -
        subsetEntropy n k - Real.logb 2 (M k) := by
  rw [← Finset.sum_neg_distrib]
  have hcongr :
      (∑ r ∈ Finset.Icc 1 k,
        -Real.logb 2 (1 - splitRejRate (s r) (256 ^ b r * M (r - 1)))) =
        ∑ r ∈ Finset.Icc 1 k, accBranchLoss (256 ^ b r * M (r - 1)) (q r) (n - k + r) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    exact (accBranchLoss_eq_neg_logb (hsplit r hr) (Nat.mul_pos (hq r hr) (by omega))).symm
  rw [hcongr]
  have hM0_pos : 0 < M 0 := by rw [hM0]; positivity
  rw [sum_accBranchLoss_eq_trace_balance hk (by norm_num : 0 < 256) hM0_pos hMr hq, hM0]
  push_cast
  rw [Real.logb_pow, logb_two_256]
  ring

/-! ### 4. Executable no-rejection byte-refill trace recurrence and large-instance evaluation -/

/-- Auxiliary fuel-bounded byte-refill loop: appends source bytes (multiplying `M` by `256` and
incrementing the byte count `acc`) until `(M % N) * R < M`, returning `(totalBytes, M_work)`. -/
def bytesNeededAux (N R : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, M, acc => (acc, M)
  | fuel + 1, M, acc =>
    match Nat.ble M ((M % N) * R) with
    | false => (acc, M)
    | true => bytesNeededAux N R fuel (256 * M) (acc + 1)

/-- Minimal number of source bytes appended to modulus `M` so that the split rejection rate for
requested range `N` satisfies `((256 ^ b * M) % N) * R < 256 ^ b * M`. -/
def bytesNeeded (N R M : ℕ) : ℕ :=
  (bytesNeededAux N R (N * R) M 0).1

/-- Definitional expansion of `bytesNeeded`. -/
theorem bytesNeeded_def (N R M : ℕ) :
    bytesNeeded N R M = (bytesNeededAux N R (N * R) M 0).1 := by rfl

private theorem bytesNeededAux_shift (N R fuel M acc : ℕ) :
    (bytesNeededAux N R fuel M acc).1 = acc + (bytesNeededAux N R fuel M 0).1 ∧
      (bytesNeededAux N R fuel M acc).2 = (bytesNeededAux N R fuel M 0).2 := by
  induction fuel generalizing M acc with
  | zero => simp [bytesNeededAux]
  | succ fuel ih =>
    simp only [bytesNeededAux]
    cases Nat.ble M (M % N * R)
    · simp
    · dsimp only
      rcases ih (256 * M) (acc + 1) with ⟨h1, h2⟩
      rcases ih (256 * M) 1 with ⟨h3, h4⟩
      simp only [Nat.zero_add] at *
      exact ⟨by omega, h2.trans h4.symm⟩

private theorem bytesNeededAux_snd_eq (N R fuel M acc : ℕ) :
    (bytesNeededAux N R fuel M acc).2 =
      256 ^ ((bytesNeededAux N R fuel M acc).1 - acc) * M := by
  induction fuel generalizing M acc with
  | zero => simp [bytesNeededAux]
  | succ fuel ih =>
    simp only [bytesNeededAux]
    cases Nat.ble M (M % N * R)
    · simp
    · dsimp only
      rw [ih (256 * M) (acc + 1)]
      have hge : acc + 1 ≤ (bytesNeededAux N R fuel (256 * M) (acc + 1)).1 := by
        rw [(bytesNeededAux_shift N R fuel (256 * M) (acc + 1)).1]
        omega
      set d := (bytesNeededAux N R fuel (256 * M) (acc + 1)).1
      have hsub : d - acc = (d - (acc + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring

private theorem le_pow_256 (x : ℕ) : x ≤ 256 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 256 ^ x := Nat.one_le_pow x 256 (by norm_num)
    omega

private theorem bytesNeededAux_lt_of_le_pow_mul {N R fuel M acc : ℕ}
    (hN : 0 < N) (hR : 1 ≤ R) (hM : 0 < M) (hfuel : N * R ≤ 256 ^ fuel * M) :
    ((bytesNeededAux N R fuel M acc).2 % N) * R < (bytesNeededAux N R fuel M acc).2 := by
  induction fuel generalizing M acc with
  | zero =>
    simp only [bytesNeededAux, pow_zero, one_mul] at hfuel ⊢
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt M hN) hR).trans_le hfuel
  | succ fuel ih =>
    simp only [bytesNeededAux]
    cases hble : Nat.ble M (M % N * R)
    · refine Nat.lt_of_not_ge fun hge ↦ ?_
      rw [Nat.ble_eq.mpr hge] at hble
      cases hble
    · apply ih (by omega)
      have hpow : 256 ^ fuel * (256 * M) = 256 ^ (fuel + 1) * M := by rw [pow_succ]; ring
      rw [hpow]
      exact hfuel

/-- For any positive range $N$, threshold $R \ge 1$, and positive modulus $M$, appending
`bytesNeeded N R M` bytes makes the split rejection rate strictly smaller than $1 / R$. -/
theorem bytesNeeded_spec {N R M : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hM : 0 < M) :
    ((256 ^ bytesNeeded N R M * M) % N) * R < 256 ^ bytesNeeded N R M * M := by
  have h1 : (bytesNeededAux N R (N * R) M 0).2 = 256 ^ bytesNeeded N R M * M := by
    simpa [bytesNeeded_def] using bytesNeededAux_snd_eq N R (N * R) M 0
  rw [← h1]
  apply bytesNeededAux_lt_of_le_pow_mul hN hR hM
  calc N * R ≤ 256 ^ (N * R) := le_pow_256 (N * R)
    _ = 256 ^ (N * R) * 1 := (Nat.mul_one _).symm
    _ ≤ 256 ^ (N * R) * M := Nat.mul_le_mul_left _ hM

/-- After appending `bytesNeeded N R M` bytes for $N > 0$, $R \ge 1$, $M > 0$, the accepted-branch
quotient $\lfloor (256^b M) / N \rfloor$ is strictly positive. -/
theorem bytesNeeded_div_pos {N R M : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hM : 0 < M) :
    0 < (256 ^ bytesNeeded N R M * M) / N := by
  have hspec := bytesNeeded_spec hN hR hM
  set Mw := 256 ^ bytesNeeded N R M * M
  have hle : N ≤ Mw := by
    by_contra hlt
    have hmod : Mw % N = Mw := Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt)
    rw [hmod] at hspec
    have hge : Mw ≤ Mw * R := Nat.le_mul_of_pos_right Mw hR
    omega
  exact Nat.div_pos hle hN

/-- Tail-recursive engine for the no-rejection byte-refill trace recurrence, executing `rem` rounds
starting from 1-based round index `r` and state `(M, bytes)`. -/
def noRejectionByteTraceAux (n k R : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, M, bytes => (M, bytes)
  | rem + 1, r, M, bytes =>
    let N := n - k + r
    match bytesNeededAux N R (N * R) M bytes with
    | (bytes', Mwork) => noRejectionByteTraceAux n k R rem (r + 1) (r * (Mwork / N)) bytes'

/-- Executable `t`-round no-rejection byte-refill trace starting from `b₀` initial source bytes
($M_0 = 256^{b_0}$), returning `(M_t, totalBytes_t)`. -/
def noRejectionByteTrace (n k R b₀ t : ℕ) : ℕ × ℕ :=
  noRejectionByteTraceAux n k R t 1 (256 ^ b₀) b₀

/-- Definitional expansion of `noRejectionByteTrace`. -/
theorem noRejectionByteTrace_def (n k R b₀ t : ℕ) :
    noRejectionByteTrace n k R b₀ t = noRejectionByteTraceAux n k R t 1 (256 ^ b₀) b₀ := by rfl

/-- Base case $t = 0$ of `noRejectionByteTrace`. -/
@[simp, grind =]
theorem noRejectionByteTrace_zero (n k R b₀ : ℕ) :
    noRejectionByteTrace n k R b₀ 0 = (256 ^ b₀, b₀) := by rfl

private theorem noRejectionByteTraceAux_add (n k R a b r M bytes : ℕ) :
    noRejectionByteTraceAux n k R (a + b) r M bytes =
      let p := noRejectionByteTraceAux n k R a r M bytes
      noRejectionByteTraceAux n k R b (r + a) p.1 p.2 := by
  induction a generalizing r M bytes with
  | zero => simp [noRejectionByteTraceAux]
  | succ a ih =>
    have hadd : a + 1 + b = (a + b) + 1 := by omega
    rw [hadd]
    simp only [noRejectionByteTraceAux]
    rw [ih (r + 1)]
    have hr : r + 1 + a = r + (a + 1) := by omega
    rw [hr]

/-- One-round step equations for `noRejectionByteTrace`: advancing from round `t` to round `t + 1`
appends `bytesNeeded (n - k + (t + 1)) R M_t` bytes, splits by `n - k + (t + 1)`, and recycles
rank radix `t + 1`. -/
theorem noRejectionByteTrace_succ (n k R b₀ t : ℕ) :
    let st := noRejectionByteTrace n k R b₀ t
    let N := n - k + (t + 1)
    let b := bytesNeeded N R st.1
    (noRejectionByteTrace n k R b₀ (t + 1)).1 = (t + 1) * ((256 ^ b * st.1) / N) ∧
      (noRejectionByteTrace n k R b₀ (t + 1)).2 = st.2 + b := by
  dsimp only
  rw [noRejectionByteTrace_def, noRejectionByteTraceAux_add n k R t 1 1 (256 ^ b₀) b₀]
  dsimp only [noRejectionByteTraceAux]
  have h1t : 1 + t = t + 1 := by omega
  rw [h1t]
  set M_t := (noRejectionByteTraceAux n k R t 1 (256 ^ b₀) b₀).1
  set B_t := (noRejectionByteTraceAux n k R t 1 (256 ^ b₀) b₀).2
  set N := n - k + (t + 1)
  have hshift := bytesNeededAux_shift N R (N * R) M_t B_t
  have hsnd := bytesNeededAux_snd_eq N R (N * R) M_t 0
  exact ⟨by rw [hshift.2, hsnd, Nat.sub_zero]; rfl, by rw [hshift.1]; rfl⟩

/-- Pool modulus $M_t$ after $t$ rounds of `noRejectionByteTrace`. -/
def traceModulus (n k R b₀ t : ℕ) : ℕ := (noRejectionByteTrace n k R b₀ t).1

/-- Definitional expansion of `traceModulus`. -/
theorem traceModulus_def (n k R b₀ t : ℕ) :
    traceModulus n k R b₀ t = (noRejectionByteTrace n k R b₀ t).1 := by rfl

/-- Number of source bytes appended in round $r \ge 1$ of `noRejectionByteTrace`. -/
def traceBytesAdded (n k R b₀ r : ℕ) : ℕ :=
  bytesNeeded (n - k + r) R (traceModulus n k R b₀ (r - 1))

/-- Definitional expansion of `traceBytesAdded`. -/
theorem traceBytesAdded_def (n k R b₀ r : ℕ) :
    traceBytesAdded n k R b₀ r =
      bytesNeeded (n - k + r) R (traceModulus n k R b₀ (r - 1)) := by rfl

/-- Pre-split working modulus $256^{b_r} M_{r-1}$ in round $r \ge 1$ of `noRejectionByteTrace`. -/
def traceWorkModulus (n k R b₀ r : ℕ) : ℕ :=
  256 ^ traceBytesAdded n k R b₀ r * traceModulus n k R b₀ (r - 1)

/-- Definitional expansion of `traceWorkModulus`. -/
theorem traceWorkModulus_def (n k R b₀ r : ℕ) :
    traceWorkModulus n k R b₀ r =
      256 ^ traceBytesAdded n k R b₀ r * traceModulus n k R b₀ (r - 1) := by rfl

/-- Accepted-branch quotient $q_r = \lfloor M_{\mathrm{work}, r} / (n - k + r) \rfloor$. -/
def traceQuot (n k R b₀ r : ℕ) : ℕ := traceWorkModulus n k R b₀ r / (n - k + r)

/-- Definitional expansion of `traceQuot`. -/
theorem traceQuot_def (n k R b₀ r : ℕ) :
    traceQuot n k R b₀ r = traceWorkModulus n k R b₀ r / (n - k + r) := by rfl

/-- Split remainder $s_r = M_{\mathrm{work}, r} \bmod (n - k + r)$. -/
def traceRem (n k R b₀ r : ℕ) : ℕ := traceWorkModulus n k R b₀ r % (n - k + r)

/-- Definitional expansion of `traceRem`. -/
theorem traceRem_def (n k R b₀ r : ℕ) :
    traceRem n k R b₀ r = traceWorkModulus n k R b₀ r % (n - k + r) := by rfl

/-- For any threshold $R \ge 1$, `traceModulus n k R b₀ t` remains strictly positive. -/
theorem traceModulus_pos {n k R b₀ : ℕ} (hR : 1 ≤ R) (t : ℕ) :
    0 < traceModulus n k R b₀ t := by
  induction t with
  | zero => rw [traceModulus_def, noRejectionByteTrace_zero]; positivity
  | succ t ih =>
    rw [traceModulus_def, (noRejectionByteTrace_succ n k R b₀ t).1]
    exact Nat.mul_pos (Nat.succ_pos t) (bytesNeeded_div_pos (by omega) hR ih)

/-- Cumulative source bytes read after $t$ rounds equals $b_0 + \sum_{r=1}^t b_r$. -/
theorem traceTotalBytes_eq_sum (n k R b₀ t : ℕ) :
    (noRejectionByteTrace n k R b₀ t).2 =
      b₀ + ∑ r ∈ Finset.Icc 1 t, traceBytesAdded n k R b₀ r := by
  induction t with
  | zero => simp [noRejectionByteTrace_zero]
  | succ t ih =>
    rw [(noRejectionByteTrace_succ n k R b₀ t).2, ih,
      sum_Icc_one_eq_sum_range _ (t + 1), Finset.sum_range_succ,
      ← sum_Icc_one_eq_sum_range _ t]
    simp [traceBytesAdded_def, traceModulus_def, Nat.add_assoc]

/-- Exact entropy balance for the executable no-rejection byte-refill trace recurrence for any
$k \le n$ and $R \ge 1$:
$-\sum_{r=1}^k \log_2(1 - \varepsilon_r) =
8 \cdot \mathrm{totalBytes}_k - \log_2 \binom{n}{k} - \log_2 M_k$. -/
theorem noRejectionByteTrace_balance {n k R b₀ : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) :
    -∑ r ∈ Finset.Icc 1 k,
      Real.logb 2 (1 - splitRejRate (traceRem n k R b₀ r) (traceWorkModulus n k R b₀ r)) =
      8 * ((noRejectionByteTrace n k R b₀ k).2 : ℝ) -
        subsetEntropy n k - Real.logb 2 ((noRejectionByteTrace n k R b₀ k).1 : ℝ) := by
  have hM0 : traceModulus n k R b₀ 0 = 256 ^ b₀ := rfl
  have hsplit : ∀ r ∈ Finset.Icc 1 k,
      256 ^ traceBytesAdded n k R b₀ r * traceModulus n k R b₀ (r - 1) =
        traceQuot n k R b₀ r * (n - k + r) + traceRem n k R b₀ r := by
    intro r _
    rw [traceQuot_def, traceRem_def, ← traceWorkModulus_def]
    exact (Nat.div_add_mod' _ _).symm
  have hMr : ∀ r ∈ Finset.Icc 1 k,
      traceModulus n k R b₀ r = r * traceQuot n k R b₀ r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [traceModulus_def, (noRejectionByteTrace_succ n k R b₀ t).1]
    simp [traceQuot_def, traceWorkModulus_def, traceBytesAdded_def, traceModulus_def]
  have hq : ∀ r ∈ Finset.Icc 1 k, 0 < traceQuot n k R b₀ r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [traceQuot_def, traceWorkModulus_def, traceBytesAdded_def]
    exact bytesNeeded_div_pos (by omega) hR (traceModulus_pos hR (r - 1))
  have hbal := sum_neg_logb_one_sub_rejRate_eq_byte_trace_balance hk hM0 hsplit hMr hq
  rw [← traceTotalBytes_eq_sum n k R b₀ k] at hbal
  simpa [traceWorkModulus_def, traceModulus_def] using hbal

/-- Exact kernel verification of the 10,000-round motivating no-rejection trace
($n = 30{,}000$, $k = 10{,}000$, $R = 2^{32}$, $M_0 = 256$): the recurrence reads exactly
$3{,}449$ source bytes and terminates at final modulus
$M_{\mathrm{final}} = 1{,}963{,}181{,}278{,}250{,}000$. -/
theorem largeTrace_recurrence_eval :
    noRejectionByteTrace 30000 10000 (2 ^ 32) 1 10000 = (1963181278250000, 3449) := by
  decide +kernel

/-- Unconditional entropy-balance identity for the motivating $30{,}000$-choose-$20{,}000$
($k = 10{,}000$) no-rejection trace:
$-\sum_{r=1}^{10{,}000} \log_2(1 - \varepsilon_r) =
8 \cdot 3449 - \log_2 \binom{30{,}000}{10{,}000} - \log_2(1{,}963{,}181{,}278{,}250{,}000)$. -/
theorem largeTrace_accBranchLoss_balance :
    -∑ r ∈ Finset.Icc 1 10000,
      Real.logb 2 (1 - splitRejRate
        (traceRem 30000 10000 (2 ^ 32) 1 r)
        (traceWorkModulus 30000 10000 (2 ^ 32) 1 r)) =
      8 * (3449 : ℝ) - subsetEntropy 30000 10000 - Real.logb 2 (1963181278250000 : ℝ) := by
  have h := noRejectionByteTrace_balance (n := 30000) (k := 10000) (R := 2 ^ 32) (b₀ := 1)
    (by omega) (by norm_num)
  rw [largeTrace_recurrence_eval] at h
  simpa using h

/-! ### 5. Efficiency metrics -/

/-- Output-only efficiency: $H_{n,m} / \mathrm{sourceBits}$. -/
noncomputable def outputOnlyEfficiency (n m : ℕ) (sourceBits : ℝ) : ℝ :=
  subsetEntropy n m / sourceBits

/-- Definitional expansion of `outputOnlyEfficiency`. -/
theorem outputOnlyEfficiency_def (n m : ℕ) (sourceBits : ℝ) :
    outputOnlyEfficiency n m sourceBits = subsetEntropy n m / sourceBits := by rfl

/-- Output-plus-pool efficiency: $(H_{n,m} + \log_2 M_{\mathrm{final}}) / \mathrm{sourceBits}$. -/
noncomputable def outputPlusPoolEfficiency (n m M_final : ℕ) (sourceBits : ℝ) : ℝ :=
  (subsetEntropy n m + Real.logb 2 M_final) / sourceBits

/-- Definitional expansion of `outputPlusPoolEfficiency`. -/
theorem outputPlusPoolEfficiency_def (n m M_final : ℕ) (sourceBits : ℝ) :
    outputPlusPoolEfficiency n m M_final sourceBits =
      (subsetEntropy n m + Real.logb 2 M_final) / sourceBits := by rfl

/-- When $\mathrm{loss} = \mathrm{sourceBits} - H_{n,m} - \log_2 M_{\mathrm{final}}$ with
$\mathrm{sourceBits} \ne 0$, `outputPlusPoolEfficiency` equals
$1 - \mathrm{loss} / \mathrm{sourceBits}$. -/
theorem outputPlusPoolEfficiency_eq_one_sub_loss {n m M_final : ℕ} {sourceBits loss : ℝ}
    (hsrc : sourceBits ≠ 0)
    (hbal : loss = sourceBits - subsetEntropy n m - Real.logb 2 M_final) :
    outputPlusPoolEfficiency n m M_final sourceBits = 1 - loss / sourceBits := by
  rw [outputPlusPoolEfficiency_def, hbal]; field_simp [hsrc]; ring

/-- Output-plus-pool efficiency identity for the motivating $(30{,}000, 20{,}000)$ trace with
$27{,}592 = 8 \cdot 3449$ source bits and $M_{\mathrm{final}} = 1{,}963{,}181{,}278{,}250{,}000$. -/
theorem largeTrace_outputPlusPoolEfficiency :
    outputPlusPoolEfficiency 30000 20000 1963181278250000 27592 =
      1 - (-∑ r ∈ Finset.Icc 1 10000,
        Real.logb 2 (1 - splitRejRate
          (traceRem 30000 10000 (2 ^ 32) 1 r)
          (traceWorkModulus 30000 10000 (2 ^ 32) 1 r))) / 27592 := by
  apply outputPlusPoolEfficiency_eq_one_sub_loss (by norm_num)
  rw [largeTrace_accBranchLoss_balance, subsetEntropy_30000_20000_eq]; norm_num

end Papers.arxiv_2607_14302
end
