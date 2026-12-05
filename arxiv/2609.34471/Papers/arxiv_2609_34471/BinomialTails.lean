module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Reis, Zhao Song, "Three Standard
   Deviations Suffice While One Does Not", arXiv:2609.34471 (v1),
   https://arxiv.org/abs/2609.34471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.SubgaussianBalancing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Rademacher Binomial Sums, Gautschi's Inequality, and Binomial Tail Bounds

Formalizes the Rademacher expectation bridge, Gautschi's central binomial bounds, and the
four binomial tail and moment inequalities of Victor Reis and Zhao Song,
*Three Standard Deviations Suffice While One Does Not* (`arXiv:2609.34471v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2609_34471.rademacherSum`, `Papers.arxiv_2609_34471.rademacherSum_def`,
  `Papers.arxiv_2609_34471.rademacherSum_apply`: sum $S_k(\varepsilon) = \sum_{j=1}^k
  \varepsilon_j$.
* `Papers.arxiv_2609_34471.integrable_rademacherPiFin`,
  `Papers.arxiv_2609_34471.integral_rademacherPiFin`,
  `Papers.arxiv_2609_34471.rademacherPiFin_real_eq_card_filter`: finite hypercube bridge for
  `Discrepancy.rademacherPiFin k`.
* `Papers.arxiv_2609_34471.rademacherSum_signVecOfBool`,
  `Papers.arxiv_2609_34471.card_filter_bool_eq`,
  `Papers.arxiv_2609_34471.card_filter_rademacherSum_eq`,
  `Papers.arxiv_2609_34471.rademacherPiFin_real_rademacherSum_eq`,
  `Papers.arxiv_2609_34471.rademacherPiFin_real_rademacherSum_le`: binomial distribution of $S_k$.
* `Papers.arxiv_2609_34471.centralBinomProb`, `Papers.arxiv_2609_34471.centralBinomProb_def`,
  `Papers.arxiv_2609_34471.gautschi_centralBinom`: central binomial probability $\beta_k =
  2^{-k}\binom{k}{k/2}$ and Gautschi's inequality.
* `Papers.arxiv_2609_34471.rademacherSum_abs_expectation_le`: $\mathbb{E}[|S_k|] \le
  \frac{4}{5}\sqrt{k}$ for even $k \ge 2$.
* `Papers.arxiv_2609_34471.rademacherSum_mgf_le`: Hoeffding bound $\mathbb{E}[\exp(t S_k /
  \sqrt{k})] \le \exp(t^2 / 2)$.
* `Papers.arxiv_2609_34471.rademacherSum_lower_tail_le`: $\mathbb{P}[S_k \le t\sqrt{k} - 1] \le
  \frac{1}{2}\exp(\sqrt{2/\pi}\, t)$ for even $k \ge 2$.
* `Papers.arxiv_2609_34471.rademacherSum_scaled_tail_le`: scaled tail bound at $\delta = 2^{-22}$
  for even $k \ge 2^{24}$ and $u \ge 0$.

## Source correspondence

Section 2.1 and Appendix A of `zhao_victor_spencer_single.tex`
(`arXiv:2609.34471v1`): `\label{eq:gautschi}` (`gautschi_centralBinom`), `\label{lem:binomial}` (a)
(`rademacherSum_abs_expectation_le`), (b) (`rademacherSum_mgf_le`), (c) and
`\label{eq:Fbound}`–`\label{eq:binomial_below_center}` (`rademacherSum_lower_tail_le`), (d) and
`\label{eq:binomial_intermediate_tail}`–`\label{eq:binomial_exponent_comparison}`
(`rademacherSum_scaled_tail_le`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal

namespace Papers.arxiv_2609_34471

/-! ### Section 1: Rademacher Sum and Finite Hypercube Bridge -/

/-- The sum $S_k(\varepsilon) = \sum_{j : \mathrm{Fin}\,k} \varepsilon_j$ of $k$ sign coordinates.
-/
def rademacherSum (k : ℕ) (ε : Fin k → ℝ) : ℝ := ∑ j : Fin k, ε j

/-- Explicit function-level definitional formula for `rademacherSum`. -/
lemma rademacherSum_def (k : ℕ) : rademacherSum k = fun ε ↦ ∑ j : Fin k, ε j := rfl

/-- Pointwise evaluation formula for `rademacherSum`. -/
@[simp, grind =]
lemma rademacherSum_apply (k : ℕ) (ε : Fin k → ℝ) : rademacherSum k ε = ∑ j : Fin k, ε j := rfl

private lemma signVecOfBool_injective {ι : Type*} :
    Function.Injective (Discrepancy.signVecOfBool (α := ι)) := fun _ _ h ↦
  Discrepancy.signVecEquiv.injective (Subtype.ext (by simpa using h))

private lemma rademacherPiFin_singleton_signVecOfBool (k : ℕ) (b : Fin k → Bool) :
    Discrepancy.rademacherPiFin k {Discrepancy.signVecOfBool b} = (2 : ℝ≥0∞)⁻¹ ^ k := by
  change Discrepancy.rademacherPi (Fin k) {Discrepancy.signVecOfBool b} = (2 : ℝ≥0∞)⁻¹ ^ k
  rw [Discrepancy.rademacherPi_def, Measure.pi_singleton]
  have hc : ∀ j : Fin k, TauCeti.Probability.rademacherMeasure
      {Discrepancy.signVecOfBool b j} = (2 : ℝ≥0∞)⁻¹ := fun j ↦ by
    cases hbj : b j <;>
      simp [Discrepancy.signVecOfBool_apply, hbj, TauCeti.Probability.rademacherMeasure_singleton]
  simp_rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma rademacherPiFin_eq_sum_dirac (k : ℕ) :
    Discrepancy.rademacherPiFin k =
      ∑ b : Fin k → Bool, ((2 : ℝ≥0∞)⁻¹ ^ k) • Measure.dirac (Discrepancy.signVecOfBool b) := by
  classical
  have hae : ∀ᵐ ε ∂(Discrepancy.rademacherPiFin k),
      ε ∈ Finset.univ.image (Discrepancy.signVecOfBool (α := Fin k)) :=
    Discrepancy.ae_isSignVector_rademacherPi.mono fun _ hε ↦ by
      obtain ⟨b, rfl⟩ := Discrepancy.exists_bool_eq_signVecOfBool hε
      exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  rw [Measure.ae_mem_finset_iff.mp hae, Finset.sum_image fun _ _ _ _ h ↦ signVecOfBool_injective h]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [rademacherPiFin_singleton_signVecOfBool]

/-- Every function on $\mathrm{Fin}\,k \to \mathbb{R}$ is integrable under
`Discrepancy.rademacherPiFin k`. -/
theorem integrable_rademacherPiFin {E : Type*} [NormedAddCommGroup E]
    (k : ℕ) (f : (Fin k → ℝ) → E) : Integrable f (Discrepancy.rademacherPiFin k) := by
  rw [rademacherPiFin_eq_sum_dirac, integrable_finsetSum_measure]
  exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure (ENNReal.pow_ne_top (by simp))

/-- The expectation of any function under `Discrepancy.rademacherPiFin k` equals its uniform
average over `Fin k → Bool`. -/
theorem integral_rademacherPiFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℕ) (f : (Fin k → ℝ) → E) :
    ∫ ε, f ε ∂(Discrepancy.rademacherPiFin k) =
      ((2 : ℝ) ^ k)⁻¹ • ∑ b : Fin k → Bool, f (Discrepancy.signVecOfBool b) := by
  rw [rademacherPiFin_eq_sum_dirac, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, inv_pow, ← Finset.smul_sum]
  · exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure (ENNReal.pow_ne_top (by simp))

/-- The real Rademacher probability of any predicate $P$ equals the normalized count of Boolean
vectors $b : \mathrm{Fin}\,k \to \mathrm{Bool}$ whose sign vector satisfies $P$. -/
theorem rademacherPiFin_real_eq_card_filter (k : ℕ) (P : (Fin k → ℝ) → Prop) [DecidablePred P] :
    (Discrepancy.rademacherPiFin k).real {ε | P ε} =
      ((Finset.univ.filter fun b : Fin k → Bool ↦
        P (Discrepancy.signVecOfBool b)).card : ℝ) / (2 : ℝ) ^ k := by
  rw [measureReal_def, rademacherPiFin_eq_sum_dirac]
  have happly :
      (∑ b : Fin k → Bool, ((2 : ℝ≥0∞)⁻¹ ^ k) • Measure.dirac (Discrepancy.signVecOfBool b))
        {ε | P ε} = ((Finset.univ.filter fun b : Fin k → Bool ↦
          P (Discrepancy.signVecOfBool b)).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
    simp only [sum_apply, smul_apply, Measure.dirac_apply, Set.indicator_apply, Set.mem_ofPred_eq,
      Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [happly, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, inv_pow, div_eq_mul_inv]

/-- The Rademacher sum of `Discrepancy.signVecOfBool b` equals $2r - k$, where $r$ is the number
of `true` coordinates of $b$. -/
theorem rademacherSum_signVecOfBool (k : ℕ) (b : Fin k → Bool) :
    rademacherSum k (Discrepancy.signVecOfBool b) =
      2 * ((Finset.univ.filter fun j : Fin k ↦ b j = true).card : ℝ) - (k : ℝ) := by
  rw [rademacherSum_apply]
  have hterm : ∀ j : Fin k,
      Discrepancy.signVecOfBool b j = (if b j = true then (2 : ℝ) else 0) - 1 := fun j ↦ by
    cases hbj : b j <;> norm_num [Discrepancy.signVecOfBool_apply, hbj]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_comm _ (2 : ℝ)]

/-- The number of Boolean vectors $b : \mathrm{Fin}\,k \to \mathrm{Bool}$ having exactly $r$
`true` entries is $\binom{k}{r}$. -/
theorem card_filter_bool_eq (k r : ℕ) :
    (Finset.univ.filter fun b : Fin k → Bool ↦
      (Finset.univ.filter fun j : Fin k ↦ b j = true).card = r).card = k.choose r := by
  classical
  have hcard : (Finset.univ.filter fun b : Fin k → Bool ↦
      (Finset.univ.filter fun j : Fin k ↦ b j = true).card = r).card =
        ((Finset.univ : Finset (Fin k)).powersetCard r).card :=
    Finset.card_bij (fun b _ ↦ Finset.univ.filter fun j : Fin k ↦ b j = true)
      (fun _ hb ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h ↦ funext fun j ↦ by simpa using congr_arg (j ∈ ·) h)
      (fun s hs ↦ ⟨fun j ↦ decide (j ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Finset.filter_eq'] using (Finset.mem_powersetCard.mp hs).2⟩, by ext j; simp⟩)
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The number of Boolean sign assignments on `Fin k` whose Rademacher sum equals $2r - k$ is
$\binom{k}{r}$. -/
theorem card_filter_rademacherSum_eq (k r : ℕ) :
    (Finset.univ.filter fun b : Fin k → Bool ↦
      rademacherSum k (Discrepancy.signVecOfBool b) = 2 * (r : ℝ) - (k : ℝ)).card =
        k.choose r := by
  rw [← card_filter_bool_eq k r]; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, rademacherSum_signVecOfBool]
  exact ⟨fun h ↦ by exact_mod_cast (by linarith :
    ((Finset.univ.filter fun j : Fin k ↦ b j = true).card : ℝ) = r), fun h ↦ by rw [h]⟩

/-- Point mass of `rademacherSum k`: $\mathbb{P}[S_k = 2r - k] = 2^{-k} \binom{k}{r}$. -/
theorem rademacherPiFin_real_rademacherSum_eq (k r : ℕ) :
    (Discrepancy.rademacherPiFin k).real {ε | rademacherSum k ε = 2 * (r : ℝ) - (k : ℝ)} =
      (k.choose r : ℝ) / (2 : ℝ) ^ k := by
  classical
  rw [rademacherPiFin_real_eq_card_filter, card_filter_rademacherSum_eq]

/-- Cumulative distribution function of `rademacherSum k`:
$\mathbb{P}[S_k \le 2j - k] = 2^{-k} \sum_{i=0}^j \binom{k}{i}$. -/
theorem rademacherPiFin_real_rademacherSum_le (k j : ℕ) :
    (Discrepancy.rademacherPiFin k).real {ε | rademacherSum k ε ≤ 2 * (j : ℝ) - (k : ℝ)} =
      (∑ i ∈ Finset.range (j + 1), (k.choose i : ℝ)) / (2 : ℝ) ^ k := by
  classical
  rw [rademacherPiFin_real_eq_card_filter]
  have hfilt : (Finset.univ.filter fun b : Fin k → Bool ↦
      rademacherSum k (Discrepancy.signVecOfBool b) ≤ 2 * (j : ℝ) - (k : ℝ)) =
        (Finset.range (j + 1)).biUnion fun i ↦ Finset.univ.filter fun b : Fin k → Bool ↦
          (Finset.univ.filter fun l : Fin k ↦ b l = true).card = i := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rademacherSum_signVecOfBool,
      Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨_, Nat.lt_succ_of_le (by exact_mod_cast (by linarith :
        ((Finset.univ.filter fun l : Fin k ↦ b l = true).card : ℝ) ≤ j)), rfl⟩,
      fun ⟨i, hi, hci⟩ ↦ by
        rw [hci]; linarith [show (i : ℝ) ≤ j by exact_mod_cast Nat.lt_succ_iff.mp hi]⟩
  rw [hfilt, Finset.card_biUnion]
  · simp_rw [card_filter_bool_eq, Nat.cast_sum]
  · exact fun _ _ _ _ hii' ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hii' ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-! ### Section 2: Gautschi's Inequality -/

/-- The central binomial probability $\beta_k = 2^{-k} \binom{k}{k/2}$. -/
noncomputable def centralBinomProb (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(k : ℤ)) * (k.choose (k / 2) : ℝ)

/-- Explicit definitional formula for `centralBinomProb`. -/
lemma centralBinomProb_def (k : ℕ) :
    centralBinomProb k = (2 : ℝ) ^ (-(k : ℤ)) * (k.choose (k / 2) : ℝ) := rfl

private lemma centralBinomProb_sq_eq_wallis (m : ℕ) :
    centralBinomProb (2 * m) ^ 2 = 1 / (((2 * m : ℝ) + 1) * Real.Wallis.W m) := by
  have hchoose : ((2 * m).choose m : ℝ) =
      (Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) ^ 2) := by
    have hnat : (2 * m).choose m * Nat.factorial m * Nat.factorial m = Nat.factorial (2 * m) := by
      simpa [show 2 * m - m = m by omega] using
        Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by simpa [pow_two, mul_assoc] using hnat)
  have hprob : centralBinomProb (2 * m) =
      (Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m)) := by
    rw [centralBinomProb_def, show (2 * m) / 2 = m by omega, hchoose, zpow_neg, zpow_natCast]; ring
  rw [hprob, Real.Wallis.W_eq_factorial_ratio]
  field_simp [show (Nat.factorial m : ℝ) ≠ 0 by positivity,
    show (Nat.factorial (2 * m) : ℝ) ≠ 0 by positivity]
  rw [show ((2 : ℝ) ^ (2 * m)) ^ 2 = (2 : ℝ) ^ (4 * m) by rw [← pow_mul]; ring_nf]

/-- Gautschi's inequality for the central binomial probability: for every positive even $k$,
$\sqrt{\frac{2}{\pi (k + 1)}} \le 2^{-k} \binom{k}{k/2} \le \sqrt{\frac{2}{\pi k}}$. -/
theorem gautschi_centralBinom {k : ℕ} (hk_even : Even k) (hk_pos : 0 < k) :
    Real.sqrt (2 / (Real.pi * (k + 1))) ≤ centralBinomProb k ∧
      centralBinomProb k ≤ Real.sqrt (2 / (Real.pi * k)) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hk_even
  have hm : 0 < m := by omega
  have hW_pos : 0 < Real.Wallis.W m := Real.Wallis.W_pos m
  have hsq := centralBinomProb_sq_eq_wallis m
  have hnonneg : 0 ≤ centralBinomProb (2 * m) := by rw [centralBinomProb_def]; positivity
  have hlo : 2 / (Real.pi * ((2 * m : ℕ) + 1)) ≤ centralBinomProb (2 * m) ^ 2 := by
    rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hWle := mul_le_mul_of_nonneg_left (Real.Wallis.W_le m)
      (by positivity : 0 ≤ 2 * (m : ℝ) + 1)
    push_cast; linarith
  have hhi : centralBinomProb (2 * m) ^ 2 ≤ 2 / (Real.pi * (2 * m : ℕ)) := by
    rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hquad : (2 * (m : ℝ)) * (2 * (m : ℝ) + 2) ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
    have hW_mul : (2 * (m : ℝ) + 1) ^ 2 * (Real.pi / 2) ≤
        ((2 * (m : ℝ) + 1) * Real.Wallis.W m) * (2 * (m : ℝ) + 2) := by
      have hleW := mul_le_mul_of_nonneg_left (Real.Wallis.le_W m)
        (by positivity : 0 ≤ (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2))
      calc (2 * (m : ℝ) + 1) ^ 2 * (Real.pi / 2)
        _ = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) *
              ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * (Real.pi / 2)) := by
            field_simp [show 2 * (m : ℝ) + 2 ≠ 0 by positivity]
        _ ≤ (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) * Real.Wallis.W m := hleW
        _ = ((2 * (m : ℝ) + 1) * Real.Wallis.W m) * (2 * (m : ℝ) + 2) := by ring
    have hpi0 := (mul_le_mul_of_nonneg_right hquad (by positivity : 0 ≤ Real.pi / 2)).trans hW_mul
    rw [mul_right_comm] at hpi0
    have hpi := le_of_mul_le_mul_right hpi0 (by positivity : 0 < 2 * (m : ℝ) + 2)
    push_cast; linarith
  exact ⟨(Real.sqrt_sq hnonneg).symm ▸ Real.sqrt_le_sqrt hlo,
    (Real.sqrt_sq hnonneg).symm ▸ Real.sqrt_le_sqrt hhi⟩

/-! ### Section 3: Absolute First Moment and Sub-Gaussian MGF (Lemma 2.2(a)–(b)) -/

private lemma sqrt_two_div_pi_le : Real.sqrt (2 / Real.pi) ≤ 4 / 5 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num, (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d2])⟩

private lemma two_mul_sub_mul_choose {m r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m) :
    (2 * (r : ℝ) - (2 * m : ℝ)) * ((2 * m).choose r : ℝ) =
      (2 * m : ℝ) * (((2 * m - 1).choose (r - 1) : ℝ) - ((2 * m - 1).choose r : ℝ)) := by
  have hstep : ∀ a, 1 ≤ a → a ≤ 2 * m →
      a * (2 * m).choose a = 2 * m * (2 * m - 1).choose (a - 1) := fun a ha1 _ ↦ by
    have h := (Nat.add_one_mul_choose_eq (2 * m - 1) (a - 1)).symm
    rw [show 2 * m - 1 + 1 = 2 * m by omega, show a - 1 + 1 = a by omega] at h; linarith
  have h1R : (r : ℝ) * ((2 * m).choose r : ℝ) =
      (2 * m : ℝ) * ((2 * m - 1).choose (r - 1) : ℝ) := by exact_mod_cast hstep r hr1 hr2
  have h2 : (2 * m - r) * (2 * m).choose r = 2 * m * (2 * m - 1).choose r := by
    by_cases htop : r = 2 * m
    · rw [htop, Nat.sub_self, zero_mul, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    · rw [← Nat.choose_symm hr2, hstep (2 * m - r) (by omega) (by omega),
        ← Nat.choose_symm (by omega : 2 * m - r - 1 ≤ 2 * m - 1),
        show 2 * m - 1 - (2 * m - r - 1) = r by omega]
  have h2R : ((2 * m : ℝ) - r) * ((2 * m).choose r : ℝ) =
      (2 * m : ℝ) * ((2 * m - 1).choose r : ℝ) := by
    have hcast : ((2 * m - r : ℕ) : ℝ) = 2 * (m : ℝ) - r := by rw [Nat.cast_sub hr2]; push_cast; rfl
    rw [← hcast]; exact_mod_cast h2
  linarith

private lemma rademacherSum_abs_expectation_eq {m : ℕ} (hm : 1 ≤ m) :
    ∫ ε, |rademacherSum (2 * m) ε| ∂(Discrepancy.rademacherPiFin (2 * m)) =
      (2 * m : ℝ) * centralBinomProb (2 * m) := by
  rw [integral_rademacherPiFin, smul_eq_mul]
  let cnt : (Fin (2 * m) → Bool) → ℕ :=
    fun b ↦ (Finset.univ.filter fun j : Fin (2 * m) ↦ b j = true).card
  have hfib : ∑ b : Fin (2 * m) → Bool,
      |rademacherSum (2 * m) (Discrepancy.signVecOfBool b)| =
        ∑ r ∈ Finset.range (2 * m + 1),
          ((2 * m).choose r : ℝ) * |2 * (r : ℝ) - (2 * m : ℝ)| := by
    have hsum := (Finset.sum_fiberwise_of_maps_to' (s := Finset.univ)
      (t := Finset.range (2 * m + 1)) (g := cnt)
      (fun b _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_filter_le _ _).trans_eq (by simp))))
      (fun r : ℕ ↦ |2 * (r : ℝ) - (2 * m : ℝ)|)).symm
    have hlhs : (∑ b : Fin (2 * m) → Bool,
        |rademacherSum (2 * m) (Discrepancy.signVecOfBool b)|) =
          ∑ b : Fin (2 * m) → Bool, |2 * (cnt b : ℝ) - (2 * m : ℝ)| :=
      Finset.sum_congr rfl fun b _ ↦ by rw [rademacherSum_signVecOfBool]; push_cast; rfl
    rw [hlhs, hsum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.sum_const, nsmul_eq_mul]; congr 1; exact_mod_cast card_filter_bool_eq (2 * m) r
  have hsplit : ∑ r ∈ Finset.range (2 * m + 1),
      ((2 * m).choose r : ℝ) * |2 * (r : ℝ) - (2 * m : ℝ)| =
        2 * ∑ r ∈ Finset.Ico (m + 1) (2 * m + 1),
          ((2 * m).choose r : ℝ) * (2 * (r : ℝ) - (2 * m : ℝ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ 2 * m + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : m < 2 * m + 1)]
    have hrefl : ∑ r ∈ Finset.range m, ((2 * m).choose r : ℝ) * |2 * (r : ℝ) - (2 * m : ℝ)| =
        ∑ r ∈ Finset.Ico (m + 1) (2 * m + 1),
          ((2 * m).choose r : ℝ) * (2 * (r : ℝ) - (2 * m : ℝ)) :=
      Finset.sum_bij (fun r _ ↦ 2 * m - r)
        (fun r hr ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
        (fun r hr ↦ ⟨2 * m - r, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega),
          by have := Finset.mem_Ico.mp hr; omega⟩)
        (fun r hr ↦ by
          have hrm : r < m := Finset.mem_range.mp hr
          rw [Nat.choose_symm (by omega : r ≤ 2 * m), Nat.cast_sub (by omega : r ≤ 2 * m),
            abs_of_nonpos (by linarith [show (r : ℝ) ≤ m by exact_mod_cast hrm.le])]
          push_cast; ring)
    have hpos_rhs : ∑ r ∈ Finset.Ico (m + 1) (2 * m + 1),
        ((2 * m).choose r : ℝ) * |2 * (r : ℝ) - (2 * m : ℝ)| =
          ∑ r ∈ Finset.Ico (m + 1) (2 * m + 1),
            ((2 * m).choose r : ℝ) * (2 * (r : ℝ) - (2 * m : ℝ)) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [abs_of_nonneg (by
          linarith [show (m : ℝ) + 1 ≤ r by exact_mod_cast (Finset.mem_Ico.mp hr).1])]
    rw [sub_self, abs_zero, mul_zero, zero_add, hrefl, hpos_rhs, ← two_mul]
  have htelesc : ∑ r ∈ Finset.Ico (m + 1) (2 * m + 1),
      ((2 * m).choose r : ℝ) * (2 * (r : ℝ) - (2 * m : ℝ)) =
        (2 * m : ℝ) * ((2 * m - 1).choose m : ℝ) := by
    have hterm : ∑ r ∈ Finset.Ico (m + 1) (2 * m + 1),
        ((2 * m).choose r : ℝ) * (2 * (r : ℝ) - (2 * m : ℝ)) =
          (2 * m : ℝ) * ∑ r ∈ Finset.Ico (m + 1) (2 * m + 1),
            (((2 * m - 1).choose (r - 1) : ℝ) - ((2 * m - 1).choose r : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr ↦ by
        have hr' := Finset.mem_Ico.mp hr
        rw [mul_comm ((2 * m).choose r : ℝ)]; exact two_mul_sub_mul_choose (by omega) (by omega)
    have hreindex : ∑ r ∈ Finset.Ico (m + 1) (2 * m + 1),
        (((2 * m - 1).choose (r - 1) : ℝ) - ((2 * m - 1).choose r : ℝ)) =
          ∑ i ∈ Finset.range m,
            (((2 * m - 1).choose (m + i) : ℝ) - ((2 * m - 1).choose (m + (i + 1)) : ℝ)) :=
      Finset.sum_bij (fun r _ ↦ r - (m + 1))
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
        (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
        (fun i hi ↦ ⟨m + 1 + i, Finset.mem_Ico.mpr (by
          have := Finset.mem_range.mp hi; omega), by omega⟩)
        (fun r hr ↦ by
          have hr' := Finset.mem_Ico.mp hr
          have h1 : r - 1 = m + (r - (m + 1)) := by omega
          have h2 : r = m + (r - (m + 1) + 1) := by omega
          rw [← h1, ← h2])
    rw [hterm, hreindex, Finset.sum_range_sub' (fun i ↦ ((2 * m - 1).choose (m + i) : ℝ)) m,
      add_zero, show m + m = 2 * m by ring,
      Nat.choose_eq_zero_of_lt (show 2 * m - 1 < 2 * m by omega), Nat.cast_zero, sub_zero]
  have hhalf : 2 * ((2 * m - 1).choose m : ℝ) = ((2 * m).choose m : ℝ) := by
    exact_mod_cast show 2 * (2 * m - 1).choose m = (2 * m).choose m by
      have hsymm : (2 * m - 1).choose (m - 1) = (2 * m - 1).choose m := by
        rw [← Nat.choose_symm (by omega : m - 1 ≤ 2 * m - 1)]; congr 1; omega
      have hpas := Nat.choose_succ_succ (2 * m - 1) (m - 1)
      rw [show (2 * m - 1).succ = 2 * m by omega, show (m - 1).succ = m by omega, hsymm] at hpas
      omega
  rw [hfib, hsplit, htelesc, centralBinomProb_def, show (2 * m) / 2 = m by omega, zpow_neg,
    zpow_natCast]
  calc ((2 : ℝ) ^ (2 * m))⁻¹ * (2 * ((2 * m : ℝ) * ((2 * m - 1).choose m : ℝ)))
    _ = (2 * m : ℝ) * (((2 : ℝ) ^ (2 * m))⁻¹ * (2 * ((2 * m - 1).choose m : ℝ))) := by ring
    _ = (2 * m : ℝ) * (((2 : ℝ) ^ (2 * m))⁻¹ * ((2 * m).choose m : ℝ)) := by rw [hhalf]

/-- Absolute first moment bound for Rademacher sums: for every even $k \ge 2$,
$\mathbb{E}[|S_k|] \le \frac{4}{5}\sqrt{k}$. -/
theorem rademacherSum_abs_expectation_le {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    ∫ ε, |rademacherSum k ε| ∂(Discrepancy.rademacherPiFin k) ≤ (4 / 5 : ℝ) * Real.sqrt k := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hk_even
  have hm : 1 ≤ m := by omega
  rw [rademacherSum_abs_expectation_eq hm]
  have hg := (gautschi_centralBinom (even_two_mul m) (by omega)).2
  have hsqrt : Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) =
      Real.sqrt (2 / Real.pi) / Real.sqrt (2 * m : ℕ) := by
    rw [show 2 / (Real.pi * ((2 * m : ℕ) : ℝ)) = (2 / Real.pi) / ((2 * m : ℕ) : ℝ) by ring,
      Real.sqrt_div (by positivity)]
  calc (2 * m : ℝ) * centralBinomProb (2 * m)
    _ ≤ (2 * m : ℝ) * Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) := by gcongr
    _ = Real.sqrt (2 / Real.pi) * Real.sqrt (2 * m : ℕ) := by
        rw [hsqrt]
        have hne : Real.sqrt (2 * m : ℕ) ≠ 0 := by positivity
        push_cast at hne ⊢; field_simp [hne]; rw [Real.sq_sqrt (by positivity)]
    _ ≤ (4 / 5 : ℝ) * Real.sqrt (2 * m : ℕ) := by gcongr; exact sqrt_two_div_pi_le

/-- Hoeffding's moment generating function bound for Rademacher sums: for all $k \in \mathbb{N}$
and $t \in \mathbb{R}$, $\mathbb{E}[\exp(t S_k / \sqrt{k})] \le \exp(t^2 / 2)$. -/
theorem rademacherSum_mgf_le (k : ℕ) (t : ℝ) :
    ∫ ε, Real.exp (t * rademacherSum k ε / Real.sqrt k) ∂(Discrepancy.rademacherPiFin k) ≤
      Real.exp (t ^ 2 / 2) := by
  cases k with
  | zero =>
    have hfun : (fun ε : Fin 0 → ℝ ↦ Real.exp (t * rademacherSum 0 ε / Real.sqrt (0 : ℕ))) =
        fun _ ↦ (1 : ℝ) := by ext ε; simp [rademacherSum_apply]
    rw [hfun, integral_const, probReal_univ, one_smul]; exact Real.one_le_exp (by positivity)
  | succ m =>
    let v : Fin (m + 1) → Fin 1 → ℝ := fun _ _ ↦ 1
    let k₀ : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hIic : Finset.Iic k₀ = Finset.univ := by
      ext j; simp [Finset.mem_Iic, Fin.le_def, k₀, Nat.le_of_lt_succ j.isLt]
    have hmgf := Discrepancy.mgf_signedPrefixSum_le v k₀ 0 (t / Real.sqrt (m + 1 : ℝ))
    have hlhs : (fun ε : Fin (m + 1) → ℝ ↦
        Real.exp ((t / Real.sqrt (m + 1 : ℝ)) * Discrepancy.signedPrefixSum v k₀ 0 ε)) =
          fun ε ↦ Real.exp (t * rademacherSum (m + 1) ε / Real.sqrt (m + 1 : ℕ)) := by
      ext ε; rw [Discrepancy.signedPrefixSum_apply, rademacherSum_apply, hIic]
      simp only [v, mul_one, Nat.cast_add, Nat.cast_one]; ring_nf
    have hrhs : Discrepancy.prefixVarProxy v k₀ 0 *
        (t / Real.sqrt (m + 1 : ℝ)) ^ 2 / 2 = t ^ 2 / 2 := by
      rw [Discrepancy.prefixVarProxy_def, hIic]
      simp only [v, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one, div_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
      field_simp
    rwa [hlhs, hrhs] at hmgf

/-! ### Section 4: Lower Binomial Tail Bound (Lemma 2.2(c)) -/

private noncomputable def binomCdf (k j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(k : ℤ)) * ∑ i ∈ Finset.range (j + 1), (k.choose i : ℝ)

private lemma one_sub_div_one_add_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 - x) / (1 + x) ≤ Real.exp (-2 * x) := by
  let h : ℝ → ℝ := fun y ↦ (1 - y) * Real.exp (2 * y) - (1 + y)
  have hderiv : ∀ y : ℝ, HasDerivAt h ((1 - 2 * y) * Real.exp (2 * y) - 1) y := fun y ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (0 - 1) y :=
      (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
    have hd2 : HasDerivAt (fun z : ℝ ↦ Real.exp (2 * z)) (2 * Real.exp (2 * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul 2).exp
    convert (hd1.mul hd2).sub (by simpa using (hasDerivAt_id y).const_add 1) using 1; ring
  have hanti : Antitone h :=
    antitone_of_deriv_nonpos (fun y ↦ (hderiv y).differentiableAt) fun y ↦ by
    rw [(hderiv y).deriv]
    have hmul := mul_le_mul_of_nonneg_right
      (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-2 * y) :
        1 - 2 * y ≤ Real.exp (-2 * y)) (Real.exp_pos (2 * y)).le
    rw [← Real.exp_add, show -2 * y + 2 * y = 0 by ring, Real.exp_zero] at hmul; linarith
  have hmul : (1 - x) * Real.exp (2 * x) ≤ 1 + x := by
    have hle := hanti hx
    simp only [h, sub_zero, mul_zero, Real.exp_zero, mul_one, add_zero] at hle; linarith
  rw [div_le_iff₀ (by linarith)]
  calc 1 - x = ((1 - x) * Real.exp (2 * x)) * Real.exp (-2 * x) := by
        rw [mul_assoc, ← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ Real.exp (-2 * x) * (1 + x) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le

private lemma sqrt_one_add_inv_le_one_add {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (1 + 1 / (k : ℝ)) ≤ 1 + 1 / (2 * (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  rw [add_sq, one_pow, add_assoc, add_le_add_iff_left]
  linarith [show 2 * 1 * (1 / (2 * (k : ℝ))) = 1 / (k : ℝ) by field_simp,
    show (0 : ℝ) ≤ (1 / (2 * (k : ℝ))) ^ 2 by positivity]

private lemma two_mul_sum_range_choose_add_central (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, (2 * m).choose i) + (2 * m).choose m = 2 ^ (2 * m) := by
  have hsum := Nat.sum_range_choose (2 * m)
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ 2 * m + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : m < 2 * m + 1)] at hsum
  have hsymm : ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), (2 * m).choose i =
      ∑ i ∈ Finset.range m, (2 * m).choose i :=
    Finset.sum_bij (fun i _ ↦ 2 * m - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
      (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
      (fun i hi ↦ ⟨2 * m - i, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      (fun i hi ↦ (Nat.choose_symm (by have := Finset.mem_Ico.mp hi; omega)).symm)
  rw [hsymm] at hsum; omega

private lemma binomCdf_half_eq (m : ℕ) :
    binomCdf (2 * m) m = (1 + centralBinomProb (2 * m)) / 2 := by
  have hreal : 2 * ∑ i ∈ Finset.range (m + 1), ((2 * m).choose i : ℝ) =
      (2 : ℝ) ^ (2 * m) + ((2 * m).choose m : ℝ) := by
    exact_mod_cast show 2 * ∑ i ∈ Finset.range (m + 1), (2 * m).choose i =
      2 ^ (2 * m) + (2 * m).choose m by
        rw [Finset.sum_range_succ]; linarith [two_mul_sum_range_choose_add_central m]
  rw [binomCdf, centralBinomProb_def, show (2 * m) / 2 = m by omega, zpow_neg, zpow_natCast]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  calc ((2 : ℝ) ^ (2 * m))⁻¹ * ∑ i ∈ Finset.range (m + 1), ((2 * m).choose i : ℝ)
    _ = ((2 : ℝ) ^ (2 * m))⁻¹ *
          (2 * ∑ i ∈ Finset.range (m + 1), ((2 * m).choose i : ℝ)) / 2 := by ring
    _ = (1 + ((2 : ℝ) ^ (2 * m))⁻¹ * ((2 * m).choose m : ℝ)) / 2 := by rw [hreal]; field_simp

private lemma binomCdf_half_sub_one_eq {m : ℕ} (hm : 1 ≤ m) :
    binomCdf (2 * m) (m - 1) = (1 - centralBinomProb (2 * m)) / 2 := by
  have hreal : 2 * ∑ i ∈ Finset.range m, ((2 * m).choose i : ℝ) + ((2 * m).choose m : ℝ) =
      (2 : ℝ) ^ (2 * m) := by exact_mod_cast two_mul_sum_range_choose_add_central m
  rw [binomCdf, show m - 1 + 1 = m by omega, centralBinomProb_def, show (2 * m) / 2 = m by omega,
    zpow_neg, zpow_natCast]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  rw [show ∑ i ∈ Finset.range m, ((2 * m).choose i : ℝ) =
    ((2 : ℝ) ^ (2 * m) - ((2 * m).choose m : ℝ)) / 2 by linarith]
  field_simp

private lemma gautschi_lower_ratio {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    Real.sqrt (2 / (Real.pi * k)) / Real.sqrt (1 + 1 / (k : ℝ)) ≤ centralBinomProb k := by
  have hg := (gautschi_centralBinom hk_even (by omega)).1
  have hkpos : (0 : ℝ) < k := by positivity
  rwa [show Real.sqrt (2 / (Real.pi * k)) / Real.sqrt (1 + 1 / (k : ℝ)) =
      Real.sqrt (2 / (Real.pi * (k + 1))) by
    rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp]

private lemma binomCdf_leftbase_bound {m : ℕ} (hm : 1 ≤ m) :
    binomCdf (2 * m) (m - 1) ≤
      (1 / 2 : ℝ) * Real.exp (-Real.sqrt (2 / (Real.pi * (2 * m : ℕ)))) := by
  set k := 2 * m
  have hk : 2 ≤ k := by omega
  set s := Real.sqrt (2 / (Real.pi * (k : ℝ)))
  have h2 : 1 / (k : ℝ) ≤ s := by
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, one_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_lt_four]
  have hsq : Real.sqrt (1 + 1 / (k : ℝ)) ≤ 1 + s / 2 := by
    linarith [sqrt_one_add_inv_le_one_add hk, show 1 / (2 * (k : ℝ)) = (1 / (k : ℝ)) / 2 by ring]
  have hlb : s / (1 + s / 2) ≤ centralBinomProb k :=
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hsq).trans
      (gautschi_lower_ratio (even_two_mul m) hk)
  have hident : 1 - s / (1 + s / 2) = (1 - s / 2) / (1 + s / 2) := by
    rw [one_sub_div (by positivity : 1 + s / 2 ≠ 0)]; ring_nf
  rw [binomCdf_half_sub_one_eq hm]
  calc (1 - centralBinomProb k) / 2
    _ ≤ (1 - s / (1 + s / 2)) / 2 := by linarith
    _ = (1 / 2 : ℝ) * ((1 - s / 2) / (1 + s / 2)) := by rw [hident]; ring
    _ ≤ (1 / 2 : ℝ) * Real.exp (-2 * (s / 2)) := by
        gcongr; exact one_sub_div_one_add_le_exp (by positivity)
    _ = (1 / 2 : ℝ) * Real.exp (-s) := by ring_nf

private lemma binomCdf_pred_div_choose {k j : ℕ} (hjk : j ≤ k) :
    (∑ i ∈ Finset.range j, (k.choose i : ℝ)) / (k.choose j : ℝ) =
      ∑ r ∈ Finset.Icc 1 j,
        ∏ q ∈ Finset.range r, ((j - q : ℕ) : ℝ) / ((k - j + q + 1 : ℕ) : ℝ) := by
  have hterm : ∀ r ≤ j, ((k.choose (j - r) : ℝ) / (k.choose j : ℝ)) =
      ∏ q ∈ Finset.range r, ((j - q : ℕ) : ℝ) / ((k - j + q + 1 : ℕ) : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.sub_zero, Finset.range_zero, Finset.prod_empty]
      exact div_self (by exact_mod_cast (Nat.choose_pos hjk).ne')
    | succ r ih =>
      obtain ⟨a', ha'⟩ : ∃ a', j - r = a' + 1 := ⟨j - r - 1, by omega⟩
      have hadjR : (k.choose a' : ℝ) / (k.choose (a' + 1) : ℝ) =
          ((a' + 1 : ℕ) : ℝ) / ((k - a' : ℕ) : ℝ) := by
        have hadj' : (k.choose (a' + 1) : ℝ) * ((a' + 1 : ℕ) : ℝ) =
            (k.choose a' : ℝ) * ((k - a' : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq k a'
        have hcp1 : (k.choose (a' + 1) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : a' + 1 ≤ k)).ne'
        have hka : ((k - a' : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k - a' ≠ 0)
        rw [div_eq_div_iff hcp1 hka]; linarith
      rw [Finset.prod_range_succ, ← ih (by omega), show j - (r + 1) = a' by omega,
        show k - j + r + 1 = k - a' by omega, ha', ← hadjR]
      have hca : (k.choose (a' + 1) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : a' + 1 ≤ k)).ne'
      field_simp [hca]
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun i _ ↦ j - i)
    (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
    (fun r hr ↦ ⟨j - r, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      simpa [show j - (j - i) = i by omega] using hterm (j - i) (by omega))

private lemma binomCdf_ratio_le_half_sub_one {k j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ k / 2 - 1) :
    binomCdf k (j - 1) / binomCdf k j ≤
      binomCdf k (k / 2 - 2) / binomCdf k (k / 2 - 1) := by
  set m := k / 2
  have hmono : (∑ i ∈ Finset.range j, (k.choose i : ℝ)) / (k.choose j : ℝ) ≤
      (∑ i ∈ Finset.range (m - 1), (k.choose i : ℝ)) / (k.choose (m - 1) : ℝ) := by
    rw [binomCdf_pred_div_choose (by omega), binomCdf_pred_div_choose (by omega)]
    refine (Finset.sum_le_sum fun r hr ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun q _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hjm)
        fun r _ _ ↦ Finset.prod_nonneg fun q _ ↦ by positivity)
    have hrj := (Finset.mem_Icc.mp hr).2
    exact div_le_div₀ (by positivity)
      (by exact_mod_cast (by omega : j - q ≤ (m - 1) - q))
      (by exact_mod_cast (by omega : 0 < k - (m - 1) + q + 1))
      (by exact_mod_cast (by omega : k - (m - 1) + q + 1 ≤ k - j + q + 1))
  have hfrac : ∀ a : ℕ, 1 ≤ a → a ≤ k →
      binomCdf k (a - 1) / binomCdf k a =
        ((∑ i ∈ Finset.range a, (k.choose i : ℝ)) / (k.choose a : ℝ)) /
          ((∑ i ∈ Finset.range a, (k.choose i : ℝ)) / (k.choose a : ℝ) + 1) := fun a ha1 hak ↦ by
    rw [binomCdf, binomCdf, show a - 1 + 1 = a by omega, Finset.sum_range_succ]
    have hcp : (k.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hak).ne'
    have hne : ∑ i ∈ Finset.range a, (k.choose i : ℝ) + (k.choose a : ℝ) ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).ne'
    field_simp [show (2 : ℝ) ^ (-(k : ℤ)) ≠ 0 by positivity, hcp, hne]
  rw [show m - 2 = m - 1 - 1 by omega, hfrac j hj1 (by omega), hfrac (m - 1) (by omega) (by omega),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma binomCdf_ratio_le {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    binomCdf (2 * m) (j - 1) / binomCdf (2 * m) j ≤
      Real.exp (-2 * Real.sqrt (2 / (Real.pi * (2 * m : ℕ)))) := by
  set k := 2 * m
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hbase := binomCdf_ratio_le_half_sub_one hj1 (by omega : j ≤ k / 2 - 1)
  rw [show k / 2 = m by omega] at hbase
  set c := centralBinomProb k
  set s := Real.sqrt (2 / (Real.pi * (k : ℝ)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_lt_one : s < 1 := by
    rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one (by positivity)]
    have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
    nlinarith
  have hc_lt_one : c < 1 := (show c ≤ s by
    simpa [c, s, k] using (gautschi_centralBinom (even_two_mul m) (by omega)).2).trans_lt hs_lt_one
  have hp : (2 : ℝ) ^ (-(k : ℤ)) * (k.choose (m - 1) : ℝ) = ((k : ℝ) / (k + 2)) * c := by
    have hadj : k.choose m * m = k.choose (m - 1) * (m + 1) := by
      have h := Nat.choose_succ_right_eq k (m - 1)
      rwa [show m - 1 + 1 = m by omega, show k - (m - 1) = m + 1 by omega] at h
    have hadjR : (k.choose (m - 1) : ℝ) = ((k : ℝ) / (k + 2)) * (k.choose m : ℝ) := by
      have h' : (k.choose m : ℝ) * (m : ℝ) = (k.choose (m - 1) : ℝ) * ((m : ℝ) + 1) := by
        exact_mod_cast hadj
      rw [show (k : ℝ) = 2 * (m : ℝ) by exact_mod_cast rfl]
      field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; linarith
    dsimp [c]; rw [centralBinomProb_def, show k / 2 = m by omega, hadjR]; ring
  have hF1 : binomCdf k (m - 1) = (1 - c) / 2 := binomCdf_half_sub_one_eq (by omega)
  have hF2 : binomCdf k (m - 2) = binomCdf k (m - 1) - ((k : ℝ) / (k + 2)) * c := by
    rw [binomCdf, binomCdf, show m - 2 + 1 = m - 1 by omega]
    conv_rhs => rw [show m - 1 + 1 = (m - 1) + 1 by rfl, Finset.sum_range_succ, mul_add]
    rw [hp]; ring
  have hratio_eq : binomCdf k (m - 2) / binomCdf k (m - 1) =
      1 - 2 * (k : ℝ) * c / (((k : ℝ) + 2) * (1 - c)) := by
    rw [hF2, hF1]; field_simp [show (1 : ℝ) - c ≠ 0 by linarith]
  have hsqrt_k : ((k : ℝ) + 2) * Real.sqrt (1 + 1 / (k : ℝ)) ≤ (k : ℝ) + 2 * ((k : ℝ) + 1) * s := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have h1 : ((k : ℝ) + 2) * Real.sqrt (1 + 1 / (k : ℝ)) ≤ (k : ℝ) + 5 / 2 + 1 / (k : ℝ) :=
      (mul_le_mul_of_nonneg_left (sqrt_one_add_inv_le_one_add (by omega)) (by positivity)).trans_eq
        (by field_simp; ring)
    have h2 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    have h3 : (3 : ℝ) ≤ 2 * ((k : ℝ) + 1) * s := by
      have hpi_gt : (3 / 4 : ℝ) < Real.sqrt (2 / Real.pi) := by
        rw [Real.lt_sqrt (by norm_num), div_pow, lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d2]
      have hamgm : 2 * Real.sqrt (k : ℝ) ≤ (k : ℝ) + 1 := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k), sq_nonneg (Real.sqrt (k : ℝ) - 1)]
      have hs_eq : s = Real.sqrt (2 / Real.pi) / Real.sqrt (k : ℝ) := by
        dsimp [s]; rw [show 2 / (Real.pi * (k : ℝ)) = (2 / Real.pi) / (k : ℝ) by ring,
          Real.sqrt_div (by positivity)]
      calc (3 : ℝ) = 2 * (3 / 4) * 2 := by norm_num
        _ ≤ 2 * Real.sqrt (2 / Real.pi) * ((k + 1) / Real.sqrt k) := by
            gcongr; rwa [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        _ = 2 * ((k : ℝ) + 1) * s := by rw [hs_eq]; ring
    linarith
  have hlb : s / Real.sqrt (1 + 1 / (k : ℝ)) ≤ c := gautschi_lower_ratio (even_two_mul m) (by omega)
  have hgt1 : 1 < Real.sqrt (1 + 1 / (k : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [show (0 : ℝ) < 1 / (k : ℝ) by positivity]
  have hden_pos : 0 < Real.sqrt (1 + 1 / (k : ℝ)) - s := by linarith
  have hratio_c : s / (Real.sqrt (1 + 1 / (k : ℝ)) - s) ≤ c / (1 - c) := by
    rw [div_le_div_iff₀ hden_pos (by linarith)]; rw [div_le_iff₀ (by positivity)] at hlb; nlinarith
  have hstep : 2 * s / (1 + s) ≤ 2 * (k : ℝ) * c / (((k : ℝ) + 2) * (1 - c)) := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (k : ℝ) * s) (by positivity)
      (by linarith : ((k : ℝ) + 2) * (Real.sqrt (1 + 1 / (k : ℝ)) - s) ≤ (k : ℝ) * (1 + s))
    have h1' : 2 * s / (1 + s) ≤
        2 * (k : ℝ) * s / (((k : ℝ) + 2) * (Real.sqrt (1 + 1 / (k : ℝ)) - s)) := by
      rwa [show 2 * (k : ℝ) * s / ((k : ℝ) * (1 + s)) = 2 * s / (1 + s) by
        field_simp [hk_pos.ne']] at h1
    have h2 : 2 * (k : ℝ) * s / (((k : ℝ) + 2) * (Real.sqrt (1 + 1 / (k : ℝ)) - s)) ≤
        2 * (k : ℝ) * c / (((k : ℝ) + 2) * (1 - c)) := by
      rw [show 2 * (k : ℝ) * s = (2 * (k : ℝ)) * s by rfl,
        show 2 * (k : ℝ) * c = (2 * (k : ℝ)) * c by rfl, ← div_mul_div_comm, ← div_mul_div_comm]
      exact mul_le_mul_of_nonneg_left hratio_c (by positivity)
    exact h1'.trans h2
  have h1s : 1 - 2 * s / (1 + s) = (1 - s) / (1 + s) := by
    field_simp [show 1 + s ≠ 0 by positivity]; ring
  calc binomCdf k (j - 1) / binomCdf k j
    _ ≤ binomCdf k (m - 2) / binomCdf k (m - 1) := hbase
    _ = 1 - 2 * (k : ℝ) * c / (((k : ℝ) + 2) * (1 - c)) := hratio_eq
    _ ≤ (1 - s) / (1 + s) := by linarith
    _ ≤ Real.exp (-2 * s) := one_sub_div_one_add_le_exp hs_pos.le

private lemma binomCdf_bound {m j : ℕ} (hm : 1 ≤ m) :
    binomCdf (2 * m) j ≤
      (1 / 2 : ℝ) * Real.exp
        (Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) * (2 * (j : ℝ) - 2 * m + 1)) := by
  by_cases hjm : m ≤ j
  · have hle : ∑ i ∈ Finset.range (j + 1), ((2 * m).choose i : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), ((2 * m).choose i : ℝ) +
          ((j - m : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ j + 1)]; gcongr
      calc ∑ i ∈ Finset.Ico (m + 1) (j + 1), ((2 * m).choose i : ℝ)
        _ ≤ ∑ _i ∈ Finset.Ico (m + 1) (j + 1), ((2 * m).choose m : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              exact_mod_cast by
                simpa [show (2 * m) / 2 = m by omega] using Nat.choose_le_middle i (2 * m)
        _ = ((j - m : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := by
            simp [Nat.card_Ico, show j + 1 - (m + 1) = j - m by omega]
    have hc : binomCdf (2 * m) j ≤
        (1 / 2 : ℝ) * (1 + centralBinomProb (2 * m) * (2 * (j : ℝ) - 2 * m + 1)) := by
      calc binomCdf (2 * m) j
        _ ≤ (2 : ℝ) ^ (-((2 * m : ℕ) : ℤ)) * (∑ i ∈ Finset.range (m + 1), ((2 * m).choose i : ℝ) +
              ((j - m : ℕ) : ℝ) * ((2 * m).choose m : ℝ)) := by
            rw [binomCdf]; exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ = binomCdf (2 * m) m + ((j - m : ℕ) : ℝ) * centralBinomProb (2 * m) := by
            rw [binomCdf, centralBinomProb_def, show (2 * m) / 2 = m by omega]; ring
        _ = (1 / 2 : ℝ) * (1 + centralBinomProb (2 * m) * (2 * (j : ℝ) - 2 * m + 1)) := by
            rw [binomCdf_half_eq, Nat.cast_sub hjm]; ring
    have hg := (gautschi_centralBinom (even_two_mul m) (by omega)).2
    have hdiff : 0 ≤ 2 * (j : ℝ) - 2 * m + 1 := by
      linarith [show (m : ℝ) ≤ j by exact_mod_cast hjm]
    have hlin : 1 + centralBinomProb (2 * m) * (2 * (j : ℝ) - 2 * m + 1) ≤
        1 + Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) * (2 * (j : ℝ) - 2 * m + 1) := by gcongr
    have hexp := Real.add_one_le_exp
      (Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) * (2 * (j : ℝ) - 2 * m + 1))
    exact hc.trans (mul_le_mul_of_nonneg_left (hlin.trans (by linarith [hexp])) (by norm_num))
  · have hlt : j < m := lt_of_not_ge hjm
    have hbelow : ∀ r : ℕ, 1 ≤ r → r ≤ m → binomCdf (2 * m) (m - r) ≤
        (1 / 2 : ℝ) * Real.exp
          (-Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) * (2 * (r : ℝ) - 1)) := by
      intro r hr1 hrm
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; rw [Nat.cast_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, mul_one]
          exact binomCdf_leftbase_bound hm
        · have hFpos : 0 < binomCdf (2 * m) (m - r) := by
            rw [binomCdf]
            exact mul_pos (by positivity) (lt_of_lt_of_le (by simp)
              (Finset.single_le_sum (f := fun i ↦ ((2 * m).choose i : ℝ))
                (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos _))))
          have hmul : binomCdf (2 * m) (m - r - 1) ≤
              Real.exp (-2 * Real.sqrt (2 / (Real.pi * (2 * m : ℕ)))) *
                binomCdf (2 * m) (m - r) :=
            (div_le_iff₀ hFpos).mp (binomCdf_ratio_le (m := m) (j := m - r) (by omega) (by omega))
          rw [show m - (r + 1) = m - r - 1 by omega]
          calc binomCdf (2 * m) (m - r - 1)
            _ ≤ Real.exp (-2 * Real.sqrt (2 / (Real.pi * (2 * m : ℕ)))) *
                  ((1 / 2 : ℝ) * Real.exp
                    (-Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) * (2 * (r : ℝ) - 1))) :=
                hmul.trans
                  (mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) (Real.exp_pos _).le)
            _ = (1 / 2 : ℝ) * Real.exp
                  (-Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) * (2 * ((r + 1 : ℕ) : ℝ) - 1)) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
    have hsub := hbelow (m - j) (by omega) (by omega)
    rw [show m - (m - j) = j by omega] at hsub
    rwa [show -Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) * (2 * ((m - j : ℕ) : ℝ) - 1) =
        Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) * (2 * (j : ℝ) - 2 * m + 1) by
      rw [Nat.cast_sub hlt.le]; ring] at hsub

/-- Lower binomial tail bound for Rademacher sums: for every even $k \ge 2$ and every
$t \in \mathbb{R}$, $\mathbb{P}[S_k \le t\sqrt{k} - 1] \le \frac{1}{2}\exp(\sqrt{2/\pi}\,t)$. -/
theorem rademacherSum_lower_tail_le {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) (t : ℝ) :
    (Discrepancy.rademacherPiFin k).real {ε | rademacherSum k ε ≤ t * Real.sqrt k - 1} ≤
      (1 / 2 : ℝ) * Real.exp (Real.sqrt (2 / Real.pi) * t) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hk_even
  have hm : 1 ≤ m := by omega
  by_cases hlt : t * Real.sqrt (2 * m : ℕ) - 1 < -(2 * m : ℝ)
  · classical
    rw [rademacherPiFin_real_eq_card_filter]
    have hempty : (Finset.univ.filter fun b : Fin (2 * m) → Bool ↦
        rademacherSum (2 * m) (Discrepancy.signVecOfBool b) ≤
          t * Real.sqrt (2 * m : ℕ) - 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b _ hle; rw [rademacherSum_signVecOfBool] at hle; push_cast at hlt hle
      linarith [show (0 : ℝ) ≤ (Finset.univ.filter fun j : Fin (2 * m) ↦ b j = true).card by
        positivity]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  · have hge : -(2 * m : ℝ) ≤ t * Real.sqrt (2 * m : ℕ) - 1 := not_lt.mp hlt
    set y : ℝ := (t * Real.sqrt (2 * m : ℕ) - 1 + (2 * m : ℝ)) / 2
    have hy : 0 ≤ y := by dsimp [y]; linarith
    set j : ℕ := min (2 * m) (Nat.floor y)
    have hjy : (j : ℝ) ≤ y :=
      (show (j : ℝ) ≤ (Nat.floor y : ℝ) by exact_mod_cast min_le_right (2 * m) _).trans
        (Nat.floor_le hy)
    have hprob : (Discrepancy.rademacherPiFin (2 * m)).real
        {ε | rademacherSum (2 * m) ε ≤ t * Real.sqrt (2 * m : ℕ) - 1} = binomCdf (2 * m) j := by
      classical
      rw [rademacherPiFin_real_eq_card_filter]
      have hfilt : (Finset.univ.filter fun b : Fin (2 * m) → Bool ↦
          rademacherSum (2 * m) (Discrepancy.signVecOfBool b) ≤
            t * Real.sqrt (2 * m : ℕ) - 1) =
          Finset.univ.filter fun b : Fin (2 * m) → Bool ↦
            rademacherSum (2 * m) (Discrepancy.signVecOfBool b) ≤
              2 * (j : ℝ) - ((2 * m : ℕ) : ℝ) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rademacherSum_signVecOfBool]
        set r := (Finset.univ.filter fun i : Fin (2 * m) ↦ b i = true).card
        have hrk : r ≤ 2 * m := (Finset.card_filter_le _ _).trans_eq (by simp)
        constructor
        · intro h
          have hrfl : r ≤ Nat.floor y := (Nat.le_floor_iff hy).mpr (by
            dsimp [y]; push_cast at h ⊢; linarith)
          have hrj : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_min hrk hrfl
          push_cast; linarith
        · intro h
          have hrj : (r : ℝ) ≤ (j : ℝ) := by push_cast at h; linarith
          have hry : (r : ℝ) ≤ y := hrj.trans hjy
          dsimp [y] at hry; push_cast at hry ⊢; linarith
      have hrhs := rademacherPiFin_real_rademacherSum_le (2 * m) j
      rw [rademacherPiFin_real_eq_card_filter] at hrhs
      calc ((Finset.univ.filter fun b : Fin (2 * m) → Bool ↦
            rademacherSum (2 * m) (Discrepancy.signVecOfBool b) ≤
              t * Real.sqrt (2 * m : ℕ) - 1).card : ℝ) / (2 : ℝ) ^ (2 * m)
        _ = ((Finset.univ.filter fun b : Fin (2 * m) → Bool ↦
              rademacherSum (2 * m) (Discrepancy.signVecOfBool b) ≤
                2 * (j : ℝ) - ((2 * m : ℕ) : ℝ)).card : ℝ) / (2 : ℝ) ^ (2 * m) := by rw [hfilt]
        _ = (∑ i ∈ Finset.range (j + 1), ((2 * m).choose i : ℝ)) / (2 : ℝ) ^ (2 * m) := by
            convert hrhs using 3
        _ = binomCdf (2 * m) j := by rw [binomCdf, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
    rw [hprob]
    have hlin : 2 * (j : ℝ) - 2 * m + 1 ≤ t * Real.sqrt (2 * m : ℕ) := by dsimp [y] at hjy; linarith
    have hsqrt_pos : 0 < Real.sqrt (2 * m : ℕ) := Real.sqrt_pos.mpr (by positivity)
    have hexp_le : Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) * (2 * (j : ℝ) - 2 * m + 1) ≤
        Real.sqrt (2 / Real.pi) * t := by
      rw [show 2 / (Real.pi * ((2 * m : ℕ) : ℝ)) = (2 / Real.pi) / ((2 * m : ℕ) : ℝ) by ring,
        Real.sqrt_div (by positivity)]
      calc Real.sqrt (2 / Real.pi) / Real.sqrt (2 * m : ℕ) * (2 * (j : ℝ) - 2 * m + 1)
        _ ≤ Real.sqrt (2 / Real.pi) / Real.sqrt (2 * m : ℕ) * (t * Real.sqrt (2 * m : ℕ)) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
        _ = Real.sqrt (2 / Real.pi) * t := by field_simp [hsqrt_pos.ne']
    exact (binomCdf_bound hm).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))

/-! ### Section 5: Shifted and Scaled Binomial Tail Bound (Lemma 2.2(d)) -/

private lemma sqrt_delta_eq : Real.sqrt ((2 : ℝ) ^ (-22 : ℤ)) = 1 / 2048 := by
  rw [show (2 : ℝ) ^ (-22 : ℤ) = 1 / 2 ^ 22 by norm_num,
    Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

private lemma scaled_tail_low (k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hlow : u ≤ 1 - (5 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ))) :
    (Discrepancy.rademacherPiFin k).real
      {ε | u + Real.sqrt ((2 : ℝ) ^ (-22 : ℤ) / k) * rademacherSum k ε ≤
        1 + (2 : ℝ) ^ (-22 : ℤ)} ≤
      (1 / 2 : ℝ) * Real.exp (4 * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ)) +
        (1 - u ^ 2) / Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (-22 : ℤ))) := by
  set δ : ℝ := (2 : ℝ) ^ (-22 : ℤ)
  have hprob1 : (Discrepancy.rademacherPiFin k).real
      {ε | u + Real.sqrt (δ / k) * rademacherSum k ε ≤ 1 + δ} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hu_sq : u ^ 2 ≤ (1 - (5 / 2 : ℝ) * Real.sqrt δ) ^ 2 := by
    have hpos_rhs : 0 ≤ 1 - (5 / 2 : ℝ) * Real.sqrt δ := by rw [sqrt_delta_eq]; norm_num
    nlinarith
  have hnum : 4 * Real.sqrt δ < 1 - u ^ 2 := by
    rw [sqrt_delta_eq] at hu_sq ⊢; norm_num at hu_sq; linarith
  have hsqrt2pi : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hlog2 : Real.log 2 < 4 * Real.sqrt δ + (1 - u ^ 2) / Real.sqrt (2 * Real.pi * δ) := by
    have h1 : 4 / 3 < (1 - u ^ 2) / (3 * Real.sqrt δ) := by
      rw [lt_div_iff₀ (by rw [sqrt_delta_eq]; norm_num),
        show (4 / 3 : ℝ) * (3 * Real.sqrt δ) = 4 * Real.sqrt δ by ring]; exact hnum
    have h2 : (1 - u ^ 2) / (3 * Real.sqrt δ) ≤ (1 - u ^ 2) / Real.sqrt (2 * Real.pi * δ) := by
      rw [Real.sqrt_mul (by positivity) δ]
      exact div_le_div_of_nonneg_left (by rw [sqrt_delta_eq] at hnum; linarith) (by positivity)
        (mul_le_mul_of_nonneg_right hsqrt2pi.le (Real.sqrt_nonneg _))
    have h4p : 0 < 4 * Real.sqrt δ := by rw [sqrt_delta_eq]; norm_num
    have hlog2_lt : Real.log 2 < 4 / 3 := by
      linarith [Real.log_two_lt_d9, show (0.6931471808 : ℝ) < 4 / 3 by norm_num]
    exact hlog2_lt.trans (h1.trans_le (h2.trans (le_add_of_nonneg_left h4p.le)))
  have h2lt : (2 : ℝ) < Real.exp (4 * Real.sqrt δ + (1 - u ^ 2) / Real.sqrt (2 * Real.pi * δ)) :=
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ < _ := Real.exp_lt_exp.mpr hlog2
  exact hprob1.trans (by linarith)

private lemma scaled_tail_mid {k : ℕ} (hk_even : Even k) (hk : 2 ^ 24 ≤ k) {u : ℝ}
    (hlow : 1 - (5 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ)) < u)
    (hmid : u ≤ 1 + (5 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ))) :
    (Discrepancy.rademacherPiFin k).real
      {ε | u + Real.sqrt ((2 : ℝ) ^ (-22 : ℤ) / k) * rademacherSum k ε ≤
        1 + (2 : ℝ) ^ (-22 : ℤ)} ≤
      (1 / 2 : ℝ) * Real.exp (4 * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ)) +
        (1 - u ^ 2) / Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (-22 : ℤ))) := by
  set δ : ℝ := (2 : ℝ) ^ (-22 : ℤ)
  have hδ_pos : 0 < δ := by positivity
  have hsqrtδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrtk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hinv_sqrtk : 1 / Real.sqrt k ≤ Real.sqrt δ / 2 := by
    have hk24 : (2 ^ 24 : ℝ) ≤ k := by exact_mod_cast hk
    have hsqrtk_ge : (2 ^ 12 : ℝ) ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by positivity) hk_pos.le]
      linarith [show ((2 ^ 12 : ℝ) ^ 2) = 2 ^ 24 by norm_num]
    rw [sqrt_delta_eq, one_div, inv_le_iff_one_le_mul₀ hsqrtk_pos]
    nlinarith [show (2 ^ 12 : ℝ) = 4096 by norm_num]
  let t : ℝ := (1 + δ - u) / Real.sqrt δ + 1 / Real.sqrt k
  have hevent : {ε : Fin k → ℝ | u + Real.sqrt (δ / k) * rademacherSum k ε ≤ 1 + δ} =
      {ε : Fin k → ℝ | rademacherSum k ε ≤ t * Real.sqrt k - 1} := by
    ext ε; simp only [Set.mem_ofPred_eq]
    have htrhs : t * Real.sqrt k - 1 = (1 + δ - u) * Real.sqrt k / Real.sqrt δ := by
      dsimp only [t]; field_simp [hsqrtδ_pos.ne', hsqrtk_pos.ne']; ring
    rw [Real.sqrt_div hδ_pos.le k, htrhs]
    constructor
    · intro h
      have h' : (Real.sqrt δ / Real.sqrt k) * rademacherSum k ε ≤ 1 + δ - u := by linarith
      calc rademacherSum k ε
        _ = (Real.sqrt k / Real.sqrt δ) * ((Real.sqrt δ / Real.sqrt k) * rademacherSum k ε) := by
            field_simp [hsqrtδ_pos.ne', hsqrtk_pos.ne']
        _ ≤ (Real.sqrt k / Real.sqrt δ) * (1 + δ - u) :=
            mul_le_mul_of_nonneg_left h' (by positivity)
        _ = (1 + δ - u) * Real.sqrt k / Real.sqrt δ := by ring
    · intro h
      have h1 : (Real.sqrt δ / Real.sqrt k) * rademacherSum k ε ≤ 1 + δ - u :=
        (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.sqrt δ / Real.sqrt k)).trans_eq
          (by field_simp [hsqrtδ_pos.ne', hsqrtk_pos.ne'])
      linarith
  have hinv2pi : (Real.sqrt (2 * Real.pi * δ))⁻¹ = Real.sqrt (2 / Real.pi) / (2 * Real.sqrt δ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    field_simp [show Real.sqrt Real.pi ≠ 0 by positivity, show Real.sqrt 2 ≠ 0 by positivity,
      hsqrtδ_pos.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hdiff_eq : Real.sqrt (2 / Real.pi) * t - (1 - u ^ 2) / Real.sqrt (2 * Real.pi * δ) =
      Real.sqrt (2 / Real.pi) * (((1 - u) ^ 2 + 2 * δ) / (2 * Real.sqrt δ) + 1 / Real.sqrt k) := by
    rw [div_eq_mul_inv (1 - u ^ 2), hinv2pi]; dsimp only [t]; field_simp [hsqrtδ_pos.ne']; ring
  have husq : (1 - u) ^ 2 ≤ (25 / 4 : ℝ) * δ := by
    have h3 : (1 - u) ^ 2 ≤ ((5 / 2 : ℝ) * Real.sqrt δ) ^ 2 := by
      nlinarith [show -(5 / 2 : ℝ) * Real.sqrt δ ≤ u - 1 by linarith,
        show u - 1 ≤ (5 / 2 : ℝ) * Real.sqrt δ by linarith]
    rwa [mul_pow, Real.sq_sqrt hδ_pos.le, show ((5 / 2 : ℝ) ^ 2) = 25 / 4 by norm_num] at h3
  have hexp_cmp : Real.sqrt (2 / Real.pi) * t - (1 - u ^ 2) / Real.sqrt (2 * Real.pi * δ) ≤
      4 * Real.sqrt δ := by
    rw [hdiff_eq]
    have hinner : ((1 - u) ^ 2 + 2 * δ) / (2 * Real.sqrt δ) + 1 / Real.sqrt k ≤
        (37 / 8 : ℝ) * Real.sqrt δ := by
      calc ((1 - u) ^ 2 + 2 * δ) / (2 * Real.sqrt δ) + 1 / Real.sqrt k
        _ ≤ ((25 / 4 : ℝ) * δ + 2 * δ) / (2 * Real.sqrt δ) + Real.sqrt δ / 2 := by gcongr
        _ = (37 / 8 : ℝ) * Real.sqrt δ := by
            field_simp [hsqrtδ_pos.ne']; nlinarith [Real.sq_sqrt hδ_pos.le]
    calc Real.sqrt (2 / Real.pi) * (((1 - u) ^ 2 + 2 * δ) / (2 * Real.sqrt δ) + 1 / Real.sqrt k)
      _ ≤ (4 / 5 : ℝ) * ((37 / 8 : ℝ) * Real.sqrt δ) :=
          mul_le_mul sqrt_two_div_pi_le hinner (by positivity) (by norm_num)
      _ ≤ 4 * Real.sqrt δ := by linarith [hsqrtδ_pos]
  rw [hevent]
  exact (rademacherSum_lower_tail_le hk_even (by omega : 2 ≤ k) t).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))

private lemma scaled_tail_high {k : ℕ} (hk_pos : 0 < k) {u : ℝ}
    (hmid : 1 + (5 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ)) < u) :
    (Discrepancy.rademacherPiFin k).real
      {ε | u + Real.sqrt ((2 : ℝ) ^ (-22 : ℤ) / k) * rademacherSum k ε ≤
        1 + (2 : ℝ) ^ (-22 : ℤ)} ≤
      (1 / 2 : ℝ) * Real.exp (4 * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ)) +
        (1 - u ^ 2) / Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (-22 : ℤ))) := by
  set δ : ℝ := (2 : ℝ) ^ (-22 : ℤ)
  have hδ_pos : 0 < δ := by positivity
  have hsqrtδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hk_real : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hsqrtk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_real
  let h : ℝ := (u - 1) / Real.sqrt δ
  have hh : (5 / 2 : ℝ) ≤ h := by dsimp only [h]; rw [le_div_iff₀ hsqrtδ_pos]; linarith
  let s : ℝ := h - Real.sqrt δ
  have hu_eq : u = 1 + h * Real.sqrt δ := by dsimp only [h]; field_simp [hsqrtδ_pos.ne']; ring
  have hevent : {ε : Fin k → ℝ | u + Real.sqrt (δ / k) * rademacherSum k ε ≤ 1 + δ} ⊆
      {ε : Fin k → ℝ | Real.exp (s ^ 2) ≤ Real.exp ((-s) * rademacherSum k ε / Real.sqrt k)} := by
    intro ε hε; simp only [Set.mem_ofPred_eq] at hε ⊢; rw [Real.exp_le_exp]
    rw [Real.sqrt_div hδ_pos.le k, hu_eq] at hε
    have hsqδ : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
    have h1 : (Real.sqrt δ / Real.sqrt k) * rademacherSum k ε ≤ -(s * Real.sqrt δ) := by
      dsimp only [s]; rw [sub_mul, hsqδ]; linarith
    have h2 : rademacherSum k ε / Real.sqrt k ≤ -s := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Real.sqrt δ)⁻¹)
      calc rademacherSum k ε / Real.sqrt k
        _ = (Real.sqrt δ)⁻¹ * ((Real.sqrt δ / Real.sqrt k) * rademacherSum k ε) := by
            field_simp [hsqrtδ_pos.ne', hsqrtk_pos.ne']
        _ ≤ (Real.sqrt δ)⁻¹ * -(s * Real.sqrt δ) := hmul
        _ = -s := by field_simp [hsqrtδ_pos.ne']
    have hs : 0 < s := by dsimp only [s]; rw [sqrt_delta_eq]; linarith
    nlinarith [show (-s) * rademacherSum k ε / Real.sqrt k =
      (-s) * (rademacherSum k ε / Real.sqrt k) by ring]
  let f : (Fin k → ℝ) → ℝ := fun ε ↦ Real.exp ((-s) * rademacherSum k ε / Real.sqrt k)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ε ↦ (Real.exp_pos _).le) (integrable_rademacherPiFin k f) (Real.exp (s ^ 2))
  have hmul_le : Real.exp (s ^ 2) *
      (Discrepancy.rademacherPiFin k).real {ε | Real.exp (s ^ 2) ≤ f ε} ≤ Real.exp (s ^ 2 / 2) :=
    hmarkov.trans ((rademacherSum_mgf_le k (-s)).trans_eq (by ring_nf))
  have hprob_le : (Discrepancy.rademacherPiFin k).real
      {ε | u + Real.sqrt (δ / k) * rademacherSum k ε ≤ 1 + δ} ≤ Real.exp (-(s ^ 2 / 2)) := by
    refine (measureReal_mono hevent).trans ?_
    rw [← le_div_iff₀' (Real.exp_pos (s ^ 2))] at hmul_le
    exact hmul_le.trans_eq (by rw [← Real.exp_sub]; congr 1; ring)
  have hsqrt2pi_ge : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.pi_gt_d2]
  have hquad_eq : (1 - u ^ 2) / Real.sqrt (2 * Real.pi * δ) - Real.log 2 - (-(s ^ 2 / 2)) =
      (1 / 2 - Real.sqrt δ / Real.sqrt (2 * Real.pi)) * h ^ 2 -
        (Real.sqrt (2 / Real.pi) + Real.sqrt δ) * h + (δ / 2 - Real.log 2) := by
    have hquot : 2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      field_simp [show Real.sqrt Real.pi ≠ 0 by positivity, show Real.sqrt 2 ≠ 0 by positivity]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    set sδ := Real.sqrt δ
    have hsqδ : δ = sδ ^ 2 := (Real.sq_sqrt hδ_pos.le).symm
    rw [hu_eq, Real.sqrt_mul (by positivity) δ, ← hquot]; dsimp only [s]
    change (1 - (1 + h * sδ) ^ 2) / (Real.sqrt (2 * Real.pi) * sδ) - Real.log 2 -
        (-((h - sδ) ^ 2 / 2)) = (1 / 2 - sδ / Real.sqrt (2 * Real.pi)) * h ^ 2 -
        (2 / Real.sqrt (2 * Real.pi) + sδ) * h + (δ / 2 - Real.log 2)
    rw [hsqδ]; field_simp [hsqrtδ_pos.ne', show Real.sqrt (2 * Real.pi) ≠ 0 by positivity]; ring
  have hcoef1 : (99 / 200 : ℝ) ≤ 1 / 2 - Real.sqrt δ / Real.sqrt (2 * Real.pi) := by
    have hdiv : Real.sqrt δ / Real.sqrt (2 * Real.pi) ≤ (1 / 2048 : ℝ) / (5 / 2) := by
      rw [sqrt_delta_eq]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt2pi_ge
    linarith
  have hcoef2 : Real.sqrt (2 / Real.pi) + Real.sqrt δ ≤ 81 / 100 := by
    rw [sqrt_delta_eq]; linarith [sqrt_two_div_pi_le]
  have hquad_pos :
      0 ≤ (1 - u ^ 2) / Real.sqrt (2 * Real.pi * δ) - Real.log 2 - (-(s ^ 2 / 2)) := by
    rw [hquad_eq]
    have h2 := mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg h)
    have h1 := mul_le_mul_of_nonneg_right hcoef2 (by linarith : 0 ≤ h)
    have hpoly : (0 : ℝ) ≤ (99 / 200 : ℝ) * h ^ 2 - (81 / 100 : ℝ) * h - 7 / 10 := by nlinarith
    linarith [Real.log_two_lt_d9, show (0.6931471808 : ℝ) < 7 / 10 by norm_num, hδ_pos]
  refine hprob_le.trans ?_
  calc Real.exp (-(s ^ 2 / 2))
    _ ≤ Real.exp (4 * Real.sqrt δ + (1 - u ^ 2) / Real.sqrt (2 * Real.pi * δ) - Real.log 2) :=
        Real.exp_le_exp.mpr ((sub_nonneg.mp hquad_pos).trans (by
          rw [add_sub_assoc]; exact le_add_of_nonneg_left (by positivity)))
    _ = (1 / 2 : ℝ) * Real.exp (4 * Real.sqrt δ + (1 - u ^ 2) / Real.sqrt (2 * Real.pi * δ)) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num)]; ring

/-- Shifted and scaled binomial tail bound: for every even $k \ge 2^{24}$ and $u \ge 0$, letting
$\delta = 2^{-22}$, $\mathbb{P}[u + \sqrt{\delta/k}\,S_k \le 1 + \delta] \le
\frac{1}{2}\exp\left(4\sqrt{\delta} + \frac{1 - u^2}{\sqrt{2\pi\delta}}\right)$. -/
theorem rademacherSum_scaled_tail_le {k : ℕ} (hk_even : Even k) (hk : 2 ^ 24 ≤ k) {u : ℝ}
    (hu : 0 ≤ u) :
    (Discrepancy.rademacherPiFin k).real
      {ε | u + Real.sqrt ((2 : ℝ) ^ (-22 : ℤ) / k) * rademacherSum k ε ≤
        1 + (2 : ℝ) ^ (-22 : ℤ)} ≤
      (1 / 2 : ℝ) * Real.exp (4 * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ)) +
        (1 - u ^ 2) / Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (-22 : ℤ))) := by
  by_cases hlow : u ≤ 1 - (5 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ))
  · exact scaled_tail_low k hu hlow
  · push Not at hlow
    by_cases hmid : u ≤ 1 + (5 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-22 : ℤ))
    · exact scaled_tail_mid hk_even hk hlow hmid
    · push Not at hmid
      exact scaled_tail_high (by omega) hmid

end Papers.arxiv_2609_34471
