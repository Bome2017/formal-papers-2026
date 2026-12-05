module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Subset sums of power values over
   Galois rings", arXiv:2610.28837, https://arxiv.org/abs/2610.28837. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28837.GaloisRing
public import Papers.arxiv_2610_28837.CycleSieve
public import Papers.arxiv_2610_28837.CharacterSums
public import Papers.arxiv_2610_28837.SmallSizeExact

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.PadicValNat

/-!
# Uniform Conductor Bounds, Conductor-Grouped Error Inequality, and Size Comparisons

This module defines the uniform conductor bounds $B_r$, proves that they majorize the complete
and twisted power-value character sums $S(\psi)$ and $S_i(\psi)$ over
$\mathrm{GR}(p^m, p^{mf})$, develops their field ($m = 1$) and unit-only ($m \le d$)
specializations, defines the conductor cycle coefficients $C_c(n)$ and proves the
conductor-grouped error inequality for subset sums $N_P(n, b)$ (together with its length-two
specialization), introduces the nonnegative relative-error majorant $\mathcal{M}_n(q)$ satisfying
$\rho_n(q) \le \mathcal{M}_n(q)$, and establishes the remaining uniform upper bounds on $A_r$ and
$B_r$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_28837.conductorBound`,
  `Papers.arxiv_2610_28837.norm_powerCharSum_le_conductorBound`,
  `Papers.arxiv_2610_28837.norm_twistedPowerCharSum_le_conductorBound`: uniform conductor
  bounds $B_r$ and modulus bounds $|S(\psi)| \le B_{c(\psi)}$ and $|S_i(\psi)| \le B_{r_i(c)}$.
- `Papers.arxiv_2610_28837.maxLayerIndex_eq_zero_of_le`,
  `Papers.arxiv_2610_28837.numPowerValues_of_le_exp`,
  `Papers.arxiv_2610_28837.fullLayerSum_eq_zero_of_le_exp`,
  `Papers.arxiv_2610_28837.conductorBound_one_of_le_exp`,
  `Papers.arxiv_2610_28837.conductorBound_eq_zero_of_two_le_of_le_exp`,
  `Papers.arxiv_2610_28837.conductorBound_field_one`: field ($m = 1$) and unit-only ($m \le d$)
  specializations of $J$, $N$, $A_r$, and $B_r$.
- `Papers.arxiv_2610_28837.conductorCycleCoeff`,
  `Papers.arxiv_2610_28837.conductorCycleCoeff_eq_sum_cyclePartitions`,
  `Papers.arxiv_2610_28837.conductorCycleCoeff_of_lt_prime`,
  `Papers.arxiv_2610_28837.norm_coeff_charGenSeries_le`: cycle coefficients $C_c(n)$,
  cycle-partition expansion, rising-factorial evaluation for $n < p$, and coefficient majorant
  $|[z^n] F_\psi(z)| \le C_{c(\psi)}(n)$.
- `Papers.arxiv_2610_28837.abs_subsetSumCount_sub_mainTerm_le`,
  `Papers.arxiv_2610_28837.abs_subsetSumCount_sub_mainTerm_le_length_two`: conductor-grouped
  finite error inequality for $N_P(n, b)$ and its explicit length-two form.
- `Papers.arxiv_2610_28837.errorMajorant`,
  `Papers.arxiv_2610_28837.uniformRelError_le_errorMajorant`,
  `Papers.arxiv_2610_28837.fullLayerSum_le`,
  `Papers.arxiv_2610_28837.conductorBound_le_mul_sqrt`,
  `Papers.arxiv_2610_28837.conductorBound_le_rpow`,
  `Papers.arxiv_2610_28837.conductorBound_le_of_subgroupIndex_eq_one`: nonnegative relative
  error majorant $\mathcal{M}_n(q)$, comparison $\rho_n(q) \le \mathcal{M}_n(q)$, and uniform
  size bounds $A_r \le q^{m - r} / g$, $B_r \le 2 q^{m - r + 1 / 2}$, and $B_r \le 2 q^{m - r}$
  when $g = 1$.

## Source correspondence

`manuscript.tex` (`arXiv:2610.28837`):
- Section 4.2 (`\eqref{eq:B}`, `\eqref{eq:twistbound}`, field and unit-only specializations):
  `conductorBound`, `conductorBound_def`, `conductorBound_zero`, `conductorBound_of_pos`,
  `conductorBound_nonneg`, `norm_powerCharSum_le_conductorBound`,
  `norm_twistedPowerCharSum_le_conductorBound`, `maxLayerIndex_eq_zero_of_le`,
  `numPowerValues_of_le_exp`, `fullLayerSum_eq_zero_of_le_exp`,
  `conductorBound_one_of_le_exp`, `conductorBound_eq_zero_of_two_le_of_le_exp`,
  `conductorBound_field_one`.
- Section 5 (`\eqref{eq:C}`, `\eqref{eq:majorant}`, Theorem 3 ,
  `\eqref{eq:error}`): `conductorCycleCoeff`, `conductorCycleCoeff_def`,
  `conductorCycleCoeff_zero`, `conductorCycleCoeff_nonneg`, `norm_coeff_charGenSeries_le`,
  `abs_subsetSumCount_sub_mainTerm_le`.
- Appendix A:
  `abs_subsetSumCount_sub_mainTerm_le_length_two`.
- Section 6 (`\eqref{eq:M}`, `\eqref{eq:cycles}`, rising-factorial formula for $p > n$,
  Lemma 4 ): `errorMajorant`, `errorMajorant_def`, `errorMajorant_nonneg`,
  `uniformRelError_le_errorMajorant`, `conductorCycleCoeff_eq_sum_cyclePartitions`,
  `conductorCycleCoeff_of_lt_prime`, `fullLayerSum_le`, `conductorBound_le_mul_sqrt`,
  `conductorBound_le_rpow`, `conductorBound_le_of_subgroupIndex_eq_one`.

## Formalization Notes

None.
-/

public section

open scoped Finset
open scoped Papers.arxiv_2610_28837

namespace Papers.arxiv_2610_28837

/-! ### 1. Uniform conductor bounds and field/unit-only specializations -/

/-- Uniform conductor bound $B_r$ for power-value character sums over $\mathrm{GR}(p^m, p^{mf})$:
$B_0 = N$ and $B_r = A_r + \mathbf{1}_{d \mid (r - 1)} q^{m - r} K_H$ for $r \ge 1$. -/
noncomputable def conductorBound (p : ℕ) [Fact p.Prime] (m f d r : ℕ) : ℝ :=
  if r = 0 then (numPowerValues p m f d : ℝ)
  else fullLayerSum p m f d r +
    if d ∣ (r - 1) then ((p ^ f : ℝ) ^ (m - r)) * fieldSubgroupBound p f d else 0

/-- Explicit unfolding of `conductorBound p m f d r`. -/
theorem conductorBound_def (p : ℕ) [Fact p.Prime] (m f d r : ℕ) :
    conductorBound p m f d r =
      if r = 0 then (numPowerValues p m f d : ℝ)
      else fullLayerSum p m f d r +
        if d ∣ (r - 1) then ((p ^ f : ℝ) ^ (m - r)) * fieldSubgroupBound p f d else 0 := by rfl

/-- At conductor `0`, `conductorBound p m f d 0` equals `(numPowerValues p m f d : ℝ)`. -/
@[simp, grind =]
theorem conductorBound_zero (p : ℕ) [Fact p.Prime] (m f d : ℕ) :
    conductorBound p m f d 0 = (numPowerValues p m f d : ℝ) := by
  rw [conductorBound_def]
  simp

/-- At any positive conductor `r ≥ 1`,
`conductorBound p m f d r = A_r + 1_{d ∣ (r - 1)} * q ^ (m - r) * K_H`. -/
theorem conductorBound_of_pos {p m f d r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) :
    conductorBound p m f d r =
      fullLayerSum p m f d r +
        if d ∣ (r - 1) then ((p ^ f : ℝ) ^ (m - r)) * fieldSubgroupBound p f d else 0 := by
  rw [conductorBound_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Whenever `1 ≤ d`, `conductorBound p m f d r` is nonnegative. -/
theorem conductorBound_nonneg {p m f d r : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    0 ≤ conductorBound p m f d r := by
  rw [conductorBound_def]
  split_ifs
  · exact Nat.cast_nonneg _
  · have hA : 0 ≤ fullLayerSum p m f d r := by rw [fullLayerSum_def]; exact Nat.cast_nonneg _
    have hK : 0 ≤ fieldSubgroupBound p f d := (fieldSubgroupBound_pos hd).le
    have hpow : 0 ≤ ((p ^ f : ℝ) ^ (m - r)) := by positivity
    exact add_nonneg hA (mul_nonneg hpow hK)
  · rw [add_zero, fullLayerSum_def]
    exact Nat.cast_nonneg _

/-- Uniform conductor bound $|S(\psi)| \le B_{c(\psi)}$ on the complete power-value character sum
over `GaloisRing p m f`. -/
theorem norm_powerCharSum_le_conductorBound {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (ψ : AddChar (GaloisRing p m f) ℂ) :
    ‖powerCharSum p m f d ψ‖ ≤ conductorBound p m f d (conductor ψ) := by
  rw [powerCharSum_eq hm hf hd hpd ψ, conductorBound_def]
  by_cases hr0 : conductor ψ = 0
  · simp [hr0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim)]
    have hA_norm : ‖(fullLayerSumNat p m f d (conductor ψ) : ℂ)‖ =
        fullLayerSum p m f d (conductor ψ) := by
      rw [Complex.norm_natCast, fullLayerSum_def]
    refine (norm_add_le _ _).trans ?_
    rw [hA_norm]
    gcongr
    split_ifs with hdvd
    · rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      have hpow_nn : 0 ≤ ((p ^ f : ℝ) ^ (m - conductor ψ)) := by positivity
      exact mul_le_mul_of_nonneg_left
        (norm_subgroupCharSum_le hf (by omega) (inducedFieldChar_ne_one (Nat.pos_of_ne_zero hr0)))
        hpow_nn
    · simp

/-- Uniform bound $|S_i(\psi)| \le B_{\max\{c(\psi) - v_p(i), 0\}}$ on the twisted power-value
character sum for any positive integer `i ≥ 1`. -/
theorem norm_twistedPowerCharSum_le_conductorBound {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (ψ : AddChar (GaloisRing p m f) ℂ) {i : ℕ} (hi : 1 ≤ i) :
    ‖twistedPowerCharSum p m f d ψ i‖ ≤
      conductorBound p m f d (conductor ψ - padicValNat p i) := by
  rw [twistedPowerCharSum_eq_powerCharSum_mulShift, ← conductor_mulShift_natCast ψ hi]
  exact norm_powerCharSum_le_conductorBound hm hf hd hpd _

/-- In the unit-only regime $1 \le m \le d$, the maximal valuation-layer index `maxLayerIndex m d`
equals `0`. -/
theorem maxLayerIndex_eq_zero_of_le {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    maxLayerIndex m d = 0 := by
  rw [maxLayerIndex_def]
  exact Nat.div_eq_of_lt (by omega)

/-- In the unit-only regime $1 \le m \le d$, the set $P$ consists solely of power units and has
cardinality $\frac{p^f - 1}{g} (p^f)^{m - 1}$. -/
theorem numPowerValues_of_le_exp {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hmd : m ≤ d) (hpd : ¬ p ∣ d) :
    numPowerValues p m f d = ((p ^ f - 1) / subgroupIndex p f d) * (p ^ f) ^ (m - 1) := by
  rw [numPowerValues_eq_sum hm hf hd hpd, maxLayerIndex_eq_zero_of_le hm hmd,
    Finset.Icc_self, Finset.sum_singleton, zero_mul, Nat.sub_zero]

/-- In the unit-only regime $1 \le m \le d$, the cumulative full-layer sum $A_r$ vanishes for
every positive conductor $r \ge 1$. -/
theorem fullLayerSum_eq_zero_of_le_exp {p m f d r : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hmd : m ≤ d) (hr : 1 ≤ r) : fullLayerSum p m f d r = 0 := by
  have hmax : maxLayerIndex m d = 0 := maxLayerIndex_eq_zero_of_le hm hmd
  have hceil_pos : 1 ≤ (r + d - 1) / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  rw [fullLayerSum_def, fullLayerSumNat_def, hmax, Finset.Icc_eq_empty (by omega),
    Finset.sum_empty, mul_zero, Nat.cast_zero]

/-- In the unit-only regime $1 \le m \le d$ with $d \ge 2$,
`conductorBound p m f d 1 = ((p ^ f : ℝ) ^ (m - 1)) * fieldSubgroupBound p f d`. -/
theorem conductorBound_one_of_le_exp {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hd : 2 ≤ d) (hmd : m ≤ d) :
    conductorBound p m f d 1 = ((p ^ f : ℝ) ^ (m - 1)) * fieldSubgroupBound p f d := by
  rw [conductorBound_of_pos le_rfl, fullLayerSum_eq_zero_of_le_exp hm (by omega) hmd le_rfl,
    zero_add, Nat.sub_self, ite_eq_left_iff.mpr (fun h ↦ (h (dvd_zero d)).elim)]

/-- In the unit-only regime $1 \le m \le d$ with $d \ge 2$, `conductorBound p m f d r = 0` for
every conductor `r` with `2 ≤ r ≤ m`. -/
theorem conductorBound_eq_zero_of_two_le_of_le_exp {p m f d r : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hd : 2 ≤ d) (hmd : m ≤ d) (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    conductorBound p m f d r = 0 := by
  rw [conductorBound_of_pos (by omega),
    fullLayerSum_eq_zero_of_le_exp hm (by omega) hmd (by omega), zero_add]
  have hndvd : ¬ d ∣ (r - 1) := by
    intro h
    have hle : d ≤ r - 1 := Nat.le_of_dvd (by omega) h
    omega
  exact ite_eq_right_iff.mpr fun h ↦ (hndvd h).elim

/-- In the finite-field case $m = 1$ with $d \ge 2$,
`conductorBound p 1 f d 1 = fieldSubgroupBound p f d`. -/
theorem conductorBound_field_one {p f d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    conductorBound p 1 f d 1 = fieldSubgroupBound p f d := by
  rw [conductorBound_one_of_le_exp le_rfl hd (by omega)]
  simp

/-! ### 2. Cycle coefficients and conductor-grouped error inequality -/

/-- Nonnegative cycle coefficient
$C_c(n) = [z^n] \exp\bigl(\sum_{i=1}^n \frac{B_{\max\{c - v_p(i), 0\}}}{i} z^i\bigr)$
associated to conductor $c$ and subset size $n$. -/
noncomputable def conductorCycleCoeff (p : ℕ) [Fact p.Prime] (m f d c n : ℕ) : ℝ :=
  PowerSeries.coeff n (expCycleSeries n (fun i ↦ conductorBound p m f d (c - padicValNat p i)))

/-- Explicit unfolding of `conductorCycleCoeff p m f d c n`. -/
theorem conductorCycleCoeff_def (p : ℕ) [Fact p.Prime] (m f d c n : ℕ) :
    conductorCycleCoeff p m f d c n =
      PowerSeries.coeff n
        (expCycleSeries n (fun i ↦ conductorBound p m f d (c - padicValNat p i))) := by rfl

/-- At subset size `0`, `conductorCycleCoeff p m f d c 0 = 1`. -/
@[simp, grind =]
theorem conductorCycleCoeff_zero (p : ℕ) [Fact p.Prime] (m f d c : ℕ) :
    conductorCycleCoeff p m f d c 0 = 1 := by
  rw [conductorCycleCoeff_def, coeff_zero_expCycleSeries]

/-- Whenever `1 ≤ d`, `conductorCycleCoeff p m f d c n` is nonnegative. -/
theorem conductorCycleCoeff_nonneg {p m f d c n : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    0 ≤ conductorCycleCoeff p m f d c n := by
  rw [conductorCycleCoeff_def]
  exact coeff_expCycleSeries_nonneg fun _ _ ↦ conductorBound_nonneg hd

/-- Finite cycle-partition expansion of `conductorCycleCoeff p m f d c n` over
`cyclePartitions n`. -/
theorem conductorCycleCoeff_eq_sum_cyclePartitions (p : ℕ) [Fact p.Prime] (m f d c n : ℕ) :
    conductorCycleCoeff p m f d c n = ∑ k ∈ cyclePartitions n, ∏ j : Fin n,
      (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k j /
        (((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ)) := by
  rw [conductorCycleCoeff_def, coeff_expCycleSeries_real_eq_sum_cyclePartitions]

/-- When `n < p`, every cycle length $1 \le i \le n$ has $v_p(i) = 0$, so
`conductorCycleCoeff p m f d c n` evaluates to the rising-factorial quotient
$\frac{B_c (B_c + 1) \cdots (B_c + n - 1)}{n!}$. -/
theorem conductorCycleCoeff_of_lt_prime {p m f d c n : ℕ} [Fact p.Prime] (hnp : n < p) :
    conductorCycleCoeff p m f d c n =
      (∏ j ∈ Finset.range n, (conductorBound p m f d c + (j : ℝ))) / (n.factorial : ℝ) := by
  rw [conductorCycleCoeff_def]
  have hser : expCycleSeries n (fun i ↦ conductorBound p m f d (c - padicValNat p i)) =
      expCycleSeries n (fun _ ↦ conductorBound p m f d c) := by
    rw [expCycleSeries_real_eq, expCycleSeries_real_eq]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    have hndvd : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt hi1 (lt_of_le_of_lt hin hnp)
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd, Nat.sub_zero]
  rw [hser, coeff_expCycleSeries_const]

/-- Coefficient majorant $|[z^n] F_\psi(z)| \le C_{c(\psi)}(n)$ for every additive character
$\psi$ of `GaloisRing p m f`. -/
theorem norm_coeff_charGenSeries_le {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (ψ : AddChar (GaloisRing p m f) ℂ) (n : ℕ) :
    ‖PowerSeries.coeff n (charGenSeries p m f d ψ)‖ ≤
      conductorCycleCoeff p m f d (conductor ψ) n := by
  rw [charGenSeries_def, conductorCycleCoeff_def]
  refine norm_coeff_prodOneAddSeries_le fun i hi ↦ ?_
  have hsum : (∑ y ∈ powerValues p m f d, ψ y ^ i) = twistedPowerCharSum p m f d ψ i := by
    rw [twistedPowerCharSum_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  rw [hsum]
  exact norm_twistedPowerCharSum_le_conductorBound hm hf hd hpd ψ (Finset.mem_Icc.mp hi).1

/-- Every value of an additive character on `GaloisRing p m f` has complex modulus `1`. -/
private lemma norm_addChar_apply_eq_one {p m f : ℕ} [hp : Fact p.Prime]
    (ψ : AddChar (GaloisRing p m f) ℂ) (x : GaloisRing p m f) : ‖ψ x‖ = 1 := by
  have hpow : ψ x ^ (p ^ m) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow, p_pow_length_eq_zero, zero_mul,
      ψ.map_zero_eq_one]
  have hnorm_pow : ‖ψ x‖ ^ (p ^ m) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg (ψ x)) (pow_ne_zero m hp.out.ne_zero)).mp hnorm_pow

/-- Conductor-grouped finite error inequality for subset sums of $d$-th power values over
$\mathrm{GR}(p^m, p^{mf})$: for every target $b \in R$ and integer $n \ge 0$,
$\left|N_P(n, b) - q^{-m} \binom{N}{n}\right| \le q^{-m} \sum_{c=1}^m (q^c - q^{c-1}) C_c(n)$. -/
theorem abs_subsetSumCount_sub_mainTerm_le {p m f d : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (n : ℕ) (b : GaloisRing p m f) :
    |(subsetSumCount p m f d n b : ℝ) -
        ((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)| ≤
      ((p ^ f : ℝ) ^ m)⁻¹ * ∑ c ∈ Finset.Icc 1 m,
        (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n := by
  classical
  let D : ℝ := (subsetSumCount p m f d n b : ℝ) -
    ((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)
  let S_ne : Finset (AddChar (GaloisRing p m f) ℂ) :=
    (Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | ψ ≠ 1}).toFinset
  have hD_complex : (D : ℂ) = (((p ^ f : ℂ) ^ m)⁻¹) *
      ∑ ψ ∈ S_ne, ψ (-b) * PowerSeries.coeff n (charGenSeries p m f d ψ) := by
    simpa [D, S_ne] using subsetSumCount_sub_mainTerm_eq hf d n b
  have hqm_nn : 0 ≤ ((p ^ f : ℝ) ^ m)⁻¹ := by positivity
  have hnorm_qm : ‖(((p ^ f : ℂ) ^ m)⁻¹)‖ = ((p ^ f : ℝ) ^ m)⁻¹ := by
    rw [norm_inv, norm_pow, norm_pow, Complex.norm_natCast]
  have hnorm_le : |D| ≤ ((p ^ f : ℝ) ^ m)⁻¹ *
      ∑ ψ ∈ S_ne, conductorCycleCoeff p m f d (conductor ψ) n := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hD_complex, norm_mul, hnorm_qm]
    refine mul_le_mul_of_nonneg_left ?_ hqm_nn
    refine (norm_sum_le S_ne _).trans (Finset.sum_le_sum fun ψ _ ↦ ?_)
    rw [norm_mul, norm_addChar_apply_eq_one ψ (-b), one_mul]
    exact norm_coeff_charGenSeries_le hm hf hd hpd ψ n
  have hgroup : (∑ ψ ∈ S_ne, conductorCycleCoeff p m f d (conductor ψ) n) =
      ∑ c ∈ Finset.Icc 1 m,
        (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n := by
    have hmaps : ∀ ψ ∈ S_ne, conductor ψ ∈ Finset.Icc 1 m := by
      intro ψ hψ
      have hne : ψ ≠ 1 := (Set.Finite.mem_toFinset _).mp hψ
      have hc0 : conductor ψ ≠ 0 := fun h0 ↦ hne (conductor_eq_zero_iff.mp h0)
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hc0, conductor_le_length ψ⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rcases Finset.mem_Icc.mp hc with ⟨hc1, hcm⟩
    have hconst : (∑ ψ ∈ S_ne.filter (fun ψ ↦ conductor ψ = c),
        conductorCycleCoeff p m f d (conductor ψ) n) =
        (#(S_ne.filter (fun ψ ↦ conductor ψ = c)) : ℝ) * conductorCycleCoeff p m f d c n := by
      have hcongr : (∑ ψ ∈ S_ne.filter (fun ψ ↦ conductor ψ = c),
          conductorCycleCoeff p m f d (conductor ψ) n) =
          ∑ _ ∈ S_ne.filter (fun ψ ↦ conductor ψ = c), conductorCycleCoeff p m f d c n :=
        Finset.sum_congr rfl fun ψ hψ ↦ by rw [(Finset.mem_filter.mp hψ).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq : S_ne.filter (fun ψ ↦ conductor ψ = c) =
        (Set.toFinite {ψ : AddChar (GaloisRing p m f) ℂ | conductor ψ = c}).toFinset := by
      ext ψ
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S_ne]
      exact ⟨And.right, fun h ↦ ⟨fun h1 ↦ by
        have h0 : conductor ψ = 0 := conductor_eq_zero_iff.mpr h1
        omega, h⟩⟩
    have hpow_le : (p ^ f) ^ (c - 1) ≤ (p ^ f) ^ c :=
      Nat.pow_le_pow_right (pow_pos hp.out.pos f) (Nat.sub_le c 1)
    rw [hconst, hfilt_eq, card_conductor_eq hf hc1 hcm, Nat.cast_sub hpow_le]
    push_cast
    rfl
  simpa [D, hgroup] using hnorm_le

/-- Explicit length-two ($m = 2$) conductor-grouped error inequality:
$\left|N_P(n, b) - q^{-2} \binom{N}{n}\right|
  \le q^{-2} \bigl((q - 1) C_1(n) + (q^2 - q) C_2(n)\bigr)$. -/
theorem abs_subsetSumCount_sub_mainTerm_le_length_two {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (n : ℕ) (b : GaloisRing p 2 f) :
    |(subsetSumCount p 2 f d n b : ℝ) -
        ((p ^ f : ℝ) ^ 2)⁻¹ * ((numPowerValues p 2 f d).choose n : ℝ)| ≤
      ((p ^ f : ℝ) ^ 2)⁻¹ *
        (((p ^ f : ℝ) - 1) * conductorCycleCoeff p 2 f d 1 n +
          (((p ^ f : ℝ) ^ 2) - (p ^ f : ℝ)) * conductorCycleCoeff p 2 f d 2 n) := by
  have h := abs_subsetSumCount_sub_mainTerm_le (p := p) (m := 2) (by omega) hf hd hpd n b
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at h
  simpa using h

/-! ### 3. Relative-error majorant and uniform size bounds on $A_r$ and $B_r$ -/

/-- Nonnegative relative-error majorant
$\mathcal{M}_n(q) = \frac{\sum_{c=1}^m (q^c - q^{c-1}) C_c(n)}{\binom{N}{n}}$. -/
noncomputable def errorMajorant (p : ℕ) [Fact p.Prime] (m f d n : ℕ) : ℝ :=
  (∑ c ∈ Finset.Icc 1 m,
    (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n) /
    ((numPowerValues p m f d).choose n : ℝ)

/-- Explicit unfolding of `errorMajorant p m f d n`. -/
theorem errorMajorant_def (p : ℕ) [Fact p.Prime] (m f d n : ℕ) :
    errorMajorant p m f d n =
      (∑ c ∈ Finset.Icc 1 m,
        (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n) /
        ((numPowerValues p m f d).choose n : ℝ) := by rfl

/-- Whenever `1 ≤ d`, `errorMajorant p m f d n` is nonnegative. -/
theorem errorMajorant_nonneg {p m f d n : ℕ} [hp : Fact p.Prime] (hd : 1 ≤ d) :
    0 ≤ errorMajorant p m f d n := by
  rw [errorMajorant_def]
  refine div_nonneg (Finset.sum_nonneg fun c _ ↦ ?_) (Nat.cast_nonneg _)
  have hq1 : (1 : ℝ) ≤ (p ^ f : ℝ) := by
    exact_mod_cast Nat.one_le_pow f p hp.out.pos
  have hdiff : 0 ≤ ((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1)) :=
    sub_nonneg.mpr (pow_le_pow_right₀ hq1 (Nat.sub_le c 1))
  exact mul_nonneg hdiff (conductorCycleCoeff_nonneg hd)

/-- Uniform relative-error comparison $\rho_n(q) \le \mathcal{M}_n(q)$ for `n ≤ N`. -/
theorem uniformRelError_le_errorMajorant {p m f d n : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (hn : n ≤ numPowerValues p m f d) :
    uniformRelError p m f d n ≤ errorMajorant p m f d n := by
  rw [uniformRelError_le_iff]
  intro b
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) ^ m := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    positivity
  have hch_pos : (0 : ℝ) < ((numPowerValues p m f d).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hmain_pos : (0 : ℝ) < ((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ) :=
    mul_pos (inv_pos.mpr hq_pos) hch_pos
  have hbound := abs_subsetSumCount_sub_mainTerm_le hm hf hd hpd n b
  rw [div_sub_one hmain_pos.ne', abs_div, abs_of_pos hmain_pos, errorMajorant_def]
  calc
    |(subsetSumCount p m f d n b : ℝ) -
        ((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)| /
      (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ))
      ≤ (((p ^ f : ℝ) ^ m)⁻¹ * ∑ c ∈ Finset.Icc 1 m,
          (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n) /
        (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)) :=
        div_le_div_of_nonneg_right hbound hmain_pos.le
    _ = (∑ c ∈ Finset.Icc 1 m,
          (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n) /
        ((numPowerValues p m f d).choose n : ℝ) :=
        mul_div_mul_left _ _ (inv_ne_zero hq_pos.ne')

/-- Uniform upper bound $A_r \le \frac{q^{m - r}}{g}$ on the cumulative full-layer sum. -/
theorem fullLayerSum_le {p m f d r : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) :
    fullLayerSum p m f d r ≤ ((p ^ f : ℝ) ^ (m - r)) / (subgroupIndex p f d : ℝ) := by
  have hq_ge : (2 : ℝ) ≤ (p ^ f : ℝ) := by
    exact_mod_cast le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hg_pos : (0 : ℝ) < subgroupIndex p f d := Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  let a := (r + d - 1) / d
  let J := maxLayerIndex m d
  by_cases haJ : a ≤ J
  · have hrad : r ≤ a * d := (le_mul_iff_ceil_div_le (by omega)).mpr le_rfl
    have had_lt : a * d < m := mul_lt_length_of_le_maxLayerIndex hm (by omega) haJ
    let m' := m - a * d
    have hm'_pos : 1 ≤ m' := by omega
    have hm'_le : m' ≤ m - r := by omega
    have hcast : (((p ^ f - 1) / subgroupIndex p f d : ℕ) : ℝ) =
        ((p ^ f : ℝ) - 1) / subgroupIndex p f d := by
      rw [Nat.cast_div (subgroupIndex_dvd_sub_one p f d) hg_pos.ne',
        Nat.cast_sub (by exact_mod_cast le_trans (by norm_num : (1 : ℝ) ≤ 2) hq_ge),
        Nat.cast_pow, Nat.cast_one]
    have hreindex :
        (∑ j ∈ Finset.Icc a J, (((p ^ f) ^ (m - j * d - 1) : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (J - a + 1), (((p ^ f) ^ (m' - k * d - 1) : ℕ) : ℝ) := by
      refine Finset.sum_bij' (fun j _ ↦ j - a) (fun k _ ↦ a + k) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j hj; exact Nat.add_sub_cancel' (Finset.mem_Icc.mp hj).1
      · intro k _; exact Nat.add_sub_cancel_left a k
      · intro j hj
        have hja : a ≤ j := (Finset.mem_Icc.mp hj).1
        have hexp : m - j * d - 1 = m' - (j - a) * d - 1 := by
          have hmul : (j - a) * d + a * d = j * d := by
            rw [← add_mul, Nat.sub_add_cancel hja]
          omega
        rw [hexp]
    have hsum_eq :
        (∑ j ∈ Finset.Icc a J, (((p ^ f) ^ (m - j * d - 1) : ℕ) : ℝ)) =
        (p ^ f : ℝ) ^ (m' - 1) *
          ∑ k ∈ Finset.range (J - a + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ k := by
      rw [hreindex, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : a + k ≤ J := by rw [Finset.mem_range] at hk; omega
      have hlt : (a + k) * d < m := mul_lt_length_of_le_maxLayerIndex hm (by omega) hk_le
      have hsplit : m' - 1 = (m' - k * d - 1) + d * k := by
        have hmul : (a + k) * d = a * d + k * d := add_mul a k d
        rw [mul_comm d k]
        omega
      calc
        (((p ^ f) ^ (m' - k * d - 1) : ℕ) : ℝ) = (p ^ f : ℝ) ^ (m' - k * d - 1) := by
          push_cast; rfl
        _ = (p ^ f : ℝ) ^ (m' - k * d - 1) *
              (((p ^ f : ℝ) ^ (d * k)) * (((p ^ f : ℝ) ^ (d * k))⁻¹)) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hq_pos.ne'), mul_one]
        _ = ((p ^ f : ℝ) ^ (m' - k * d - 1) * (p ^ f : ℝ) ^ (d * k)) *
              ((((p ^ f : ℝ) ^ d)⁻¹) ^ k) := by
            rw [← mul_assoc, pow_mul, inv_pow]
        _ = (p ^ f : ℝ) ^ (m' - 1) * ((((p ^ f : ℝ) ^ d)⁻¹) ^ k) := by
            rw [← pow_add, ← hsplit]
    have hqd_ge_q : (p ^ f : ℝ) ≤ (p ^ f : ℝ) ^ d := le_self_pow₀ (by linarith) (by omega)
    have hinv_le : ((p ^ f : ℝ) ^ d)⁻¹ ≤ (p ^ f : ℝ)⁻¹ := inv_anti₀ hq_pos hqd_ge_q
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (J - a + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ k :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr (pow_nonneg hq_pos.le d)) _
    have hgm := geom_sum_mul (((p ^ f : ℝ) ^ d)⁻¹) (J - a + 1)
    have hr_pow_nn : 0 ≤ (((p ^ f : ℝ) ^ d)⁻¹) ^ (J - a + 1) :=
      pow_nonneg (inv_nonneg.mpr (pow_nonneg hq_pos.le d)) _
    have hprod_le : (1 - (p ^ f : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (J - a + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ k ≤ 1 := by
      calc
        (1 - (p ^ f : ℝ)⁻¹) *
            ∑ k ∈ Finset.range (J - a + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ k ≤
            (1 - ((p ^ f : ℝ) ^ d)⁻¹) *
              ∑ k ∈ Finset.range (J - a + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) hsum_nn
        _ = 1 - (((p ^ f : ℝ) ^ d)⁻¹) ^ (J - a + 1) := by linarith
        _ ≤ 1 := by linarith
    have hA_eq : fullLayerSum p m f d r =
        (((p ^ f : ℝ) ^ m') / subgroupIndex p f d) *
          ((1 - (p ^ f : ℝ)⁻¹) *
            ∑ k ∈ Finset.range (J - a + 1), (((p ^ f : ℝ) ^ d)⁻¹) ^ k) := by
      rw [fullLayerSum_def, fullLayerSumNat_def, Nat.cast_mul, hcast, Nat.cast_sum]
      change (((p ^ f : ℝ) - 1) / subgroupIndex p f d) *
          (∑ j ∈ Finset.Icc a J, (((p ^ f) ^ (m - j * d - 1) : ℕ) : ℝ)) = _
      rw [hsum_eq]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hm'_pos
      rw [ht, Nat.add_sub_cancel_left, add_comm 1 t, pow_succ]
      field_simp [hq_pos.ne', hg_pos.ne']
    have hQm'_nn : 0 ≤ ((p ^ f : ℝ) ^ m') / subgroupIndex p f d :=
      div_nonneg (by positivity) hg_pos.le
    calc
      fullLayerSum p m f d r ≤ ((p ^ f : ℝ) ^ m') / subgroupIndex p f d := by
        rw [hA_eq]
        exact mul_le_of_le_one_right hQm'_nn hprod_le
      _ ≤ ((p ^ f : ℝ) ^ (m - r)) / subgroupIndex p f d := by
        refine div_le_div_of_nonneg_right ?_ hg_pos.le
        exact pow_le_pow_right₀ (by linarith) hm'_le
  · have hempty : Finset.Icc a J = ∅ := Finset.Icc_eq_empty haJ
    have hA0 : fullLayerSum p m f d r = 0 := by
      rw [fullLayerSum_def, fullLayerSumNat_def]
      change ((((p ^ f - 1) / subgroupIndex p f d) *
        ∑ j ∈ Finset.Icc a J, (p ^ f) ^ (m - j * d - 1) : ℕ) : ℝ) = 0
      rw [hempty, Finset.sum_empty, mul_zero, Nat.cast_zero]
    rw [hA0]
    exact div_nonneg (by positivity) hg_pos.le

/-- Uniform upper bound $B_r \le 2 q^{m - r} \sqrt{q}$ for every positive conductor `1 ≤ r`. -/
theorem conductorBound_le_mul_sqrt {p m f d r : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hr : 1 ≤ r) :
    conductorBound p m f d r ≤ 2 * ((p ^ f : ℝ) ^ (m - r)) * Real.sqrt (p ^ f : ℝ) := by
  have hg1 : (1 : ℝ) ≤ subgroupIndex p f d := by exact_mod_cast subgroupIndex_pos (by omega)
  have hq1 : (1 : ℝ) ≤ (p ^ f : ℝ) := by
    exact_mod_cast Nat.one_le_pow f p hp.out.pos
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (p ^ f : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq1
  have hpow_nn : 0 ≤ (p ^ f : ℝ) ^ (m - r) := by positivity
  have hA : fullLayerSum p m f d r ≤ ((p ^ f : ℝ) ^ (m - r)) * Real.sqrt (p ^ f : ℝ) := by
    calc
      fullLayerSum p m f d r ≤ ((p ^ f : ℝ) ^ (m - r)) / (subgroupIndex p f d : ℝ) :=
        fullLayerSum_le hm hf hd
      _ ≤ (p ^ f : ℝ) ^ (m - r) := div_le_self hpow_nn hg1
      _ ≤ ((p ^ f : ℝ) ^ (m - r)) * Real.sqrt (p ^ f : ℝ) := le_mul_of_one_le_right hpow_nn hsqrt1
  have hB_term : (if d ∣ (r - 1) then ((p ^ f : ℝ) ^ (m - r)) * fieldSubgroupBound p f d else 0) ≤
      ((p ^ f : ℝ) ^ (m - r)) * Real.sqrt (p ^ f : ℝ) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (fieldSubgroupBound_le_sqrt (by omega)) hpow_nn
    · positivity
  rw [conductorBound_of_pos hr]
  linarith

/-- Uniform real-exponent upper bound $B_r \le 2 q^{m - r + 1 / 2}$ for `1 ≤ r ≤ m`. -/
theorem conductorBound_le_rpow {p m f d r : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hr : 1 ≤ r) (hrm : r ≤ m) :
    conductorBound p m f d r ≤ 2 * (p ^ f : ℝ) ^ ((m - r : ℝ) + (1 : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    positivity
  have hrpow : (p ^ f : ℝ) ^ ((m - r : ℝ) + (1 : ℝ) / 2) =
      ((p ^ f : ℝ) ^ (m - r)) * Real.sqrt (p ^ f : ℝ) := by
    rw [Real.rpow_add hq_pos, ← Nat.cast_sub hrm, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hrpow, ← mul_assoc]
  exact conductorBound_le_mul_sqrt hm hf hd hr

/-- Stronger index-one bound $B_r \le 2 q^{m - r}$ when `subgroupIndex p f d = 1` and `1 ≤ r`. -/
theorem conductorBound_le_of_subgroupIndex_eq_one {p m f d r : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hr : 1 ≤ r) (hg : subgroupIndex p f d = 1) :
    conductorBound p m f d r ≤ 2 * ((p ^ f : ℝ) ^ (m - r)) := by
  have hpow_nn : 0 ≤ (p ^ f : ℝ) ^ (m - r) := by positivity
  have hA : fullLayerSum p m f d r ≤ (p ^ f : ℝ) ^ (m - r) := by
    have h := fullLayerSum_le (p := p) (m := m) (f := f) (d := d) (r := r) hm hf hd
    simpa [hg] using h
  have hB_term : (if d ∣ (r - 1) then ((p ^ f : ℝ) ^ (m - r)) * fieldSubgroupBound p f d else 0) ≤
      (p ^ f : ℝ) ^ (m - r) := by
    split_ifs
    · rw [fieldSubgroupBound_of_subgroupIndex_eq_one hg, mul_one]
    · exact hpow_nn
  rw [conductorBound_of_pos hr]
  linarith

end Papers.arxiv_2610_28837
