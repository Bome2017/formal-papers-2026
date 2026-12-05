module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Chris Cummins, Ben Eltschig,
   Dejan Grubisic, Leopold Haller, Letong Hong, Andranik Kurghinyan, Kenny Lau, Hugh Leather,
   Seewoo Lee, Aram Markosyan, Ken Ono, Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex
   Schneidman, Volker Seeker, Shubho Sengupta, Ishan Sinha, Jimmy Xin, Jujian Zhang, "Dead ends
   in square-free digit walks", arXiv:2602.05095 (v2), https://arxiv.org/abs/2602.05095. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2602_05095.LocalObstruction

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Truncated and Infinite Dead-End Euler Products

Formalizes primes up to a real cutoff, primorials $P(z)$ and $M(z) = P(z)^2$, the truncated and
infinite Euler products $C_{b,z}(S)$ and $C_b(S)$, absolute convergence and quantitative $O(1/z)$
tail estimates, the dead-end density constants $c_{\mathrm{dead}}(b)$ and $c_{\mathrm{dead}}$,
and the logarithmic power-series identity for rapid numerical evaluation from Evan Chen et al.,
*Dead ends in square-free digit walks* (`arXiv:2602.05095v2`,
`main.tex`).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `primesUpTo`, `primorialReal`, `primorialSqReal`, `truncatedEulerProduct`,
  `decimalTruncatedEulerProduct`, `eulerProductConst`, `decimalEulerProductConst`,
  `deadEndDensity`, `decimalDeadEndDensity`.
- `summable_abs_localObstructionCount_div_sq`, `multipliable_eulerProductConst`,
  `hasProd_eulerProductConst`, `summable_abs_log_one_sub_decimalObstructionCount`,
  `tendsto_truncatedEulerProduct`, `eulerProductConst_eq_truncatedEulerProduct_mul_tprod`,
  `abs_eulerProductConst_sub_truncatedEulerProduct_le`, `isBigO_eulerProductConst_sub`,
  `abs_decimalEulerProductConst_sub_truncatedEulerProduct_le`,
  `abs_decimalEulerProductConst_sub_le`, `isBigO_decimalEulerProductConst_sub`.
- `tsum_log_one_sub_div_sq_primes_ge_seven_real`, `tsum_log_one_sub_div_sq_primes_ge_seven_of_lt`,
  `tsum_log_one_sub_div_sq_primes_ge_seven`: double-series identity
  $\sum_{p \ge 7} \log(1 - a / p^2) = -\sum_{k \ge 1} \frac{a^k}{k} \sum_{p \ge 7} p^{-2k}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.05095v2`):
- **Section 1**: `eulerProductConst`,
  `decimalEulerProductConst`, `deadEndDensity`, `decimalDeadEndDensity`.
- **Section 2.2** (`\eqref{CzS}`): `primesUpTo`, `primorialReal`,
  `primorialSqReal`, `truncatedEulerProduct`, `decimalTruncatedEulerProduct`,
  `multipliable_eulerProductConst`, `tendsto_truncatedEulerProduct`,
  `abs_eulerProductConst_sub_truncatedEulerProduct_le`, `isBigO_decimalEulerProductConst_sub`.
- **Section 4.2**: `tsum_log_one_sub_div_sq_primes_ge_seven_real`,
  `tsum_log_one_sub_div_sq_primes_ge_seven_of_lt`, `tsum_log_one_sub_div_sq_primes_ge_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05095

open Filter Finset
open scoped Asymptotics Topology

/-! ### Primes Up to a Real Cutoff, Primorials, and Euler Products -/

section EulerProducts

/-- The finite set of prime numbers `p` satisfying `(p : ℝ) ≤ z`. -/
noncomputable def primesUpTo (z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime

theorem primesUpTo_def (z : ℝ) :
    primesUpTo z = (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime := by rfl

@[simp, grind =]
theorem mem_primesUpTo_iff {p : ℕ} {z : ℝ} :
    p ∈ primesUpTo z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  rw [primesUpTo_def, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hpz⟩, hp⟩
    have hz0 : 0 ≤ z := by
      by_contra hneg
      push Not at hneg
      have hfl : ⌊z⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
      omega
    exact ⟨hp, (Nat.cast_le.mpr hpz).trans (Nat.floor_le hz0)⟩
  · rintro ⟨hp, hpz⟩
    exact ⟨⟨hp.pos, Nat.le_floor hpz⟩, hp⟩

theorem primesUpTo_of_lt_two {z : ℝ} (hz : z < 2) : primesUpTo z = ∅ := by
  ext p
  simp only [mem_primesUpTo_iff, Finset.notMem_empty, iff_false, not_and]
  intro hp hpz
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  linarith

@[gcongr]
theorem primesUpTo_mono {y z : ℝ} (hyz : y ≤ z) : primesUpTo y ⊆ primesUpTo z := by
  intro p hp
  rw [mem_primesUpTo_iff] at hp ⊢
  exact ⟨hp.1, hp.2.trans hyz⟩

/-- The primorial $P(z) = \prod_{p \le z} p$ over all primes up to `z`. -/
noncomputable def primorialReal (z : ℝ) : ℕ :=
  ∏ p ∈ primesUpTo z, p

theorem primorialReal_def (z : ℝ) : primorialReal z = ∏ p ∈ primesUpTo z, p := by rfl

theorem primorialReal_pos (z : ℝ) : 0 < primorialReal z :=
  Finset.prod_pos fun _ hp ↦ (mem_primesUpTo_iff.mp hp).1.pos

/-- The squared primorial $M(z) = P(z)^2 = \prod_{p \le z} p^2$. -/
noncomputable def primorialSqReal (z : ℝ) : ℕ :=
  primorialReal z ^ 2

theorem primorialSqReal_def (z : ℝ) : primorialSqReal z = primorialReal z ^ 2 := by rfl

/-- `primorialSqReal z` equals the product of `p ^ 2` over all primes `p ≤ z`. -/
theorem primorialSqReal_eq_prod_sq (z : ℝ) :
    primorialSqReal z = ∏ p ∈ primesUpTo z, p ^ 2 := by
  rw [primorialSqReal_def, primorialReal_def, Finset.prod_pow]

/-- `primorialSqReal z` is strictly positive for every `z : ℝ`. -/
theorem primorialSqReal_pos (z : ℝ) : 0 < primorialSqReal z :=
  pow_pos (primorialReal_pos z) 2

/-- Truncated Euler product $C_{b,z}(S) = \prod_{p \le z} (1 - \nu_{p,b}(S) / p^2)$. -/
noncomputable def truncatedEulerProduct (b : ℕ) (z : ℝ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ primesUpTo z, (1 - (localObstructionCount p b S : ℝ) / (p : ℝ) ^ 2)

theorem truncatedEulerProduct_def (b : ℕ) (z : ℝ) (S : Finset ℕ) :
    truncatedEulerProduct b z S =
      ∏ p ∈ primesUpTo z, (1 - (localObstructionCount p b S : ℝ) / (p : ℝ) ^ 2) := by rfl

/-- Base-`10` truncated Euler product $C_z(S) = C_{10,z}(S)$. -/
noncomputable abbrev decimalTruncatedEulerProduct (z : ℝ) (S : Finset ℕ) : ℝ :=
  truncatedEulerProduct 10 z S

private lemma eulerFactor_nonneg (p b : ℕ) (S : Finset ℕ) :
    0 ≤ 1 - (localObstructionCount p b S : ℝ) / (p : ℝ) ^ 2 := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hle : (localObstructionCount p b S : ℝ) ≤ (p : ℝ) ^ 2 := by
      exact_mod_cast localObstructionCount_le_sq p b S
    have hpos : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
    have hdiv : (localObstructionCount p b S : ℝ) / (p : ℝ) ^ 2 ≤ 1 :=
      (div_le_one hpos).mpr hle
    linarith

private lemma eulerFactor_le_one (p b : ℕ) (S : Finset ℕ) :
    1 - (localObstructionCount p b S : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hnn : 0 ≤ (localObstructionCount p b S : ℝ) / (p : ℝ) ^ 2 := by positivity
  linarith

theorem truncatedEulerProduct_nonneg (b : ℕ) (z : ℝ) (S : Finset ℕ) :
    0 ≤ truncatedEulerProduct b z S :=
  Finset.prod_nonneg fun p _ ↦ eulerFactor_nonneg p b S

theorem truncatedEulerProduct_le_one (b : ℕ) (z : ℝ) (S : Finset ℕ) :
    truncatedEulerProduct b z S ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ ↦ eulerFactor_nonneg p b S) fun p _ ↦ eulerFactor_le_one p b S

/-- Ratio identity $\bigl(\prod_{p \le z} (p^2 - \nu_{p,b}(S))\bigr) / M(z) = C_{b,z}(S)$
connecting Chinese Remainder allowed-class counts with the truncated Euler product. -/
theorem prod_sq_sub_localObstructionCount_div_primorialSqReal (b : ℕ) (z : ℝ) (S : Finset ℕ) :
    ((∏ p ∈ primesUpTo z, (p ^ 2 - localObstructionCount p b S) : ℕ) : ℝ) /
        (primorialSqReal z : ℝ) =
      truncatedEulerProduct b z S := by
  rw [primorialSqReal_eq_prod_sq, truncatedEulerProduct_def, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := (mem_primesUpTo_iff.mp hp).1
  have hle : localObstructionCount p b S ≤ p ^ 2 := localObstructionCount_le_sq p b S
  have hp0 : (p : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos (Nat.cast_pos.mpr hpp.pos)).ne'
  rw [Nat.cast_sub hle, Nat.cast_pow, sub_div, div_self hp0]

/-- Infinite Euler product $C_b(S) = \prod_{p\text{ prime}} (1 - \nu_{p,b}(S) / p^2)$. -/
noncomputable def eulerProductConst (b : ℕ) (S : Finset ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (localObstructionCount (p : ℕ) b S : ℝ) / ((p : ℕ) : ℝ) ^ 2)

theorem eulerProductConst_def (b : ℕ) (S : Finset ℕ) :
    eulerProductConst b S =
      ∏' p : Nat.Primes, (1 - (localObstructionCount (p : ℕ) b S : ℝ) / ((p : ℕ) : ℝ) ^ 2) := by
  rfl

/-- Base-`10` infinite Euler product $C(S) = C_{10}(S)$. -/
noncomputable abbrev decimalEulerProductConst (S : Finset ℕ) : ℝ :=
  eulerProductConst 10 S

private lemma summable_primes_one_div_sq :
    Summable fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ 2 :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.Primes.coe_nat_injective

/-- For any positive base `b > 0` and any finite digit set `S`, the series
$\sum_p |\nu_{p,b}(S) / p^2|$ over all primes converges. -/
theorem summable_abs_localObstructionCount_div_sq {b : ℕ} (hb : 0 < b) (S : Finset ℕ) :
    Summable fun p : Nat.Primes ↦
      |(localObstructionCount (p : ℕ) b S : ℝ) / ((p : ℕ) : ℝ) ^ 2| := by
  let M : ℕ := max (b ^ 2) (1 + S.card)
  refine (summable_primes_one_div_sq.mul_left (M : ℝ)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun p ↦ ?_
  have hle : localObstructionCount (p : ℕ) b S ≤ M := by
    by_cases hpb : (p : ℕ) ≤ b
    · exact (localObstructionCount_le_sq (p : ℕ) b S).trans
        ((Nat.pow_le_pow_left hpb 2).trans (le_max_left _ _))
    · push Not at hpb
      have hndvd : ¬ (p : ℕ) ∣ b := fun hdvd ↦ (Nat.le_of_dvd hb hdvd).not_gt hpb
      exact (localObstructionCount_le_one_add_card p.prop hndvd S).trans (le_max_right _ _)
  have hnn : 0 ≤ (localObstructionCount (p : ℕ) b S : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by positivity
  rw [abs_of_nonneg hnn]
  calc (localObstructionCount (p : ℕ) b S : ℝ) / ((p : ℕ) : ℝ) ^ 2
      ≤ (M : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by gcongr
    _ = (M : ℝ) * (1 / ((p : ℕ) : ℝ) ^ 2) := by ring

private lemma summable_abs_localObstructionCount_zero_of_zero_notMem {S : Finset ℕ}
    (h0 : 0 ∉ S) :
    Summable fun p : Nat.Primes ↦
      |(localObstructionCount (p : ℕ) 0 S : ℝ) / ((p : ℕ) : ℝ) ^ 2| := by
  let D : ℕ := S.sup id
  let M : ℕ := max (D ^ 2) 1
  refine (summable_primes_one_div_sq.mul_left (M : ℝ)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun p ↦ ?_
  have hle : localObstructionCount (p : ℕ) 0 S ≤ M := by
    by_cases hpD : (p : ℕ) ≤ D
    · exact (localObstructionCount_le_sq (p : ℕ) 0 S).trans
        ((Nat.pow_le_pow_left hpD 2).trans (le_max_left _ _))
    · push Not at hpD
      have hone : localObstructionCount (p : ℕ) 0 S = 1 := by
        have hfilt : ((Finset.range ((p : ℕ) ^ 2)).filter fun n ↦
            (p : ℕ) ^ 2 ∣ n ∨ ∃ d ∈ S, (p : ℕ) ^ 2 ∣ 0 * n + d) = {0} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_range, zero_mul, zero_add,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hnlt, hndvd | ⟨d, hdS, hddvd⟩⟩
            · exact Nat.eq_zero_of_dvd_of_lt hndvd hnlt
            · exfalso
              have hd0 : 0 < d := Nat.pos_of_ne_zero fun hd ↦ h0 (hd ▸ hdS)
              have hdD : d ≤ D := Finset.le_sup (f := id) hdS
              have hple : (p : ℕ) ^ 2 ≤ d := Nat.le_of_dvd hd0 hddvd
              have hp1 : (p : ℕ) ≤ (p : ℕ) ^ 2 := Nat.le_self_pow two_ne_zero (p : ℕ)
              omega
          · rintro rfl
            exact ⟨pow_pos p.prop.pos 2, Or.inl (dvd_zero _)⟩
        rw [localObstructionCount_def, hfilt, Finset.card_singleton]
      exact hone.le.trans (le_max_right _ _)
  have hnn : 0 ≤ (localObstructionCount (p : ℕ) 0 S : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by positivity
  rw [abs_of_nonneg hnn]
  calc (localObstructionCount (p : ℕ) 0 S : ℝ) / ((p : ℕ) : ℝ) ^ 2
      ≤ (M : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by gcongr
    _ = (M : ℝ) * (1 / ((p : ℕ) : ℝ) ^ 2) := by ring

private lemma localObstructionCount_zero_of_zero_mem (p : ℕ) {S : Finset ℕ} (h0 : 0 ∈ S) :
    localObstructionCount p 0 S = p ^ 2 := by
  have hfilt : ((Finset.range (p ^ 2)).filter fun n ↦
      p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ 0 * n + d) = Finset.range (p ^ 2) :=
    Finset.filter_eq_self.mpr fun n _ ↦ Or.inr ⟨0, h0, by simp⟩
  rw [localObstructionCount_def, hfilt, Finset.card_range]

/-- The infinite Euler product defining `eulerProductConst b S` is unconditionally multipliable
for every `b : ℕ` and `S : Finset ℕ`. -/
theorem multipliable_eulerProductConst (b : ℕ) (S : Finset ℕ) :
    Multipliable fun p : Nat.Primes ↦
      (1 - (localObstructionCount (p : ℕ) b S : ℝ) / ((p : ℕ) : ℝ) ^ 2) := by
  by_cases hb : 0 < b
  · exact multipliable_one_sub_of_summable
      ((summable_abs_localObstructionCount_div_sq hb S).congr
        fun _ ↦ (Real.norm_eq_abs _).symm)
  · have hb0 : b = 0 := by omega
    subst hb0
    by_cases h0 : 0 ∈ S
    · refine multipliable_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, ?_⟩
      rw [localObstructionCount_zero_of_zero_mem 2 h0]
      norm_num
    · exact multipliable_one_sub_of_summable
        ((summable_abs_localObstructionCount_zero_of_zero_notMem h0).congr
          fun _ ↦ (Real.norm_eq_abs _).symm)

theorem hasProd_eulerProductConst (b : ℕ) (S : Finset ℕ) :
    HasProd (fun p : Nat.Primes ↦
        (1 - (localObstructionCount (p : ℕ) b S : ℝ) / ((p : ℕ) : ℝ) ^ 2))
      (eulerProductConst b S) :=
  (multipliable_eulerProductConst b S).hasProd

theorem eulerProductConst_nonneg (b : ℕ) (S : Finset ℕ) :
    0 ≤ eulerProductConst b S :=
  ge_of_tendsto' (hasProd_eulerProductConst b S) fun _ ↦
    Finset.prod_nonneg fun p _ ↦ eulerFactor_nonneg (p : ℕ) b S

theorem eulerProductConst_le_one (b : ℕ) (S : Finset ℕ) :
    eulerProductConst b S ≤ 1 :=
  le_of_tendsto' (hasProd_eulerProductConst b S) fun _ ↦
    Finset.prod_le_one₀ (fun p _ ↦ eulerFactor_nonneg (p : ℕ) b S)
      fun p _ ↦ eulerFactor_le_one (p : ℕ) b S

/-- For every subset `S ⊆ decimalDigits`, the logarithmic Euler-product series
$\sum_{p \ge 7} |\log(1 - \nu_p(S) / p^2)|$ over primes `p ≥ 7` converges. -/
theorem summable_abs_log_one_sub_decimalObstructionCount {S : Finset ℕ}
    (hS : S ⊆ decimalDigits) :
    Summable fun p : {p : Nat.Primes // 7 ≤ (p : ℕ)} ↦
      |Real.log (1 - (decimalObstructionCount (p.1 : ℕ) S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)| := by
  have hu : Summable fun p : {p : Nat.Primes // 7 ≤ (p : ℕ)} ↦
      -((decimalObstructionCount (p.1 : ℕ) S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by
    have habs := (summable_abs_localObstructionCount_div_sq (by norm_num : 0 < 10) S).subtype
      fun p : Nat.Primes ↦ 7 ≤ (p : ℕ)
    refine (habs.congr fun p ↦ ?_).neg
    exact abs_of_nonneg (by positivity)
  have hlog := (Real.summable_log_one_add_of_summable hu).neg
  refine hlog.congr fun p ↦ ?_
  have hcard : S.card ≤ 10 := (Finset.card_le_card hS).trans_eq (card_baseDigits 10)
  have hp7 : 7 ≤ (p.1 : ℕ) := p.2
  have hnu : decimalObstructionCount (p.1 : ℕ) S ≤ 11 := by
    have h := (decimalObstructionCount_of_seven_le p.1.prop hp7 hS).2
    omega
  have hp_sq : (49 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ 2 := by
    have hp7r : (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast hp7
    nlinarith
  have hnu_r : (decimalObstructionCount (p.1 : ℕ) S : ℝ) ≤ 11 := by exact_mod_cast hnu
  have hdiv_lt : (decimalObstructionCount (p.1 : ℕ) S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hdiv_nn : 0 ≤ (decimalObstructionCount (p.1 : ℕ) S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2 := by
    positivity
  have hlog_nonpos : Real.log
      (1 - (decimalObstructionCount (p.1 : ℕ) S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  simp only [← sub_eq_add_neg]
  exact (abs_of_nonpos hlog_nonpos).symm

private noncomputable def primeFinsetUpTo (z : ℝ) : Finset Nat.Primes :=
  (primesUpTo z).attach.map
    ⟨fun q : {x : ℕ // x ∈ primesUpTo z} ↦
        (⟨q.1, (mem_primesUpTo_iff.mp q.2).1⟩ : Nat.Primes),
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)⟩

private lemma mem_primeFinsetUpTo_iff {p : Nat.Primes} {z : ℝ} :
    p ∈ primeFinsetUpTo z ↔ ((p : ℕ) : ℝ) ≤ z := by
  rw [primeFinsetUpTo, Finset.mem_map]
  constructor
  · rintro ⟨⟨q, hq⟩, -, hqp⟩
    have hq_eq : q = (p : ℕ) := congrArg (fun r : Nat.Primes ↦ (r : ℕ)) hqp
    rw [← hq_eq]
    exact (mem_primesUpTo_iff.mp hq).2
  · intro hpz
    refine ⟨⟨(p : ℕ), mem_primesUpTo_iff.mpr ⟨p.prop, hpz⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact (Nat.Primes.coe_nat_inj _ _).mp rfl

private lemma prod_primeFinsetUpTo_eq_truncatedEulerProduct (b : ℕ) (z : ℝ) (S : Finset ℕ) :
    (∏ p ∈ primeFinsetUpTo z,
        (1 - (localObstructionCount (p : ℕ) b S : ℝ) / ((p : ℕ) : ℝ) ^ 2)) =
      truncatedEulerProduct b z S := by
  rw [truncatedEulerProduct_def]
  refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · exact fun p hp ↦ mem_primesUpTo_iff.mpr ⟨p.prop, mem_primeFinsetUpTo_iff.mp hp⟩
  · exact fun _ _ _ _ h ↦ (Nat.Primes.coe_nat_inj _ _).mp h
  · intro q hq
    rcases mem_primesUpTo_iff.mp hq with ⟨hq_prime, hq_le⟩
    exact ⟨(⟨q, hq_prime⟩ : Nat.Primes), mem_primeFinsetUpTo_iff.mpr hq_le, rfl⟩

/-- As `z → ∞`, the truncated Euler product `truncatedEulerProduct b z S` converges to
`eulerProductConst b S`. -/
theorem tendsto_truncatedEulerProduct (b : ℕ) (S : Finset ℕ) :
    Tendsto (fun z : ℝ ↦ truncatedEulerProduct b z S) Filter.atTop
      (𝓝 (eulerProductConst b S)) := by
  have htend_fin : Tendsto primeFinsetUpTo Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    refine ⟨((F.sup fun p : Nat.Primes ↦ (p : ℕ) : ℕ) : ℝ), fun z hz p hpF ↦ ?_⟩
    rw [mem_primeFinsetUpTo_iff]
    have hple : (p : ℕ) ≤ F.sup fun q : Nat.Primes ↦ (q : ℕ) :=
      Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hpF
    exact (Nat.cast_le.mpr hple).trans hz
  have hcomp := (hasProd_eulerProductConst b S).comp htend_fin
  exact hcomp.congr fun z ↦ prod_primeFinsetUpTo_eq_truncatedEulerProduct b z S

private lemma multipliable_tail_eulerProduct (b : ℕ) (z : ℝ) (S : Finset ℕ) :
    Multipliable fun p : {p : Nat.Primes // z < ((p : ℕ) : ℝ)} ↦
      (1 - (localObstructionCount (p.1 : ℕ) b S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by
  by_cases hb : 0 < b
  · refine multipliable_one_sub_of_summable ?_
    have hs := (summable_abs_localObstructionCount_div_sq hb S).subtype
      fun p : Nat.Primes ↦ z < ((p : ℕ) : ℝ)
    exact hs.congr fun _ ↦ (Real.norm_eq_abs _).symm
  · have hb0 : b = 0 := by omega
    subst hb0
    by_cases h0 : 0 ∈ S
    · obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (⌊z⌋₊ + 1)
      have hqz : z < (q : ℝ) := (Nat.lt_floor_add_one z).trans_le (by exact_mod_cast hq_ge)
      refine multipliable_of_exists_eq_zero ⟨⟨⟨q, hq_prime⟩, hqz⟩, ?_⟩
      change 1 - (localObstructionCount q 0 S : ℝ) / (q : ℝ) ^ 2 = 0
      rw [localObstructionCount_zero_of_zero_mem q h0]
      have hq0 : ((q : ℝ) ^ 2) ≠ 0 := (sq_pos_of_pos (Nat.cast_pos.mpr hq_prime.pos)).ne'
      simp [hq0]
    · refine multipliable_one_sub_of_summable ?_
      have hs := (summable_abs_localObstructionCount_zero_of_zero_notMem h0).subtype
        fun p : Nat.Primes ↦ z < ((p : ℕ) : ℝ)
      exact hs.congr fun _ ↦ (Real.norm_eq_abs _).symm

/-- Exact splitting of `eulerProductConst b S` at any real cutoff `z : ℝ` into the finite product
`truncatedEulerProduct b z S` times the infinite tail product over primes `p > z`. -/
theorem eulerProductConst_eq_truncatedEulerProduct_mul_tprod (b : ℕ) (z : ℝ) (S : Finset ℕ) :
    eulerProductConst b S =
      truncatedEulerProduct b z S *
        ∏' p : {p : Nat.Primes // z < ((p : ℕ) : ℝ)},
          (1 - (localObstructionCount (p.1 : ℕ) b S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by
  let f : Nat.Primes → ℝ := fun p ↦
    1 - (localObstructionCount (p : ℕ) b S : ℝ) / ((p : ℕ) : ℝ) ^ 2
  let s : Set Nat.Primes := (primeFinsetUpTo z : Set Nat.Primes)
  have hs_mult : Multipliable (f ∘ (↑) : s → ℝ) :=
    ⟨∏ p ∈ (primeFinsetUpTo z).attach, f p.1, hasProd_fintype _⟩
  let eCompl : (↑sᶜ : Type) ≃ {p : Nat.Primes // z < ((p : ℕ) : ℝ)} :=
    Equiv.subtypeEquivRight fun p ↦ by
      simp only [s, Set.mem_compl_iff, Finset.mem_coe, mem_primeFinsetUpTo_iff, not_le]
  have hsc_mult : Multipliable (f ∘ (↑) : ↑sᶜ → ℝ) :=
    eCompl.multipliable_iff.mpr (multipliable_tail_eulerProduct b z S)
  have hsplit := (Multipliable.tprod_mul_tprod_compl (f := f) (s := s) hs_mult hsc_mult).symm
  have hhead : (∏' x : s, f x) = truncatedEulerProduct b z S := by
    rw [show (∏' x : s, f x) = ∏ x ∈ primeFinsetUpTo z, f x from
      Finset.tprod_subtype (primeFinsetUpTo z) f]
    exact prod_primeFinsetUpTo_eq_truncatedEulerProduct b z S
  have htail : (∏' x : ↑sᶜ, f x) =
      ∏' p : {p : Nat.Primes // z < ((p : ℕ) : ℝ)}, f p.1 :=
    eCompl.tprod_eq fun p ↦ f p.1
  rw [eulerProductConst_def]
  change ∏' p : Nat.Primes, f p = _
  rw [hsplit, hhead, htail]

private lemma finset_prod_one_sub_bounds {α : Type*} (F : Finset α) (u : α → ℝ)
    (hu0 : ∀ x ∈ F, 0 ≤ u x) (hu1 : ∀ x ∈ F, u x ≤ 1) :
    (0 ≤ ∏ x ∈ F, (1 - u x)) ∧ (∏ x ∈ F, (1 - u x) ≤ 1) ∧
      1 - (∏ x ∈ F, (1 - u x)) ≤ ∑ x ∈ F, u x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a G ha ih =>
    have hG0 : ∀ x ∈ G, 0 ≤ u x := fun x hx ↦ hu0 x (Finset.mem_insert_of_mem hx)
    have hG1 : ∀ x ∈ G, u x ≤ 1 := fun x hx ↦ hu1 x (Finset.mem_insert_of_mem hx)
    rcases ih hG0 hG1 with ⟨hP0, hP1, hPsum⟩
    have ha0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a G)
    have ha1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a G)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨mul_nonneg (by linarith) hP0, by nlinarith, ?_⟩
    have hstep : 1 - (1 - u a) * (∏ x ∈ G, (1 - u x)) ≤
        u a + (1 - ∏ x ∈ G, (1 - u x)) := by nlinarith
    linarith

private lemma sum_primes_gt_one_div_sq_le {z : ℝ} (hz : 2 ≤ z)
    (F : Finset {p : Nat.Primes // z < ((p : ℕ) : ℝ)}) :
    (∑ p ∈ F, 1 / ((p.1 : ℕ) : ℝ) ^ 2) ≤ 2 / z := by
  let N : ℕ := ⌊z⌋₊
  have hz0 : 0 ≤ z := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor hz
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let valP : {p : Nat.Primes // z < ((p : ℕ) : ℝ)} → ℕ := fun p ↦ (p.1 : ℕ)
  let K : ℕ := F.sup valP + 1
  have hsub : ∀ p ∈ F, N + 1 ≤ valP p ∧ valP p < N + 1 + K := by
    intro p hpF
    have hp_gt : N < valP p := by
      by_contra hle
      push Not at hle
      have h1 : (valP p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      have h2 : (N : ℝ) ≤ z := Nat.floor_le hz0
      linarith [p.2]
    have hp_sup : valP p ≤ F.sup valP := Finset.le_sup (f := valP) hpF
    exact ⟨by omega, by omega⟩
  let g : {p : Nat.Primes // z < ((p : ℕ) : ℝ)} → ℕ := fun p ↦ valP p - (N + 1)
  have hg_def : ∀ p, g p = valP p - (N + 1) := fun _ ↦ rfl
  have hg_inj : Set.InjOn g F := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [hg_def, hg_def] at heq
    have h1 := (hsub p₁ hp₁).1
    have h2 := (hsub p₂ hp₂).1
    have hnat : valP p₁ = valP p₂ := by omega
    exact Subtype.ext ((Nat.Primes.coe_nat_inj _ _).mp hnat)
  have hg_mem : ∀ p ∈ F, g p ∈ Finset.range K := by
    intro p hpF
    have h := hsub p hpF
    rw [Finset.mem_range, hg_def]
    omega
  have hsum_le_range :
      (∑ p ∈ F, 1 / ((p.1 : ℕ) : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.range K, 1 / ((N + 1 + k : ℕ) : ℝ) ^ 2 := by
    have himg : F.image g ⊆ Finset.range K := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hpF, rfl⟩
      exact hg_mem p hpF
    have heq_sum : (∑ m ∈ F.image g, 1 / ((N + 1 + m : ℕ) : ℝ) ^ 2) =
        ∑ p ∈ F, 1 / ((p.1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_image hg_inj]
      refine Finset.sum_congr rfl fun p hpF ↦ ?_
      have h1 := (hsub p hpF).1
      have hm : N + 1 + g p = valP p := by rw [hg_def]; omega
      change 1 / ((N + 1 + g p : ℕ) : ℝ) ^ 2 = 1 / (valP p : ℝ) ^ 2
      rw [hm]
    rw [← heq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
  have htele_step : ∀ k : ℕ,
      1 / ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤
        1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ) := by
    intro k
    have ha_pos : 0 < ((N + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N + k)
    have hb_pos : 0 < ((N + (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N + (k + 1))
    have hcast_eq : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by
      push_cast; ring
    have hcast_lhs : ((N + 1 + k : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hcast_lhs, hcast_eq]
    rw [div_sub_div _ _ ha_pos.ne' (by linarith)]
    rw [div_le_div_iff₀ (by positivity) (mul_pos ha_pos (by linarith))]
    nlinarith
  have htele_sum :
      (∑ k ∈ Finset.range K, 1 / ((N + 1 + k : ℕ) : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
    calc (∑ k ∈ Finset.range K, 1 / ((N + 1 + k : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range K, (1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ htele_step k
      _ = 1 / ((N + 0 : ℕ) : ℝ) - 1 / ((N + K : ℕ) : ℝ) :=
          Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((N + k : ℕ) : ℝ)) K
      _ ≤ 1 / (N : ℝ) := by
          rw [Nat.add_zero]
          have hNK : 0 ≤ 1 / ((N + K : ℕ) : ℝ) := by positivity
          linarith
  have hN_two_z : 1 / (N : ℝ) ≤ 2 / z := by
    have hz_lt : z < (N : ℝ) + 1 := Nat.lt_floor_add_one z
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hz_le : z ≤ 2 * (N : ℝ) := by linarith
    rw [div_le_div_iff₀ hN_pos (by linarith)]
    linarith
  exact hsum_le_range.trans (htele_sum.trans hN_two_z)

private lemma abs_eulerProductConst_sub_le_of_forall_gt (b : ℕ) (S : Finset ℕ) {z : ℝ}
    (hz : 2 ≤ z) (hndvd : ∀ p : ℕ, p.Prime → z < (p : ℝ) → ¬ p ∣ b) :
    |eulerProductConst b S - truncatedEulerProduct b z S| ≤
      2 * ((S.card : ℝ) + 1) / z := by
  let u : {p : Nat.Primes // z < ((p : ℕ) : ℝ)} → ℝ :=
    fun p ↦ (localObstructionCount (p.1 : ℕ) b S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2
  let T : ℝ := ∏' p : {p : Nat.Primes // z < ((p : ℕ) : ℝ)}, (1 - u p)
  have hT_hasProd : HasProd (fun p ↦ 1 - u p) T :=
    (multipliable_tail_eulerProduct b z S).hasProd
  have hu0 : ∀ p, 0 ≤ u p := fun _ ↦ by positivity
  have hu1 : ∀ p, u p ≤ 1 := fun p ↦ by
    have h := eulerFactor_nonneg (p.1 : ℕ) b S
    change 0 ≤ 1 - u p at h
    linarith
  have hT_nonneg : 0 ≤ T :=
    ge_of_tendsto' hT_hasProd fun F ↦
      (finset_prod_one_sub_bounds F u (fun p _ ↦ hu0 p) (fun p _ ↦ hu1 p)).1
  have hT_le_one : T ≤ 1 :=
    le_of_tendsto' hT_hasProd fun F ↦
      (finset_prod_one_sub_bounds F u (fun p _ ↦ hu0 p) (fun p _ ↦ hu1 p)).2.1
  have hF_bound : ∀ F : Finset {p : Nat.Primes // z < ((p : ℕ) : ℝ)},
      1 - (∏ p ∈ F, (1 - u p)) ≤ 2 * ((S.card : ℝ) + 1) / z := by
    intro F
    have h1 := (finset_prod_one_sub_bounds F u (fun p _ ↦ hu0 p) (fun p _ ↦ hu1 p)).2.2
    have h2 : (∑ p ∈ F, u p) ≤ ((S.card : ℝ) + 1) * ∑ p ∈ F, 1 / ((p.1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hcard_le : localObstructionCount (p.1 : ℕ) b S ≤ 1 + S.card :=
        localObstructionCount_le_one_add_card p.1.prop (hndvd (p.1 : ℕ) p.1.prop p.2) S
      have hcast : (localObstructionCount (p.1 : ℕ) b S : ℝ) ≤ (S.card : ℝ) + 1 := by
        have h' : (localObstructionCount (p.1 : ℕ) b S : ℝ) ≤ (1 + S.card : ℕ) := by
          exact_mod_cast hcard_le
        push_cast at h'
        linarith
      calc (localObstructionCount (p.1 : ℕ) b S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2
          ≤ ((S.card : ℝ) + 1) / ((p.1 : ℕ) : ℝ) ^ 2 := by gcongr
        _ = ((S.card : ℝ) + 1) * (1 / ((p.1 : ℕ) : ℝ) ^ 2) := by ring
    have h3 := sum_primes_gt_one_div_sq_le hz F
    have hcard_nn : 0 ≤ (S.card : ℝ) + 1 := by positivity
    calc 1 - (∏ p ∈ F, (1 - u p))
        ≤ ∑ p ∈ F, u p := h1
      _ ≤ ((S.card : ℝ) + 1) * ∑ p ∈ F, 1 / ((p.1 : ℕ) : ℝ) ^ 2 := h2
      _ ≤ ((S.card : ℝ) + 1) * (2 / z) := mul_le_mul_of_nonneg_left h3 hcard_nn
      _ = 2 * ((S.card : ℝ) + 1) / z := by ring
  have h1_sub_T : 1 - T ≤ 2 * ((S.card : ℝ) + 1) / z :=
    le_of_tendsto' (tendsto_const_nhds.sub hT_hasProd) hF_bound
  rw [eulerProductConst_eq_truncatedEulerProduct_mul_tprod b z S]
  change |truncatedEulerProduct b z S * T - truncatedEulerProduct b z S| ≤ _
  have hcz0 : 0 ≤ truncatedEulerProduct b z S := truncatedEulerProduct_nonneg b z S
  have hcz1 : truncatedEulerProduct b z S ≤ 1 := truncatedEulerProduct_le_one b z S
  have hrew : truncatedEulerProduct b z S * T - truncatedEulerProduct b z S =
      -(truncatedEulerProduct b z S * (1 - T)) := by ring
  rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg hcz0 (by linarith))]
  calc truncatedEulerProduct b z S * (1 - T)
      ≤ 1 * (1 - T) := mul_le_mul_of_nonneg_right hcz1 (by linarith)
    _ = 1 - T := one_mul _
    _ ≤ 2 * ((S.card : ℝ) + 1) / z := h1_sub_T

/-- Quantitative Euler-product tail bound in any positive base `b > 0`: for every `S : Finset ℕ`
and every `z ≥ max (b : ℝ) 2`,
`|eulerProductConst b S - truncatedEulerProduct b z S| ≤ 2 * (S.card + 1) / z`. -/
theorem abs_eulerProductConst_sub_truncatedEulerProduct_le {b : ℕ} (hb : 0 < b)
    (S : Finset ℕ) {z : ℝ} (hz : max (b : ℝ) 2 ≤ z) :
    |eulerProductConst b S - truncatedEulerProduct b z S| ≤
      2 * ((S.card : ℝ) + 1) / z := by
  refine abs_eulerProductConst_sub_le_of_forall_gt b S ((le_max_right _ _).trans hz)
    fun p _ hpz hdvd ↦ ?_
  have hbz : (b : ℝ) ≤ z := (le_max_left _ _).trans hz
  have hple : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.le_of_dvd hb hdvd
  linarith

/-- For any positive base `b > 0` and finite set `S`, the Euler-product truncation error satisfies
`eulerProductConst b S - truncatedEulerProduct b z S = O(1 / z)` as `z → ∞`. -/
theorem isBigO_eulerProductConst_sub {b : ℕ} (hb : 0 < b) (S : Finset ℕ) :
    (fun z : ℝ ↦ eulerProductConst b S - truncatedEulerProduct b z S) =O[Filter.atTop]
      (fun z : ℝ ↦ 1 / z) := by
  refine Asymptotics.IsBigO.of_bound (2 * ((S.card : ℝ) + 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop (max (b : ℝ) 2)] with z hz
  have hz_pos : 0 < z := lt_of_lt_of_le two_pos ((le_max_right _ _).trans hz)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hz_pos), mul_one_div]
  exact abs_eulerProductConst_sub_truncatedEulerProduct_le hb S hz

/-- Quantitative base-`10` Euler-product tail bound valid for every `S : Finset ℕ` and every
`z ≥ 7`: `|decimalEulerProductConst S - decimalTruncatedEulerProduct z S| ≤ 2 * (S.card + 1) / z`.
-/
theorem abs_decimalEulerProductConst_sub_truncatedEulerProduct_le (S : Finset ℕ) {z : ℝ}
    (hz : 7 ≤ z) :
    |decimalEulerProductConst S - decimalTruncatedEulerProduct z S| ≤
      2 * ((S.card : ℝ) + 1) / z := by
  refine abs_eulerProductConst_sub_le_of_forall_gt 10 S (by linarith) fun p hp hpz hdvd ↦ ?_
  have hp7 : (7 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz hpz
  have hp8 : 8 ≤ p := by
    have h7 : 7 < p := by exact_mod_cast hp7
    omega
  have hple : p ≤ 10 := Nat.le_of_dvd (by omega) hdvd
  interval_cases p <;> revert hp hdvd <;> decide

/-- Uniform `O(1 / z)` tail bound for the base-`10` Euler product across all subsets
`S ⊆ decimalDigits` and all `z ≥ 7`. -/
theorem abs_decimalEulerProductConst_sub_le :
    ∃ K > 0, ∀ S ⊆ decimalDigits, ∀ z : ℝ, 7 ≤ z →
      |decimalEulerProductConst S - decimalTruncatedEulerProduct z S| ≤ K / z := by
  refine ⟨22, by positivity, fun S hS z hz ↦ ?_⟩
  have hcard : S.card ≤ 10 := (Finset.card_le_card hS).trans_eq (card_baseDigits 10)
  have hcard_r : (S.card : ℝ) ≤ 10 := by exact_mod_cast hcard
  have hz_pos : 0 < z := by linarith
  calc |decimalEulerProductConst S - decimalTruncatedEulerProduct z S|
      ≤ 2 * ((S.card : ℝ) + 1) / z :=
        abs_decimalEulerProductConst_sub_truncatedEulerProduct_le S hz
    _ ≤ 22 / z := by
        rw [div_le_div_iff_of_pos_right hz_pos]
        linarith

/-- Asymptotic `O(1 / z)` formulation of the base-`10` Euler-product tail bound. -/
theorem isBigO_decimalEulerProductConst_sub (S : Finset ℕ) :
    (fun z : ℝ ↦ decimalEulerProductConst S - decimalTruncatedEulerProduct z S) =O[Filter.atTop]
      (fun z : ℝ ↦ 1 / z) :=
  isBigO_eulerProductConst_sub (by norm_num : 0 < 10) S

/-- The asymptotic base-`b` dead-end density constant
$c_{\mathrm{dead}}(b) = \sum_{S \subseteq \mathcal{D}_b} (-1)^{|S|} C_b(S)$. -/
noncomputable def deadEndDensity (b : ℕ) : ℝ :=
  ∑ S ∈ (baseDigits b).powerset, (-1 : ℝ) ^ S.card * eulerProductConst b S

theorem deadEndDensity_def (b : ℕ) :
    deadEndDensity b =
      ∑ S ∈ (baseDigits b).powerset, (-1 : ℝ) ^ S.card * eulerProductConst b S := by rfl

attribute [irreducible] deadEndDensity

/-- The asymptotic base-`10` dead-end density constant $c_{\mathrm{dead}} = c_{\mathrm{dead}}(10)$.
-/
noncomputable abbrev decimalDeadEndDensity : ℝ :=
  deadEndDensity 10

/-! ### Logarithmic Power-Series Identity for Rapid Numerical Evaluation -/

/-- Real-parameterized logarithmic power-series identity over primes `p ≥ 7` for `0 ≤ a < 49`:
$\sum_{p \ge 7} \log(1 - a / p^2) = -\sum_{k = 0}^\infty \frac{a^{k+1}}{k+1}
  \sum_{p \ge 7} \frac{1}{p^{2(k+1)}}$. -/
theorem tsum_log_one_sub_div_sq_primes_ge_seven_real {a : ℝ} (ha₀ : 0 ≤ a) (ha₄₉ : a < 49) :
    (∑' p : {p : Nat.Primes // 7 ≤ (p : ℕ)},
        Real.log (1 - a / ((p.1 : ℕ) : ℝ) ^ 2)) =
      - ∑' k : ℕ, (a ^ (k + 1) / (k + 1 : ℝ)) *
          (∑' p : {p : Nat.Primes // 7 ≤ (p : ℕ)},
            1 / ((p.1 : ℕ) : ℝ) ^ (2 * (k + 1))) := by
  let P7 := {p : Nat.Primes // 7 ≤ (p : ℕ)}
  let g : P7 → ℕ → ℝ := fun p k ↦
    (a / ((p.1 : ℕ) : ℝ) ^ 2) ^ (k + 1) / (k + 1 : ℝ)
  have hdiv_lt : ∀ p : P7, |a / ((p.1 : ℕ) : ℝ) ^ 2| < 1 := by
    intro p
    have hp7 : (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.2
    have hpsq : (49 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ 2 := by nlinarith
    rw [abs_of_nonneg (div_nonneg ha₀ (by positivity)), div_lt_one (by linarith)]
    linarith
  have hg_hasSum : ∀ p : P7,
      HasSum (g p) (-Real.log (1 - a / ((p.1 : ℕ) : ℝ) ^ 2)) :=
    fun p ↦ Real.hasSum_pow_div_log_of_abs_lt_one (hdiv_lt p)
  have hg_sum_p : Summable fun p : P7 ↦ ∑' k : ℕ, g p k := by
    have hu : Summable fun p : P7 ↦ -(a / ((p.1 : ℕ) : ℝ) ^ 2) := by
      have hs := (summable_primes_one_div_sq.mul_left a).subtype
        fun p : Nat.Primes ↦ 7 ≤ (p : ℕ)
      refine (hs.congr fun p ↦ ?_).neg
      change a * (1 / ((p.1 : ℕ) : ℝ) ^ 2) = a / ((p.1 : ℕ) : ℝ) ^ 2
      ring
    exact (Real.summable_log_one_add_of_summable hu).neg.congr fun p ↦ by
      simp only [← sub_eq_add_neg]
      exact ((hg_hasSum p).tsum_eq).symm
  have hg_uncurry : Summable (Function.uncurry g) := by
    refine (summable_prod_of_nonneg fun pk ↦ ?_).mpr ⟨fun p ↦ (hg_hasSum p).summable, hg_sum_p⟩
    change 0 ≤ (a / ((pk.1.1 : ℕ) : ℝ) ^ 2) ^ (pk.2 + 1) / (pk.2 + 1 : ℝ)
    exact div_nonneg (pow_nonneg (div_nonneg ha₀ (by positivity)) _) (by positivity)
  have hcomm := hg_uncurry.tsum_comm
  have hlhs : (∑' p : P7, ∑' k : ℕ, g p k) =
      - ∑' p : P7, Real.log (1 - a / ((p.1 : ℕ) : ℝ) ^ 2) := by
    calc (∑' p : P7, ∑' k : ℕ, g p k)
        = ∑' p : P7, -Real.log (1 - a / ((p.1 : ℕ) : ℝ) ^ 2) :=
          tsum_congr fun p ↦ (hg_hasSum p).tsum_eq
      _ = - ∑' p : P7, Real.log (1 - a / ((p.1 : ℕ) : ℝ) ^ 2) := tsum_neg
  have hrhs : (∑' k : ℕ, ∑' p : P7, g p k) =
      ∑' k : ℕ, (a ^ (k + 1) / (k + 1 : ℝ)) *
        (∑' p : P7, 1 / ((p.1 : ℕ) : ℝ) ^ (2 * (k + 1))) := by
    refine tsum_congr fun k ↦ ?_
    have hterm : ∀ p : P7, g p k =
        (a ^ (k + 1) / (k + 1 : ℝ)) * (1 / ((p.1 : ℕ) : ℝ) ^ (2 * (k + 1))) := by
      intro p
      change (a / ((p.1 : ℕ) : ℝ) ^ 2) ^ (k + 1) / (k + 1 : ℝ) = _
      rw [div_pow, ← pow_mul]
      ring
    rw [tsum_congr hterm, tsum_mul_left]
  linarith

/-- For any natural number `a < 49`, the prime logarithm sum over primes `p ≥ 7` expands into the
rapidly convergent double series
$\sum_{p \ge 7} \log(1 - a / p^2) = -\sum_{k = 0}^\infty \frac{a^{k+1}}{k+1}
  \sum_{p \ge 7} \frac{1}{p^{2(k+1)}}$. -/
theorem tsum_log_one_sub_div_sq_primes_ge_seven_of_lt {a : ℕ} (ha : a < 49) :
    (∑' p : {p : Nat.Primes // 7 ≤ (p : ℕ)},
        Real.log (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)) =
      - ∑' k : ℕ, ((a : ℝ) ^ (k + 1) / (k + 1 : ℝ)) *
          (∑' p : {p : Nat.Primes // 7 ≤ (p : ℕ)},
            1 / ((p.1 : ℕ) : ℝ) ^ (2 * (k + 1))) :=
  tsum_log_one_sub_div_sq_primes_ge_seven_real (Nat.cast_nonneg a) (by exact_mod_cast ha)

/-- For every integer `1 ≤ a ≤ 9`, the prime logarithm sum over primes `p ≥ 7` satisfies
$\sum_{p \ge 7} \log(1 - a / p^2) = -\sum_{k = 0}^\infty \frac{a^{k+1}}{k+1}
  \sum_{p \ge 7} \frac{1}{p^{2(k+1)}}$. -/
theorem tsum_log_one_sub_div_sq_primes_ge_seven {a : ℕ} (ha₁ : 1 ≤ a) (ha₉ : a ≤ 9) :
    (∑' p : {p : Nat.Primes // 7 ≤ (p : ℕ)},
        Real.log (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)) =
      - ∑' k : ℕ, ((a : ℝ) ^ (k + 1) / (k + 1 : ℝ)) *
          (∑' p : {p : Nat.Primes // 7 ≤ (p : ℕ)},
            1 / ((p.1 : ℕ) : ℝ) ^ (2 * (k + 1))) :=
  tsum_log_one_sub_div_sq_primes_ge_seven_real
    (zero_le_one.trans (by exact_mod_cast ha₁))
    (lt_of_le_of_lt (show (a : ℝ) ≤ 9 by exact_mod_cast ha₉) (by norm_num))

end EulerProducts


end Papers.arxiv_2602_05095
