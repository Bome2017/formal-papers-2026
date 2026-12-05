module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Large Sets of Integers with
   No Harmonic Triples", arXiv:2607.05823, https://arxiv.org/abs/2607.05823. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Deterministic Deletion Bound and Prime Selection

This module develops the deterministic combinatorial and analytic ingredients used in the main
harmonic-triple-free set construction of `HM_bounds.tex`:

1. **Collapsed parameter triples `U_q(Y)`**: the finset `collapsedTriples q Y` of triples
   `(h, d, m)` satisfying `1 ≤ d < h`, `q ∣ d`, `1 ≤ m`, and `h * (h + d) * m ≤ Y`, together with
   its cardinality `collapsedTripleCount q Y` and the upper bound
   `collapsedTripleCount q Y ≤ 2 * Y * log Y / q` (and `≤ Y * log Y / q` for `Y ≥ 8`).
2. **Odd coprime integers `V`**: the finset `oddCoprimeFinset q Y` of odd integers in `[1, Y]`
   not divisible by `q`, together with the cardinality lower bound
   `#(oddCoprimeFinset q Y) ≥ (1 / 2 - 1 / q) * Y`.
3. **Bertrand prime choice**: selecting a prime `q` with `K * log Y ≤ q ≤ 2 * K * log Y` for
   sufficiently large `Y`, and the combined net lower bound
   `#(oddCoprimeFinset q Y) - U_q(Y) ≥ (1 / 6 - 2 / K) * Y`.

## Main declarations

- `Papers.arxiv_2607_05823.collapsedTriples`,
  `Papers.arxiv_2607_05823.collapsedTripleCount`: parametrized collapsed triples and count.
- `Papers.arxiv_2607_05823.collapsedTripleCount_eq_sum`,
  `Papers.arxiv_2607_05823.collapsedTripleCount_le_sum_one_div`,
  `Papers.arxiv_2607_05823.collapsedTripleCount_le`,
  `Papers.arxiv_2607_05823.collapsedTripleCount_le_of_eight_le`: exact divisor-floor formula
  and logarithmic upper bounds on `collapsedTripleCount`.
- `Papers.arxiv_2607_05823.oddCoprimeFinset`,
  `Papers.arxiv_2607_05823.card_oddCoprimeFinset_ge`,
  `Papers.arxiv_2607_05823.card_oddCoprimeFinset_ge_of_three_le`,
  `Papers.arxiv_2607_05823.card_oddCoprimeFinset_ge_of_five_le`: odd coprime integers in
  `[1, Y]` and explicit density lower bounds.
- `Papers.arxiv_2607_05823.exists_prime_between`,
  `Papers.arxiv_2607_05823.exists_prime_between_mul_log`: prime selection via Bertrand's
  postulate.
- `Papers.arxiv_2607_05823.card_oddCoprimeFinset_sub_collapsedTripleCount_ge`: net lower bound
  combining `oddCoprimeFinset` and `collapsedTripleCount`.

## Source correspondence

- `HM_bounds.tex`, Section 3:
  - Prime choice `K log Y ≤ q ≤ 2 K log Y`: `exists_prime_between`,
    `exists_prime_between_mul_log`
  - Set `V` of odd integers in `[1, Y]` not divisible by `q` and lower bound `|V| ≫ Y`:
    `oddCoprimeFinset`, `card_oddCoprimeFinset_ge`, `card_oddCoprimeFinset_ge_of_three_le`,
    `card_oddCoprimeFinset_ge_of_five_le`
  - Collapsed triple count `U_q(Y)` and bound `U_q(Y) ≪ Y log Y / q`:
    `collapsedTriples`, `collapsedTripleCount`, `collapsedTripleCount_eq_sum`,
    `collapsedTripleCount_le_sum_one_div`, `collapsedTripleCount_le`,
    `collapsedTripleCount_le_of_eight_le`
  - Combined lower bound `c₁ Y - c₂ (Y log Y / q) ≥ (c₁ - c₂ / K) Y`:
    `card_oddCoprimeFinset_sub_collapsedTripleCount_ge`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05823

/-! ### Collapsed Parametrized Triples -/

/-- The finite set of parameter triples $(h, d, m)$ with $1 \le d < h$, $q \mid d$, $1 \le m$, and
$h (h + d) m \le Y$, enumerating odd harmonic triples whose entries collapse modulo $q$. -/
def collapsedTriples (q Y : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 Y ×ˢ (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y)).filter fun p ↦
    1 ≤ p.2.1 ∧ p.2.1 < p.1 ∧ q ∣ p.2.1 ∧ 1 ≤ p.2.2 ∧ p.1 * (p.1 + p.2.1) * p.2.2 ≤ Y

/-- The cardinality $U_q(Y)$ of `collapsedTriples q Y`. -/
def collapsedTripleCount (q Y : ℕ) : ℕ :=
  (collapsedTriples q Y).card

/-- Definitional unfolding of `collapsedTriples`. -/
theorem collapsedTriples_def (q Y : ℕ) :
    collapsedTriples q Y =
      (Finset.Icc 1 Y ×ˢ (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y)).filter fun p ↦
        1 ≤ p.2.1 ∧ p.2.1 < p.1 ∧ q ∣ p.2.1 ∧ 1 ≤ p.2.2 ∧ p.1 * (p.1 + p.2.1) * p.2.2 ≤ Y :=
  rfl

/-- Definitional unfolding of `collapsedTripleCount`. -/
theorem collapsedTripleCount_def (q Y : ℕ) :
    collapsedTripleCount q Y = (collapsedTriples q Y).card :=
  rfl

/-- A triple $p = (h, d, m)$ lies in `collapsedTriples q Y` if and only if $1 \le d < h$,
$q \mid d$, $1 \le m$, and $h (h + d) m \le Y$. -/
@[simp, grind =]
theorem mem_collapsedTriples_iff {q Y : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ collapsedTriples q Y ↔
      1 ≤ p.2.1 ∧ p.2.1 < p.1 ∧ q ∣ p.2.1 ∧ 1 ≤ p.2.2 ∧ p.1 * (p.1 + p.2.1) * p.2.2 ≤ Y := by
  rw [collapsedTriples_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hd1, hdh, hqd, hm1, hle⟩ ↦ ?_⟩
  have hh_le : p.1 ≤ Y := by
    calc
      p.1 = p.1 * 1 * 1 := by ring
      _ ≤ p.1 * (p.1 + p.2.1) * p.2.2 := by gcongr; omega
      _ ≤ Y := hle
  have hd_le : p.2.1 ≤ Y := hdh.le.trans hh_le
  have hm_le : p.2.2 ≤ Y := by
    calc
      p.2.2 = 1 * 1 * p.2.2 := by ring
      _ ≤ p.1 * (p.1 + p.2.1) * p.2.2 := by gcongr <;> omega
      _ ≤ Y := hle
  exact ⟨⟨⟨by omega, hh_le⟩, ⟨hd1, hd_le⟩, ⟨hm1, hm_le⟩⟩, hd1, hdh, hqd, hm1, hle⟩

/-- Any triple $(h, d, m)$ in `collapsedTriples q Y` satisfies $2 \le h$, $h^2 \le Y$,
$h \le \lfloor \sqrt{Y} \rfloor$, $d \le Y$, and $m \le Y$. -/
theorem mem_collapsedTriples_bounds {q Y : ℕ} {p : ℕ × ℕ × ℕ}
    (hp : p ∈ collapsedTriples q Y) :
    2 ≤ p.1 ∧ p.1 ^ 2 ≤ Y ∧ p.1 ≤ Nat.sqrt Y ∧ p.2.1 ≤ Y ∧ p.2.2 ≤ Y := by
  rw [mem_collapsedTriples_iff] at hp
  rcases hp with ⟨hd1, hdh, -, hm1, hle⟩
  have hh2 : 2 ≤ p.1 := by omega
  have hsq : p.1 ^ 2 ≤ Y := by
    calc
      p.1 ^ 2 = p.1 * p.1 * 1 := by ring
      _ ≤ p.1 * (p.1 + p.2.1) * p.2.2 := by gcongr; omega
      _ ≤ Y := hle
  have hsqrt : p.1 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
  have hh_le : p.1 ≤ Y := by
    calc
      p.1 = p.1 * 1 * 1 := by ring
      _ ≤ p.1 * (p.1 + p.2.1) * p.2.2 := by gcongr; omega
      _ ≤ Y := hle
  have hd_le : p.2.1 ≤ Y := hdh.le.trans hh_le
  have hm_le : p.2.2 ≤ Y := by
    calc
      p.2.2 = 1 * 1 * p.2.2 := by ring
      _ ≤ p.1 * (p.1 + p.2.1) * p.2.2 := by gcongr <;> omega
      _ ≤ Y := hle
  exact ⟨hh2, hsq, hsqrt, hd_le, hm_le⟩

/-- When $q = 0$, no triple satisfies $q \mid d$ and $1 \le d$, so `collapsedTriples 0 Y` is
empty. -/
@[simp]
theorem collapsedTriples_zero_left (Y : ℕ) : collapsedTriples 0 Y = ∅ := by
  ext p
  simp only [mem_collapsedTriples_iff, zero_dvd_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hd1, -, hzero, -⟩
  omega

/-- When $q = 0$, `collapsedTripleCount 0 Y` is zero. -/
@[simp]
theorem collapsedTripleCount_zero_left (Y : ℕ) : collapsedTripleCount 0 Y = 0 := by
  simp [collapsedTripleCount_def]

/-- When $Y < 6$, `collapsedTriples q Y` is empty because every valid triple has
$h (h + d) m \ge 2 \cdot 3 \cdot 1 = 6$. -/
theorem collapsedTriples_eq_empty_of_lt_six {q Y : ℕ} (hY : Y < 6) :
    collapsedTriples q Y = ∅ := by
  ext p
  simp only [mem_collapsedTriples_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hd1, hdh, -, hm1, hle⟩
  have hmin : 6 ≤ p.1 * (p.1 + p.2.1) * p.2.2 := by
    calc
      6 = 2 * 3 * 1 := by norm_num
      _ ≤ p.1 * (p.1 + p.2.1) * p.2.2 := by gcongr <;> omega
  omega

/-- When $Y < 6$, `collapsedTripleCount q Y` vanishes. -/
theorem collapsedTripleCount_eq_zero_of_lt_six {q Y : ℕ} (hY : Y < 6) :
    collapsedTripleCount q Y = 0 := by
  rw [collapsedTripleCount_def, collapsedTriples_eq_empty_of_lt_six hY, Finset.card_empty]

/-- For $q > 0$, `collapsedTripleCount q Y` equals the double floor sum
$\sum_{h=1}^{\lfloor \sqrt{Y} \rfloor} \sum_{j=1}^{\lfloor (h-1)/q \rfloor}
\lfloor Y / (h (h + q j)) \rfloor$. -/
theorem collapsedTripleCount_eq_sum {q Y : ℕ} (hq : 0 < q) :
    collapsedTripleCount q Y =
      ∑ h ∈ Finset.Icc 1 (Nat.sqrt Y),
        ∑ j ∈ Finset.Icc 1 ((h - 1) / q), Y / (h * (h + q * j)) := by
  let S : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 (Nat.sqrt Y)).sigma fun h ↦
      (Finset.Icc 1 ((h - 1) / q)).sigma fun j ↦
        Finset.Icc 1 (Y / (h * (h + q * j)))
  have hcardS : S.card =
      ∑ h ∈ Finset.Icc 1 (Nat.sqrt Y),
        ∑ j ∈ Finset.Icc 1 ((h - 1) / q), Y / (h * (h + q * j)) := by
    simp only [S, Finset.card_sigma, Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcardS, collapsedTripleCount_def]
  refine (Finset.card_bij (fun x _ ↦ (x.1, q * x.2.1, x.2.2)) ?_ ?_ ?_).symm
  · intro x hx
    simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨hh1, _⟩, ⟨hj1, hj_le⟩, ⟨hm1, hm_le⟩⟩
    have hqj_le : q * x.2.1 ≤ x.1 - 1 := by
      calc
        q * x.2.1 ≤ q * ((x.1 - 1) / q) := Nat.mul_le_mul_left q hj_le
        _ ≤ x.1 - 1 := Nat.mul_div_le (x.1 - 1) q
    have hqj_pos : 1 ≤ q * x.2.1 := Nat.mul_pos hq hj1
    have hqj_lt : q * x.2.1 < x.1 := by omega
    have hden_pos : 0 < x.1 * (x.1 + q * x.2.1) := by positivity
    have hmul_le : x.1 * (x.1 + q * x.2.1) * x.2.2 ≤ Y := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hden_pos).mp hm_le
    rw [mem_collapsedTriples_iff]
    exact ⟨hqj_pos, hqj_lt, dvd_mul_right q x.2.1, hm1, hmul_le⟩
  · intro x _ y _ hxy
    have h1 : x.1 = y.1 := congrArg Prod.fst hxy
    have h2 : q * x.2.1 = q * y.2.1 := congrArg (fun p ↦ p.2.1) hxy
    have h3 : x.2.2 = y.2.2 := congrArg (fun p ↦ p.2.2) hxy
    have h2' : x.2.1 = y.2.1 := Nat.eq_of_mul_eq_mul_left hq h2
    rcases x with ⟨x1, x2, x3⟩
    rcases y with ⟨y1, y2, y3⟩
    dsimp only at h1 h2' h3
    subst h1 h2' h3
    rfl
  · intro p hp
    have hp_bounds := mem_collapsedTriples_bounds hp
    rw [mem_collapsedTriples_iff] at hp
    rcases hp with ⟨hd1, hdh, ⟨j, hj_eq⟩, hm1, hle⟩
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hj_zero : j = 0 := by omega
      rw [hj_zero, mul_zero] at hj_eq
      omega
    have hj_le : j ≤ (p.1 - 1) / q := by
      refine (Nat.le_div_iff_mul_le hq).mpr ?_
      rw [mul_comm, ← hj_eq]
      omega
    have hden_pos : 0 < p.1 * (p.1 + q * j) := by
      have hh2 := hp_bounds.1
      positivity
    have hm_le : p.2.2 ≤ Y / (p.1 * (p.1 + q * j)) := by
      refine (Nat.le_div_iff_mul_le hden_pos).mpr ?_
      rw [mul_comm, ← hj_eq]
      exact hle
    refine ⟨⟨p.1, ⟨j, p.2.2⟩⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨by omega, hp_bounds.2.2.1⟩, ⟨hj_pos, hj_le⟩, ⟨hm1, hm_le⟩⟩
    · ext <;> simp [hj_eq]

/-- Intermediate harmonic-sum upper bound on $U_q(Y)$: for every $q > 0$ and $Y \in \mathbb{N}$,
$U_q(Y) \le \frac{Y}{q} \sum_{h=1}^{\lfloor \sqrt{Y} \rfloor} \frac{1}{h}$. -/
theorem collapsedTripleCount_le_sum_one_div {q Y : ℕ} (hq : 0 < q) :
    (collapsedTripleCount q Y : ℝ) ≤
      ((Y : ℝ) / (q : ℝ)) * ∑ h ∈ Finset.Icc 1 (Nat.sqrt Y), (1 : ℝ) / (h : ℝ) := by
  rw [collapsedTripleCount_eq_sum hq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh ↦ ?_
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hinner :
      ∑ j ∈ Finset.Icc 1 ((h - 1) / q), ((Y / (h * (h + q * j)) : ℕ) : ℝ) ≤
        ((Y : ℝ) / (q : ℝ)) * ((1 : ℝ) / (h : ℝ)) := by
    calc
      ∑ j ∈ Finset.Icc 1 ((h - 1) / q), ((Y / (h * (h + q * j)) : ℕ) : ℝ)
        ≤ ∑ _j ∈ Finset.Icc 1 ((h - 1) / q), (Y : ℝ) / ((h : ℝ) * (h : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hdiv : ((Y / (h * (h + q * j)) : ℕ) : ℝ) ≤
              (Y : ℝ) / ((h * (h + q * j) : ℕ) : ℝ) := Nat.cast_div_le
          refine hdiv.trans ?_
          have hden_le : (h : ℝ) * (h : ℝ) ≤ ((h * (h + q * j) : ℕ) : ℝ) := by
            push_cast
            have hqj_nonneg : 0 ≤ (q : ℝ) * (j : ℝ) := by positivity
            nlinarith
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = (((Finset.Icc 1 ((h - 1) / q)).card : ℕ) : ℝ) *
            ((Y : ℝ) / ((h : ℝ) * (h : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((h : ℝ) / (q : ℝ)) * ((Y : ℝ) / ((h : ℝ) * (h : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          have hdiv_le : (((h - 1) / q : ℕ) : ℝ) ≤ ((h - 1 : ℕ) : ℝ) / (q : ℝ) :=
            Nat.cast_div_le
          have hsub_le : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
          exact hdiv_le.trans (div_le_div_of_nonneg_right hsub_le hq_pos.le)
      _ = ((Y : ℝ) / (q : ℝ)) * ((1 : ℝ) / (h : ℝ)) := by
          field_simp [hh_pos.ne', hq_pos.ne']
  exact hinner

private lemma log_nat_sqrt_le_half_log {Y : ℕ} (hY : 4 ≤ Y) :
    Real.log (Nat.sqrt Y : ℝ) ≤ Real.log (Y : ℝ) / 2 := by
  have hsqrt_ge : 2 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
  have hsqrt_pos : (0 : ℝ) < (Nat.sqrt Y : ℝ) := by positivity
  have hsq : ((Nat.sqrt Y : ℕ) : ℝ) ^ 2 ≤ (Y : ℝ) := by
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le Y)
  have hlog := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Sharp upper bound on $U_q(Y)$ for $Y \ge 8$: for every $q > 0$ and $Y \ge 8$,
$U_q(Y) \le \frac{Y \log Y}{q}$. -/
theorem collapsedTripleCount_le_of_eight_le {q Y : ℕ} (hq : 0 < q) (hY : 8 ≤ Y) :
    (collapsedTripleCount q Y : ℝ) ≤ (Y : ℝ) * Real.log (Y : ℝ) / (q : ℝ) := by
  have hsqrt_ge : 2 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
  have hlog_sqrt := log_nat_sqrt_le_half_log (by omega : 4 ≤ Y)
  have hlog8 : (2 : ℝ) < Real.log (Y : ℝ) :=
    Real.two_lt_log_eight.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hY))
  have hharm : ∑ h ∈ Finset.Icc 1 (Nat.sqrt Y), (1 : ℝ) / (h : ℝ) < Real.log (Y : ℝ) := by
    rw [Real.sum_Icc_one_div_eq_harmonic]
    have hlt := Real.harmonic_lt_one_add_log hsqrt_ge
    linarith
  have hbase := collapsedTripleCount_le_sum_one_div (Y := Y) hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  calc
    (collapsedTripleCount q Y : ℝ)
      ≤ ((Y : ℝ) / (q : ℝ)) * ∑ h ∈ Finset.Icc 1 (Nat.sqrt Y), (1 : ℝ) / (h : ℝ) := hbase
    _ ≤ ((Y : ℝ) / (q : ℝ)) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_left hharm.le (by positivity)
    _ = (Y : ℝ) * Real.log (Y : ℝ) / (q : ℝ) := by ring

/-- Explicit upper bound on $U_q(Y)$: for every $q > 0$ and every $Y \in \mathbb{N}$,
$U_q(Y) \le \frac{2 Y \log Y}{q}$. -/
theorem collapsedTripleCount_le {q Y : ℕ} (hq : 0 < q) :
    (collapsedTripleCount q Y : ℝ) ≤ 2 * (Y : ℝ) * Real.log (Y : ℝ) / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  rcases lt_or_ge Y 6 with hlt6 | hge6
  · rw [collapsedTripleCount_eq_zero_of_lt_six hlt6, Nat.cast_zero]
    rcases eq_or_ne Y 0 with rfl | hY0
    · simp
    · have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hY0
      have hlog : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
      positivity
  · rcases lt_or_ge Y 8 with hlt8 | hge8
    · have hsqrt_ge : 2 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
      have hlog_sqrt := log_nat_sqrt_le_half_log (by omega : 4 ≤ Y)
      have hlog4 : (1 : ℝ) < Real.log (Y : ℝ) := by
        have h13 : (13 : ℝ) / 12 < Real.log 4 := Real.thirteen_div_twelve_lt_log_four
        have hle : Real.log 4 ≤ Real.log (Y : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ Y))
        linarith
      have hharm :
          ∑ h ∈ Finset.Icc 1 (Nat.sqrt Y), (1 : ℝ) / (h : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
        rw [Real.sum_Icc_one_div_eq_harmonic]
        have hlt := Real.harmonic_lt_one_add_log hsqrt_ge
        linarith
      calc
        (collapsedTripleCount q Y : ℝ)
          ≤ ((Y : ℝ) / (q : ℝ)) * ∑ h ∈ Finset.Icc 1 (Nat.sqrt Y), (1 : ℝ) / (h : ℝ) :=
            collapsedTripleCount_le_sum_one_div hq
        _ ≤ ((Y : ℝ) / (q : ℝ)) * (2 * Real.log (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = 2 * (Y : ℝ) * Real.log (Y : ℝ) / (q : ℝ) := by ring
    · have h8 := collapsedTripleCount_le_of_eight_le hq hge8
      have hlog_nonneg : 0 ≤ Real.log (Y : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
      have hmul : (Y : ℝ) * Real.log (Y : ℝ) / (q : ℝ) ≤
          2 * (Y : ℝ) * Real.log (Y : ℝ) / (q : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hq_pos.le
        nlinarith [show (0 : ℝ) ≤ (Y : ℝ) from by positivity]
      exact h8.trans hmul

/-! ### Odd Integers Coprime to `q` -/

/-- The finite set of odd integers in $\{1, \dots, Y\}$ not divisible by $q$. -/
def oddCoprimeFinset (q Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter fun n ↦ Odd n ∧ ¬ q ∣ n

/-- Definitional unfolding of `oddCoprimeFinset`. -/
theorem oddCoprimeFinset_def (q Y : ℕ) :
    oddCoprimeFinset q Y = (Finset.Icc 1 Y).filter fun n ↦ Odd n ∧ ¬ q ∣ n :=
  rfl

/-- An integer $n$ lies in `oddCoprimeFinset q Y` if and only if $1 \le n \le Y$, $n$ is odd,
and $q \nmid n$. -/
@[simp, grind =]
theorem mem_oddCoprimeFinset_iff {q Y n : ℕ} :
    n ∈ oddCoprimeFinset q Y ↔ 1 ≤ n ∧ n ≤ Y ∧ Odd n ∧ ¬ q ∣ n := by
  rw [oddCoprimeFinset_def, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- Every element of `oddCoprimeFinset q Y` lies in `Finset.Icc 1 Y`. -/
theorem oddCoprimeFinset_subset_Icc (q Y : ℕ) :
    oddCoprimeFinset q Y ⊆ Finset.Icc 1 Y :=
  Finset.filter_subset _ _

/-- For $q > 1$ and $Y \ge 1$, the integer $1$ belongs to `oddCoprimeFinset q Y`. -/
theorem one_mem_oddCoprimeFinset {q Y : ℕ} (hq : 1 < q) (hY : 1 ≤ Y) :
    1 ∈ oddCoprimeFinset q Y := by
  rw [mem_oddCoprimeFinset_iff]
  exact ⟨le_rfl, hY, odd_one, fun hdvd ↦ by have := Nat.le_of_dvd zero_lt_one hdvd; omega⟩

private lemma card_filter_odd_Icc (Y : ℕ) :
    ((Finset.Icc 1 Y).filter Odd).card = (Y + 1) / 2 := by
  rw [← Finset.card_range ((Y + 1) / 2)]
  refine (Finset.card_bij (fun k _ ↦ 2 * k + 1) ?_ ?_ ?_).symm
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hk_le : 2 * k + 1 ≤ Y := by omega
    exact ⟨⟨by omega, hk_le⟩, ⟨k, rfl⟩⟩
  · intro a _ b _ hab
    omega
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨_, hnY⟩, ⟨k, rfl⟩⟩
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_range]
    omega

private lemma card_filter_dvd_Icc {q : ℕ} (hq : 0 < q) (Y : ℕ) :
    ((Finset.Icc 1 Y).filter (q ∣ ·)).card = Y / q := by
  have hcard : (Finset.Icc 1 (Y / q)).card = Y / q := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard]
  refine (Finset.card_bij (fun j _ ↦ q * j) ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hqj_pos : 1 ≤ q * j := Nat.mul_pos hq hj.1
    have hqj_le : q * j ≤ Y := by
      calc
        q * j ≤ q * (Y / q) := Nat.mul_le_mul_left q hj.2
        _ ≤ Y := Nat.mul_div_le Y q
    exact ⟨⟨hqj_pos, hqj_le⟩, dvd_mul_right q j⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hq hab
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnY⟩, ⟨j, rfl⟩⟩
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have : j = 0 := by omega
      subst this
      omega
    have hj_le : j ≤ Y / q := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hnY)
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_le⟩, rfl⟩

/-- Lower bound on the cardinality of `oddCoprimeFinset q Y`: for every $q > 0$ and
$Y \in \mathbb{N}$, $\#(\mathrm{oddCoprimeFinset}\ q\ Y) \ge \left(\frac{1}{2} -
\frac{1}{q}\right) Y$. -/
theorem card_oddCoprimeFinset_ge {q Y : ℕ} (hq : 0 < q) :
    (1 / 2 - 1 / (q : ℝ)) * (Y : ℝ) ≤ ((oddCoprimeFinset q Y).card : ℝ) := by
  have hsdiff :
      oddCoprimeFinset q Y = (Finset.Icc 1 Y).filter Odd \ (Finset.Icc 1 Y).filter (q ∣ ·) := by
    ext n
    simp only [mem_oddCoprimeFinset_iff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have hcard_le :
      ((Finset.Icc 1 Y).filter Odd).card ≤
        (oddCoprimeFinset q Y).card + ((Finset.Icc 1 Y).filter (q ∣ ·)).card := by
    rw [hsdiff]
    calc
      ((Finset.Icc 1 Y).filter Odd).card
        ≤ ((Finset.Icc 1 Y).filter Odd \ (Finset.Icc 1 Y).filter (q ∣ ·) ∪
            (Finset.Icc 1 Y).filter (q ∣ ·)).card := by
          rw [Finset.sdiff_union_self_eq_union]
          exact Finset.card_le_card Finset.subset_union_left
      _ ≤ _ := Finset.card_union_le _ _
  have hreal_le :
      (((Y + 1) / 2 : ℕ) : ℝ) - ((Y / q : ℕ) : ℝ) ≤ ((oddCoprimeFinset q Y).card : ℝ) := by
    have hcast :
        (((Finset.Icc 1 Y).filter Odd).card : ℝ) ≤
          ((oddCoprimeFinset q Y).card : ℝ) + (((Finset.Icc 1 Y).filter (q ∣ ·)).card : ℝ) := by
      exact_mod_cast hcard_le
    rw [card_filter_odd_Icc, card_filter_dvd_Icc hq] at hcast
    linarith
  have hodd_lb : (Y : ℝ) / 2 ≤ (((Y + 1) / 2 : ℕ) : ℝ) := by
    have hnat : Y ≤ 2 * ((Y + 1) / 2) := by omega
    have hreal : (Y : ℝ) ≤ 2 * (((Y + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hdvd_ub : ((Y / q : ℕ) : ℝ) ≤ (Y : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hsub : (1 / 2 - 1 / (q : ℝ)) * (Y : ℝ) = (Y : ℝ) / 2 - (Y : ℝ) / (q : ℝ) := by ring
  linarith

/-- For every $q \ge 3$ and $Y \in \mathbb{N}$,
$\#(\mathrm{oddCoprimeFinset}\ q\ Y) \ge \frac{1}{6} Y$. -/
theorem card_oddCoprimeFinset_ge_of_three_le {q Y : ℕ} (hq : 3 ≤ q) :
    (1 / 6 : ℝ) * (Y : ℝ) ≤ ((oddCoprimeFinset q Y).card : ℝ) := by
  have hq0 : 0 < q := by omega
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hq_real
  have h2 : (1 / 6 : ℝ) ≤ 1 / 2 - 1 / (q : ℝ) := by linarith
  have hmul : (1 / 6 : ℝ) * (Y : ℝ) ≤ (1 / 2 - 1 / (q : ℝ)) * (Y : ℝ) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  exact hmul.trans (card_oddCoprimeFinset_ge hq0)

/-- For every $q \ge 5$ and $Y \in \mathbb{N}$,
$\#(\mathrm{oddCoprimeFinset}\ q\ Y) \ge \frac{3}{10} Y$. -/
theorem card_oddCoprimeFinset_ge_of_five_le {q Y : ℕ} (hq : 5 ≤ q) :
    (3 / 10 : ℝ) * (Y : ℝ) ≤ ((oddCoprimeFinset q Y).card : ℝ) := by
  have hq0 : 0 < q := by omega
  have hq_real : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) ≤ 1 / 5 :=
    one_div_le_one_div_of_le (by norm_num) hq_real
  have h2 : (3 / 10 : ℝ) ≤ 1 / 2 - 1 / (q : ℝ) := by linarith
  have hmul : (3 / 10 : ℝ) * (Y : ℝ) ≤ (1 / 2 - 1 / (q : ℝ)) * (Y : ℝ) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  exact hmul.trans (card_oddCoprimeFinset_ge hq0)

/-! ### Bertrand Prime Selection and Net Lower Bound -/

/-- By Bertrand's postulate, for every real number $L \ge 2$ there exists a prime $q$ with
$L \le q < 2 L$. -/
theorem exists_prime_between {L : ℝ} (hL : 2 ≤ L) :
    ∃ q : ℕ, q.Prime ∧ L ≤ (q : ℝ) ∧ (q : ℝ) < 2 * L := by
  have h1_lt : (1 : ℝ) < L := by linarith
  have hceil_gt : 1 < ⌈L⌉₊ := Nat.lt_ceil.mpr (by simpa using h1_lt)
  have hceil_ge2 : 2 ≤ ⌈L⌉₊ := hceil_gt
  let n : ℕ := ⌈L⌉₊ - 1
  have hn0 : n ≠ 0 := by omega
  obtain ⟨q, hq_prime, hnq, hq2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  have hceil_le_q : ⌈L⌉₊ ≤ q := by omega
  have hL_le_q : L ≤ (q : ℝ) := by
    exact (Nat.le_ceil L).trans (by exact_mod_cast hceil_le_q)
  have hceil_lt : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn_lt : (n : ℝ) < L := by
    have hn_eq : (n : ℝ) = (⌈L⌉₊ : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ ⌈L⌉₊)
    linarith
  have hq_lt : (q : ℝ) < 2 * L := by
    have hq_le : (q : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hq2n
    linarith
  exact ⟨q, hq_prime, hL_le_q, hq_lt⟩

/-- For any real $K$ and natural number $Y$ satisfying $3 \le K \log Y$, there exists an odd prime
$q \ge 3$ with $K \log Y \le q \le 2 K \log Y$. -/
theorem exists_prime_between_mul_log {K : ℝ} {Y : ℕ} (hKY : 3 ≤ K * Real.log (Y : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ 3 ≤ q ∧
      K * Real.log (Y : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * (K * Real.log (Y : ℝ)) := by
  obtain ⟨q, hq_prime, hq_lb, hq_ub⟩ :=
    exists_prime_between (by linarith : (2 : ℝ) ≤ K * Real.log (Y : ℝ))
  have h3_real : (3 : ℝ) ≤ (q : ℝ) := hKY.trans hq_lb
  have hq3 : 3 ≤ q := by exact_mod_cast h3_real
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  exact ⟨q, hq_prime, hq_odd, hq3, hq_lb, hq_ub.le⟩

private lemma collapsedTripleCount_le_two_div_mul {K : ℝ} {q Y : ℕ}
    (hK : 0 < K) (hq : 0 < q) (hY : 1 ≤ Y) (hq_lb : K * Real.log (Y : ℝ) ≤ (q : ℝ)) :
    (collapsedTripleCount q Y : ℝ) ≤ (2 / K) * (Y : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hlog_nonneg : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
  have hlog_div : Real.log (Y : ℝ) / (q : ℝ) ≤ 1 / K := by
    rw [div_le_div_iff₀ hq_pos hK]
    linarith
  calc
    (collapsedTripleCount q Y : ℝ)
      ≤ 2 * (Y : ℝ) * Real.log (Y : ℝ) / (q : ℝ) := collapsedTripleCount_le hq
    _ = 2 * (Y : ℝ) * (Real.log (Y : ℝ) / (q : ℝ)) := by ring
    _ ≤ 2 * (Y : ℝ) * (1 / K) := mul_le_mul_of_nonneg_left hlog_div (by positivity)
    _ = (2 / K) * (Y : ℝ) := by ring

/-- Combined deterministic lower bound: when $q \ge 3$, $K > 0$, $Y \ge 1$, and
$K \log Y \le q$, we have
$\#(\mathrm{oddCoprimeFinset}\ q\ Y) - U_q(Y) \ge \left(\frac{1}{6} - \frac{2}{K}\right) Y$. -/
theorem card_oddCoprimeFinset_sub_collapsedTripleCount_ge {K : ℝ} {q Y : ℕ}
    (hK : 0 < K) (hq : 3 ≤ q) (hY : 1 ≤ Y) (hq_lb : K * Real.log (Y : ℝ) ≤ (q : ℝ)) :
    (1 / 6 - 2 / K) * (Y : ℝ) ≤
      ((oddCoprimeFinset q Y).card : ℝ) - (collapsedTripleCount q Y : ℝ) := by
  have hU_le := collapsedTripleCount_le_two_div_mul hK (by omega) hY hq_lb
  have hV_ge := card_oddCoprimeFinset_ge_of_three_le (Y := Y) hq
  linarith

/-- Sharper combined deterministic lower bound when $q \ge 5$:
$\#(\mathrm{oddCoprimeFinset}\ q\ Y) - U_q(Y) \ge \left(\frac{3}{10} - \frac{2}{K}\right) Y$. -/
theorem card_oddCoprimeFinset_sub_collapsedTripleCount_ge_of_five_le {K : ℝ} {q Y : ℕ}
    (hK : 0 < K) (hq : 5 ≤ q) (hY : 1 ≤ Y) (hq_lb : K * Real.log (Y : ℝ) ≤ (q : ℝ)) :
    (3 / 10 - 2 / K) * (Y : ℝ) ≤
      ((oddCoprimeFinset q Y).card : ℝ) - (collapsedTripleCount q Y : ℝ) := by
  have hU_le := collapsedTripleCount_le_two_div_mul hK (by omega) hY hq_lb
  have hV_ge := card_oddCoprimeFinset_ge_of_five_le (Y := Y) hq
  linarith

end Papers.arxiv_2607_05823
