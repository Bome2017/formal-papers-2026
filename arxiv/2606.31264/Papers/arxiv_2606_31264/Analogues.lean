module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Some new
   congruences and identities for $SOME(n)$, $DSOME(n)$, $\overline{SOME}(n)$ functions and
   analogues", arXiv:2606.31264, https://arxiv.org/abs/2606.31264. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2606_31264.Defs

import Mathlib.Data.ZMod.Basic

/-!
# General Partition-Family and Colored-Partition Analogues of `SOME`

Under standard Lean axioms, this module formalizes the divisibility, congruence, generating
series, and Möbius-inversion characterizations for the general partition-family analogue
$S_{\mathcal{P}}(n)$ and the colored-partition analogue $S_{\mathbf{c}}(n)$ from Gaurab Bardhan and
Nipen Saikia, *"Some new congruences and identities for $SOME(n)$, $DSOME(n)$,
$\overline{SOME}(n)$ functions and analogues"* (`arXiv:2606.31264`, Sections 4 and 5).

## Main declarations

- **Residue-class part counts across arbitrary partition families**:
  `totalPartsMod`, `totalPartsMod_def`, `totalPartsMod_empty`, `totalPartsMod_zero`,
  `totalPartsMod_of_ge`, and `sum_range_totalPartsMod`.
- **General partition-family congruences ($S_{\mathcal{P}}(n)$)**:
  - `partSomeWeight_modEq_four`: $\omega(\lambda) \equiv n \pmod{4}$ for every partition $\lambda$
    of $n$.
  - `familySome_modEq_four`, `familySome_four_mul_modEq_zero`, `familySome_two_mul_modEq_zero`:
    $S_{\mathcal{P}}(4n) \equiv 0 \pmod{4}$ and $S_{\mathcal{P}}(2n) \equiv 0 \pmod{2}$.
  - `familySome_modEq_lcm` and `familySome_modEq_zero_iff_sum_lcm`: general modulo-$k$ congruence
    and vanishing criterion via residue counts modulo $\mathrm{lcm}(2, k)$ for $k \ge 1$.
  - `familySome_modEq_three` and `familySome_modEq_zero_three_iff`: modulo-$3$ congruence and
    characterization $T_1(n) + T_2(n) \equiv T_4(n) + T_5(n) \pmod{3}$.
- **Colored-partition generating series, Möbius inversion, and congruences ($S_{\mathbf{c}}(n)$)**:
  - `hasSum_coloredSomeSeries` and `tsum_coloredSomeSeries`: coefficientwise infinite-series
    convergence of $\Gamma(X) \sum_{j \ge 1} (-1)^{j+1} j c_j X^j / (1 - X^j)$ to
    `coloredSomeSeries c` in `PowerSeries.WithPiTopology`.
  - `moebius_inversion_pos_iff`, `sum_divisors_dvd_iff`,
    `forall_pos_coloredSome_modEq_zero_iff_sum_divisors`, and
    `forall_pos_coloredSome_modEq_zero_iff`: full characterization
    $(\forall n \ge 1,\; S_{\mathbf{c}}(n) \equiv 0 \pmod{k}) \iff
    (\forall j \ge 1,\; k \mid j c_j)$ via unit cancellation of
    `PowerSeries.weightedPartitionSeries (ZMod k) c` and Möbius inversion.
  - `forall_pos_coloredSome_modEq_zero_three_iff` and
    `forall_pos_coloredSome_modEq_zero_four_iff`: explicit modulo-$3$ and modulo-$4$ criteria on
    the color multiplicity sequence $c$.
  - `multipleColoredPartitions`, `multipleColoredSome`, `multipleColoredPartitionsEquiv`,
    `multipleColoredSome_eq_coloredSome`, `multipleColoredSome_modEq_zero`: colored partitions
    whose parts are multiples of $k$ satisfy $S_{\mathbf{c}, k}(n) \equiv 0 \pmod{k}$.
  - `dvd_coloredSome_const` and `coloredSome_const_modEq_zero`: constant $k$-colored partitions
    satisfy $k \mid S_k(n)$.
- **Intended-domain non-vacuity and sharpness benchmarks**:
  `benchmarkColorSeq`, `forall_pos_coloredSome_benchmarkColorSeq_modEq_zero_four`,
  `coloredSome_benchmarkColorSeq_one`, `not_four_dvd_benchmarkColorSeq_four`, and
  `not_familySome_modEq_zero_iff_sum_lcm_at_zero`.

## Source correspondence

Source file: `Nsome.tex` (lines 797–1134):
- Section 4, `\label{b3}` (lines 813–852): `partSomeWeight_modEq_four`.
- Section 4, `\label{2n}` (lines 854–870): `familySome_modEq_four`,
  `familySome_four_mul_modEq_zero`, `familySome_two_mul_modEq_zero`.
- Section 4, `\label{Tb2}` (lines 872–912): `totalPartsMod`, `familySome_modEq_three`,
  `familySome_modEq_zero_three_iff`.
- Section 4, `\label{Tb3}` (lines 914–940): `familySome_modEq_lcm`,
  `familySome_modEq_zero_iff_sum_lcm`.
- Section 5, `\label{Tc1}` (lines 954–995): `hasSum_coloredSomeSeries`, `tsum_coloredSomeSeries`.
- Section 5, Möbius inversion & `\label{t5}` (lines 996–1094): `moebius_inversion_pos_iff`,
  `sum_divisors_dvd_iff`, `forall_pos_coloredSome_modEq_zero_iff_sum_divisors`,
  `forall_pos_coloredSome_modEq_zero_iff`.
- Section 5, Corollaries (lines 1097–1133): `forall_pos_coloredSome_modEq_zero_three_iff`,
  `forall_pos_coloredSome_modEq_zero_four_iff`, `multipleColoredPartitions`, `multipleColoredSome`,
  `multipleColoredPartitionsEquiv`, `multipleColoredSome_eq_coloredSome`,
  `multipleColoredSome_modEq_zero`, `dvd_coloredSome_const`, `coloredSome_const_modEq_zero`.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2606_31264

/-! ### Section 1: Residue-Class Part Counts Across Arbitrary Partition Families -/

/-- Total number of parts congruent to `r` modulo `m` (counted with multiplicity) occurring across
all partitions in the family `A n` of partitions of `n`. -/
def totalPartsMod (A : ∀ n : ℕ, Finset (Nat.Partition n)) (m r n : ℕ) : ℕ :=
  ∑ p ∈ A n, Multiset.card (p.parts.filter fun a ↦ a % m = r)

/-- Definitional unfolding of `totalPartsMod`. -/
theorem totalPartsMod_def (A : ∀ n : ℕ, Finset (Nat.Partition n)) (m r n : ℕ) :
    totalPartsMod A m r n = ∑ p ∈ A n, Multiset.card (p.parts.filter fun a ↦ a % m = r) := by
  rfl

@[simp]
theorem totalPartsMod_empty (m r n : ℕ) : totalPartsMod (fun _ ↦ ∅) m r n = 0 := by
  simp [totalPartsMod_def]

/-- If the partition family `A n` is empty at `n`, then `totalPartsMod A m r n = 0`. -/
theorem totalPartsMod_eq_zero_of_empty {A : ∀ n : ℕ, Finset (Nat.Partition n)} {m r n : ℕ}
    (h : A n = ∅) : totalPartsMod A m r n = 0 := by
  rw [totalPartsMod_def, h, Finset.sum_empty]

@[simp]
theorem totalPartsMod_zero (A : ∀ n : ℕ, Finset (Nat.Partition n)) (m r : ℕ) :
    totalPartsMod A m r 0 = 0 := by
  rw [totalPartsMod_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hp : p.parts = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    have hpos := p.parts_pos ha
    have hle : a ≤ 0 := by simpa [p.parts_sum] using Multiset.le_sum_of_mem ha
    omega
  rw [hp]
  simp

@[simp]
theorem totalPartsMod_of_ge {A : ∀ n : ℕ, Finset (Nat.Partition n)} {m r n : ℕ}
    (hm : 1 ≤ m) (hr : m ≤ r) : totalPartsMod A m r n = 0 := by
  rw [totalPartsMod_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro a _ hmod
  have hlt : a % m < m := Nat.mod_lt a hm
  omega

private theorem sum_range_card_filter_mod (s : Multiset ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range m, Multiset.card (s.filter fun a ↦ a % m = r) = Multiset.card s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have hlt : a % m < m := Nat.mod_lt a hm
    have hstep : ∀ r ∈ Finset.range m,
        Multiset.card (((a ::ₘ s).filter fun x ↦ x % m = r)) =
          Multiset.card (s.filter fun x ↦ x % m = r) + if a % m = r then 1 else 0 := by
      intro r _
      by_cases h : a % m = r
      · rw [Multiset.filter_cons_of_pos (p := fun x ↦ x % m = r) s h, Multiset.card_cons,
          ite_eq_left h]
      · rw [Multiset.filter_cons_of_neg (p := fun x ↦ x % m = r) s h, ite_eq_right h, add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_range.mpr hlt), Multiset.card_cons]

/-- Summing `totalPartsMod A m r n` over all residues `0 ≤ r < m` (with `1 ≤ m`) recovers the total
number of parts across all partitions in `A n`. -/
theorem sum_range_totalPartsMod (A : ∀ n : ℕ, Finset (Nat.Partition n)) {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) :
    ∑ r ∈ Finset.range m, totalPartsMod A m r n = ∑ p ∈ A n, Multiset.card p.parts := by
  simp_rw [totalPartsMod_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ sum_range_card_filter_mod p.parts hm

/-! ### Section 2: Modulo 4 and Modulo 2 Congruences for $S_{\mathcal{P}}(n)$ -/

/-- For every integer partition `p` of `n`, the parity-signed part weight satisfies
$\omega(p) \equiv n \pmod{4}$. -/
theorem partSomeWeight_modEq_four {n : ℕ} (p : Nat.Partition n) :
    partSomeWeight p ≡ (n : ℤ) [ZMOD 4] := by
  rw [partSomeWeight_eq_sub_two_mul_evenPartSum, Int.modEq_iff_dvd]
  obtain ⟨h, hh⟩ := even_evenPartSum p
  refine ⟨(h : ℤ), ?_⟩
  rw [hh]
  push_cast
  ring

/-- For any partition family `A` and any `n : ℕ`, $S_{\mathcal{P}}(n) \equiv |A(n)| \cdot n
\pmod{4}$. -/
theorem familySome_modEq_four (A : ∀ n : ℕ, Finset (Nat.Partition n)) (n : ℕ) :
    familySome A n ≡ ((A n).card : ℤ) * (n : ℤ) [ZMOD 4] := by
  rw [familySome_def, Int.modEq_iff_dvd]
  have hconst : ((A n).card : ℤ) * (n : ℤ) = ∑ _p ∈ A n, (n : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun p _ ↦ Int.modEq_iff_dvd.mp (partSomeWeight_modEq_four p)

/-- For any partition family `A` and any `n : ℕ`, $S_{\mathcal{P}}(4n) \equiv 0 \pmod{4}$. -/
theorem familySome_four_mul_modEq_zero (A : ∀ n : ℕ, Finset (Nat.Partition n)) (n : ℕ) :
    familySome A (4 * n) ≡ 0 [ZMOD 4] := by
  refine (familySome_modEq_four A (4 * n)).trans ?_
  rw [Int.modEq_zero_iff_dvd]
  refine ⟨((A (4 * n)).card : ℤ) * (n : ℤ), ?_⟩
  push_cast
  ring

/-- For any partition family `A` and any `n : ℕ`, $S_{\mathcal{P}}(2n) \equiv 0 \pmod{2}$. -/
theorem familySome_two_mul_modEq_zero (A : ∀ n : ℕ, Finset (Nat.Partition n)) (n : ℕ) :
    familySome A (2 * n) ≡ 0 [ZMOD 2] := by
  have h4 : familySome A (2 * n) ≡ ((A (2 * n)).card : ℤ) * ((2 * n : ℕ) : ℤ) [ZMOD 2] :=
    (familySome_modEq_four A (2 * n)).of_dvd (by decide : (2 : ℤ) ∣ 4)
  refine h4.trans ?_
  rw [Int.modEq_zero_iff_dvd]
  refine ⟨((A (2 * n)).card : ℤ) * (n : ℤ), ?_⟩
  push_cast
  ring

/-! ### Section 3: Modulo $k$ and Modulo $3$ Characterizations of $S_{\mathcal{P}}(n)$ -/

private theorem signed_part_modEq_mod_of_even_of_dvd {k L : ℕ} (h2 : 2 ∣ L) (hk : k ∣ L)
    (a : ℕ) :
    (-1 : ℤ) ^ (a + 1) * (a : ℤ) ≡
      (-1 : ℤ) ^ (a % L + 1) * ((a % L : ℕ) : ℤ) [ZMOD (k : ℤ)] := by
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := hk
  set q := a / L
  set r := a % L
  have hdiv : a = L * q + r := (Nat.div_add_mod a L).symm
  have hsign : (-1 : ℤ) ^ (a + 1) = (-1 : ℤ) ^ (r + 1) := by
    rw [hdiv, hu, show 2 * u * q + r + 1 = (r + 1) + 2 * (u * q) by ring, pow_add,
      (even_two_mul (u * q)).neg_one_pow, mul_one]
  rw [hsign, Int.modEq_iff_dvd]
  refine ⟨-((-1 : ℤ) ^ (r + 1) * (v : ℤ) * (q : ℤ)), ?_⟩
  rw [hdiv, hv]
  push_cast
  ring

private theorem multiset_sum_signed_modEq_mod {k L : ℕ} (h2 : 2 ∣ L) (hk : k ∣ L)
    (s : Multiset ℕ) :
    (s.map fun a : ℕ ↦ (-1 : ℤ) ^ (a + 1) * (a : ℤ)).sum ≡
      (s.map fun a : ℕ ↦ (-1 : ℤ) ^ (a % L + 1) * ((a % L : ℕ) : ℤ)).sum [ZMOD (k : ℤ)] := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (signed_part_modEq_mod_of_even_of_dvd h2 hk a).add ih

private theorem multiset_sum_signed_mod_eq_sum_range {L : ℕ} (hL : 1 ≤ L) (s : Multiset ℕ) :
    (s.map fun a : ℕ ↦ (-1 : ℤ) ^ (a % L + 1) * ((a % L : ℕ) : ℤ)).sum =
      ∑ r ∈ Finset.range L,
        (-1 : ℤ) ^ (r + 1) * (r : ℤ) * ((Multiset.card (s.filter fun a ↦ a % L = r) : ℕ) : ℤ) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hlt : a % L < L := Nat.mod_lt a hL
    have hstep : ∀ r ∈ Finset.range L,
        (-1 : ℤ) ^ (r + 1) * (r : ℤ) *
            ((Multiset.card (((a ::ₘ s).filter fun x ↦ x % L = r)) : ℕ) : ℤ) =
          (-1 : ℤ) ^ (r + 1) * (r : ℤ) *
            ((Multiset.card (s.filter fun x ↦ x % L = r) : ℕ) : ℤ) +
          if a % L = r then (-1 : ℤ) ^ (a % L + 1) * ((a % L : ℕ) : ℤ) else 0 := by
      intro r _
      by_cases h : a % L = r
      · rw [Multiset.filter_cons_of_pos (p := fun x ↦ x % L = r) s h, Multiset.card_cons,
          ite_eq_left h, h]
        push_cast
        ring
      · rw [Multiset.filter_cons_of_neg (p := fun x ↦ x % L = r) s h, ite_eq_right h, add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_range.mpr hlt), add_comm]

/-- For every integer `k ≥ 1` and partition `p` of `n`, with $L = \mathrm{lcm}(2, k)$, the weight
$\omega(p)$ is congruent modulo $k$ to $\sum_{r=0}^{L-1} (-1)^{r+1} r \cdot \#\{a \in p : a \equiv r
\pmod L\}$. -/
theorem partSomeWeight_modEq_sum_lcm {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (p : Nat.Partition n) :
    partSomeWeight p ≡
      ∑ r ∈ Finset.range (Nat.lcm 2 k),
        (-1 : ℤ) ^ (r + 1) * (r : ℤ) *
          ((Multiset.card (p.parts.filter fun a ↦ a % Nat.lcm 2 k = r) : ℕ) : ℤ)
      [ZMOD (k : ℤ)] := by
  have hL : 1 ≤ Nat.lcm 2 k := Nat.lcm_pos two_pos hk
  rw [partSomeWeight_eq_sum_map, ← multiset_sum_signed_mod_eq_sum_range hL p.parts]
  exact multiset_sum_signed_modEq_mod (Nat.dvd_lcm_left 2 k) (Nat.dvd_lcm_right 2 k) p.parts

/-- For any positive integer `k` ($1 \le k$), partition family `A`, and `n : ℕ`, with
$L = \mathrm{lcm}(2, k)$,
$S_{\mathcal{P}}(n) \equiv \sum_{r=0}^{L-1} (-1)^{r+1} r \, M_r(n) \pmod{k}$. -/
theorem familySome_modEq_lcm {k : ℕ} (hk : 1 ≤ k) (A : ∀ n : ℕ, Finset (Nat.Partition n))
    (n : ℕ) :
    familySome A n ≡
      ∑ r ∈ Finset.range (Nat.lcm 2 k),
        (-1 : ℤ) ^ (r + 1) * (r : ℤ) * (totalPartsMod A (Nat.lcm 2 k) r n : ℤ)
      [ZMOD (k : ℤ)] := by
  have hsum :
      ∑ r ∈ Finset.range (Nat.lcm 2 k),
          (-1 : ℤ) ^ (r + 1) * (r : ℤ) * (totalPartsMod A (Nat.lcm 2 k) r n : ℤ) =
        ∑ p ∈ A n, ∑ r ∈ Finset.range (Nat.lcm 2 k),
          (-1 : ℤ) ^ (r + 1) * (r : ℤ) *
            ((Multiset.card (p.parts.filter fun a ↦ a % Nat.lcm 2 k = r) : ℕ) : ℤ) := by
    simp_rw [totalPartsMod_def, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [familySome_def, hsum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun p _ ↦ Int.modEq_iff_dvd.mp (partSomeWeight_modEq_sum_lcm hk p)

/-- Characterization of $S_{\mathcal{P}}(n) \equiv 0 \pmod{k}$ for $k \ge 1$ in terms of residue
counts $M_r(n)$ modulo $L = \mathrm{lcm}(2, k)$. -/
theorem familySome_modEq_zero_iff_sum_lcm {k : ℕ} (hk : 1 ≤ k)
    (A : ∀ n : ℕ, Finset (Nat.Partition n)) (n : ℕ) :
    familySome A n ≡ 0 [ZMOD (k : ℤ)] ↔
      (∑ r ∈ Finset.range (Nat.lcm 2 k),
        (-1 : ℤ) ^ (r + 1) * (r : ℤ) * (totalPartsMod A (Nat.lcm 2 k) r n : ℤ)) ≡
        0 [ZMOD (k : ℤ)] := by
  have hcong := familySome_modEq_lcm hk A n
  exact ⟨fun h ↦ hcong.symm.trans h, fun h ↦ hcong.trans h⟩

/-- Modulo-$3$ congruence for any partition family `A`:
$S_{\mathcal{P}}(n) \equiv T_1(n) + T_2(n) - T_4(n) - T_5(n) \pmod{3}$, where $T_r(n)$ counts parts
congruent to $r \pmod{6}$ with multiplicity across `A n`. -/
theorem familySome_modEq_three (A : ∀ n : ℕ, Finset (Nat.Partition n)) (n : ℕ) :
    familySome A n ≡
      (totalPartsMod A 6 1 n : ℤ) + (totalPartsMod A 6 2 n : ℤ) -
        (totalPartsMod A 6 4 n : ℤ) - (totalPartsMod A 6 5 n : ℤ) [ZMOD 3] := by
  have h6 := familySome_modEq_lcm (by omega : 1 ≤ 3) A n
  have hlcm : Nat.lcm 2 3 = 6 := by decide
  rw [hlcm] at h6
  refine h6.trans ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨(totalPartsMod A 6 2 n : ℤ) - (totalPartsMod A 6 3 n : ℤ) +
      (totalPartsMod A 6 4 n : ℤ) - 2 * (totalPartsMod A 6 5 n : ℤ), ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Modulo-$3$ vanishing criterion for $S_{\mathcal{P}}(n)$:
$S_{\mathcal{P}}(n) \equiv 0 \pmod{3}$ if and only if
$T_1(n) + T_2(n) \equiv T_4(n) + T_5(n) \pmod{3}$. -/
theorem familySome_modEq_zero_three_iff (A : ∀ n : ℕ, Finset (Nat.Partition n)) (n : ℕ) :
    familySome A n ≡ 0 [ZMOD 3] ↔
      totalPartsMod A 6 1 n + totalPartsMod A 6 2 n ≡
        totalPartsMod A 6 4 n + totalPartsMod A 6 5 n [MOD 3] := by
  have hcong := familySome_modEq_three A n
  rw [← Int.natCast_modEq_iff]
  constructor
  · intro h0
    have hdiff : (totalPartsMod A 6 1 n : ℤ) + (totalPartsMod A 6 2 n : ℤ) -
        (totalPartsMod A 6 4 n : ℤ) - (totalPartsMod A 6 5 n : ℤ) ≡ 0 [ZMOD 3] :=
      hcong.symm.trans h0
    rw [Int.modEq_iff_dvd] at hdiff ⊢
    obtain ⟨q, hq⟩ := hdiff
    refine ⟨q, ?_⟩
    push_cast
    linarith
  · intro hmod
    refine hcong.trans ?_
    rw [Int.modEq_iff_dvd] at hmod ⊢
    obtain ⟨q, hq⟩ := hmod
    refine ⟨q, ?_⟩
    push_cast at hq
    linarith

/-! ### Section 4: Colored-Partition Generating Series, Small-`n` Values, and Möbius Inversion -/

/-- Infinite-series representation of `coloredSomeSeries c` in `PowerSeries.WithPiTopology`:
$\sum_{j=0}^\infty P_{\mathbf{c}}(X) \cdot (-1)^{j+2} (j+1) c(j+1) \frac{X^{j+1}}{1 - X^{j+1}} =
\sum_{n=0}^\infty S_{\mathbf{c}}(n) X^n$. -/
theorem hasSum_coloredSomeSeries (c : ℕ → ℕ) :
    HasSum
      (fun j : ℕ ↦
        PowerSeries.weightedPartitionSeries ℤ c *
          PaperLib.PowerSeries.lambertTerm
            ((-1 : ℤ) ^ (j + 2) * ((j + 1 : ℕ) : ℤ) * (c (j + 1) : ℤ)) (j + 1) (j + 1))
      (coloredSomeSeries c) := by
  let a : ℕ → ℤ := fun m ↦ (-1 : ℤ) ^ (m + 1) * (m : ℤ) * (c m : ℤ)
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hvanish : ∀ j ∉ Finset.range n,
      (PowerSeries.weightedPartitionSeries ℤ c *
        PaperLib.PowerSeries.lambertTerm (a (j + 1)) (j + 1) (j + 1)).coeff n = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have huv2 : uv.2 ≤ n := by
      have := Finset.mem_antidiagonal.mp huv
      omega
    rw [PaperLib.PowerSeries.coeff_lambertTerm]
    split_ifs with hcond
    · omega
    · simp
  have hfin :
      ∑ j ∈ Finset.range n,
          (PowerSeries.weightedPartitionSeries ℤ c *
            PaperLib.PowerSeries.lambertTerm (a (j + 1)) (j + 1) (j + 1)).coeff n =
        (coloredSomeSeries c).coeff n := by
    rw [← map_sum, ← Finset.mul_sum, coloredSomeSeries_eq c, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have huv2 : uv.2 ≤ n := by
      have := Finset.mem_antidiagonal.mp huv
      omega
    congr 1
    have hreindex :
        ∑ j ∈ Finset.range n, PaperLib.PowerSeries.lambertTerm (a (j + 1)) (j + 1) (j + 1) =
          ∑ m ∈ Finset.Icc 1 n, PaperLib.PowerSeries.lambertTerm (a m) m m := by
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact Finset.mem_range.mpr (by omega)
      · intro _ _; omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        omega
    rw [hreindex, PaperLib.PowerSeries.lambertSeries_def]
    exact PaperLib.PowerSeries.coeff_sum_lambertTerm_eq_coeff_shiftedLambertSeries
      (a := a) (s := id) (fun _ _ ↦ le_rfl) huv2
  exact hfin ▸ hasSum_sum_of_ne_finset_zero hvanish

/-- Topological `tsum` form of `hasSum_coloredSomeSeries` in `PowerSeries.WithPiTopology`. -/
theorem tsum_coloredSomeSeries (c : ℕ → ℕ) :
    (∑' j : ℕ,
      PowerSeries.weightedPartitionSeries ℤ c *
        PaperLib.PowerSeries.lambertTerm
          ((-1 : ℤ) ^ (j + 2) * ((j + 1 : ℕ) : ℤ) * (c (j + 1) : ℤ)) (j + 1) (j + 1)) =
      coloredSomeSeries c :=
  (hasSum_coloredSomeSeries c).tsum_eq

/-- At `n = 1`, `coloredSome c 1 = c 1` for every color multiplicity sequence `c`. -/
@[simp]
theorem coloredSome_one (c : ℕ → ℕ) : coloredSome c 1 = (c 1 : ℤ) := by
  rw [coloredSome_eq_sum_weightedPartitionCount]
  have h1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  rw [h1, Finset.sum_singleton, Nat.sub_self, Combinatorics.weightedPartitionCount_zero,
    Nat.divisors_one, Finset.sum_singleton]
  ring

/-- At `n = 2`, `coloredSome c 2 = (c 1)^2 + c 1 - 2 c 2` for every color multiplicity sequence
`c`. -/
theorem coloredSome_two (c : ℕ → ℕ) :
    coloredSome c 2 = (c 1 : ℤ) ^ 2 + (c 1 : ℤ) - 2 * (c 2 : ℤ) := by
  rw [coloredSome_eq_sum_weightedPartitionCount]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), show 2 - 1 = 1 from rfl, Nat.sub_self,
    Combinatorics.weightedPartitionCount_one, Combinatorics.weightedPartitionCount_zero,
    Nat.divisors_one, Nat.prime_two.divisors, Finset.sum_singleton, Finset.sum_pair (by decide)]
  ring

/-- Classical Möbius inversion equivalence for integer-valued functions on positive integers:
$F(n) = \sum_{d \mid n} f(d)$ for all $n \ge 1$ if and only if
$f(n) = \sum_{d \mid n} \mu(d) F(n / d)$ for all $n \ge 1$. -/
theorem moebius_inversion_pos_iff (F f : ℕ → ℤ) :
    (∀ n : ℕ, 1 ≤ n → F n = ∑ d ∈ n.divisors, f d) ↔
      ∀ n : ℕ, 1 ≤ n →
        f n = ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * F (n / d) := by
  have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := F)
  have hcast : ∀ n : ℕ,
      (∑ x ∈ n.divisorsAntidiagonal, Int.cast (ArithmeticFunction.moebius x.1) * F x.2) =
        ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * F (n / d) := fun n ↦ by
    simp only [Int.cast_id]
    exact Nat.sum_divisorsAntidiagonal fun x y ↦ ArithmeticFunction.moebius x * F y
  refine Iff.trans ?_ (Iff.trans h ?_)
  · refine forall_congr' fun n ↦ ?_
    exact ⟨fun hn hpos ↦ (hn hpos).symm, fun hn hle ↦ (hn hle).symm⟩
  · refine forall_congr' fun n ↦ ?_
    exact ⟨fun hn hle ↦ by rw [← hn hle, hcast n], fun hn hpos ↦ by rw [hcast n, ← hn hpos]⟩

/-- Divisor-sum divisibility equivalence via Möbius inversion: an integer `m` divides
$\sum_{d \mid n} a(d)$ for every $n \ge 1$ if and only if `m` divides $a(j)$ for every $j \ge 1$. -/
theorem sum_divisors_dvd_iff (a : ℕ → ℤ) (m : ℤ) :
    (∀ n : ℕ, 1 ≤ n → m ∣ ∑ d ∈ n.divisors, a d) ↔ ∀ j : ℕ, 1 ≤ j → m ∣ a j := by
  constructor
  · intro h j hj
    let F : ℕ → ℤ := fun n ↦ ∑ d ∈ n.divisors, a d
    have hinv : a j = ∑ d ∈ j.divisors, ArithmeticFunction.moebius d * F (j / d) :=
      (moebius_inversion_pos_iff F a).mp (fun _ _ ↦ rfl) j hj
    rw [hinv]
    refine Finset.dvd_sum fun d hd ↦ ?_
    have hdvd : d ∣ j := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hq1 : 1 ≤ j / d := Nat.div_pos (Nat.le_of_dvd hj hdvd) hd1
    exact dvd_mul_of_dvd_right (h (j / d) hq1) _
  · intro h n _
    exact Finset.dvd_sum fun d hd ↦ h d (Nat.pos_of_mem_divisors hd)

/-- Generating-series unit-cancellation step modulo `k`: $S_{\mathbf{c}}(n) \equiv 0 \pmod{k}$ for
all $n \ge 1$ if and only if $k \mid \sum_{j \mid n} (-1)^{j+1} j c_j$ for all $n \ge 1$. -/
theorem forall_pos_coloredSome_modEq_zero_iff_sum_divisors (c : ℕ → ℕ) (k : ℕ) :
    (∀ n : ℕ, 1 ≤ n → coloredSome c n ≡ 0 [ZMOD (k : ℤ)]) ↔
      ∀ n : ℕ, 1 ≤ n →
        (k : ℤ) ∣ ∑ j ∈ n.divisors, (-1 : ℤ) ^ (j + 1) * (j : ℤ) * (c j : ℤ) := by
  let φ : ℤ →+* ZMod k := Int.castRingHom (ZMod k)
  let a : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ (j + 1) * (j : ℤ) * (c j : ℤ)
  have hseries_lhs :
      (∀ n : ℕ, 1 ≤ n → coloredSome c n ≡ 0 [ZMOD (k : ℤ)]) ↔
        (coloredSomeSeries c).map φ = 0 := by
    rw [PowerSeries.ext_iff]
    constructor
    · intro h n
      rw [PowerSeries.coeff_map, coeff_coloredSomeSeries, map_zero]
      rcases eq_or_ne n 0 with rfl | hn
      · rw [coloredSome_zero, map_zero]
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mpr
          (Int.modEq_zero_iff_dvd.mp (h n (Nat.pos_of_ne_zero hn)))
    · intro h n hn
      have hn0 := h n
      rw [PowerSeries.coeff_map, coeff_coloredSomeSeries, map_zero] at hn0
      exact Int.modEq_zero_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hn0)
  have hmap_eq :
      (coloredSomeSeries c).map φ =
        PowerSeries.weightedPartitionSeries (ZMod k) c *
          (PaperLib.PowerSeries.lambertSeries a).map φ := by
    have hm := congrArg (PowerSeries.map φ) (coloredSomeSeries_eq c)
    rwa [map_mul, PowerSeries.map_weightedPartitionSeries] at hm
  have hunit :
      (coloredSomeSeries c).map φ = 0 ↔
        (PaperLib.PowerSeries.lambertSeries a).map φ = 0 := by
    rw [hmap_eq]
    exact (PowerSeries.isUnit_weightedPartitionSeries (ZMod k) c).mul_right_eq_zero
  have hseries_rhs :
      (PaperLib.PowerSeries.lambertSeries a).map φ = 0 ↔
        ∀ n : ℕ, 1 ≤ n → (k : ℤ) ∣ ∑ j ∈ n.divisors, a j := by
    rw [PowerSeries.ext_iff]
    constructor
    · intro h n _
      have hn0 := h n
      rw [PowerSeries.coeff_map, PaperLib.PowerSeries.coeff_lambertSeries, map_zero] at hn0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hn0
    · intro h n
      rw [PowerSeries.coeff_map, PaperLib.PowerSeries.coeff_lambertSeries, map_zero]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mpr (h n (Nat.pos_of_ne_zero hn))
  exact hseries_lhs.trans (hunit.trans hseries_rhs)

/-- Complete divisibility characterization for the colored-partition analogue $S_{\mathbf{c}}(n)$:
$S_{\mathbf{c}}(n) \equiv 0 \pmod{k}$ for every integer $n \ge 1$ if and only if $k \mid j c_j$ for
every integer $j \ge 1$. -/
theorem forall_pos_coloredSome_modEq_zero_iff (c : ℕ → ℕ) (k : ℕ) :
    (∀ n : ℕ, 1 ≤ n → coloredSome c n ≡ 0 [ZMOD (k : ℤ)]) ↔
      ∀ j : ℕ, 1 ≤ j → k ∣ j * c j := by
  rw [forall_pos_coloredSome_modEq_zero_iff_sum_divisors, sum_divisors_dvd_iff]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  have hsign :
      ((k : ℤ) ∣ (-1 : ℤ) ^ (j + 1) * (j : ℤ) * (c j : ℤ)) ↔
        ((k : ℤ) ∣ ((j * c j : ℕ) : ℤ)) := by
    rw [mul_assoc, ← Nat.cast_mul]
    constructor
    · intro hd
      have hd' := dvd_mul_of_dvd_right hd ((-1 : ℤ) ^ (j + 1))
      rwa [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨j + 1, by ring⟩, one_mul] at hd'
    · intro hd
      exact dvd_mul_of_dvd_right hd _
  exact hsign.trans Int.ofNat_dvd

/-! ### Section 5: Modulo-3, Modulo-4, Multiple-of-`k`, and Constant-Color Corollaries -/

/-- Modulo-$3$ criterion for $S_{\mathbf{c}}(n)$: $S_{\mathbf{c}}(n) \equiv 0 \pmod{3}$ for every
$n \ge 1$ if and only if $3 \mid c_j$ for every $j \ge 1$ not divisible by $3$ (with no restriction
on $c_j$ when $3 \mid j$). -/
theorem forall_pos_coloredSome_modEq_zero_three_iff (c : ℕ → ℕ) :
    (∀ n : ℕ, 1 ≤ n → coloredSome c n ≡ 0 [ZMOD 3]) ↔
      ∀ j : ℕ, 1 ≤ j → ¬ 3 ∣ j → 3 ∣ c j := by
  have h := forall_pos_coloredSome_modEq_zero_iff c 3
  change (∀ n : ℕ, 1 ≤ n → coloredSome c n ≡ 0 [ZMOD 3]) ↔ _ at h
  rw [h]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hdvd hndvd
    exact (Nat.prime_three.dvd_mul.mp hdvd).resolve_left hndvd
  · intro hcond
    by_cases h3 : 3 ∣ j
    · exact dvd_mul_of_dvd_left h3 (c j)
    · exact dvd_mul_of_dvd_right (hcond h3) j

private theorem four_dvd_mul_iff (j x : ℕ) :
    4 ∣ j * x ↔ ((j % 4 = 1 ∨ j % 4 = 3) → 4 ∣ x) ∧ (j % 4 = 2 → 2 ∣ x) := by
  have hdiv : j = 4 * (j / 4) + j % 4 := (Nat.div_add_mod j 4).symm
  have hrem : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  generalize hr_eq : j % 4 = r at hdiv hrem ⊢
  generalize hq_eq : j / 4 = q at hdiv
  generalize hb : q * x = b
  rcases hrem with hr | hr | hr | hr
  · constructor
    · intro _
      exact ⟨fun h13 ↦ by omega, fun h2 ↦ by omega⟩
    · intro _
      exact ⟨b, by rw [hdiv, hr, ← hb]; ring⟩
  · constructor
    · rintro ⟨m, hm⟩
      refine ⟨fun _ ↦ ⟨m - b, ?_⟩, fun h2 ↦ by omega⟩
      have hmul : j * x = 4 * b + x := by rw [hdiv, hr, ← hb]; ring
      omega
    · intro hcond
      obtain ⟨m, hm⟩ := hcond.1 (Or.inl hr)
      exact ⟨b + m, by rw [hdiv, hr, ← hb, hm]; ring⟩
  · constructor
    · rintro ⟨m, hm⟩
      refine ⟨fun h13 ↦ by omega, fun _ ↦ ⟨m - b, ?_⟩⟩
      have hmul : j * x = 4 * b + 2 * x := by rw [hdiv, hr, ← hb]; ring
      omega
    · intro hcond
      obtain ⟨m, hm⟩ := hcond.2 hr
      exact ⟨b + m, by rw [hdiv, hr, ← hb, hm]; ring⟩
  · constructor
    · rintro ⟨m, hm⟩
      refine ⟨fun _ ↦ ⟨3 * m - 3 * b - 2 * x, ?_⟩, fun h2 ↦ by omega⟩
      have hmul : 3 * (j * x) = 4 * (3 * b + 2 * x) + x := by rw [hdiv, hr, ← hb]; ring
      omega
    · intro hcond
      obtain ⟨m, hm⟩ := hcond.1 (Or.inr hr)
      exact ⟨j * m, by rw [hm]; ring⟩

/-- Modulo-$4$ criterion for $S_{\mathbf{c}}(n)$: $S_{\mathbf{c}}(n) \equiv 0 \pmod{4}$ for every
$n \ge 1$ if and only if for every $j \ge 1$, $4 \mid c_j$ when $j \equiv 1, 3 \pmod{4}$ and
$2 \mid c_j$ when $j \equiv 2 \pmod{4}$ (with no restriction when $j \equiv 0 \pmod{4}$). -/
theorem forall_pos_coloredSome_modEq_zero_four_iff (c : ℕ → ℕ) :
    (∀ n : ℕ, 1 ≤ n → coloredSome c n ≡ 0 [ZMOD 4]) ↔
      ∀ j : ℕ, 1 ≤ j → ((j % 4 = 1 ∨ j % 4 = 3) → 4 ∣ c j) ∧ (j % 4 = 2 → 2 ∣ c j) := by
  have h := forall_pos_coloredSome_modEq_zero_iff c 4
  change (∀ n : ℕ, 1 ≤ n → coloredSome c n ≡ 0 [ZMOD 4]) ↔ _ at h
  rw [h]
  exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ four_dvd_mul_iff j (c j)

/-- Finite set of `c`-colored partitions of `n` in which every part size is a multiple of `k`. -/
noncomputable def multipleColoredPartitions (c : ℕ → ℕ) (k n : ℕ) :
    Finset (Combinatorics.ColoredPartition c n) :=
  Finset.univ.filter fun Λ ↦ ∀ p ∈ Λ.parts, k ∣ p.1

/-- Definitional unfolding of `multipleColoredPartitions`. -/
theorem multipleColoredPartitions_def (c : ℕ → ℕ) (k n : ℕ) :
    multipleColoredPartitions c k n = Finset.univ.filter fun Λ ↦ ∀ p ∈ Λ.parts, k ∣ p.1 := by
  rfl

@[simp, grind =]
theorem mem_multipleColoredPartitions {c : ℕ → ℕ} {k n : ℕ}
    {Λ : Combinatorics.ColoredPartition c n} :
    Λ ∈ multipleColoredPartitions c k n ↔ ∀ p ∈ Λ.parts, k ∣ p.1 := by
  simp [multipleColoredPartitions_def]

/-- The `SOME` analogue $S_{\mathbf{c}, k}(n)$ summed over all `c`-colored partitions of `n` whose
part sizes are multiples of `k`. -/
noncomputable def multipleColoredSome (c : ℕ → ℕ) (k n : ℕ) : ℤ :=
  ∑ Λ ∈ multipleColoredPartitions c k n, coloredPartSomeWeight Λ

/-- Definitional unfolding of `multipleColoredSome`. -/
theorem multipleColoredSome_def (c : ℕ → ℕ) (k n : ℕ) :
    multipleColoredSome c k n = ∑ Λ ∈ multipleColoredPartitions c k n, coloredPartSomeWeight Λ := by
  rfl

@[simp]
theorem multipleColoredSome_zero (c : ℕ → ℕ) (k : ℕ) : multipleColoredSome c k 0 = 0 := by
  simp [multipleColoredSome_def]

@[simp]
theorem multipleColoredSome_zero_left (c : ℕ → ℕ) (n : ℕ) : multipleColoredSome c 0 n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact multipleColoredSome_zero c 0
  · rw [multipleColoredSome_def]
    refine Finset.sum_eq_zero fun Λ hΛ ↦ ?_
    exfalso
    rw [mem_multipleColoredPartitions] at hΛ
    have hne : Λ.parts ≠ 0 := by
      intro h0
      have hs := Λ.parts_sum
      simp [h0] at hs
      exact hn hs.symm
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
    have hp0 : p.1 = 0 := zero_dvd_iff.mp (hΛ p hp)
    have hpos := Λ.parts_pos hp
    omega

/-- Canonical equivalence between the subtype of `c`-colored partitions of `n` with parts divisible
by `k` and `Combinatorics.ColoredPartition (fun j ↦ if k ∣ j then c j else 0) n`. -/
noncomputable def multipleColoredPartitionsEquiv (c : ℕ → ℕ) (k n : ℕ) :
    {Λ // Λ ∈ multipleColoredPartitions c k n} ≃
      Combinatorics.ColoredPartition (fun j ↦ if k ∣ j then c j else 0) n where
  toFun x :=
    { parts := x.1.parts
      parts_pos := x.1.parts_pos
      parts_color hp := by
        rw [ite_eq_left ((mem_multipleColoredPartitions.mp x.2) _ hp)]
        exact x.1.parts_color hp
      parts_sum := x.1.parts_sum }
  invFun Δ :=
    ⟨{ parts := Δ.parts
       parts_pos := Δ.parts_pos
       parts_color hp := by
         have hc := Δ.parts_color hp
         split_ifs at hc with hdvd
         · exact hc
         · omega
       parts_sum := Δ.parts_sum },
     mem_multipleColoredPartitions.mpr fun p hp ↦ by
       have hc := Δ.parts_color hp
       by_contra hndvd
       rw [ite_eq_right hndvd] at hc
       omega⟩
  left_inv x := by
    ext1
    ext1
    rfl
  right_inv Δ := by
    ext1
    rfl

@[simp]
theorem multipleColoredPartitionsEquiv_apply_parts (c : ℕ → ℕ) (k n : ℕ)
    (x : {Λ // Λ ∈ multipleColoredPartitions c k n}) :
    (multipleColoredPartitionsEquiv c k n x).parts = x.1.parts := by
  rfl

@[simp]
theorem multipleColoredPartitionsEquiv_symm_apply_val_parts (c : ℕ → ℕ) (k n : ℕ)
    (Δ : Combinatorics.ColoredPartition (fun j ↦ if k ∣ j then c j else 0) n) :
    ((multipleColoredPartitionsEquiv c k n).symm Δ).1.parts = Δ.parts := by
  rfl

/-- Bridge identifying `multipleColoredSome c k n` with `coloredSome` for the indicator-restricted
color sequence `j ↦ if k ∣ j then c j else 0`. -/
theorem multipleColoredSome_eq_coloredSome (c : ℕ → ℕ) (k n : ℕ) :
    multipleColoredSome c k n = coloredSome (fun j ↦ if k ∣ j then c j else 0) n := by
  rw [multipleColoredSome_def, ← Finset.sum_coe_sort (multipleColoredPartitions c k n),
    coloredSome_def, ← Equiv.sum_comp (multipleColoredPartitionsEquiv c k n)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coloredPartSomeWeight_eq_sum_map, coloredPartSomeWeight_eq_sum_map,
    multipleColoredPartitionsEquiv_apply_parts]

/-- Every partition family of `c`-colored partitions whose part sizes are multiples of `k` satisfies
$S_{\mathbf{c}, k}(n) \equiv 0 \pmod{k}$. -/
theorem multipleColoredSome_modEq_zero (c : ℕ → ℕ) (k n : ℕ) :
    multipleColoredSome c k n ≡ 0 [ZMOD (k : ℤ)] := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [multipleColoredSome_zero]
  · rw [multipleColoredSome_eq_coloredSome]
    refine (forall_pos_coloredSome_modEq_zero_iff
      (fun j ↦ if k ∣ j then c j else 0) k).mpr (fun j _ ↦ ?_) n (Nat.pos_of_ne_zero hn)
    by_cases hk : k ∣ j
    · exact dvd_mul_of_dvd_left hk _
    · rw [ite_eq_right hk, mul_zero]
      exact dvd_zero k

/-- Divisibility form of `multipleColoredSome_modEq_zero`: $(k : \mathbb{Z}) \mid S_{\mathbf{c},
k}(n)$. -/
theorem dvd_multipleColoredSome (c : ℕ → ℕ) (k n : ℕ) :
    (k : ℤ) ∣ multipleColoredSome c k n :=
  Int.modEq_zero_iff_dvd.mp (multipleColoredSome_modEq_zero c k n)

/-- When every positive integer part size appears in `k` colors, $S_k(n) \equiv 0 \pmod{k}$. -/
theorem coloredSome_const_modEq_zero (k n : ℕ) :
    coloredSome (fun _ ↦ k) n ≡ 0 [ZMOD (k : ℤ)] := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [coloredSome_zero]
  · exact (forall_pos_coloredSome_modEq_zero_iff (fun _ ↦ k) k).mpr
      (fun j _ ↦ dvd_mul_left k j) n (Nat.pos_of_ne_zero hn)

/-- Divisibility form of `coloredSome_const_modEq_zero`: $(k : \mathbb{Z}) \mid S_k(n)$ for every
`k, n : ℕ`. -/
theorem dvd_coloredSome_const (k n : ℕ) : (k : ℤ) ∣ coloredSome (fun _ ↦ k) n :=
  Int.modEq_zero_iff_dvd.mp (coloredSome_const_modEq_zero k n)

/-! ### Section 6: Intended-Domain Non-Vacuity & Sharpness Benchmarks -/

/-- Non-constant benchmark color multiplicity sequence exercising all three residue regimes modulo
`4`: `1` on multiples of `4`, `2` on `j ≡ 2 (mod 4)`, and `4` on odd `j`. -/
def benchmarkColorSeq (j : ℕ) : ℕ :=
  if j % 4 = 0 then 1 else if j % 4 = 2 then 2 else 4

/-- Definitional unfolding of `benchmarkColorSeq`. -/
theorem benchmarkColorSeq_def (j : ℕ) :
    benchmarkColorSeq j = if j % 4 = 0 then 1 else if j % 4 = 2 then 2 else 4 := by
  rfl

/-- At `j = 4`, `benchmarkColorSeq 4 = 1` is divisible neither by `2` nor by `4`. -/
theorem not_two_dvd_benchmarkColorSeq_four : ¬ 2 ∣ benchmarkColorSeq 4 := by
  rw [benchmarkColorSeq_def]
  decide

/-- At `j = 4`, `benchmarkColorSeq 4 = 1` is not divisible by `4`. -/
theorem not_four_dvd_benchmarkColorSeq_four : ¬ 4 ∣ benchmarkColorSeq 4 := by
  rw [benchmarkColorSeq_def]
  decide

/-- Non-vanishing witness: `coloredSome benchmarkColorSeq 1 = 4 ≠ 0`. -/
theorem coloredSome_benchmarkColorSeq_one : coloredSome benchmarkColorSeq 1 = 4 := by
  rw [coloredSome_one, benchmarkColorSeq_def]
  decide

/-- Second explicit evaluation: `coloredSome benchmarkColorSeq 2 = 16`. -/
theorem coloredSome_benchmarkColorSeq_two : coloredSome benchmarkColorSeq 2 = 16 := by
  rw [coloredSome_two, benchmarkColorSeq_def, benchmarkColorSeq_def]
  decide

/-- Non-vacuity benchmark: despite `benchmarkColorSeq 4 = 1` being coprime to `4`, every positive
value `coloredSome benchmarkColorSeq n` is divisible by `4`, while `coloredSome benchmarkColorSeq 1
≠ 0`. -/
theorem forall_pos_coloredSome_benchmarkColorSeq_modEq_zero_four :
    (∀ n : ℕ, 1 ≤ n → coloredSome benchmarkColorSeq n ≡ 0 [ZMOD 4]) ∧
      coloredSome benchmarkColorSeq 1 ≠ 0 := by
  refine ⟨(forall_pos_coloredSome_modEq_zero_four_iff benchmarkColorSeq).mpr fun j _ ↦ ?_, ?_⟩
  · rw [benchmarkColorSeq_def]
    refine ⟨?_, ?_⟩
    · rintro (h1 | h3)
      · simp [h1]
      · simp [h3]
    · intro h2
      simp [h2]
  · rw [coloredSome_benchmarkColorSeq_one]
    decide

/-- Sharpness of the positivity hypothesis `hk : 1 ≤ k` in `familySome_modEq_zero_iff_sum_lcm`: at
`k = 0`, `Nat.lcm 2 0 = 0` makes the residue range empty while `familySome (fun _ ↦ Finset.univ) 1 =
1 ≠ 0`. -/
theorem not_familySome_modEq_zero_iff_sum_lcm_at_zero :
    ¬ (familySome (fun _ ↦ Finset.univ) 1 ≡ 0 [ZMOD ((0 : ℕ) : ℤ)] ↔
        (∑ r ∈ Finset.range (Nat.lcm 2 0),
          (-1 : ℤ) ^ (r + 1) * (r : ℤ) *
            (totalPartsMod (fun _ ↦ Finset.univ) (Nat.lcm 2 0) r 1 : ℤ)) ≡
          0 [ZMOD ((0 : ℕ) : ℤ)]) := by
  have hlhs : ¬ familySome (fun _ ↦ Finset.univ) 1 ≡ 0 [ZMOD ((0 : ℕ) : ℤ)] := by
    rw [← some_eq_familySome_univ, some_one, Nat.cast_zero, Int.modEq_zero_iff_dvd, zero_dvd_iff]
    decide
  have hrhs :
      (∑ r ∈ Finset.range (Nat.lcm 2 0),
        (-1 : ℤ) ^ (r + 1) * (r : ℤ) *
          (totalPartsMod (fun _ ↦ Finset.univ) (Nat.lcm 2 0) r 1 : ℤ)) ≡
        0 [ZMOD ((0 : ℕ) : ℤ)] := by
    simp
  exact fun hiff ↦ hlhs (hiff.mpr hrhs)

end Papers.arxiv_2606_31264
