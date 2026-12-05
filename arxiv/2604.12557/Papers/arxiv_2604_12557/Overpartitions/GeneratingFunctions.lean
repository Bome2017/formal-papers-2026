module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Subhash Chand Bhoria, Pramod Eyyunni, Subhrangsu Santra, "On the number of missing integers in
partitions", arXiv:2604.12557, https://arxiv.org/abs/2604.12557. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_12557.Overpartitions.Defs
public import Papers.arxiv_2604_12557.Partitions.GeneratingFunctions

/-!
# Section 3 Overpartition Analytic Generating Functions and Mod-4 Congruence

Formalizes all analytic generating-function identities and the mod-4 congruence of Section 3 of
`Missing_integers_BES.tex` (`arXiv:2604.12557`):

- **Theorem 3.1** (`\label{OP_j(n,m)GFN}`, `\eqref{Main_GFN2}`): repaired analytic identity for
  `\sum_{n \ge 1} \sum_{m \ge 0} \overline{P}_j(n, m) w^m q^n` with the omitted `1 \le \ell < j`
  fiber contribution `(-q; q)_{j - 1} / (q; q)_{j - 1} - 1` restored, alongside the unshifted
  fiber identity where the largest part is `\ge j`.
- **Corollaries 3.2–3.5** (`\label{Corollary 3.2}`, `\eqref{W_GFN_OP}`,
  `w = 0`, `w = 1`, and `w = -1`): bivariate generating function `((w - 2)q; q)_∞ / (wq; q)_∞`,
  gap-free overpartitions `\sum \overline{\mathcal{P}}^*(n) q^n = (-2q; q)_∞`, single-missing
  overpartition generating function `(-2q; q)_∞ \sum_{k \ge 1} 2q^{2k} / (1 + 2q^k)` (and its
  erased-product form), Corteel--Lovejoy's overpartition generating function at `w = 1`, and the
  alternating parity series `\sum (\overline{\mathcal{M}}_e(n) - \overline{\mathcal{M}}_o(n)) q^n
  = (-3q; q)_∞ / (-q; q)_∞`.
- **Theorem 3.7**: formal power series transfer over
  `(ZMod 4)⟦X⟧` yielding the exact mod-4 congruence for `\overline{\mathcal{M}}_e(n) -
  \overline{\mathcal{M}}_o(n)` for every `n ≥ 1`.

## Main declarations

- `Papers.arxiv_2604_12557.tsum_missingOverpartitionCount_repaired`,
  `Papers.arxiv_2604_12557.tsum_missingOverpartitionCount_largestPart_ge`: Theorem 3.1 (repaired &
  largest-part `≥ j` restriction).
- `Papers.arxiv_2604_12557.tsum_missingOneOverpartitionCount`: Corollary 3.2 (`j = 1`).
- `Papers.arxiv_2604_12557.tsum_gapFreeOverpartitionCount`: Corollary 3.3 (`w = 0`).
- `Papers.arxiv_2604_12557.tsum_missingOneOverpartitionCount_one`,
  `Papers.arxiv_2604_12557.tsum_missingOneOverpartitionCount_one_prod`: Corollary 3.4
  (`\overline{P}(n, 1)`).
- `Papers.arxiv_2604_12557.tsum_overpartitionCount_eq_div_qPochhammerInf`,
  `Papers.arxiv_2604_12557.tsum_evenMissingOverpartition_sub_oddMissingOverpartition`:
  Corollary 3.5 (`w = 1` & `w = -1`).
- `Papers.arxiv_2604_12557.
    evenMissingOverpartition_sub_oddMissingOverpartition_powerSeries_zmod4`,
  `Papers.arxiv_2604_12557.evenMissingOverpartition_sub_oddMissingOverpartition_zmod4`:
  Theorem 3.7 (mod-4 congruence).

## Source correspondence

- `\label{OP_j(n,m)GFN}` / `\eqref{Main_GFN2}`:
  `tsum_missingOverpartitionCount_repaired`, `tsum_missingOverpartitionCount_largestPart_ge`
- `\label{Corollary 3.2}` / `\eqref{W_GFN_OP}`: `tsum_missingOneOverpartitionCount`
- Corollary 3.3 (`w = 0`): `tsum_gapFreeOverpartitionCount`
- Corollary 3.4:
  `tsum_missingOneOverpartitionCount_one`, `tsum_missingOneOverpartitionCount_one_prod`
- `w = 1` specialization & Corollary 3.5 (`w = -1`):
  `tsum_overpartitionCount_eq_div_qPochhammerInf`,
  `tsum_evenMissingOverpartition_sub_oddMissingOverpartition`
- `\label{OP_1(n,m)(w=-1)GFN}`:
  `evenMissingOverpartition_sub_oddMissingOverpartition_powerSeries_zmod4`,
  `evenMissingOverpartition_sub_oddMissingOverpartition_zmod4`

## Formalization Notes

In Theorem 3.1 (`\label{OP_j(n,m)GFN}`, `\eqref{Main_GFN2}`), the source omits the `1 ≤ \ell < j`
largest-part fiber contribution `(-q; q)_{j - 1} / (q; q)_{j - 1} - 1` (nonzero whenever `j ≥ 2`)
and omits the convergence restriction `|wq| < 1` (needed when `|w| > 1` and `j ≥ 1`). Both are
made explicit here and disproved in `Papers/arxiv_2604_12557/Errata.lean`.
-/

@[expose] public section

open scoped Finset BigOperators PowerSeries PowerSeries.WithPiTopology
open PowerSeries (X C expand rescale pentagonalSeries ramanujanPhi)

namespace Papers.arxiv_2604_12557

open Nat.Partition

/-! ### Theorem 3.1 (`j ≥ 1`) and Largest-Part Restriction -/

private theorem weightedMissingCount_two_eq_sum (w : ℂ) (j n : ℕ) :
    weightedMissingCount 2 w j n =
      ∑ m ∈ Finset.range (n + 1), (missingOverpartitionCount j n m : ℂ) * w ^ m := by
  rw [weightedMissingCount_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [missingOverpartitionCount_eq_sum_two_pow]
  push_cast
  rfl

/-- **Theorem 3.1** (repaired, `\eqref{Main_GFN2}`): For `0 < j`, `w ≠ 0`,
`‖q‖ < 1`, `‖w * q‖ < 1`, and `((w - 2) / w; q)_j ≠ 0`, the generating function of
`\overline{P}_j(n, m)` over `n ≥ 1` equals the tail of the `q`-binomial series plus the
`1 ≤ \ell < j` largest-part fiber contribution `(-q; q)_{j - 1} / (q; q)_{j - 1} - 1`. -/
theorem tsum_missingOverpartitionCount_repaired {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    {j : ℕ} (hj : 0 < j) (hw : w ≠ 0) (hp : TauCeti.qPochhammer ((w - 2) / w) q j ≠ 0) :
    (∑' n : ℕ+, (∑' m : ℕ, (missingOverpartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ)) =
      (2 * w ^ (-j : ℤ) * TauCeti.qPochhammer (-q) q (j - 1) /
          TauCeti.qPochhammer ((w - 2) / w) q j) *
        (TauCeti.qPochhammerInf ((w - 2) * q) q / TauCeti.qPochhammerInf (w * q) q -
          ∑ l ∈ Finset.range j,
            TauCeti.qPochhammer ((w - 2) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l) +
        (TauCeti.qPochhammer (-q) q (j - 1) / TauCeti.qPochhammer q q (j - 1) - 1) := by
  have h2 := tsum_pnat_weightedMissingCount_eq 2 hq hwq hj hw hp
  have harg : -((2 : ℂ) - 1) * q = -q := by ring
  rw [harg] at h2
  rw [← h2]
  refine tsum_congr fun n ↦ ?_
  have hbound : ∀ m : ℕ, n + 1 ≤ m → missingOverpartitionCount j n m = 0 := fun m hm ↦ by
    rw [missingOverpartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hcnt := (Finset.mem_filter.mp hx).2
    have hle1 := missingCount_le_largestPart_sub x.1 j
    have hle2 := x.1.largestPart_le
    omega
  have hsum :
      (∑' m : ℕ, (missingOverpartitionCount j n m : ℂ) * w ^ m) =
        ∑ m ∈ Finset.range (n + 1), (missingOverpartitionCount j n m : ℂ) * w ^ m := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [hbound m hm]
  rw [hsum, weightedMissingCount_two_eq_sum]

/-- **Theorem 3.1 (largest part `≥ j` restriction)**: When restricted to overpartitions with
largest part `≥ j`, the generating series equals the paper's `q`-binomial tail formula
`(2 w^{-j} (-q; q)_{j - 1} / ((w - 2)/w; q)_j) * (((w - 2)q; q)_∞ / (wq; q)_∞ - ∑_{ℓ < j} ...)`
with no additional `(-q; q)_{j - 1} / (q; q)_{j - 1} - 1` shift. -/
theorem tsum_missingOverpartitionCount_largestPart_ge {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    {j : ℕ} (hj : 0 < j) (hw : w ≠ 0) (hp : TauCeti.qPochhammer ((w - 2) / w) q j ≠ 0) :
    (∑' n : ℕ+,
        (∑ x ∈ (overpartitions n).filter (fun x ↦ j ≤ x.1.largestPart),
          w ^ missingCount x.1 j) * q ^ (n : ℕ)) =
      (2 * w ^ (-j : ℤ) * TauCeti.qPochhammer (-q) q (j - 1) /
          TauCeti.qPochhammer ((w - 2) / w) q j) *
        (TauCeti.qPochhammerInf ((w - 2) * q) q / TauCeti.qPochhammerInf (w * q) q -
          ∑ l ∈ Finset.range j,
            TauCeti.qPochhammer ((w - 2) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l) := by
  have h := tsum_pnat_weightedMissingCount_largestPart_ge 2 hq hwq hj hw hp
  have harg : -((2 : ℂ) - 1) * q = -q := by ring
  rw [harg] at h
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hrew :
      (overpartitions n).filter (fun x ↦ j ≤ x.1.largestPart) =
        ((Finset.univ.filter (fun p : Nat.Partition n ↦ j ≤ p.largestPart)).sigma
            fun p ↦ p.parts.toFinset.powerset).map
          ⟨fun x : Σ p : Nat.Partition n, Finset ℕ ↦ (x.1, x.2),
            fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩ := by
    ext ⟨p, S⟩
    simp only [Finset.mem_filter, mem_overpartitions, isOverpartition_iff, Finset.mem_map,
      Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · rintro ⟨hS, hP⟩; exact ⟨⟨p, S⟩, ⟨hP, hS⟩, rfl⟩
    · rintro ⟨⟨p', S'⟩, ⟨hP, hS⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨hS, hP⟩
  rw [hrew, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change (∑ _ ∈ p.parts.toFinset.powerset, w ^ missingCount p j) = _
  simp [numDistinctParts_def]

/-! ### Corollaries 3.2–3.5 (`j = 1`, `w = 0`, `w = 1`, `w = -1`) -/

/-- **Corollary 3.2** (`\label{Corollary 3.2}`, `\eqref{W_GFN_OP}`): For `‖q‖ < 1` and
`‖w * q‖ < 1`, `\sum_{n \ge 0} \sum_{m \ge 0} \overline{P}(n, m) w^m q^n =
((w - 2)q; q)_∞ / (wq; q)_∞`. -/
theorem tsum_missingOneOverpartitionCount {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) :
    (∑' n : ℕ, (∑' m : ℕ, (missingOneOverpartitionCount n m : ℂ) * w ^ m) * q ^ n) =
      TauCeti.qPochhammerInf ((w - 2) * q) q / TauCeti.qPochhammerInf (w * q) q := by
  have h := tsum_weightedMissingCount_one 2 hq hwq
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  have hbound : ∀ m : ℕ, n + 1 ≤ m → missingOneOverpartitionCount n m = 0 := fun m hm ↦ by
    rw [missingOneOverpartitionCount_def, missingOverpartitionCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hcnt := (Finset.mem_filter.mp hx).2
    have hle1 := missingCount_le_largestPart_sub x.1 1
    have hle2 := x.1.largestPart_le
    omega
  have hsum :
      (∑' m : ℕ, (missingOneOverpartitionCount n m : ℂ) * w ^ m) =
        ∑ m ∈ Finset.range (n + 1), (missingOneOverpartitionCount n m : ℂ) * w ^ m := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [hbound m hm]
  have h1 : ∀ m : ℕ, missingOneOverpartitionCount n m = missingOverpartitionCount 1 n m :=
    fun m ↦ missingOneOverpartitionCount_def n m
  rw [hsum]
  simp_rw [h1]
  rw [← weightedMissingCount_two_eq_sum w 1 n]

/-- **Corollary 3.3** (`w = 0` specialization):
`\sum_{n \ge 0} \overline{\mathcal{P}}^*(n) q^n = (-2q; q)_∞` for `‖q‖ < 1`. -/
theorem tsum_gapFreeOverpartitionCount {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gapFreeOverpartitionCount n : ℂ) * q ^ n) = TauCeti.qPochhammerInf (-2 * q) q := by
  have h := tsum_weightedMissingCount_one 2 (w := 0) hq (by simp)
  have harg : ((0 : ℂ) - 2) * q = -2 * q := by ring
  rw [harg, zero_mul, TauCeti.qPochhammerInf_zero_left, div_one] at h
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  congr 1
  rw [gapFreeOverpartitionCount_eq_sum_two_pow, weightedMissingCount_def]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : missingCount p 1 = 0 <;> simp [hp, numDistinctParts_def]

/-- **Corollary 3.4**: For `‖q‖ < 1` with `1 + 2 q^k ≠ 0` for all
`k ≥ 1` (in particular for `‖q‖ < 1/2`),
`\sum_{n \ge 0} \overline{P}(n, 1) q^n = (-2q; q)_∞ \sum_{k \ge 1} 2q^{2k} / (1 + 2q^k)`. -/
theorem tsum_missingOneOverpartitionCount_one {q : ℂ} (hq : ‖q‖ < 1)
    (hreg : ∀ k : ℕ+, 1 + (2 : ℂ) * q ^ (k : ℕ) ≠ 0) :
    (∑' n : ℕ, (missingOneOverpartitionCount n 1 : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (-2 * q) q *
        ∑' k : ℕ+, 2 * q ^ (2 * (k : ℕ)) / (1 + 2 * q ^ (k : ℕ)) := by
  have h := tsum_weightedMissingOneCoeff 2 hq hreg
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  rw [missingOneOverpartitionCount_eq_sum_two_pow, weightedMissingOneCoeff_def]
  push_cast
  rfl

/-- **Corollary 3.4 (erased-product form)**:
`\sum_{n \ge 0} \overline{P}(n, 1) q^n = \sum_{n \ge 1} 2q^{2n} \prod_{k \ge 1, k \ne n} (1 + 2q^k)`
for `‖q‖ < 1` with `1 + 2 q^k ≠ 0`. -/
theorem tsum_missingOneOverpartitionCount_one_prod {q : ℂ} (hq : ‖q‖ < 1)
    (hreg : ∀ k : ℕ+, 1 + (2 : ℂ) * q ^ (k : ℕ) ≠ 0) :
    (∑' n : ℕ, (missingOneOverpartitionCount n 1 : ℂ) * q ^ n) =
      ∑' n : ℕ+, 2 * q ^ (2 * (n : ℕ)) * ∏' k : {k : ℕ+ // k ≠ n}, (1 + 2 * q ^ (k : ℕ)) := by
  rw [tsum_missingOneOverpartitionCount_one hq hreg, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hprod := tprod_subtype_ne_mul_eq_qPochhammerInf 2 hq n (hreg n)
  rw [← hprod]
  field_simp [hreg n]

/-- **Section 3 (`w = 1` specialization)**: Setting `w = 1` in `\eqref{W_GFN_OP}` recovers
Corteel--Lovejoy's overpartition generating function `\sum_{n \ge 0} \overline{p}(n) q^n =
(-q; q)_∞ / (q; q)_∞` for `‖q‖ < 1`. -/
theorem tsum_overpartitionCount_eq_div_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q := by
  have h := tsum_weightedMissingCount_one 2 (w := 1) hq (by simpa using hq)
  have harg : ((1 : ℂ) - 2) * q = -q := by ring
  rw [harg, one_mul] at h
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  rw [overpartitionCount_eq_sum_two_pow, weightedMissingCount_def]
  push_cast
  simp [numDistinctParts_def]

private theorem weightedMissingCount_two_neg_one_eq_sub (n : ℕ) :
    weightedMissingCount 2 (-1) 1 n =
      (evenMissingOverpartitionCount n : ℂ) - oddMissingOverpartitionCount n := by
  rw [weightedMissingCount_def, evenMissingOverpartitionCount_eq_sum_two_pow,
    oddMissingOverpartitionCount_eq_sum_two_pow]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Nat.Partition n))
    (fun p ↦ Even (missingCount p 1))
    (fun p ↦ (2 : ℂ) ^ p.numDistinctParts * (-1 : ℂ) ^ missingCount p 1)
  rw [← hsplit]
  have heven :
      (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ Even (missingCount p 1)),
          (2 : ℂ) ^ p.numDistinctParts * (-1 : ℂ) ^ missingCount p 1) =
        ((∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ Even (missingCount p 1)),
            2 ^ p.numDistinctParts : ℕ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2.neg_one_pow, mul_one]
  have hodd :
      (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ ¬ Even (missingCount p 1)),
          (2 : ℂ) ^ p.numDistinctParts * (-1 : ℂ) ^ missingCount p 1) =
        -((∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ Odd (missingCount p 1)),
            2 ^ p.numDistinctParts : ℕ) : ℂ) := by
    simp_rw [Nat.not_even_iff_odd]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2.neg_one_pow]
    ring
  rw [heven, hodd, sub_eq_add_neg]

/-- **Corollary 3.5 (`w = -1` specialization)**: For `‖q‖ < 1`,
`\sum_{n \ge 0} (\overline{\mathcal{M}}_e(n) - \overline{\mathcal{M}}_o(n)) q^n =
(-3q; q)_∞ / (-q; q)_∞`. -/
theorem tsum_evenMissingOverpartition_sub_oddMissingOverpartition {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((evenMissingOverpartitionCount n : ℂ) - oddMissingOverpartitionCount n) * q ^ n) =
      TauCeti.qPochhammerInf (-3 * q) q / TauCeti.qPochhammerInf (-q) q := by
  have h := tsum_weightedMissingCount_one 2 (w := -1) hq (by simpa using hq)
  have harg : ((-1 : ℂ) - 2) * q = -3 * q := by ring
  rw [harg, neg_one_mul] at h
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  rw [weightedMissingCount_two_neg_one_eq_sub]

/-! ### Theorem 3.7: Mod-4 Congruence -/

/-- Formal power series identity over `(ZMod 4)⟦X⟧` underlying Theorem 3.7:
`\sum_{n \ge 0} (\overline{\mathcal{M}}_e(n) - \overline{\mathcal{M}}_o(n)) X^n = \varphi(-X)`
in `(ZMod 4)⟦X⟧`. -/
theorem evenMissingOverpartition_sub_oddMissingOverpartition_powerSeries_zmod4 :
    PowerSeries.mk
        (fun n ↦
          (((evenMissingOverpartitionCount n : ℤ) - oddMissingOverpartitionCount n : ℤ) : ZMod 4)) =
      rescale (-1) (ramanujanPhi (ZMod 4)) := by
  let _ : TopologicalSpace (ZMod 4) := ⊥
  have _ : DiscreteTopology (ZMod 4) := ⟨rfl⟩
  let a : ℕ → ℤ := fun n ↦
    (evenMissingOverpartitionCount n : ℤ) - oddMissingOverpartitionCount n
  have ha_summ : Summable fun n : ℕ ↦ ‖(a n : ℂ)‖ * (1 / 2 : ℝ) ^ n := by
    have hs := summable_norm_weightedMissingCount 2 (w := (-1 : ℂ)) (q := (1 / 2 : ℂ))
      (by norm_num) (by norm_num) 1
    refine hs.congr fun n ↦ ?_
    rw [weightedMissingCount_two_neg_one_eq_sub, norm_mul, norm_pow]
    have hnorm_a :
        ‖(a n : ℂ)‖ = ‖(evenMissingOverpartitionCount n : ℂ) - oddMissingOverpartitionCount n‖ := by
      dsimp [a]; push_cast; rfl
    have hnorm_q : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [Complex.norm_div, norm_one, Complex.norm_ofNat]
    rw [hnorm_a, hnorm_q]
  have ha_eq : ∀ q : ℂ, ‖q‖ < min 1 (1 / 2 : ℝ) →
      (∑' n : ℕ, (a n : ℂ) * q ^ n) =
        TauCeti.qPochhammerInf ((-3 : ℤ) * q) q / TauCeti.qPochhammerInf ((-1 : ℤ) * q) q := by
    intro q hq
    have hq1 : ‖q‖ < 1 := hq.trans_le (min_le_left _ _)
    have h := tsum_evenMissingOverpartition_sub_oddMissingOverpartition hq1
    push_cast
    rw [neg_one_mul]
    refine (tsum_congr fun n ↦ ?_).trans h
    dsimp [a]; push_cast; rfl
  have hring :=
    powerSeries_mk_mul_tprod_eq_tprod_ring a (-1) (-3) (by norm_num) ha_summ ha_eq (ZMod 4)
  have hc1 : ∀ n : ℕ,
      (1 - C ((-1 : ℤ) : ZMod 4) * (X : (ZMod 4)⟦X⟧) ^ (n + 1)) =
        1 + (X : (ZMod 4)⟦X⟧) ^ (n + 1) := fun n ↦ by
    simp [sub_eq_add_neg]
  have hc2 : ∀ n : ℕ,
      (1 - C ((-3 : ℤ) : ZMod 4) * (X : (ZMod 4)⟦X⟧) ^ (n + 1)) =
        1 - (X : (ZMod 4)⟦X⟧) ^ (n + 1) := fun n ↦ by
    have h3 : ((-3 : ℤ) : ZMod 4) = 1 := by decide
    rw [h3, map_one, one_mul]
  simp_rw [hc1, hc2, PowerSeries.WithPiTopology.tprod_one_sub_X_pow (ZMod 4)] at hring
  have hprod := congrArg (· * ∏' n : ℕ, (1 - (X : (ZMod 4)⟦X⟧) ^ (2 * n + 1))) hring
  rw [mul_assoc, PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd, mul_one,
    ← PowerSeries.tprod_one_sub_odd_mul_expand_two] at hprod
  have hphi : rescale (-1) (ramanujanPhi (ZMod 4)) =
      (∏' n : ℕ, (1 - (X : (ZMod 4)⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) :=
    PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod
  have hrearr :
      (∏' n : ℕ, (1 - (X : (ZMod 4)⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          (∏' n : ℕ, (1 - (X : (ZMod 4)⟦X⟧) ^ (2 * n + 1))) =
        rescale (-1) (ramanujanPhi (ZMod 4)) := by
    rw [hphi]
    ring
  exact hprod.trans hrearr

/-- **Theorem 3.7**: For every positive integer `n ≥ 1`,
`\overline{\mathcal{M}}_e(n) - \overline{\mathcal{M}}_o(n) \equiv 0 \pmod 4` if `n` is not a
square, and `2 \pmod 4` if `n` is a square. -/
theorem evenMissingOverpartition_sub_oddMissingOverpartition_zmod4 {n : ℕ} (hn : 1 ≤ n) :
    (((evenMissingOverpartitionCount n : ℤ) - oddMissingOverpartitionCount n : ℤ) : ZMod 4) =
      if IsSquare n then 2 else 0 := by
  have hps := congrArg (PowerSeries.coeff n)
    evenMissingOverpartition_sub_oddMissingOverpartition_powerSeries_zmod4
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi] at hps
  rw [hps, ite_eq_right (by omega : n ≠ 0)]
  by_cases hsq : Nat.sqrt n ^ 2 = n
  · have hisq : IsSquare n := ⟨Nat.sqrt n, by rw [← sq, hsq]⟩
    rw [ite_eq_left hsq, ite_eq_left hisq]
    by_cases hev : Even n
    · rw [hev.neg_one_pow]; decide
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
      rw [hodd.neg_one_pow]; decide
  · have hnot_sq : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hsq (by rw [Nat.sqrt_eq, sq])
    rw [ite_eq_right hsq, ite_eq_right hnot_sq, mul_zero]

end Papers.arxiv_2604_12557
