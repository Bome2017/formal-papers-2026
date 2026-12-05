module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Subhash Chand Bhoria, Pramod Eyyunni, Subhrangsu Santra, "On the number of missing integers in
partitions", arXiv:2604.12557, https://arxiv.org/abs/2604.12557. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2604_12557.Partitions.PowerSeriesBridge
public import Papers.arxiv_2604_12557.Partitions.WeightedSeries

/-!
# Section 2 Analytic Generating Functions and Mod-3 Congruence

Formalizes the analytic generating-function identities and modular congruence of Section 2 of
`Missing_integers_BES.tex` (`arXiv:2604.12557`):

- **Theorem 2.1** (`\label{P_j(n,m)GFN}`, `\eqref{W_GFN_U}`): repaired analytic identity for
  `\sum_{n \ge 1} \sum_{m \ge 0} P_j(n, m) w^m q^n` with the omitted `1 \le \ell < j` fiber
  contribution `1 / (q; q)_{j - 1} - 1` restored, alongside the unshifted fiber identity where the
  largest part is `\ge j`.
- **Corollaries 2.2–2.5** (`\label{P_1(n,m)GFN}`, `\eqref{Main_GFN}`,
  `w = 0`, `w = 1`, and `w = -1`): bivariate generating function `((w - 1)q; q)_∞ / (wq; q)_∞`,
  gap-free partitions `\sum \mathcal{P}^*(n) q^n = (-q; q)_∞`, single-missing generating function
  `(-q; q)_∞ \sum_{k \ge 1} q^{2k} / (1 + q^k)` (and its erased-product form), Euler's partition
  identity at `w = 1`, and the alternating parity series `\sum (\mathcal{M}_e(n) - \mathcal{M}_o(n))
  q^n = (-2q; q)_∞ / (-q; q)_∞`.
- **Theorem 2.6**: formal power series transfer over `(ZMod 3)⟦X⟧`
  yielding the exact mod-3 congruence for `\mathcal{M}_e(n) - \mathcal{M}_o(n)` for every
  `n ≥ 1`.

## Main declarations

- `Papers.arxiv_2604_12557.tsum_missingPartitionCount_repaired`,
  `Papers.arxiv_2604_12557.tsum_missingPartitionCount_largestPart_ge`: Theorem 2.1 (repaired &
  largest-part `≥ j` restriction).
- `Papers.arxiv_2604_12557.tsum_missingOnePartitionCount`: Corollary 2.2 (`j = 1`).
- `Papers.arxiv_2604_12557.tsum_gapFreePartitionCount`: Corollary 2.3 (`w = 0`).
- `Papers.arxiv_2604_12557.tprod_subtype_ne_mul_eq_qPochhammerInf`,
  `Papers.arxiv_2604_12557.tsum_missingOnePartitionCount_one`,
  `Papers.arxiv_2604_12557.tsum_missingOnePartitionCount_one_prod`: Corollary 2.4 (`P(n, 1)`).
- `Papers.arxiv_2604_12557.tsum_card_partition_eq_inv_qPochhammerInf`,
  `Papers.arxiv_2604_12557.tsum_evenMissing_sub_oddMissing`: Corollary 2.5 (`w = 1` & `w = -1`).
- `Papers.arxiv_2604_12557.evenMissing_sub_oddMissing_powerSeries_zmod3`,
  `Papers.arxiv_2604_12557.evenMissing_sub_oddMissing_zmod3`: Theorem 2.6 (mod-3 congruence).

## Source correspondence

- `\label{P_j(n,m)GFN}` / `\eqref{W_GFN_U}`:
  `tsum_missingPartitionCount_repaired`, `tsum_missingPartitionCount_largestPart_ge`
- `\label{P_1(n,m)GFN}` / `\eqref{Main_GFN}`: `tsum_missingOnePartitionCount`
- Corollary 2.3 (`w = 0`): `tsum_gapFreePartitionCount`
- Corollary 2.4:
  `tsum_missingOnePartitionCount_one`, `tsum_missingOnePartitionCount_one_prod`
- `w = 1` specialization & Corollary 2.5 (`w = -1`):
  `tsum_card_partition_eq_inv_qPochhammerInf`, `tsum_evenMissing_sub_oddMissing`
- `\label{P_1(n,m)(w=-1)GFN}`:
  `evenMissing_sub_oddMissing_powerSeries_zmod3`, `evenMissing_sub_oddMissing_zmod3`

## Formalization Notes

In Theorem 2.1 (`\label{P_j(n,m)GFN}`, `\eqref{W_GFN_U}`), the source writes `1 / (q; q)_{j - 1}`
outside the `\ell \ge j` sum (which omits the partitions with largest part `< j`, whose sum is
`1 / (q; q)_{j - 1} - 1`), and omits the convergence restriction `|wq| < 1` (needed when `|w| > 1`
and `j \ge 1`). Both are made explicit here and disproved in `Papers/arxiv_2604_12557/Errata.lean`.
-/

@[expose] public section

open scoped Finset BigOperators PowerSeries PowerSeries.WithPiTopology
open PowerSeries (X C expand rescale pentagonalSeries ramanujanPhi)

namespace Papers.arxiv_2604_12557

open Nat.Partition

/-! ### Theorem 2.1 (`j ≥ 1`) and Largest-Part Restriction -/

private theorem weightedMissingCount_one_eq_sum (w : ℂ) (j n : ℕ) :
    weightedMissingCount 1 w j n =
      ∑ m ∈ Finset.range (n + 1), (missingPartitionCount j n m : ℂ) * w ^ m := by
  rw [weightedMissingCount_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [missingPartitionCount_def, Finset.card_eq_sum_ones]
  push_cast
  simp

/-- **Theorem 2.1** (repaired, `\eqref{W_GFN_U}`): For `0 < j`, `w ≠ 0`,
`‖q‖ < 1`, `‖w * q‖ < 1`, and `((w - 1) / w; q)_j ≠ 0`, the generating function of `P_j(n, m)` over
`n ≥ 1` equals the tail of the `q`-binomial series plus the `1 ≤ \ell < j` largest-part fiber
contribution `1 / (q; q)_{j - 1} - 1`. -/
theorem tsum_missingPartitionCount_repaired {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    {j : ℕ} (hj : 0 < j) (hw : w ≠ 0) (hp : TauCeti.qPochhammer ((w - 1) / w) q j ≠ 0) :
    (∑' n : ℕ+, (∑' m : ℕ, (missingPartitionCount j n m : ℂ) * w ^ m) * q ^ (n : ℕ)) =
      (w ^ (-j : ℤ) / TauCeti.qPochhammer ((w - 1) / w) q j) *
        (TauCeti.qPochhammerInf ((w - 1) * q) q / TauCeti.qPochhammerInf (w * q) q -
          ∑ l ∈ Finset.range j,
            TauCeti.qPochhammer ((w - 1) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l) +
        (1 / TauCeti.qPochhammer q q (j - 1) - 1) := by
  have h1 := tsum_pnat_weightedMissingCount_eq 1 hq hwq hj hw hp
  simp only [sub_self, zero_mul, neg_zero, TauCeti.qPochhammer_zero_left, mul_one,
    one_mul] at h1
  rw [← h1]
  refine tsum_congr fun n ↦ ?_
  have hbound : ∀ m : ℕ, n + 1 ≤ m → missingPartitionCount j n m = 0 := fun m hm ↦ by
    rw [missingPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp_mem
    have hcnt := (Finset.mem_filter.mp hp_mem).2
    have hle1 := missingCount_le_largestPart_sub p j
    have hle2 := p.largestPart_le
    omega
  have hsum :
      (∑' m : ℕ, (missingPartitionCount j n m : ℂ) * w ^ m) =
        ∑ m ∈ Finset.range (n + 1), (missingPartitionCount j n m : ℂ) * w ^ m := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [hbound m hm]
  rw [hsum, weightedMissingCount_one_eq_sum]

/-- **Theorem 2.1 (largest part `≥ j` restriction)**: When restricted to partitions with largest
part `≥ j`, the generating series equals the paper's `q`-binomial tail formula
`(w^{-j} / ((w - 1)/w; q)_j) * (((w - 1)q; q)_∞ / (wq; q)_∞ - ∑_{ℓ < j} ...)` with no
additional `1 / (q; q)_{j - 1} - 1` shift. -/
theorem tsum_missingPartitionCount_largestPart_ge {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    {j : ℕ} (hj : 0 < j) (hw : w ≠ 0) (hp : TauCeti.qPochhammer ((w - 1) / w) q j ≠ 0) :
    (∑' n : ℕ+,
        (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ j ≤ p.largestPart),
          w ^ missingCount p j) * q ^ (n : ℕ)) =
      (w ^ (-j : ℤ) / TauCeti.qPochhammer ((w - 1) / w) q j) *
        (TauCeti.qPochhammerInf ((w - 1) * q) q / TauCeti.qPochhammerInf (w * q) q -
          ∑ l ∈ Finset.range j,
            TauCeti.qPochhammer ((w - 1) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l) := by
  have h := tsum_pnat_weightedMissingCount_largestPart_ge 1 hq hwq hj hw hp
  simp only [sub_self, zero_mul, neg_zero, TauCeti.qPochhammer_zero_left, mul_one,
    one_mul] at h
  simpa only [one_pow, one_mul] using h

/-! ### Corollaries 2.2–2.5 (`j = 1`, `w = 0`, `w = 1`, `w = -1`) -/

/-- **Corollary 2.2** (`\label{P_1(n,m)GFN}`, `\eqref{Main_GFN}`): For `‖q‖ < 1` and `‖w * q‖ < 1`,
`\sum_{n \ge 0} \sum_{m \ge 0} P(n, m) w^m q^n = ((w - 1)q; q)_∞ / (wq; q)_∞`. -/
theorem tsum_missingOnePartitionCount {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) :
    (∑' n : ℕ, (∑' m : ℕ, (missingOnePartitionCount n m : ℂ) * w ^ m) * q ^ n) =
      TauCeti.qPochhammerInf ((w - 1) * q) q / TauCeti.qPochhammerInf (w * q) q := by
  have h := tsum_weightedMissingCount_one 1 hq hwq
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  have hbound : ∀ m : ℕ, n + 1 ≤ m → missingOnePartitionCount n m = 0 := fun m hm ↦ by
    rw [missingOnePartitionCount_def, missingPartitionCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hcnt := (Finset.mem_filter.mp hp).2
    have hle1 := missingCount_le_largestPart_sub p 1
    have hle2 := p.largestPart_le
    omega
  have hsum :
      (∑' m : ℕ, (missingOnePartitionCount n m : ℂ) * w ^ m) =
        ∑ m ∈ Finset.range (n + 1), (missingOnePartitionCount n m : ℂ) * w ^ m := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [hbound m hm]
  rw [hsum]
  simp_rw [missingOnePartitionCount_def]
  rw [← weightedMissingCount_one_eq_sum w 1 n]

/-- **Corollary 2.3** (`w = 0` specialization): `\sum_{n \ge 0} \mathcal{P}^*(n) q^n = (-q; q)_∞`
for `‖q‖ < 1`. -/
theorem tsum_gapFreePartitionCount {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gapFreePartitionCount n : ℂ) * q ^ n) = TauCeti.qPochhammerInf (-q) q := by
  have h := tsum_weightedMissingCount_one 1 (w := 0) hq (by simp)
  simp only [zero_sub, neg_one_mul, zero_mul, TauCeti.qPochhammerInf_zero_left, div_one] at h
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  rw [gapFreePartitionCount_def, missingOnePartitionCount_def, missingPartitionCount_def,
    weightedMissingCount_def]
  congr 1
  simp only [one_pow, one_mul]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : missingCount p 1 = 0 <;> simp [hp]

private theorem mul_tprod_subtype_ne {α : Type*} {f : α → ℂ}
    (hf : Multipliable f) (a : α) (hfa : f a ≠ 0) :
    f a * ∏' x : {x : α // x ≠ a}, f x.1 = ∏' x : α, f x := by
  classical
  have hf' := hf.hasProd
  rw [HasProd, SummationFilter.unconditional_filter] at hf'
  have hmap : Filter.Tendsto
      (fun s : Finset {x : α // x ≠ a} ↦ insert a (s.map ⟨Subtype.val, Subtype.val_injective⟩))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro t
    refine ⟨t.subtype (· ≠ a), fun s hs x hx ↦ ?_⟩
    by_cases hxa : x = a
    · subst hxa; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxa⟩, hs ?_, rfl⟩)
      exact Finset.mem_subtype.mpr hx
  have hprod : Filter.Tendsto (fun s : Finset {x : α // x ≠ a} ↦ f a * ∏ x ∈ s, f x.1)
      Filter.atTop (nhds (∏' x : α, f x)) := by
    refine (hf'.comp hmap).congr fun s ↦ ?_
    have ha : a ∉ s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _; exact x.2
    simp [Finset.prod_insert ha]
  have hhas : HasProd (fun x : {x : α // x ≠ a} ↦ f x.1) ((f a)⁻¹ * ∏' x : α, f x) := by
    rw [HasProd, SummationFilter.unconditional_filter]
    refine (hprod.const_mul (f a)⁻¹).congr fun s ↦ ?_
    rw [inv_mul_cancel_left₀ hfa]
  rw [hhas.tprod_eq, mul_inv_cancel_left₀ hfa]

/-- Finite-prefix product equality relating `(1 + α * q ^ k)` and `qPochhammerInf (-α * q) q`. -/
theorem tprod_subtype_ne_mul_eq_qPochhammerInf (α : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ+)
    (hreg : 1 + α * q ^ (n : ℕ) ≠ 0) :
    (1 + α * q ^ (n : ℕ)) * ∏' k : {k : ℕ+ // k ≠ n}, (1 + α * q ^ (k : ℕ)) =
      TauCeti.qPochhammerInf (-α * q) q := by
  let g : ℕ+ → ℂ := fun k ↦ 1 + α * q ^ (k : ℕ)
  let eNat : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun k ↦ (k : ℕ) - 1
      left_inv := fun _ ↦ rfl
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.pos) }
  let eSucc : ℕ ≃ {k : ℕ // k ≠ 0} :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_ne_zero k⟩
      invFun := fun k ↦ k.1 - 1
      left_inv := fun _ ↦ rfl
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero k.2)) }
  have hmul_nat : Multipliable (g ∘ eNat) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-α)).congr fun k ↦ by
      change 1 - q ^ (k + 1) * -α = 1 + α * q ^ (k + 1)
      ring
  have hmul_pnat : Multipliable g := eNat.multipliable_iff.mp hmul_nat
  have heq_pnat : g n * ∏' k : {k : ℕ+ // k ≠ n}, g k.1 = ∏' k : ℕ+, g k :=
    mul_tprod_subtype_ne hmul_pnat n hreg
  have heq_zero :
      (g ∘ eNat) 0 * ∏' k : {k : ℕ // k ≠ 0}, (g ∘ eNat) k.1 = ∏' k : ℕ, (g ∘ eNat) k := by
    by_cases h0 : (g ∘ eNat) 0 = 0
    · rw [h0, zero_mul]
      have hhas0 : HasProd (g ∘ eNat) 0 := by
        rw [HasProd, SummationFilter.unconditional_filter]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop ({0} : Finset ℕ)] with s hs
        exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self 0)) h0).symm
      exact hhas0.tprod_eq.symm
    · exact mul_tprod_subtype_ne hmul_nat 0 h0
  change g n * ∏' k : {k : ℕ+ // k ≠ n}, g k.1 = TauCeti.qPochhammerInf (-α * q) q
  rw [heq_pnat, ← eNat.tprod_eq g]
  change ∏' k : ℕ, (g ∘ eNat) k = TauCeti.qPochhammerInf (-α * q) q
  rw [← heq_zero,
    ← eSucc.tprod_eq (fun k : {k : ℕ // k ≠ 0} ↦ (g ∘ eNat) k.1), TauCeti.qPochhammerInf_def]
  have h0 : (g ∘ eNat) 0 = 1 - -α * q := by
    change 1 + α * q ^ 1 = 1 - -α * q
    ring
  rw [h0]
  congr 1
  refine tprod_congr fun k ↦ ?_
  change 1 + α * q ^ (k + 2) = 1 - q ^ (k + 1) * (-α * q)
  rw [pow_succ']
  ring

/-- **Corollary 2.4**: For `‖q‖ < 1`,
`\sum_{n \ge 0} P(n, 1) q^n = (-q; q)_∞ \sum_{k \ge 1} q^{2k} / (1 + q^k)`. -/
theorem tsum_missingOnePartitionCount_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (missingOnePartitionCount n 1 : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q * ∑' k : ℕ+, q ^ (2 * (k : ℕ)) / (1 + q ^ (k : ℕ)) := by
  have hreg : ∀ k : ℕ+, 1 + (1 : ℂ) * q ^ (k : ℕ) ≠ 0 := fun k h0 ↦ by
    have hlt : ‖q ^ (k : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq k.pos.ne'
    have hneg : q ^ (k : ℕ) = -1 := by linear_combination h0
    rw [hneg, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h := tsum_weightedMissingOneCoeff 1 hq hreg
  simp only [neg_one_mul, one_mul] at h
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  rw [missingOnePartitionCount_def, missingPartitionCount_def, weightedMissingOneCoeff_def]
  simp

/-- **Corollary 2.4 (erased-product form)**:
`\sum_{n \ge 0} P(n, 1) q^n = \sum_{n \ge 1} q^{2n} \prod_{k \ge 1, k \ne n} (1 + q^k)` for
`‖q‖ < 1`. -/
theorem tsum_missingOnePartitionCount_one_prod {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (missingOnePartitionCount n 1 : ℂ) * q ^ n) =
      ∑' n : ℕ+, q ^ (2 * (n : ℕ)) * ∏' k : {k : ℕ+ // k ≠ n}, (1 + q ^ (k : ℕ)) := by
  rw [tsum_missingOnePartitionCount_one hq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hreg : 1 + (1 : ℂ) * q ^ (n : ℕ) ≠ 0 := fun h0 ↦ by
    have hlt : ‖q ^ (n : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq n.pos.ne'
    have hneg : q ^ (n : ℕ) = -1 := by linear_combination h0
    rw [hneg, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hprod := tprod_subtype_ne_mul_eq_qPochhammerInf 1 hq n hreg
  rw [one_mul] at hreg
  simp only [one_mul, neg_one_mul] at hprod
  rw [← hprod]
  field_simp [hreg]

/-- **Section 2 (`w = 1` specialization)**: Setting `w = 1` in `\eqref{Main_GFN}` recovers
Euler's generating function `\sum_{n \ge 0} p(n) q^n = 1 / (q; q)_∞` for `‖q‖ < 1`. -/
theorem tsum_card_partition_eq_inv_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q := by
  have h := tsum_weightedMissingCount_one 1 (w := 1) hq (by simpa using hq)
  simp only [sub_self, zero_mul, TauCeti.qPochhammerInf_zero_left, one_mul] at h
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  rw [weightedMissingCount_def]
  simp [Finset.card_univ]

private theorem weightedMissingCount_one_neg_one_eq_sub (n : ℕ) :
    weightedMissingCount 1 (-1) 1 n =
      (evenMissingPartitionCount n : ℂ) - oddMissingPartitionCount n := by
  rw [weightedMissingCount_def, evenMissingPartitionCount_def, oddMissingPartitionCount_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Nat.Partition n))
    (fun p ↦ Even (missingCount p 1))
    (fun p ↦ (1 : ℂ) ^ p.numDistinctParts * (-1 : ℂ) ^ missingCount p 1)
  rw [← hsplit]
  have heven :
      (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ Even (missingCount p 1)),
          (1 : ℂ) ^ p.numDistinctParts * (-1 : ℂ) ^ missingCount p 1) =
        (#{p : Nat.Partition n | Even (missingCount p 1)} : ℂ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [one_pow, one_mul, (Finset.mem_filter.mp hp).2.neg_one_pow, Nat.cast_one]
  have hodd :
      (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ ¬ Even (missingCount p 1)),
          (1 : ℂ) ^ p.numDistinctParts * (-1 : ℂ) ^ missingCount p 1) =
        -(#{p : Nat.Partition n | Odd (missingCount p 1)} : ℂ) := by
    simp_rw [Nat.not_even_iff_odd]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [one_pow, one_mul, (Finset.mem_filter.mp hp).2.neg_one_pow, Nat.cast_one]
  rw [heven, hodd, sub_eq_add_neg]

/-- **Corollary 2.5 (`w = -1` specialization)**: For `‖q‖ < 1`,
`\sum_{n \ge 0} (\mathcal{M}_e(n) - \mathcal{M}_o(n)) q^n = (-2q; q)_∞ / (-q; q)_∞`. -/
theorem tsum_evenMissing_sub_oddMissing {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((evenMissingPartitionCount n : ℂ) - oddMissingPartitionCount n) * q ^ n) =
      TauCeti.qPochhammerInf (-2 * q) q / TauCeti.qPochhammerInf (-q) q := by
  have h := tsum_weightedMissingCount_one 1 (w := -1) hq (by simpa using hq)
  have harg : ((-1 : ℂ) - 1) * q = -2 * q := by ring
  rw [harg, neg_one_mul] at h
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  rw [weightedMissingCount_one_neg_one_eq_sub]

/-! ### Theorem 2.6: Mod-3 Congruence -/

/-- Formal power series identity over `(ZMod 3)⟦X⟧` underlying Theorem 2.6:
`\sum_{n \ge 0} (\mathcal{M}_e(n) - \mathcal{M}_o(n)) X^n = \varphi(-X)` in `(ZMod 3)⟦X⟧`. -/
theorem evenMissing_sub_oddMissing_powerSeries_zmod3 :
    PowerSeries.mk
        (fun n ↦ (((evenMissingPartitionCount n : ℤ) - oddMissingPartitionCount n : ℤ) : ZMod 3)) =
      rescale (-1) (ramanujanPhi (ZMod 3)) := by
  let _ : TopologicalSpace (ZMod 3) := ⊥
  have _ : DiscreteTopology (ZMod 3) := ⟨rfl⟩
  let a : ℕ → ℤ := fun n ↦ (evenMissingPartitionCount n : ℤ) - oddMissingPartitionCount n
  have ha_summ : Summable fun n : ℕ ↦ ‖(a n : ℂ)‖ * (1 / 2 : ℝ) ^ n := by
    have hs := summable_norm_weightedMissingCount 1 (w := (-1 : ℂ)) (q := (1 / 2 : ℂ))
      (by norm_num) (by norm_num) 1
    refine hs.congr fun n ↦ ?_
    rw [weightedMissingCount_one_neg_one_eq_sub, norm_mul, norm_pow]
    have hnorm_a :
        ‖(a n : ℂ)‖ = ‖(evenMissingPartitionCount n : ℂ) - oddMissingPartitionCount n‖ := by
      dsimp [a]; push_cast; rfl
    have hnorm_q : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [Complex.norm_div, norm_one, Complex.norm_ofNat]
    rw [hnorm_a, hnorm_q]
  have ha_eq : ∀ q : ℂ, ‖q‖ < min 1 (1 / 2 : ℝ) →
      (∑' n : ℕ, (a n : ℂ) * q ^ n) =
        TauCeti.qPochhammerInf ((-2 : ℤ) * q) q / TauCeti.qPochhammerInf ((-1 : ℤ) * q) q := by
    intro q hq
    have hq1 : ‖q‖ < 1 := hq.trans_le (min_le_left _ _)
    have h := tsum_evenMissing_sub_oddMissing hq1
    push_cast
    rw [neg_one_mul]
    refine (tsum_congr fun n ↦ ?_).trans h
    dsimp [a]; push_cast; rfl
  have hring :=
    powerSeries_mk_mul_tprod_eq_tprod_ring a (-1) (-2) (by norm_num) ha_summ ha_eq (ZMod 3)
  have hc1 : ∀ n : ℕ,
      (1 - C ((-1 : ℤ) : ZMod 3) * (X : (ZMod 3)⟦X⟧) ^ (n + 1)) =
        1 + (X : (ZMod 3)⟦X⟧) ^ (n + 1) := fun n ↦ by
    simp [sub_eq_add_neg]
  have hc2 : ∀ n : ℕ,
      (1 - C ((-2 : ℤ) : ZMod 3) * (X : (ZMod 3)⟦X⟧) ^ (n + 1)) =
        1 - (X : (ZMod 3)⟦X⟧) ^ (n + 1) := fun n ↦ by
    have h2 : ((-2 : ℤ) : ZMod 3) = 1 := by decide
    rw [h2, map_one, one_mul]
  simp_rw [hc1, hc2, PowerSeries.WithPiTopology.tprod_one_sub_X_pow (ZMod 3)] at hring
  have hprod := congrArg (· * ∏' n : ℕ, (1 - (X : (ZMod 3)⟦X⟧) ^ (2 * n + 1))) hring
  rw [mul_assoc, PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd, mul_one,
    ← PowerSeries.tprod_one_sub_odd_mul_expand_two] at hprod
  have hphi : rescale (-1) (ramanujanPhi (ZMod 3)) =
      (∏' n : ℕ, (1 - (X : (ZMod 3)⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) :=
    PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod
  have hrearr :
      (∏' n : ℕ, (1 - (X : (ZMod 3)⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          (∏' n : ℕ, (1 - (X : (ZMod 3)⟦X⟧) ^ (2 * n + 1))) =
        rescale (-1) (ramanujanPhi (ZMod 3)) := by
    rw [hphi]
    ring
  exact hprod.trans hrearr

/-- **Theorem 2.6**: For every positive integer `n ≥ 1`,
`\mathcal{M}_e(n) - \mathcal{M}_o(n) \equiv 0 \pmod 3` if `n` is not a square,
`1 \pmod 3` if `n` is an odd square, and `2 \pmod 3` if `n` is an even square. -/
theorem evenMissing_sub_oddMissing_zmod3 {n : ℕ} (hn : 1 ≤ n) :
    (((evenMissingPartitionCount n : ℤ) - oddMissingPartitionCount n : ℤ) : ZMod 3) =
      if IsSquare n then
        if Even n then 2 else 1
      else 0 := by
  have hps := congrArg (PowerSeries.coeff n) evenMissing_sub_oddMissing_powerSeries_zmod3
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi] at hps
  rw [hps, ite_eq_right (by omega : n ≠ 0)]
  by_cases hsq : Nat.sqrt n ^ 2 = n
  · have hisq : IsSquare n := ⟨Nat.sqrt n, by rw [← sq, hsq]⟩
    rw [ite_eq_left hsq, ite_eq_left hisq]
    by_cases hev : Even n
    · rw [ite_eq_left hev, hev.neg_one_pow]
      decide
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
      rw [ite_eq_right hev, hodd.neg_one_pow]
      decide
  · have hnot_sq : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hsq (by rw [Nat.sqrt_eq, sq])
    rw [ite_eq_right hsq, ite_eq_right hnot_sq, mul_zero]

end Papers.arxiv_2604_12557
