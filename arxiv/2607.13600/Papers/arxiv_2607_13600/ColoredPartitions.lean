module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, M. P.
   Thejitha, "Generalization of Ramanujan's Continued Fractions for Even Order",
   arXiv:2607.13600, https://arxiv.org/abs/2607.13600. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13600.Order76Identities
public import PaperLib.Combinatorics.Enumerative.ColoredPartition

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Colored Partition Identities from Order-76 Continued Fractions (Section 5)

This module formalizes Section 5 of Dipika Sarkar, S. N. Fathima, and M. P. Thejitha,
*Generalization of Ramanujan's Continued Fractions for Even Order* (`arXiv:2607.13600`),
interpreting the $q^{76}$-product identities `order76Y9_sub_prod` and `order76Y9_add_prod`
combinatorially via colored integer partitions.

## Main declarations

* `Papers.arxiv_2607_13600.partCount`, `partCount_four`, `coloredPartCount`,
  `coloredPartCount_eq_card`, `coloredPartCount_two_three`, `coloredPartCount_tsum_eq`:
  ordinary and $r$-colored partition functions $p(n)$ and $C_r(n)$.
* `Papers.arxiv_2607_13600.wtAtom76`, `wtPair76`, `tprod_wtAtom76`, `tprod_wtPair76`,
  `tsum_nat_cast_eq_zero_of_eq`: generating-function bridge for residue-weighted colored
  partitions modulo $76$ and analytic coefficient uniqueness on $\lVert q \rVert < 1$.
* `Papers.arxiv_2607_13600.k1Count`, `k2Count`, `k3Count`, `theorem_5_1_repaired`,
  `theorem_5_1_repaired_nat`, `remark_5_1_repaired`: sharp repaired Theorem 5.1 and Remark 5.1.
* `Papers.arxiv_2607_13600.k1CountLit`, `k2CountLit`, `k3CountLit`,
  `theorem_5_1_literal_disproof`: literal printed weights and counterexample at $n = 18$.
* `Papers.arxiv_2607_13600.f1Count`, `f2Count`, `f3Count`, `theorem_5_2_repaired`,
  `remark_5_2_repaired`: sharp repaired Theorem 5.2 and Remark 5.2.
* `Papers.arxiv_2607_13600.f1CountLit`, `f2CountLit`, `f3CountLit`,
  `theorem_5_2_literal_disproof`: literal printed weights and counterexample at $n = 37$.
* `Papers.arxiv_2607_13600.coloredPartitions_nonvacuous_witness`: non-vacuity and separation
  witnesses.

## Source correspondence

* Section 5 preliminaries (`document.tex:491-509`): `partCount`, `partCount_four`,
  `coloredPartCount`, `coloredPartCount_eq_card`, `coloredPartCount_two_three`,
  `coloredPartCount_tsum_eq`.
* Theorem 5.1 (`\label{at5.1}`, `document.tex:511-551`) and Remark 5.1 (`document.tex:552-558`):
  `k1Weight`, `k2Weight`, `k3Weight`, `k1Count`, `k2Count`, `k3Count`, `theorem_5_1_repaired`,
  `theorem_5_1_repaired_nat`, `remark_5_1_repaired`, `k1WeightLit`, `k2WeightLit`,
  `k3WeightLit`, `k1CountLit`, `k2CountLit`, `k3CountLit`, `theorem_5_1_literal_disproof`.
* Theorem 5.2 (`\label{at5.2}`, `document.tex:559-586`) and Remark 5.2 (`document.tex:587-593`):
  `f1Weight`, `f2Weight`, `f3Weight`, `f1Count`, `f2Count`, `f3Count`, `theorem_5_2_repaired`,
  `remark_5_2_repaired`, `f1WeightLit`, `f2WeightLit`, `f3WeightLit`, `f1CountLit`,
  `f2CountLit`, `f3CountLit`, `theorem_5_2_literal_disproof`.

## Formalization Notes

In the printed text (`document.tex:511-593`), both Section 5 partition identities contain literal
transcription discrepancies relative to the underlying $q$-product identities `order76Y9_sub_prod`
and `order76Y9_add_prod`:
1. Theorem 5.1 prints `±38` with `2` colors (rather than `4`, since $38 \equiv -38 \pmod{76}$)
   in $K_1$ and $K_2$, prints `±33` instead of `±37` in $K_2$, and prints `±17` instead of `±19`
   in $K_3$. At $n = 18$, literal $K_1^{\mathrm{lit}}(18) = 20$, $K_2^{\mathrm{lit}}(0) = 1$,
   and $K_3^{\mathrm{lit}}(18) = 23 \neq 19$, falsifying both literal Theorem 5.1 and Remark 5.1.
2. Theorem 5.2 prints `±38` with `1` color (rather than `2`) in $F_1$ and $F_2$, and prints
   `±1 and ±33 (mod 68)` instead of `±1 and ±37 (mod 76)` for the `2`-colored parts of $F_3$.
   At $n = 37$, literal $F_1^{\mathrm{lit}}(37) = 78$, $F_2^{\mathrm{lit}}(19) = 2$, and
   $F_3^{\mathrm{lit}}(37) = 79$, falsifying $F_1(n) + F_2(n - 18) = F_3(n)$ since $78 + 2 \ne 79$.
-/

public section

namespace Papers.arxiv_2607_13600

open scoped BigOperators Topology
open Filter TauCeti

/-! ### Preliminaries: ordinary and $r$-colored partition counts -/

/-- The ordinary integer partition function $p(n)$, counting `Nat.Partition n`. -/
noncomputable def partCount (n : ℕ) : ℕ :=
  Fintype.card n.Partition

/-- Definitional unfolding of `partCount`. -/
theorem partCount_def (n : ℕ) : partCount n = Fintype.card n.Partition := by rfl

/-- Evaluation of the ordinary partition function at `4`: $p(4) = 5$. -/
theorem partCount_four : partCount 4 = 5 := by
  rw [partCount_def, ← Combinatorics.weightedPartitionCount_const_one 4,
    ← Combinatorics.weightedPartitionCompute_eq]
  decide

/-- The $r$-colored partition function $C_r(n)$, counting partitions of $n$ in which each part has
$r$ distinct colors. -/
noncomputable def coloredPartCount (r n : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount (fun _ ↦ r) n

/-- Definitional unfolding of `coloredPartCount`. -/
theorem coloredPartCount_def (r n : ℕ) :
    coloredPartCount r n = Combinatorics.weightedPartitionCount (fun _ ↦ r) n := by rfl

/-- Cardinality interpretation of $C_r(n)$ via `Combinatorics.ColoredPartition`. -/
theorem coloredPartCount_eq_card (r n : ℕ) :
    coloredPartCount r n = Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ r) n) := by
  rw [coloredPartCount_def, Combinatorics.card_coloredPartition]

/-- Evaluation of the $2$-colored partition function at `3`: $C_2(3) = 10$. -/
theorem coloredPartCount_two_three : coloredPartCount 2 3 = 10 := by
  rw [coloredPartCount_def]
  exact Combinatorics.weightedPartitionCount_const_two_three

/-- Generating function for $C_r(n)$ on $\lVert q \rVert < 1$:
$\sum_{n=0}^{\infty} C_r(n) q^n = (q; q)_\infty^{-r}$. -/
theorem coloredPartCount_tsum_eq {r : ℕ} {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coloredPartCount r n : ℂ) * q ^ n) = (qPochhammerInf q q ^ r)⁻¹ := by
  simp_rw [coloredPartCount_def]
  rw [Combinatorics.tsum_complex_weightedPartitionCount_eq_tprod
    (Combinatorics.hasPolyWeightGrowth_const r) hq]
  have hm := Combinatorics.multipliable_complex_inv_one_sub_pow
    (Combinatorics.hasPolyWeightGrowth_const r) hq
  have ht1 := hm.hasProd.tendsto_prod_nat
  have hne : qPochhammerInf q q ^ r ≠ 0 :=
    pow_ne_zero r (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have ht2 := ((tendsto_qPochhammer hq q).pow r).inv₀ hne
  have heq : (fun M : ℕ ↦ ∏ k ∈ Finset.range M, ((1 - q ^ (k + 1)) ^ r)⁻¹) =
      fun M : ℕ ↦ (qPochhammer q q M ^ r)⁻¹ := by
    ext M; rw [qPochhammer_def, Finset.prod_inv_distrib, Finset.prod_pow]
    congr 2; exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_succ']
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-! ### Generating-function bridge for residue-weighted partitions modulo `76` -/

/-- Unit-indicator weight selecting positive integers congruent to `r` modulo `76`. -/
def wtAtom76 (r k : ℕ) : ℕ :=
  if k ≠ 0 ∧ k % 76 = r % 76 then 1 else 0

/-- Definitional unfolding of `wtAtom76`. -/
theorem wtAtom76_def (r k : ℕ) :
    wtAtom76 r k = if k ≠ 0 ∧ k % 76 = r % 76 then 1 else 0 := by rfl

/-- Symmetric pair weight `wtAtom76 r k + wtAtom76 (76 - r) k` for `(q^{r±}; q^{76})_\infty`. -/
def wtPair76 (r k : ℕ) : ℕ :=
  wtAtom76 r k + wtAtom76 (76 - r) k

/-- Definitional unfolding of `wtPair76`. -/
theorem wtPair76_def (r k : ℕ) :
    wtPair76 r k = wtAtom76 r k + wtAtom76 (76 - r) k := by rfl

/-- Polynomial weight growth for `wtAtom76 r`. -/
theorem hasPolyWeightGrowth_wtAtom76 (r : ℕ) : Combinatorics.HasPolyWeightGrowth (wtAtom76 r) :=
  ⟨1, 0, fun _ _ ↦ by dsimp [wtAtom76]; split_ifs <;> omega⟩

/-- Polynomial weight growth for `wtPair76 r`. -/
theorem hasPolyWeightGrowth_wtPair76 (r : ℕ) : Combinatorics.HasPolyWeightGrowth (wtPair76 r) :=
  Combinatorics.hasPolyWeightGrowth_add (hasPolyWeightGrowth_wtAtom76 r)
    (hasPolyWeightGrowth_wtAtom76 (76 - r))

private lemma norm_pow_lt_one' {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

/-- Infinite Euler product for a single residue class `r` modulo `76` (`1 ≤ r ≤ 76`). -/
theorem tprod_wtAtom76 {r : ℕ} (hr1 : 1 ≤ r) (hr76 : r ≤ 76) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ wtAtom76 r (k + 1))⁻¹) =
      (qPochhammerInf (q ^ r) (q ^ 76))⁻¹ := by
  let f : ℕ → ℂ := fun k ↦ ((1 - q ^ (k + 1)) ^ wtAtom76 r (k + 1))⁻¹
  let idx : ℕ → ℕ := fun m ↦ 76 * m + (r - 1)
  have hidx : Function.Injective idx := fun a b hab ↦ by dsimp [idx] at hab; omega
  have hsupp : Function.mulSupport f ⊆ Set.range idx := by
    intro k hk; rw [Function.mem_mulSupport] at hk; by_contra hnot
    have hne : (k + 1) % 76 ≠ r % 76 := by
      intro hmod; apply hnot
      rcases lt_or_eq_of_le hr76 with hlt | rfl
      · have : r % 76 = r := Nat.mod_eq_of_lt hlt
        exact ⟨(k + 1) / 76, by dsimp [idx]; omega⟩
      · have : (k + 1) % 76 = 0 := by simpa using hmod
        exact ⟨(k + 1) / 76 - 1, by dsimp [idx]; omega⟩
    have hw : wtAtom76 r (k + 1) = 0 := by
      rw [wtAtom76_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
    exact hk (by simp [f, hw])
  have hf_mult := Combinatorics.multipliable_complex_inv_one_sub_pow
    (hasPolyWeightGrowth_wtAtom76 r) hq
  have hprod_idx : HasProd (f ∘ idx) (∏' k : ℕ, f k) :=
    (hidx.hasProd_iff fun k hk ↦ Function.notMem_mulSupport.mp fun hm ↦ hk (hsupp hm)).mpr
      hf_mult.hasProd
  have hfi : ∀ m : ℕ, (f ∘ idx) m = (1 - q ^ r * (q ^ 76) ^ m)⁻¹ := fun m ↦ by
    dsimp [Function.comp_apply, f, idx]
    have hidx1 : 76 * m + (r - 1) + 1 = 76 * m + r := by omega
    have hw : wtAtom76 r (76 * m + (r - 1) + 1) = 1 := by
      rw [hidx1, wtAtom76_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h
    rw [hw, pow_one, hidx1, ← pow_mul, ← pow_add, add_comm r]
  have ht1 : Tendsto (fun M : ℕ ↦ ∏ m ∈ Finset.range M, (1 - q ^ r * (q ^ 76) ^ m)⁻¹)
      atTop (nhds (∏' k : ℕ, f k)) := by simpa only [hfi] using hprod_idx.tendsto_prod_nat
  have h76 : ‖q ^ 76‖ < 1 := norm_pow_lt_one' hq (by norm_num)
  have ht2 := (tendsto_qPochhammer h76 (q ^ r)).inv₀
    (qPochhammerInf_ne_zero_of_norm_lt_one h76 (norm_pow_lt_one' hq (by omega)))
  rw [show (fun M : ℕ ↦ ∏ m ∈ Finset.range M, (1 - q ^ r * (q ^ 76) ^ m)⁻¹) =
      fun M : ℕ ↦ (qPochhammer (q ^ r) (q ^ 76) M)⁻¹ from by
    ext M; rw [qPochhammer_def, Finset.prod_inv_distrib]] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Splitting the Euler infinite product along a pointwise sum of polynomial-growth weights. -/
theorem tprod_add_weights {α β : ℕ → ℕ} (hα : Combinatorics.HasPolyWeightGrowth α)
    (hβ : Combinatorics.HasPolyWeightGrowth β) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ (α (k + 1) + β (k + 1)))⁻¹) =
      (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) *
        (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ β (k + 1))⁻¹) := by
  have h1 := Combinatorics.multipliable_complex_inv_one_sub_pow hα hq
  have h2 := Combinatorics.multipliable_complex_inv_one_sub_pow hβ hq
  rw [← h1.tprod_mul h2]; exact tprod_congr fun k ↦ by rw [pow_add, mul_inv]

/-- Squaring the Euler infinite product when doubling a polynomial-growth weight. -/
theorem tprod_two_mul_weight {α : ℕ → ℕ} (hα : Combinatorics.HasPolyWeightGrowth α)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ (2 * α (k + 1)))⁻¹) =
      (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) ^ 2 := by
  rw [show (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ (2 * α (k + 1)))⁻¹) =
      fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ (α (k + 1) + α (k + 1)))⁻¹ from by ext k; rw [two_mul],
    tprod_add_weights hα hα hq, sq]

/-- Infinite Euler product for the symmetric pair weight `wtPair76 r` (`1 ≤ r ≤ 75`). -/
theorem tprod_wtPair76 {r : ℕ} (hr1 : 1 ≤ r) (hr75 : r ≤ 75) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ wtPair76 r (k + 1))⁻¹) =
      (qPochhammerInfPM r 76 q)⁻¹ := by
  simp_rw [wtPair76_def]
  rw [tprod_add_weights (hasPolyWeightGrowth_wtAtom76 r)
    (hasPolyWeightGrowth_wtAtom76 (76 - r)) hq,
    tprod_wtAtom76 hr1 (by omega) hq,
    tprod_wtAtom76 (by omega : 1 ≤ 76 - r) (by omega : 76 - r ≤ 76) hq,
    ← mul_inv, qPochhammerInfPM_def, qPochhammerInf₂_def]

/-- Power-series coefficient uniqueness on the unit disk `‖q‖ < 1` for integer sequences. -/
theorem tsum_nat_cast_eq_zero_of_eq {a b : ℕ → ℤ}
    (hsumA : ∀ {q : ℂ}, ‖q‖ < 1 → Summable fun n ↦ (a n : ℂ) * q ^ n)
    (hsumB : ∀ {q : ℂ}, ‖q‖ < 1 → Summable fun n ↦ (b n : ℂ) * q ^ n)
    (heq : ∀ {q : ℂ}, ‖q‖ < 1 →
      (∑' n : ℕ, (a n : ℂ) * q ^ n) = ∑' n : ℕ, (b n : ℂ) * q ^ n)
    (n : ℕ) : a n = b n := by
  let c : ℕ → ℤ := fun k ↦ a k - b k
  have hsumC : ∀ {q : ℂ}, ‖q‖ < 1 → Summable fun k ↦ (c k : ℂ) * q ^ k := fun {q} hq ↦ by
    simpa [c, Int.cast_sub, sub_mul] using (hsumA hq).sub (hsumB hq)
  have hzeroC : ∀ {q : ℂ}, ‖q‖ < 1 → (∑' k : ℕ, (c k : ℂ) * q ^ k) = 0 := fun {q} hq ↦ by
    have hs := (hsumA hq).tsum_sub (hsumB hq)
    rw [heq hq, sub_self] at hs; simpa [c, Int.cast_sub, sub_mul] using hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hsumC (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)).tendsto_atTop_zero 1 one_pos
  let M : ℝ := 1 + ∑ k ∈ Finset.range N, ‖(c k : ℂ) * (1 / 2 : ℂ) ^ k‖
  have hM_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖(c k : ℂ) * (1 / 2 : ℂ) ^ k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc_bound : ∀ k : ℕ, ‖(c k : ℂ)‖ ≤ M * 2 ^ k := fun k ↦ by
    have hkM : ‖(c k : ℂ) * (1 / 2 : ℂ) ^ k‖ ≤ M := by
      by_cases hkn : k < N
      · have := Finset.single_le_sum (f := fun j ↦ ‖(c j : ℂ) * (1 / 2 : ℂ) ^ j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hkn); linarith
      · have := (hN k (not_lt.mp hkn)).le; rw [dist_zero_right] at this; linarith
    have hpow : ‖(c k : ℂ) * (1 / 2 : ℂ) ^ k‖ = ‖(c k : ℂ)‖ * (2 ^ k)⁻¹ := by
      rw [norm_mul, norm_pow, one_div, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num, inv_pow]
    rwa [hpow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hkM
  have hc_zero : ∀ k : ℕ, c k = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind n ih =>
      have htail_eq : ∀ K : ℕ,
          (c n : ℂ) + ∑' k : ℕ, (c (k + 1 + n) : ℂ) * (((K + 4 : ℕ) : ℂ)⁻¹) ^ (k + 1) = 0 := by
        intro K; let q : ℂ := ((K + 4 : ℕ) : ℂ)⁻¹
        have hqn : q ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        have hq_norm : ‖q‖ < 1 := by
          rw [norm_inv, Complex.norm_natCast, inv_lt_one_iff₀]
          right; exact_mod_cast (by omega : 1 < K + 4)
        have hs := hsumC hq_norm
        have hsplit := hs.sum_add_tsum_nat_add n
        rw [hzeroC hq_norm, Finset.sum_eq_zero fun k hk ↦ by
          rw [ih k (Finset.mem_range.mp hk), Int.cast_zero, zero_mul], zero_add,
          show (∑' k : ℕ, (c (k + n) : ℂ) * q ^ (k + n)) =
            q ^ n * ∑' k : ℕ, (c (k + n) : ℂ) * q ^ k from by
            rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_add]; ring] at hsplit
        have hsum_s : Summable fun k : ℕ ↦ (c (k + n) : ℂ) * q ^ k :=
          (((summable_nat_add_iff n).mpr hs).mul_left (q ^ n)⁻¹).congr fun k ↦ by
            rw [pow_add]; field_simp
        have hstep := hsum_s.tsum_eq_zero_add
        rw [(mul_eq_zero.mp hsplit).resolve_left hqn, zero_add, pow_zero, mul_one] at hstep
        simpa only [add_assoc, add_comm 1 n] using hstep.symm
      have hM_pos : 0 < M := by linarith
      have hbound_norm : ∀ K : ℕ,
          ‖∑' k : ℕ, (c (k + 1 + n) : ℂ) * (((K + 4 : ℕ) : ℂ)⁻¹) ^ (k + 1)‖ ≤
            4 * M * 2 ^ n * ((K + 4 : ℕ) : ℝ)⁻¹ := fun K ↦ by
        let q : ℂ := ((K + 4 : ℕ) : ℂ)⁻¹
        have hq_norm : ‖q‖ = ((K + 4 : ℕ) : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
        have h2q : 2 * ‖q‖ ≤ 1 / 2 := by
          rw [hq_norm]
          have := inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 4 ≤ K + 4) :
            (4 : ℝ) ≤ ((K + 4 : ℕ) : ℝ))
          linarith
        have hterm : ∀ k : ℕ, ‖(c (k + 1 + n) : ℂ) * q ^ (k + 1)‖ ≤
            (M * 2 ^ n * (2 * ‖q‖)) * (1 / 2 : ℝ) ^ k := fun k ↦ by
          rw [norm_mul, norm_pow]
          calc ‖(c (k + 1 + n) : ℂ)‖ * ‖q‖ ^ (k + 1)
              ≤ (M * 2 ^ (k + 1 + n)) * ‖q‖ ^ (k + 1) :=
                mul_le_mul_of_nonneg_right (hc_bound _) (pow_nonneg (norm_nonneg q) _)
            _ = (M * 2 ^ n * (2 * ‖q‖)) * (2 * ‖q‖) ^ k := by
                rw [pow_add, pow_add, pow_one, mul_pow, pow_succ]; ring
            _ ≤ (M * 2 ^ n * (2 * ‖q‖)) * (1 / 2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2q k) (by positivity)
        have hgeom : Summable fun k : ℕ ↦ (M * 2 ^ n * (2 * ‖q‖)) * (1 / 2 : ℝ) ^ k :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
        have hsum_norm := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
        calc ‖∑' k : ℕ, (c (k + 1 + n) : ℂ) * q ^ (k + 1)‖
            ≤ ∑' k : ℕ, ‖(c (k + 1 + n) : ℂ) * q ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' k : ℕ, (M * 2 ^ n * (2 * ‖q‖)) * (1 / 2 : ℝ) ^ k :=
              hsum_norm.tsum_le_tsum hterm hgeom
          _ = (M * 2 ^ n * (2 * ‖q‖)) * 2 := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          _ = 4 * M * 2 ^ n * ((K + 4 : ℕ) : ℝ)⁻¹ := by rw [hq_norm]; ring
      have hinv : Tendsto (fun K : ℕ ↦ ((K + 4 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4))
      have htail_tend : Tendsto (fun K : ℕ ↦
          ∑' k : ℕ, (c (k + 1 + n) : ℂ) * (((K + 4 : ℕ) : ℂ)⁻¹) ^ (k + 1)) atTop (nhds 0) :=
        squeeze_zero_norm hbound_norm
          (by simpa using (tendsto_const_nhds (x := 4 * M * 2 ^ n)).mul hinv)
      have hconst : Tendsto (fun _ : ℕ ↦ -(c n : ℂ)) atTop (nhds 0) :=
        htail_tend.congr fun K ↦ eq_neg_of_add_eq_zero_right (htail_eq K)
      exact Int.cast_eq_zero.mp (neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst))
  exact sub_eq_zero.mp (hc_zero n)

private lemma tsum_shifted_nat_cast {α : ℕ → ℕ} (hα : Combinatorics.HasPolyWeightGrowth α)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ((if 18 ≤ n then (Combinatorics.weightedPartitionCount α (n - 18) : ℤ)
        else 0 : ℤ) : ℂ) * q ^ n) ∧
      q ^ 18 * (∑' m : ℕ, (Combinatorics.weightedPartitionCount α m : ℂ) * q ^ m) =
        ∑' n : ℕ, ((if 18 ≤ n then (Combinatorics.weightedPartitionCount α (n - 18) : ℤ)
          else 0 : ℤ) : ℂ) * q ^ n := by
  have hbase :=
    (Combinatorics.summable_complex_weightedPartitionCount_mul_pow hα hq).hasSum.mul_left (q ^ 18)
  let shift : ℕ → ℕ := fun m ↦ m + 18
  have hshift : Function.Injective shift := fun _ _ h ↦ by dsimp [shift] at h; omega
  have hs : HasSum (fun n : ℕ ↦
      ((if 18 ≤ n then (Combinatorics.weightedPartitionCount α (n - 18) : ℤ)
        else 0 : ℤ) : ℂ) * q ^ n)
      (q ^ 18 * ∑' m : ℕ, (Combinatorics.weightedPartitionCount α m : ℂ) * q ^ m) := by
    rw [← hshift.hasSum_iff fun n hn ↦ by
      have hlt : ¬ 18 ≤ n := fun hge ↦ hn ⟨n - 18, by dsimp [shift]; omega⟩
      simp [hlt]]
    refine hbase.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, shift, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
      pow_add]
    push_cast; ring
  exact ⟨hs.summable, hs.tsum_eq.symm⟩

private lemma wtAtom76_eq_ite {r k : ℕ} (hk : k ≠ 0) (hr : r < 76) :
    wtAtom76 r k = if k % 76 = r then 1 else 0 := by
  rw [wtAtom76_def, Nat.mod_eq_of_lt hr]; simp [hk]

private lemma wtPair76_eq_ite {r k : ℕ} (hk : k ≠ 0) (hr : 1 ≤ r ∧ r ≤ 37) :
    wtPair76 r k = (if k % 76 = r then 1 else 0) + (if k % 76 = 76 - r then 1 else 0) := by
  rw [wtPair76_def, wtAtom76_eq_ite hk (by omega), wtAtom76_eq_ite hk (by omega)]

private lemma wtPair76_thirtyEight {k : ℕ} (hk : k ≠ 0) :
    wtPair76 38 k = if k % 76 = 38 then 2 else 0 := by
  rw [wtPair76_def, wtAtom76_eq_ite hk (by decide : 38 < 76)]; split_ifs <;> omega

private lemma hasPolyWeightGrowth_wtQuad (a b c d : ℕ) :
    Combinatorics.HasPolyWeightGrowth (fun k ↦
      wtPair76 a k + wtPair76 b k + 2 * wtPair76 c k + 2 * wtPair76 d k) :=
  Combinatorics.hasPolyWeightGrowth_add
    (Combinatorics.hasPolyWeightGrowth_add
      (Combinatorics.hasPolyWeightGrowth_add (hasPolyWeightGrowth_wtPair76 a)
        (hasPolyWeightGrowth_wtPair76 b))
      (Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 c)))
    (Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 d))

private lemma tsum_wtQuad {a b c d : ℕ}
    (h : 1 ≤ a ∧ a ≤ 75 ∧ 1 ≤ b ∧ b ≤ 75 ∧ 1 ≤ c ∧ c ≤ 75 ∧ 1 ≤ d ∧ d ≤ 75)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Combinatorics.weightedPartitionCount (fun k ↦
        wtPair76 a k + wtPair76 b k + 2 * wtPair76 c k + 2 * wtPair76 d k) n : ℂ) * q ^ n) =
      (qPochhammerInfPM a 76 q * qPochhammerInfPM b 76 q *
        qPochhammerInfPM c 76 q ^ 2 * qPochhammerInfPM d 76 q ^ 2)⁻¹ := by
  rw [Combinatorics.tsum_complex_weightedPartitionCount_eq_tprod
    (hasPolyWeightGrowth_wtQuad a b c d) hq]
  have ha := hasPolyWeightGrowth_wtPair76 a; have hb := hasPolyWeightGrowth_wtPair76 b
  have hc := Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 c)
  have hd := Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 d)
  rw [tprod_add_weights (Combinatorics.hasPolyWeightGrowth_add
      (Combinatorics.hasPolyWeightGrowth_add ha hb) hc) hd hq,
    tprod_add_weights (Combinatorics.hasPolyWeightGrowth_add ha hb) hc hq,
    tprod_add_weights ha hb hq, tprod_wtPair76 h.1 h.2.1 hq, tprod_wtPair76 h.2.2.1 h.2.2.2.1 hq,
    tprod_two_mul_weight (hasPolyWeightGrowth_wtPair76 c) hq,
    tprod_two_mul_weight (hasPolyWeightGrowth_wtPair76 d) hq,
    tprod_wtPair76 h.2.2.2.2.1 h.2.2.2.2.2.1 hq,
    tprod_wtPair76 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2 hq]
  simp only [inv_pow, ← mul_inv]

/-! ### Theorem 5.1 and Remark 5.1: Literal Disproof and Sharp Repair -/

/-- Literal weight `K_1^lit`: allowed parts mod `76` are `±1, ±18, ±20, ±38`, with `±1, ±38`
receiving `2` colors and `±18, ±20` receiving `1`. -/
def k1WeightLit (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ (k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 18 ∨ k % 76 = 58 ∨ k % 76 = 20 ∨
      k % 76 = 56 ∨ k % 76 = 38) then
    if k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 38 then 2 else 1
  else 0

/-- Literal weight `K_2^lit`: allowed parts mod `76` are `±18, ±20, ±37, ±38`, with `±33, ±38`
receiving `2` colors and the rest `1`. -/
def k2WeightLit (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ (k % 76 = 18 ∨ k % 76 = 58 ∨ k % 76 = 20 ∨ k % 76 = 56 ∨ k % 76 = 37 ∨
      k % 76 = 39 ∨ k % 76 = 38) then
    if k % 76 = 33 ∨ k % 76 = 43 ∨ k % 76 = 38 then 2 else 1
  else 0

/-- Literal weight `K_3^lit`: allowed parts mod `76` are `±1, ±17, ±37`, each with `2` colors. -/
def k3WeightLit (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ (k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 17 ∨ k % 76 = 59 ∨ k % 76 = 37 ∨
      k % 76 = 39) then 2 else 0

/-- Definitional unfolding of `k1WeightLit`. -/
theorem k1WeightLit_def (k : ℕ) : k1WeightLit k = if k ≠ 0 ∧ (k % 76 = 1 ∨ k % 76 = 75 ∨
    k % 76 = 18 ∨ k % 76 = 58 ∨ k % 76 = 20 ∨ k % 76 = 56 ∨ k % 76 = 38) then
    if k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 38 then 2 else 1 else 0 := by rfl

/-- Definitional unfolding of `k2WeightLit`. -/
theorem k2WeightLit_def (k : ℕ) : k2WeightLit k = if k ≠ 0 ∧ (k % 76 = 18 ∨ k % 76 = 58 ∨
    k % 76 = 20 ∨ k % 76 = 56 ∨ k % 76 = 37 ∨ k % 76 = 39 ∨ k % 76 = 38) then
    if k % 76 = 33 ∨ k % 76 = 43 ∨ k % 76 = 38 then 2 else 1 else 0 := by rfl

/-- Definitional unfolding of `k3WeightLit`. -/
theorem k3WeightLit_def (k : ℕ) : k3WeightLit k = if k ≠ 0 ∧ (k % 76 = 1 ∨ k % 76 = 75 ∨
    k % 76 = 17 ∨ k % 76 = 59 ∨ k % 76 = 37 ∨ k % 76 = 39) then 2 else 0 := by rfl

/-- Literal printed count `K_1^lit(n)`. -/
noncomputable def k1CountLit (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount k1WeightLit n
/-- Literal printed count `K_2^lit(n)`. -/
noncomputable def k2CountLit (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount k2WeightLit n
/-- Literal printed count `K_3^lit(n)`. -/
noncomputable def k3CountLit (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount k3WeightLit n

/-- Definitional unfolding of `k1CountLit`. -/
theorem k1CountLit_def (n : ℕ) :
    k1CountLit n = Combinatorics.weightedPartitionCount k1WeightLit n := by rfl
/-- Definitional unfolding of `k2CountLit`. -/
theorem k2CountLit_def (n : ℕ) :
    k2CountLit n = Combinatorics.weightedPartitionCount k2WeightLit n := by rfl
/-- Definitional unfolding of `k3CountLit`. -/
theorem k3CountLit_def (n : ℕ) :
    k3CountLit n = Combinatorics.weightedPartitionCount k3WeightLit n := by rfl

/-- Sharp repaired weight `K_1` matching `order76Y9_sub_prod`: `{1, 75}` have `2` colors, `{38}` has
`4` colors (since $38 \equiv -38 \pmod{76}$), and `{18, 58, 20, 56}` have `1` color. -/
def k1Weight (k : ℕ) : ℕ :=
  wtPair76 18 k + wtPair76 20 k + 2 * wtPair76 1 k + 2 * wtPair76 38 k

/-- Sharp repaired weight `K_2` matching `order76Y9_sub_prod`: `{37, 39}` have `2` colors, `{38}`
has `4` colors, and `{18, 58, 20, 56}` have `1` color. -/
def k2Weight (k : ℕ) : ℕ :=
  wtPair76 18 k + wtPair76 20 k + 2 * wtPair76 37 k + 2 * wtPair76 38 k

/-- Sharp repaired weight `K_3` matching `order76Y9_sub_prod`: `{1, 75, 19, 57, 37, 39}` have `2`
colors (`±19` replacing misprinted `±17`). -/
def k3Weight (k : ℕ) : ℕ :=
  2 * wtPair76 1 k + 2 * wtPair76 19 k + 2 * wtPair76 37 k

/-- Definitional unfolding of `k1Weight`. -/
theorem k1Weight_def (k : ℕ) :
    k1Weight k = wtPair76 18 k + wtPair76 20 k + 2 * wtPair76 1 k + 2 * wtPair76 38 k := by rfl
/-- Definitional unfolding of `k2Weight`. -/
theorem k2Weight_def (k : ℕ) :
    k2Weight k = wtPair76 18 k + wtPair76 20 k + 2 * wtPair76 37 k + 2 * wtPair76 38 k := by rfl
/-- Definitional unfolding of `k3Weight`. -/
theorem k3Weight_def (k : ℕ) :
    k3Weight k = 2 * wtPair76 1 k + 2 * wtPair76 19 k + 2 * wtPair76 37 k := by rfl

/-- Explicit residue-class evaluation for repaired `k1Weight`. -/
theorem k1Weight_apply (k : ℕ) :
    k1Weight k =
      if k = 0 then 0
      else if k % 76 = 1 ∨ k % 76 = 75 then 2
      else if k % 76 = 38 then 4
      else if k % 76 = 18 ∨ k % 76 = 58 ∨ k % 76 = 20 ∨ k % 76 = 56 then 1
      else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [k1Weight_def, wtPair76_def, wtAtom76_def]
  · simp only [hk, ↓reduceIte, k1Weight_def]
    rw [wtPair76_eq_ite hk (r := 18) (by decide), wtPair76_eq_ite hk (r := 20) (by decide),
      wtPair76_eq_ite hk (r := 1) (by decide), wtPair76_thirtyEight hk]
    simp only [Nat.reduceSub]; generalize k % 76 = r
    by_cases hr : r = 1 ∨ r = 75 ∨ r = 38 ∨ r = 18 ∨ r = 58 ∨ r = 20 ∨ r = 56
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [not_or] at hr; simp [hr]

/-- Explicit residue-class evaluation for repaired `k2Weight`. -/
theorem k2Weight_apply (k : ℕ) :
    k2Weight k =
      if k = 0 then 0
      else if k % 76 = 37 ∨ k % 76 = 39 then 2
      else if k % 76 = 38 then 4
      else if k % 76 = 18 ∨ k % 76 = 58 ∨ k % 76 = 20 ∨ k % 76 = 56 then 1
      else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [k2Weight_def, wtPair76_def, wtAtom76_def]
  · simp only [hk, ↓reduceIte, k2Weight_def]
    rw [wtPair76_eq_ite hk (r := 18) (by decide), wtPair76_eq_ite hk (r := 20) (by decide),
      wtPair76_eq_ite hk (r := 37) (by decide), wtPair76_thirtyEight hk]
    simp only [Nat.reduceSub]; generalize k % 76 = r
    by_cases hr : r = 37 ∨ r = 39 ∨ r = 38 ∨ r = 18 ∨ r = 58 ∨ r = 20 ∨ r = 56
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [not_or] at hr; simp [hr]

/-- Explicit residue-class evaluation for repaired `k3Weight`. -/
theorem k3Weight_apply (k : ℕ) :
    k3Weight k =
      if k = 0 then 0
      else if k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 19 ∨ k % 76 = 57 ∨
          k % 76 = 37 ∨ k % 76 = 39 then 2
      else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [k3Weight_def, wtPair76_def, wtAtom76_def]
  · simp only [hk, ↓reduceIte, k3Weight_def]
    rw [wtPair76_eq_ite hk (r := 1) (by decide), wtPair76_eq_ite hk (r := 19) (by decide),
      wtPair76_eq_ite hk (r := 37) (by decide)]
    simp only [Nat.reduceSub]; generalize k % 76 = r
    by_cases hr : r = 1 ∨ r = 75 ∨ r = 19 ∨ r = 57 ∨ r = 37 ∨ r = 39
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [not_or] at hr; simp [hr]

/-- Repaired colored partition count $K_1(n)$. -/
noncomputable def k1Count (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount k1Weight n
/-- Repaired colored partition count $K_2(n)$. -/
noncomputable def k2Count (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount k2Weight n
/-- Repaired colored partition count $K_3(n)$. -/
noncomputable def k3Count (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount k3Weight n

/-- Definitional unfolding of `k1Count`. -/
theorem k1Count_def (n : ℕ) : k1Count n = Combinatorics.weightedPartitionCount k1Weight n := by rfl
/-- Definitional unfolding of `k2Count`. -/
theorem k2Count_def (n : ℕ) : k2Count n = Combinatorics.weightedPartitionCount k2Weight n := by rfl
/-- Definitional unfolding of `k3Count`. -/
theorem k3Count_def (n : ℕ) : k3Count n = Combinatorics.weightedPartitionCount k3Weight n := by rfl

private lemma hasPolyWeightGrowth_k1 : Combinatorics.HasPolyWeightGrowth k1Weight := by
  rw [funext k1Weight_def]; exact hasPolyWeightGrowth_wtQuad 18 20 1 38

private lemma hasPolyWeightGrowth_k2 : Combinatorics.HasPolyWeightGrowth k2Weight := by
  rw [funext k2Weight_def]; exact hasPolyWeightGrowth_wtQuad 18 20 37 38

private lemma hasPolyWeightGrowth_k3 : Combinatorics.HasPolyWeightGrowth k3Weight :=
  Combinatorics.hasPolyWeightGrowth_add
    (Combinatorics.hasPolyWeightGrowth_add
      (Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 1))
      (Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 19)))
    (Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 37))

private lemma k1Count_tsum_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (k1Count n : ℂ) * q ^ n) =
      (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
        qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 38 76 q ^ 2)⁻¹ := by
  simpa only [k1Count_def, funext k1Weight_def] using tsum_wtQuad (by decide) hq

private lemma k2Count_tsum_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (k2Count n : ℂ) * q ^ n) =
      (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
        qPochhammerInfPM 37 76 q ^ 2 * qPochhammerInfPM 38 76 q ^ 2)⁻¹ := by
  simpa only [k2Count_def, funext k2Weight_def] using tsum_wtQuad (by decide) hq

private lemma k3Count_tsum_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (k3Count n : ℂ) * q ^ n) =
      (qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 19 76 q ^ 2 *
        qPochhammerInfPM 37 76 q ^ 2)⁻¹ := by
  simp_rw [k3Count_def]
  rw [Combinatorics.tsum_complex_weightedPartitionCount_eq_tprod hasPolyWeightGrowth_k3 hq]
  have h1 := Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 1)
  have h19 := Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 19)
  have h37 := Combinatorics.hasPolyWeightGrowth_const_mul 2 (hasPolyWeightGrowth_wtPair76 37)
  simp only [k3Weight_def]
  rw [tprod_add_weights (Combinatorics.hasPolyWeightGrowth_add h1 h19) h37 hq,
    tprod_add_weights h1 h19 hq,
    tprod_two_mul_weight (hasPolyWeightGrowth_wtPair76 1) hq,
    tprod_two_mul_weight (hasPolyWeightGrowth_wtPair76 19) hq,
    tprod_two_mul_weight (hasPolyWeightGrowth_wtPair76 37) hq,
    tprod_wtPair76 (by norm_num) (by norm_num) hq, tprod_wtPair76 (by norm_num) (by norm_num) hq,
    tprod_wtPair76 (by norm_num) (by norm_num) hq]
  simp only [inv_pow, ← mul_inv]

/-- Sharp repaired partition identity: for all `n ≥ 18`,
`k1Count n - k2Count (n - 18) - k3Count n = 0` in `ℤ`. -/
theorem theorem_5_1_repaired (n : ℕ) (hn : 18 ≤ n) :
    (k1Count n : ℤ) - (k2Count (n - 18) : ℤ) - (k3Count n : ℤ) = 0 := by
  let a : ℕ → ℤ := fun m ↦ (k1Count m : ℤ)
  let b : ℕ → ℤ := fun m ↦ (if 18 ≤ m then (k2Count (m - 18) : ℤ) else 0) + (k3Count m : ℤ)
  have heq := tsum_nat_cast_eq_zero_of_eq (a := a) (b := b)
    (fun {q} hq ↦ by simpa [a, k1Count_def] using
      Combinatorics.summable_complex_weightedPartitionCount_mul_pow hasPolyWeightGrowth_k1 hq)
    (fun {q} hq ↦ by
      have hs2 := (tsum_shifted_nat_cast hasPolyWeightGrowth_k2 hq).1
      have hs3 := Combinatorics.summable_complex_weightedPartitionCount_mul_pow
        hasPolyWeightGrowth_k3 hq
      simpa [b, k2Count_def, k3Count_def, Int.cast_add, add_mul] using hs2.add hs3)
    (fun {q} hq ↦ by
      have hsub := order76Y9_sub_prod hq
      rw [← k1Count_tsum_eq hq, ← k2Count_tsum_eq hq, ← k3Count_tsum_eq hq] at hsub
      have hsh := (tsum_shifted_nat_cast hasPolyWeightGrowth_k2 hq).2
      simp_rw [← k2Count_def] at hsh; rw [hsh] at hsub
      have hsum := (tsum_shifted_nat_cast hasPolyWeightGrowth_k2 hq).1.tsum_add
        (Combinatorics.summable_complex_weightedPartitionCount_mul_pow hasPolyWeightGrowth_k3 hq)
      simp only [← k2Count_def, ← k3Count_def] at hsum
      dsimp only [a, b]; simp only [Int.cast_add, Int.cast_natCast]
      rw [eq_add_of_sub_eq' hsub, ← hsum]
      exact tsum_congr fun m ↦ by push_cast; ring)
    n
  dsimp only [a, b] at heq
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h] at heq; omega

/-- Natural-number form of the repaired identity: for all `n ≥ 18`,
`k1Count n = k2Count (n - 18) + k3Count n`. -/
theorem theorem_5_1_repaired_nat (n : ℕ) (hn : 18 ≤ n) :
    k1Count n = k2Count (n - 18) + k3Count n := by
  have h := theorem_5_1_repaired n hn; omega

/-- Explicit repaired evaluation at `n = 18`: `k1Count 18 = 20`, `k2Count 0 = 1`, and
`k3Count 18 = 19`. -/
theorem remark_5_1_repaired : k1Count 18 = 20 ∧ k2Count 0 = 1 ∧ k3Count 18 = 19 := by
  simp only [k1Count_def, k2Count_def, k3Count_def, ← Combinatorics.weightedPartitionCompute_eq]
  decide +kernel

/-- Disproof of the literal `K_1^lit / K_2^lit / K_3^lit` claim at `n = 18`:
`k1CountLit 18 = 20`, `k2CountLit 0 = 1`, and `k3CountLit 18 = 23 ≠ 19`, so
`(k1CountLit 18 : ℤ) - k2CountLit 0 - k3CountLit 18 ≠ 0`. -/
theorem theorem_5_1_literal_disproof :
    k1CountLit 18 = 20 ∧ k2CountLit 0 = 1 ∧ k3CountLit 18 = 23 ∧
      (k1CountLit 18 : ℤ) - (k2CountLit 0 : ℤ) - (k3CountLit 18 : ℤ) ≠ 0 ∧
      k3CountLit 18 ≠ 19 := by
  have hvals : k1CountLit 18 = 20 ∧ k2CountLit 0 = 1 ∧ k3CountLit 18 = 23 := by
    simp only [k1CountLit_def, k2CountLit_def, k3CountLit_def,
      ← Combinatorics.weightedPartitionCompute_eq]
    decide +kernel
  refine ⟨hvals.1, hvals.2.1, hvals.2.2, ?_, ?_⟩ <;> omega

/-! ### Theorem 5.2 and Remark 5.2: Literal Disproof and Sharp Repair -/

/-- Literal weight `F_1^lit`: allowed parts mod `76` are `±1, ±19, ±36, ±38`, with `±1, ±19`
receiving `2` colors and `±36, 38` receiving `1`. -/
def f1WeightLit (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ (k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 19 ∨ k % 76 = 57 ∨ k % 76 = 36 ∨
      k % 76 = 40 ∨ k % 76 = 38) then
    if k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 19 ∨ k % 76 = 57 then 2 else 1
  else 0

/-- Literal weight `F_2^lit`: allowed parts mod `76` are `±19, ±36, ±37, ±38`, with `±19, ±37`
receiving `2` colors and `±36, 38` receiving `1`. -/
def f2WeightLit (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ (k % 76 = 19 ∨ k % 76 = 57 ∨ k % 76 = 36 ∨ k % 76 = 40 ∨ k % 76 = 37 ∨
      k % 76 = 39 ∨ k % 76 = 38) then
    if k % 76 = 19 ∨ k % 76 = 57 ∨ k % 76 = 37 ∨ k % 76 = 39 then 2 else 1
  else 0

/-- Literal weight `F_3^lit`: allowed parts mod `76` are `±1, ±18, ±20, ±37`, with parts
`≡ ±1, ±33 (mod 68)` receiving `2` colors and the rest receiving `1`. -/
def f3WeightLit (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ (k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 18 ∨ k % 76 = 58 ∨ k % 76 = 20 ∨
      k % 76 = 56 ∨ k % 76 = 37 ∨ k % 76 = 39) then
    if k % 68 = 1 ∨ k % 68 = 67 ∨ k % 68 = 33 ∨ k % 68 = 35 then 2 else 1
  else 0

/-- Definitional unfolding of `f1WeightLit`. -/
theorem f1WeightLit_def (k : ℕ) : f1WeightLit k = if k ≠ 0 ∧ (k % 76 = 1 ∨ k % 76 = 75 ∨
    k % 76 = 19 ∨ k % 76 = 57 ∨ k % 76 = 36 ∨ k % 76 = 40 ∨ k % 76 = 38) then
    if k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 19 ∨ k % 76 = 57 then 2 else 1 else 0 := by rfl

/-- Definitional unfolding of `f2WeightLit`. -/
theorem f2WeightLit_def (k : ℕ) : f2WeightLit k = if k ≠ 0 ∧ (k % 76 = 19 ∨ k % 76 = 57 ∨
    k % 76 = 36 ∨ k % 76 = 40 ∨ k % 76 = 37 ∨ k % 76 = 39 ∨ k % 76 = 38) then
    if k % 76 = 19 ∨ k % 76 = 57 ∨ k % 76 = 37 ∨ k % 76 = 39 then 2 else 1 else 0 := by rfl

/-- Definitional unfolding of `f3WeightLit`. -/
theorem f3WeightLit_def (k : ℕ) : f3WeightLit k = if k ≠ 0 ∧ (k % 76 = 1 ∨ k % 76 = 75 ∨
    k % 76 = 18 ∨ k % 76 = 58 ∨ k % 76 = 20 ∨ k % 76 = 56 ∨ k % 76 = 37 ∨ k % 76 = 39) then
    if k % 68 = 1 ∨ k % 68 = 67 ∨ k % 68 = 33 ∨ k % 68 = 35 then 2 else 1 else 0 := by rfl

/-- Literal printed count `F_1^lit(n)`. -/
noncomputable def f1CountLit (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount f1WeightLit n
/-- Literal printed count `F_2^lit(n)`. -/
noncomputable def f2CountLit (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount f2WeightLit n
/-- Literal printed count `F_3^lit(n)`. -/
noncomputable def f3CountLit (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount f3WeightLit n

/-- Definitional unfolding of `f1CountLit`. -/
theorem f1CountLit_def (n : ℕ) :
    f1CountLit n = Combinatorics.weightedPartitionCount f1WeightLit n := by rfl
/-- Definitional unfolding of `f2CountLit`. -/
theorem f2CountLit_def (n : ℕ) :
    f2CountLit n = Combinatorics.weightedPartitionCount f2WeightLit n := by rfl
/-- Definitional unfolding of `f3CountLit`. -/
theorem f3CountLit_def (n : ℕ) :
    f3CountLit n = Combinatorics.weightedPartitionCount f3WeightLit n := by rfl

/-- Sharp repaired weight `F_1` matching `order76Y9_add_prod`: `{1, 75, 19, 57, 38}` have `2`
colors (since $38 \equiv -38 \pmod{76}$) and `{36, 40}` have `1` color. -/
def f1Weight (k : ℕ) : ℕ :=
  wtPair76 36 k + wtPair76 38 k + 2 * wtPair76 1 k + 2 * wtPair76 19 k

/-- Sharp repaired weight `F_2` matching `order76Y9_add_prod`: `{19, 57, 37, 39, 38}` have `2`
colors and `{36, 40}` have `1` color. -/
def f2Weight (k : ℕ) : ℕ :=
  wtPair76 36 k + wtPair76 38 k + 2 * wtPair76 19 k + 2 * wtPair76 37 k

/-- Sharp repaired weight `F_3` matching `order76Y9_add_prod`: `{1, 75, 37, 39}` have `2` colors
and `{18, 58, 20, 56}` have `1` color. -/
def f3Weight (k : ℕ) : ℕ :=
  wtPair76 18 k + wtPair76 20 k + 2 * wtPair76 1 k + 2 * wtPair76 37 k

/-- Definitional unfolding of `f1Weight`. -/
theorem f1Weight_def (k : ℕ) :
    f1Weight k = wtPair76 36 k + wtPair76 38 k + 2 * wtPair76 1 k + 2 * wtPair76 19 k := by rfl
/-- Definitional unfolding of `f2Weight`. -/
theorem f2Weight_def (k : ℕ) :
    f2Weight k = wtPair76 36 k + wtPair76 38 k + 2 * wtPair76 19 k + 2 * wtPair76 37 k := by rfl
/-- Definitional unfolding of `f3Weight`. -/
theorem f3Weight_def (k : ℕ) :
    f3Weight k = wtPair76 18 k + wtPair76 20 k + 2 * wtPair76 1 k + 2 * wtPair76 37 k := by rfl

/-- Explicit residue-class evaluation for repaired `f1Weight`. -/
theorem f1Weight_apply (k : ℕ) :
    f1Weight k =
      if k = 0 then 0
      else if k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 19 ∨ k % 76 = 57 ∨ k % 76 = 38 then 2
      else if k % 76 = 36 ∨ k % 76 = 40 then 1
      else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [f1Weight_def, wtPair76_def, wtAtom76_def]
  · simp only [hk, ↓reduceIte, f1Weight_def]
    rw [wtPair76_eq_ite hk (r := 36) (by decide), wtPair76_thirtyEight hk,
      wtPair76_eq_ite hk (r := 1) (by decide), wtPair76_eq_ite hk (r := 19) (by decide)]
    simp only [Nat.reduceSub]; generalize k % 76 = r
    by_cases hr : r = 1 ∨ r = 75 ∨ r = 19 ∨ r = 57 ∨ r = 38 ∨ r = 36 ∨ r = 40
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [not_or] at hr; simp [hr]

/-- Explicit residue-class evaluation for repaired `f2Weight`. -/
theorem f2Weight_apply (k : ℕ) :
    f2Weight k =
      if k = 0 then 0
      else if k % 76 = 19 ∨ k % 76 = 57 ∨ k % 76 = 37 ∨ k % 76 = 39 ∨ k % 76 = 38 then 2
      else if k % 76 = 36 ∨ k % 76 = 40 then 1
      else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [f2Weight_def, wtPair76_def, wtAtom76_def]
  · simp only [hk, ↓reduceIte, f2Weight_def]
    rw [wtPair76_eq_ite hk (r := 36) (by decide), wtPair76_thirtyEight hk,
      wtPair76_eq_ite hk (r := 19) (by decide), wtPair76_eq_ite hk (r := 37) (by decide)]
    simp only [Nat.reduceSub]; generalize k % 76 = r
    by_cases hr : r = 19 ∨ r = 57 ∨ r = 37 ∨ r = 39 ∨ r = 38 ∨ r = 36 ∨ r = 40
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [not_or] at hr; simp [hr]

/-- Explicit residue-class evaluation for repaired `f3Weight`. -/
theorem f3Weight_apply (k : ℕ) :
    f3Weight k =
      if k = 0 then 0
      else if k % 76 = 1 ∨ k % 76 = 75 ∨ k % 76 = 37 ∨ k % 76 = 39 then 2
      else if k % 76 = 18 ∨ k % 76 = 58 ∨ k % 76 = 20 ∨ k % 76 = 56 then 1
      else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [f3Weight_def, wtPair76_def, wtAtom76_def]
  · simp only [hk, ↓reduceIte, f3Weight_def]
    rw [wtPair76_eq_ite hk (r := 18) (by decide), wtPair76_eq_ite hk (r := 20) (by decide),
      wtPair76_eq_ite hk (r := 1) (by decide), wtPair76_eq_ite hk (r := 37) (by decide)]
    simp only [Nat.reduceSub]; generalize k % 76 = r
    by_cases hr : r = 1 ∨ r = 75 ∨ r = 37 ∨ r = 39 ∨ r = 18 ∨ r = 58 ∨ r = 20 ∨ r = 56
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [not_or] at hr; simp [hr]

/-- Repaired colored partition count $F_1(n)$. -/
noncomputable def f1Count (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount f1Weight n
/-- Repaired colored partition count $F_2(n)$. -/
noncomputable def f2Count (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount f2Weight n
/-- Repaired colored partition count $F_3(n)$. -/
noncomputable def f3Count (n : ℕ) : ℕ := Combinatorics.weightedPartitionCount f3Weight n

/-- Definitional unfolding of `f1Count`. -/
theorem f1Count_def (n : ℕ) : f1Count n = Combinatorics.weightedPartitionCount f1Weight n := by rfl
/-- Definitional unfolding of `f2Count`. -/
theorem f2Count_def (n : ℕ) : f2Count n = Combinatorics.weightedPartitionCount f2Weight n := by rfl
/-- Definitional unfolding of `f3Count`. -/
theorem f3Count_def (n : ℕ) : f3Count n = Combinatorics.weightedPartitionCount f3Weight n := by rfl

private lemma hasPolyWeightGrowth_f1 : Combinatorics.HasPolyWeightGrowth f1Weight := by
  rw [funext f1Weight_def]; exact hasPolyWeightGrowth_wtQuad 36 38 1 19

private lemma hasPolyWeightGrowth_f2 : Combinatorics.HasPolyWeightGrowth f2Weight := by
  rw [funext f2Weight_def]; exact hasPolyWeightGrowth_wtQuad 36 38 19 37

private lemma hasPolyWeightGrowth_f3 : Combinatorics.HasPolyWeightGrowth f3Weight := by
  rw [funext f3Weight_def]; exact hasPolyWeightGrowth_wtQuad 18 20 1 37

private lemma f1Count_tsum_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (f1Count n : ℂ) * q ^ n) =
      (qPochhammerInfPM 36 76 q * qPochhammerInfPM 38 76 q *
        qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 19 76 q ^ 2)⁻¹ := by
  simpa only [f1Count_def, funext f1Weight_def] using tsum_wtQuad (by decide) hq

private lemma f2Count_tsum_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (f2Count n : ℂ) * q ^ n) =
      (qPochhammerInfPM 36 76 q * qPochhammerInfPM 38 76 q *
        qPochhammerInfPM 19 76 q ^ 2 * qPochhammerInfPM 37 76 q ^ 2)⁻¹ := by
  simpa only [f2Count_def, funext f2Weight_def] using tsum_wtQuad (by decide) hq

private lemma f3Count_tsum_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (f3Count n : ℂ) * q ^ n) =
      (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
        qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 37 76 q ^ 2)⁻¹ := by
  simpa only [f3Count_def, funext f3Weight_def] using tsum_wtQuad (by decide) hq

/-- Sharp repaired partition identity: for all `n ≥ 18`,
`f1Count n + f2Count (n - 18) = f3Count n`. -/
theorem theorem_5_2_repaired (n : ℕ) (hn : 18 ≤ n) :
    f1Count n + f2Count (n - 18) = f3Count n := by
  let a : ℕ → ℤ := fun m ↦ (f1Count m : ℤ) + if 18 ≤ m then (f2Count (m - 18) : ℤ) else 0
  let b : ℕ → ℤ := fun m ↦ (f3Count m : ℤ)
  have heq := tsum_nat_cast_eq_zero_of_eq (a := a) (b := b)
    (fun {q} hq ↦ by
      have hs1 := Combinatorics.summable_complex_weightedPartitionCount_mul_pow
        hasPolyWeightGrowth_f1 hq
      have hs2 := (tsum_shifted_nat_cast hasPolyWeightGrowth_f2 hq).1
      simpa [a, f1Count_def, f2Count_def, Int.cast_add, add_mul] using hs1.add hs2)
    (fun {q} hq ↦ by simpa [b, f3Count_def] using
      Combinatorics.summable_complex_weightedPartitionCount_mul_pow hasPolyWeightGrowth_f3 hq)
    (fun {q} hq ↦ by
      have hadd := order76Y9_add_prod hq
      rw [← f1Count_tsum_eq hq, ← f2Count_tsum_eq hq, ← f3Count_tsum_eq hq] at hadd
      have hsh := (tsum_shifted_nat_cast hasPolyWeightGrowth_f2 hq).2
      simp_rw [← f2Count_def] at hsh; rw [hsh] at hadd
      have hsum := (Combinatorics.summable_complex_weightedPartitionCount_mul_pow
        hasPolyWeightGrowth_f1 hq).tsum_add (tsum_shifted_nat_cast hasPolyWeightGrowth_f2 hq).1
      simp only [← f1Count_def, ← f2Count_def] at hsum
      dsimp only [a, b]; simp only [Int.cast_add, Int.cast_natCast]
      rw [← hadd, ← hsum]
      exact tsum_congr fun m ↦ by push_cast; ring)
    n
  dsimp only [a, b] at heq
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h] at heq; omega

/-- Explicit repaired evaluation at `n = 18`: `f1Count 18 = 19`, `f2Count 0 = 1`, and
`f3Count 18 = 20`. -/
theorem remark_5_2_repaired : f1Count 18 = 19 ∧ f2Count 0 = 1 ∧ f3Count 18 = 20 := by
  simp only [f1Count_def, f2Count_def, f3Count_def, ← Combinatorics.weightedPartitionCompute_eq]
  decide +kernel

/-- Disproof of the literal `F_1^lit / F_2^lit / F_3^lit` claim at `n = 37`:
`f1CountLit 37 = 78`, `f2CountLit 19 = 2`, and `f3CountLit 37 = 79`, so
`f1CountLit 37 + f2CountLit 19 ≠ f3CountLit 37`. -/
theorem theorem_5_2_literal_disproof :
    f1CountLit 37 = 78 ∧ f2CountLit 19 = 2 ∧ f3CountLit 37 = 79 ∧
      f1CountLit 37 + f2CountLit 19 ≠ f3CountLit 37 := by
  have hvals : f1CountLit 37 = 78 ∧ f2CountLit 19 = 2 ∧ f3CountLit 37 = 79 := by
    simp only [f1CountLit_def, f2CountLit_def, f3CountLit_def,
      ← Combinatorics.weightedPartitionCompute_eq]
    decide +kernel
  refine ⟨hvals.1, hvals.2.1, hvals.2.2, ?_⟩; omega

/-! ### Non-vacuity and separation witness -/

/-- Non-vacuity and separation witness: instantiates the repaired partition identities at
`n = 18` and `n = 37`, records `p(4) = 5` and `C_2(3) = 10`, and separates repaired counts
from literal counts at `n = 18` (`19 ≠ 23`) and `n = 37` (`80 ≠ 79`). -/
theorem coloredPartitions_nonvacuous_witness :
    partCount 4 = 5 ∧
      coloredPartCount 2 3 = 10 ∧
      (k1Count 18 : ℤ) - (k2Count 0 : ℤ) - (k3Count 18 : ℤ) = 0 ∧
      f1Count 18 + f2Count 0 = f3Count 18 ∧
      f1Count 37 + f2Count 19 = f3Count 37 ∧
      k3Count 18 ≠ k3CountLit 18 ∧
      f3Count 37 ≠ f3CountLit 37 := by
  refine ⟨partCount_four, coloredPartCount_two_three, theorem_5_1_repaired 18 (by decide),
    theorem_5_2_repaired 18 (by decide), theorem_5_2_repaired 37 (by decide), ?_, ?_⟩
  · rw [remark_5_1_repaired.2.2, theorem_5_1_literal_disproof.2.2.1]; decide
  · have h37 : f3Count 37 = 80 := by
      rw [← theorem_5_2_repaired 37 (by decide)]
      simp only [f1Count_def, f2Count_def, ← Combinatorics.weightedPartitionCompute_eq]
      decide +kernel
    rw [h37, theorem_5_2_literal_disproof.2.2.1]; decide

end Papers.arxiv_2607_13600
