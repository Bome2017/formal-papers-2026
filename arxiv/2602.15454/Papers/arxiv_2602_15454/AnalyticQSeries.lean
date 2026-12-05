module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Relations
   for partitions with distinct even parts except the largest part which is even",
   arXiv:2602.15454, https://arxiv.org/abs/2602.15454. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import Papers.arxiv_2602_15454.DeGeneratingFunctions

/-!
# Analytic $q$-Series Generating Functions on the Unit Disc (`‖q‖ < 1`)

Analytic evaluations on `{q : ℂ // ‖q‖ < 1}` of the $q$-series preliminaries and generating
functions from Section 1 and Section 2 (`\eqref{ie1}`--`\eqref{ie3}`, `\eqref{regg}`,
`\eqref{pedg}`, `\eqref{ie5}`, `\eqref{ce1}`, `\eqref{s2e1}`, `\eqref{s2e2}`) of
Bardhan--Saikia (`arXiv:2602.15454`).

## Main declarations

- `qPochhammerInf_eq_mul_even_odd_complex`, `qBinomial_complex`: Section 1 analytic
  $q$-Pochhammer splitting `\eqref{ie2}` and $q$-binomial theorem `\eqref{ie3}`.
- `tsum_regPartitionCount_mul_pow`, `tsum_pedCount_mul_pow`, `tsum_cubicPartitionCount_mul_pow`:
  analytic generating functions `\eqref{regg}`, `\eqref{pedg}`, `\eqref{ie5}`, and `\eqref{ce1}`
  on `‖q‖ < 1`.
- `tsum_deGeCount_mul_pow`, `tsum_deEqCount_mul_pow`: analytic double-series evaluations of
  `\eqref{s2e1}` and `\eqref{s2e2}` on `‖q‖ < 1`.
-/

@[expose] public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2602_15454

/-! ### Section 1 Analytic $q$-Pochhammer Splitting and $q$-Binomial Theorem -/

/-- **Equation `\eqref{ie2}`** (even--odd infinite $q$-Pochhammer splitting): for `‖q‖ < 1` and
`α : ℂ`, `(α; q)_∞ = (α; q^2)_∞ * (α q; q^2)_∞`. -/
theorem qPochhammerInf_eq_mul_even_odd_complex (α : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf α q =
      TauCeti.qPochhammerInf α (q ^ 2) * TauCeti.qPochhammerInf (α * q) (q ^ 2) :=
  QCalculus.qPochhammerInf_eq_mul_even_odd α hq

/-- **Equation `\eqref{ie3}`** ($q$-binomial theorem): for `‖q‖ < 1`, `‖z‖ < 1`, and `α : ℂ`,
`∑_{n ≥ 0} ((α; q)_n / (q; q)_n) z^n = (α z; q)_∞ / (z; q)_∞`. -/
theorem qBinomial_complex (α : ℂ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer α q n / TauCeti.qPochhammer q q n * z ^ n) =
      TauCeti.qPochhammerInf (α * z) q / TauCeti.qPochhammerInf z q :=
  QCalculus.tsum_qBinomial α hq hz

/-! ### $q$-Pochhammer Lower Bounds and Unit-Disc Power Series Convergence -/

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm

private lemma qPochhammerInf_real_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < TauCeti.qPochhammerInf r r := by
  have hne : TauCeti.qPochhammerInf r r ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])
      (by rwa [Real.norm_of_nonneg hr0])
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf r r := by
    refine ge_of_tendsto' (TauCeti.tendsto_qPochhammer (by rwa [Real.norm_of_nonneg hr0]) r) ?_
    intro n
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_nonneg fun k _ ↦ ?_
    have hk : r * r ^ k ≤ 1 := by
      rw [← pow_succ']
      exact pow_le_one₀ hr0 hr1.le
    linarith
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma qPochhammerInf_le_norm_qPochhammer {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammerInf ‖a‖ ‖q‖ ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have hq_norm : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hantitone : Antitone (TauCeti.qPochhammer ‖a‖ ‖q‖) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hnonneg : 0 ≤ TauCeti.qPochhammer ‖a‖ ‖q‖ k := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_nonneg fun j _ ↦ ?_
      have hj : ‖a‖ * ‖q‖ ^ j ≤ 1 :=
        (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans ha.le
      linarith
    have hle1 : 1 - ‖a‖ * ‖q‖ ^ k ≤ 1 := by
      have : 0 ≤ ‖a‖ * ‖q‖ ^ k := by positivity
      linarith
    exact mul_le_of_le_one_right hnonneg hle1
  have h2 : TauCeti.qPochhammer ‖a‖ ‖q‖ n ≤ ‖TauCeti.qPochhammer a q n‖ := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, norm_mul]
      refine mul_le_mul ih ?_ ?_ (norm_nonneg _)
      · simpa only [norm_one, norm_mul, norm_pow] using norm_sub_norm_le (1 : ℂ) (a * q ^ k)
      · have hk : ‖a‖ * ‖q‖ ^ k ≤ 1 :=
          (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans ha.le
        linarith
  have h1 : TauCeti.qPochhammerInf ‖a‖ ‖q‖ ≤ TauCeti.qPochhammer ‖a‖ ‖q‖ n :=
    hantitone.le_of_tendsto (TauCeti.tendsto_qPochhammer hq_norm ‖a‖) n
  exact h1.trans h2

private lemma summable_norm_coeff_mul_pow_of_bound {f : ℂ⟦X⟧} {C : ℝ}
    (hC : ∀ n : ℕ, ‖coeff n f‖ ≤ C) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖coeff n f * q ^ n‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg (coeff 0 f)).trans (hC 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg q) n)

private lemma summable_coeff_mul_pow_of_bound {f : ℂ⟦X⟧} {C : ℝ}
    (hC : ∀ n : ℕ, ‖coeff n f‖ ≤ C) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ coeff n f * q ^ n :=
  (summable_norm_coeff_mul_pow_of_bound hC hq).of_norm

private lemma tsum_coeff_mul_pow_mul_eq {f g : ℂ⟦X⟧} {q : ℂ}
    (hf : Summable fun n : ℕ ↦ ‖coeff n f * q ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖coeff n g * q ^ n‖) :
    (∑' n : ℕ, coeff n f * q ^ n) * (∑' n : ℕ, coeff n g * q ^ n) =
      ∑' n : ℕ, coeff n (f * g) * q ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp, pow_add]
  ring

private lemma coeff_pentagonalSeries_norm_le (n : ℕ) :
    ‖coeff n (pentagonalSeries ℂ)‖ ≤ 1 := by
  by_cases hp : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hp
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩ <;> simp
  · rw [coeff_pentagonalSeries_eq_zero ℂ hp, norm_zero]
    exact zero_le_one

private lemma coeff_expand_pentagonalSeries_norm_le {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    ‖coeff n (expand m hm (pentagonalSeries ℂ))‖ ≤ 1 := by
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_expand_mul]
    exact coeff_pentagonalSeries_norm_le k
  · rw [coeff_expand_of_not_dvd m hm _ hd, norm_zero]
    exact zero_le_one

private lemma tsum_pentagonalSeries_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, coeff n (pentagonalSeries ℂ) * q ^ n) = TauCeti.qPochhammerInf q q := by
  rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]
  have hsum : HasSum ((fun n : ℕ ↦ coeff n (pentagonalSeries ℂ) * q ^ n) ∘ pentagonal)
      (∑' n : ℕ, coeff n (pentagonalSeries ℂ) * q ^ n) :=
    (Function.Injective.hasSum_iff pentagonal_injective fun n hn ↦ by
      rw [coeff_pentagonalSeries_eq_zero ℂ hn, zero_mul]).mpr
      (summable_coeff_mul_pow_of_bound coeff_pentagonalSeries_norm_le hq).hasSum
  have hsum' : HasSum (fun k : ℤ ↦ (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2))
      (∑' n : ℕ, coeff n (pentagonalSeries ℂ) * q ^ n) := by
    refine hsum.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have hnn : 0 ≤ k * (3 * k - 1) / 2 := by
      refine Int.ediv_nonneg ?_ (by decide)
      rcases le_or_gt 0 k with hk | hk
      · rcases eq_or_lt_of_le hk with rfl | hk1 <;> nlinarith
      · nlinarith
    have hsign : (Int.negOnePow k : ℂ) = (-1 : ℂ) ^ k := by
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · simp only [Int.negOnePow_even _ ⟨m, two_mul m⟩]
        rw [show (2 : ℤ) * m = m * 2 by ring, zpow_mul, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      · simp only [Int.negOnePow_odd _ ⟨m, rfl⟩]
        have hsq : ((-1 : ℂ) ^ m) ^ (2 : ℤ) = 1 := by
          rw [← zpow_mul, mul_comm, zpow_mul]; norm_num
        rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
          show (2 : ℤ) * m = m * 2 by ring, zpow_mul, hsq]
        norm_num
    rw [coeff_pentagonalSeries_pentagonal, pentagonal_def, hsign, ← zpow_natCast,
      Int.toNat_of_nonneg hnn]
  exact hsum'.tsum_eq.symm

private lemma tsum_expand_pentagonalSeries_eq_qPochhammerInf {m : ℕ} (hm : m ≠ 0)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, coeff n (expand m hm (pentagonalSeries ℂ)) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ m) (q ^ m) := by
  have hqm : ‖q ^ m‖ < 1 := norm_pow_lt_one hq hm
  rw [← tsum_pentagonalSeries_eq_qPochhammerInf hqm]
  have hmul_inj : Function.Injective (fun k : ℕ ↦ m * k) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h
  have hsum : HasSum ((fun n : ℕ ↦ coeff n (expand m hm (pentagonalSeries ℂ)) * q ^ n) ∘
      fun k : ℕ ↦ m * k)
      (∑' n : ℕ, coeff n (expand m hm (pentagonalSeries ℂ)) * q ^ n) :=
    (Function.Injective.hasSum_iff hmul_inj fun n hn ↦ by
      rw [coeff_expand_of_not_dvd m hm _ fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩, zero_mul]).mpr
      (summable_coeff_mul_pow_of_bound (coeff_expand_pentagonalSeries_norm_le hm) hq).hasSum
  have hsum' : HasSum (fun k : ℕ ↦ coeff k (pentagonalSeries ℂ) * (q ^ m) ^ k)
      (∑' n : ℕ, coeff n (expand m hm (pentagonalSeries ℂ)) * q ^ n) := by
    refine hsum.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [coeff_expand_mul, ← pow_mul]
  exact hsum'.tsum_eq.symm

private lemma coeff_inv_oneSubXPow_eq (a : ℕ) (ha : a ≠ 0) (d : ℕ) :
    coeff d (((oneSubXPowUnit ℝ a ha)⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) = if a ∣ d then 1 else 0 := by
  have hmul : (1 - (X : ℝ⟦X⟧) ^ a) *
      (((oneSubXPowUnit ℝ a ha)⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) = 1 := by
    have hv : ((oneSubXPowUnit ℝ a ha : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) = 1 - (X : ℝ⟦X⟧) ^ a := rfl
    rw [← hv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  induction d using Nat.strong_induction_on with
  | ind d ihd =>
    have hc := congrArg (coeff d) hmul
    rw [sub_mul, one_mul, map_sub, mul_comm ((X : ℝ⟦X⟧) ^ a), coeff_mul_X_pow', coeff_one] at hc
    by_cases hle : a ≤ d
    · rw [ite_eq_left hle, ihd (d - a) (by omega)] at hc
      have hd0 : d ≠ 0 := by omega
      rw [ite_eq_right hd0] at hc
      by_cases hdvd : a ∣ d
      · have hdvd' : a ∣ d - a := Nat.dvd_sub hdvd (dvd_refl a)
        rw [ite_eq_left hdvd'] at hc
        rw [ite_eq_left hdvd]
        linarith
      · have hdvd' : ¬ a ∣ d - a := fun h ↦ hdvd (by
          obtain ⟨c, hc'⟩ := h
          have hd_eq : d = a + a * c := by omega
          exact ⟨c + 1, by linarith⟩)
        rw [ite_eq_right hdvd'] at hc
        rw [ite_eq_right hdvd]
        linarith
    · rw [ite_eq_right hle, sub_zero] at hc
      rcases d with _ | d
      · simp at hc ⊢
      · have hndvd : ¬ a ∣ d + 1 := fun h ↦ hle (Nat.le_of_dvd (Nat.succ_pos d) h)
        rw [ite_eq_right (Nat.succ_ne_zero d)] at hc
        rw [ite_eq_right hndvd]
        exact hc

private lemma summable_card_partition_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ) * r ^ n := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hpos := qPochhammerInf_real_pos hr0 hr1
  refine summable_of_sum_range_le (c := 1 / TauCeti.qPochhammerInf r r)
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) fun N ↦ ?_
  have hcoeff_eq : ∀ n < N, (Fintype.card (Nat.Partition n) : ℝ) =
      coeff n (∏ k ∈ Finset.range N,
        (((oneSubXPowUnit ℝ (k + 1) (Nat.succ_ne_zero k))⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)) := by
    intro n hn
    have hext : ∀ m, n ≤ m →
        coeff n (∏ k ∈ Finset.range n,
          (((oneSubXPowUnit ℝ (k + 1) (Nat.succ_ne_zero k))⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)) =
        coeff n (∏ k ∈ Finset.range m,
          (((oneSubXPowUnit ℝ (k + 1) (Nat.succ_ne_zero k))⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [ih, Finset.prod_range_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ coeff a _ * coeff b _), Finset.sum_eq_single n]
        · rw [Nat.sub_self, coeff_inv_oneSubXPow_eq (k + 1) (Nat.succ_ne_zero k) 0,
            ite_eq_left (dvd_zero _), mul_one]
        · intro a ha hne
          rw [Finset.mem_range] at ha
          rw [coeff_inv_oneSubXPow_eq (k + 1) (Nat.succ_ne_zero k) (n - a),
            ite_eq_right (fun hdvd ↦ by
              have hle := Nat.le_of_dvd (by omega) hdvd
              omega), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
    let _ : TopologicalSpace ℝ := ⊥
    have _ : DiscreteTopology ℝ := ⟨rfl⟩
    have hprod := PowerSeries.hasProd_weightedPartitionSeries (R := ℝ) (fun _ ↦ 1)
    rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto, nhds_discrete] at hprod
    have hprodn := hprod n
    rw [Filter.tendsto_pure] at hprodn
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hprodn
    set M := max N (s₀.sup id + 1)
    have hsub : s₀ ⊆ Finset.range M := fun x hx ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx)
        (lt_of_lt_of_le (Nat.lt_succ_self (s₀.sup id)) (le_max_right N (s₀.sup id + 1))))
    have hval := hs₀ (Finset.range M) hsub
    simp only [pow_one, coeff_weightedPartitionSeries,
      Combinatorics.weightedPartitionCount_const_one] at hval
    rw [← hval, ← hext M (hn.le.trans (le_max_left N _)), hext N hn.le]
  have hnonneg_coeff : ∀ (S : Finset ℕ) (m : ℕ),
      0 ≤ coeff m (∏ k ∈ S,
        (((oneSubXPowUnit ℝ (k + 1) (Nat.succ_ne_zero k))⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)) := by
    intro S
    induction S using Finset.induction with
    | empty => intro m; rw [Finset.prod_empty, coeff_one]; split_ifs <;> norm_num
    | insert a s ha ih =>
      intro m
      rw [Finset.prod_insert ha, coeff_mul]
      refine Finset.sum_nonneg fun p _ ↦ mul_nonneg ?_ (ih p.2)
      rw [coeff_inv_oneSubXPow_eq (a + 1) (Nat.succ_ne_zero a) p.1]
      split_ifs <;> norm_num
  have hpoly_nonneg : ∀ (S : Finset ℕ) (m : ℕ),
      0 ≤ coeff m (∏ k ∈ S, ∑ j ∈ Finset.range N, (X : ℝ⟦X⟧) ^ ((k + 1) * j)) := by
    intro S
    induction S using Finset.induction with
    | empty => intro m; rw [Finset.prod_empty, coeff_one]; split_ifs <;> norm_num
    | insert a s ha ih =>
      intro m
      rw [Finset.prod_insert ha, coeff_mul]
      refine Finset.sum_nonneg fun p _ ↦ mul_nonneg ?_ (ih p.2)
      rw [map_sum]
      refine Finset.sum_nonneg fun b _ ↦ ?_
      rw [coeff_X_pow]
      split_ifs <;> norm_num
  have htrunc : ∀ (S : Finset ℕ) (m : ℕ), m < N →
      coeff m (∏ k ∈ S,
        (((oneSubXPowUnit ℝ (k + 1) (Nat.succ_ne_zero k))⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)) ≤
      coeff m (∏ k ∈ S, ∑ j ∈ Finset.range N, (X : ℝ⟦X⟧) ^ ((k + 1) * j)) := by
    intro S
    induction S using Finset.induction with
    | empty => intro m _; rw [Finset.prod_empty, Finset.prod_empty]
    | insert a s ha ih =>
      intro m hmN
      rw [Finset.prod_insert ha, Finset.prod_insert ha, coeff_mul, coeff_mul]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      refine mul_le_mul ?_ (ih p.2 (by omega)) (hnonneg_coeff s p.2) ?_
      · rw [coeff_inv_oneSubXPow_eq (a + 1) (Nat.succ_ne_zero a) p.1, map_sum]
        split_ifs with hdvd
        · obtain ⟨j, hj⟩ := hdvd
          have hjN : j < N := by nlinarith
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro b _ hb
            rw [coeff_X_pow,
              ite_eq_right (fun h ↦ hb (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
                (h.symm.trans hj)))]
          · intro hnot; exact absurd (Finset.mem_range.mpr hjN) hnot
        · refine Finset.sum_nonneg fun b _ ↦ ?_
          rw [coeff_X_pow]; split_ifs <;> norm_num
      · rw [map_sum]
        refine Finset.sum_nonneg fun b _ ↦ ?_
        rw [coeff_X_pow]; split_ifs <;> norm_num
  set Ppoly : ℝ⟦X⟧ := ∏ k ∈ Finset.range N, ∑ j ∈ Finset.range N, (X : ℝ⟦X⟧) ^ ((k + 1) * j)
  have hdeg_le : ∀ (S : Finset ℕ) (m : ℕ), (∑ k ∈ S, (k + 1) * N) < m →
      coeff m (∏ k ∈ S, ∑ j ∈ Finset.range N, (X : ℝ⟦X⟧) ^ ((k + 1) * j)) = 0 := by
    intro S
    induction S using Finset.induction with
    | empty => intro m hm; rw [Finset.prod_empty, coeff_one, ite_eq_right (by omega)]
    | insert a s ha ih =>
      intro m hm
      rw [Finset.sum_insert ha] at hm
      rw [Finset.prod_insert ha, coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : (a + 1) * N < p.1
      · have hzero : coeff p.1 (∑ j ∈ Finset.range N, (X : ℝ⟦X⟧) ^ ((a + 1) * j)) = 0 := by
          rw [map_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [coeff_X_pow, ite_eq_right (by nlinarith)]
        rw [hzero, zero_mul]
      · rw [ih p.2 (by omega), mul_zero]
  have heval_poly : ∀ (S : Finset ℕ) (B : ℕ), (∑ k ∈ S, (k + 1) * N) ≤ B →
      (∑ n ∈ Finset.range (B + 1),
        coeff n (∏ k ∈ S, ∑ j ∈ Finset.range N, (X : ℝ⟦X⟧) ^ ((k + 1) * j)) * r ^ n) =
        ∏ k ∈ S, ∑ j ∈ Finset.range N, r ^ ((k + 1) * j) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro B _
      rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_eq_single 0]
      · simp
      · intro n _ hn; rw [coeff_one, ite_eq_right hn, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos B)) hnot
    | insert a s ha ih =>
      intro B hB
      rw [Finset.sum_insert ha] at hB
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      set Ba := (a + 1) * N
      set Bs := ∑ k ∈ s, (k + 1) * N
      set fa : ℝ⟦X⟧ := ∑ j ∈ Finset.range N, (X : ℝ⟦X⟧) ^ ((a + 1) * j)
      set fs : ℝ⟦X⟧ := ∏ k ∈ s, ∑ j ∈ Finset.range N, (X : ℝ⟦X⟧) ^ ((k + 1) * j)
      have hfa0 : ∀ i, Ba < i → coeff i fa = 0 := by
        intro i hi
        dsimp only [Ba] at hi
        rw [map_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [coeff_X_pow, ite_eq_right (by nlinarith)]
      have hfs0 : ∀ m, Bs < m → coeff m fs = 0 := hdeg_le s
      have hconv : (∑ n ∈ Finset.range (B + 1), coeff n (fa * fs) * r ^ n) =
          (∑ i ∈ Finset.range (Ba + 1), coeff i fa * r ^ i) *
            (∑ m ∈ Finset.range (Bs + 1), coeff m fs * r ^ m) := by
        rw [Finset.sum_mul_sum]
        have hbij : (∑ n ∈ Finset.range (B + 1), coeff n (fa * fs) * r ^ n) =
            ∑ p ∈ (Finset.range (B + 1)).sigma Finset.antidiagonal,
              (coeff p.2.1 fa * r ^ p.2.1) * (coeff p.2.2 fs * r ^ p.2.2) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [coeff_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_antidiagonal] at hp
          rw [← hp, pow_add]; ring
        rw [hbij]
        set emb : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ := fun q ↦ ⟨q.1 + q.2, q⟩
        have hemb_inj : Set.InjOn emb ↑(Finset.range (Ba + 1) ×ˢ Finset.range (Bs + 1)) :=
          fun _ _ _ _ h ↦ congrArg Sigma.snd h
        have hsub : (Finset.range (Ba + 1) ×ˢ Finset.range (Bs + 1)).image emb ⊆
            (Finset.range (B + 1)).sigma Finset.antidiagonal := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
          refine ⟨?_, rfl⟩
          dsimp only [emb]
          omega
        rw [← Finset.sum_subset hsub, Finset.sum_image hemb_inj, Finset.sum_product]
        intro p hp _
        have hnot_prod : ¬ (p.2.1 ≤ Ba ∧ p.2.2 ≤ Bs) := by
          rintro ⟨h1, h2⟩
          refine ‹p ∉ (Finset.range (Ba + 1) ×ˢ Finset.range (Bs + 1)).image emb›
            (Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩)
          · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            exact ⟨by omega, by omega⟩
          · rcases p with ⟨n, ⟨i, j⟩⟩
            rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
            dsimp only [emb] at *
            rcases hp with ⟨_, rfl⟩
            rfl
        by_cases h1 : Ba < p.2.1
        · rw [hfa0 p.2.1 h1, zero_mul, zero_mul]
        · have h2 : Bs < p.2.2 := by omega
          rw [hfs0 p.2.2 h2, zero_mul, mul_zero]
      have hfa_eval : (∑ i ∈ Finset.range (Ba + 1), coeff i fa * r ^ i) =
          ∑ j ∈ Finset.range N, r ^ ((a + 1) * j) := by
        have hfa_sum : (∑ i ∈ Finset.range (Ba + 1), coeff i fa * r ^ i) =
            ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range (Ba + 1),
              coeff i ((X : ℝ⟦X⟧) ^ ((a + 1) * j)) * r ^ i := by
          simp_rw [fa, map_sum, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hfa_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [Finset.sum_eq_single ((a + 1) * j)]
        · simp
        · intro i _ hi; rw [coeff_X_pow, ite_eq_right hi, zero_mul]
        · intro hnot
          have hle : (a + 1) * j ≤ (a + 1) * N := Nat.mul_le_mul_left (a + 1) hj.le
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
      rw [hconv, hfa_eval, ih Bs (le_refl Bs)]
  set M := N * (N * N)
  have hM : (∑ k ∈ Finset.range N, (k + 1) * N) ≤ M := by
    calc ∑ k ∈ Finset.range N, (k + 1) * N
        ≤ ∑ _k ∈ Finset.range N, N * N := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_range] at hk; nlinarith
      _ = M := by simp [M]
  have hsum_le_poly :
      (∑ n ∈ Finset.range N, (Fintype.card (Nat.Partition n) : ℝ) * r ^ n) ≤
        ∑ n ∈ Finset.range (M + 1), coeff n Ppoly * r ^ n := by
    have hsub : Finset.range N ⊆ Finset.range (M + 1) := by
      refine Finset.range_mono ?_
      rcases N with _ | N
      · simp
      · have h1 : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self (N + 1)
        have h2 : (N + 1) * (N + 1) ≤ (N + 1) * ((N + 1) * (N + 1)) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
        omega
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · rw [Finset.mem_range] at hn
      rw [hcoeff_eq n hn]
      exact mul_le_mul_of_nonneg_right (htrunc (Finset.range N) n hn) (pow_nonneg hr0 n)
    · intro n _ _
      exact mul_nonneg (hpoly_nonneg (Finset.range N) n) (pow_nonneg hr0 n)
  have hpoly_le : (∏ k ∈ Finset.range N, ∑ j ∈ Finset.range N, r ^ ((k + 1) * j)) ≤
      1 / TauCeti.qPochhammerInf r r := by
    have hfac_le : ∀ k : ℕ,
        (∑ j ∈ Finset.range N, r ^ ((k + 1) * j)) ≤ (1 - r * r ^ k)⁻¹ := by
      intro k
      have hrk0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 (k + 1)
      have hrk1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k)
      have hgeom : (∑ j ∈ Finset.range N, (r ^ (k + 1)) ^ j) ≤ (1 - r ^ (k + 1))⁻¹ := by
        rw [← tsum_geometric_of_lt_one hrk0 hrk1]
        exact (summable_geometric_of_lt_one hrk0 hrk1).sum_le_tsum (Finset.range N)
          fun j _ ↦ pow_nonneg hrk0 j
      simpa only [pow_mul, ← pow_succ'] using hgeom
    have hprod_le : (∏ k ∈ Finset.range N, ∑ j ∈ Finset.range N, r ^ ((k + 1) * j)) ≤
        ∏ k ∈ Finset.range N, (1 - r * r ^ k)⁻¹ := by
      suffices ∀ m : ℕ, (∏ k ∈ Finset.range m, ∑ j ∈ Finset.range N, r ^ ((k + 1) * j)) ≤
          ∏ k ∈ Finset.range m, (1 - r * r ^ k)⁻¹ from this N
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range m, (1 - r * r ^ k)⁻¹ := by
          refine Finset.prod_nonneg fun k _ ↦ ?_
          have hk : r * r ^ k < 1 := by
            rw [← pow_succ']
            exact pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k)
          exact inv_nonneg.mpr (by linarith)
        exact mul_le_mul ihm (hfac_le m)
          (Finset.sum_nonneg fun j _ ↦ pow_nonneg hr0 _) hprod_nonneg
    have hinv : (∏ k ∈ Finset.range N, (1 - r * r ^ k)⁻¹) =
        (TauCeti.qPochhammer r r N)⁻¹ := by
      rw [TauCeti.qPochhammer_def, Finset.prod_inv_distrib]
    rw [hinv] at hprod_le
    have hqp_ge : TauCeti.qPochhammerInf r r ≤ TauCeti.qPochhammer r r N := by
      have hantitone : Antitone (TauCeti.qPochhammer r r) := by
        refine antitone_nat_of_succ_le fun k ↦ ?_
        rw [TauCeti.qPochhammer_succ]
        have hnn : 0 ≤ TauCeti.qPochhammer r r k := by
          rw [TauCeti.qPochhammer_def]
          refine Finset.prod_nonneg fun j _ ↦ ?_
          have hj : r * r ^ j ≤ 1 := by rw [← pow_succ']; exact pow_le_one₀ hr0 hr1.le
          linarith
        have hle1 : 1 - r * r ^ k ≤ 1 := by
          have : 0 ≤ r * r ^ k := by positivity
          linarith
        exact mul_le_of_le_one_right hnn hle1
      exact hantitone.le_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm r) N
    rw [one_div]
    exact hprod_le.trans (inv_anti₀ hpos hqp_ge)
  exact hsum_le_poly.trans ((heval_poly (Finset.range N) M hM).trans_le hpoly_le)

private lemma summable_norm_of_le_card_partition {c : ℕ → ℕ}
    (hc : ∀ n : ℕ, c n ≤ Fintype.card (Nat.Partition n)) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(c n : ℂ) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_card_partition_mul_pow (norm_nonneg q) hq)
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc n)) (pow_nonneg (norm_nonneg q) n)

private lemma summable_prod_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      (Fintype.card (Nat.Partition p.1) : ℝ) * ‖q‖ ^ p.1 *
        ((Fintype.card (Nat.Partition p.2) : ℝ) * ‖q‖ ^ p.2) :=
  (summable_card_partition_mul_pow (norm_nonneg q) hq).mul_of_nonneg
    (summable_card_partition_mul_pow (norm_nonneg q) hq)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-! ### Unit-Disc Generating Functions (`\eqref{regg}`, `\eqref{pedg}`, `\eqref{ce1}`) -/

/-- **Equation `\eqref{regg}`** on the unit disc `‖q‖ < 1`: for `t ≥ 1`,
`∑_{n ≥ 0} reg_t(n) q^n = (q^t; q^t)_∞ / (q; q)_∞`. -/
theorem tsum_regPartitionCount_mul_pow {t : ℕ} (ht : 1 ≤ t) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (regPartitionCount t n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ t) (q ^ t) / TauCeti.qPochhammerInf q q := by
  have ht0 : t ≠ 0 := by omega
  have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  refine eq_div_of_mul_eq hq_ne ?_
  rw [mul_comm, ← tsum_pentagonalSeries_eq_qPochhammerInf hq]
  have hreg_summ : Summable fun n : ℕ ↦ ‖coeff n (regSeries ℂ t) * q ^ n‖ := by
    simpa only [coeff_regSeries] using
      summable_norm_of_le_card_partition
        (fun n ↦ by unfold regPartitionCount; exact Finset.card_le_univ _) hq
  have hmul : (∑' n : ℕ, coeff n (pentagonalSeries ℂ) * q ^ n) *
      (∑' n : ℕ, (regPartitionCount t n : ℂ) * q ^ n) =
      ∑' n : ℕ, coeff n (pentagonalSeries ℂ * regSeries ℂ t) * q ^ n := by
    have h1 := tsum_coeff_mul_pow_mul_eq
      (summable_norm_coeff_mul_pow_of_bound coeff_pentagonalSeries_norm_le hq) hreg_summ
    simpa only [coeff_regSeries] using h1
  rw [hmul, pentagonalSeries_mul_regSeries ℂ ht0,
    tsum_expand_pentagonalSeries_eq_qPochhammerInf ht0 hq]

/-- **Equation `\eqref{pedg}` and `\eqref{ie5}`** on the unit disc `‖q‖ < 1`:
`∑_{n ≥ 0} ped(n) q^n = (q^4; q^4)_∞ / (q; q)_∞ = (-q^2; q^2)_∞ / (q; q^2)_∞`. -/
theorem tsum_pedCount_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q := by
  simp_rw [pedCount_eq_regPartitionCount_four]
  exact tsum_regPartitionCount_mul_pow (by decide) hq

/-- **Equation `\eqref{ce1}`** on the unit disc `‖q‖ < 1`:
`∑_{n ≥ 0} a(n) q^n = 1 / ((q; q)_∞ (q^2; q^2)_∞)`. -/
theorem tsum_cubicPartitionCount_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (cubicPartitionCount n : ℂ) * q ^ n) =
      1 / (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have hq1_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq2_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (by decide))
      (norm_pow_lt_one hq (by decide))
  refine eq_div_of_mul_eq (mul_ne_zero hq1_ne hq2_ne) ?_
  rw [mul_comm, ← tsum_pentagonalSeries_eq_qPochhammerInf hq,
    ← tsum_expand_pentagonalSeries_eq_qPochhammerInf (by decide) hq]
  have hp1_summ : Summable fun n : ℕ ↦ ‖coeff n (pentagonalSeries ℂ) * q ^ n‖ :=
    summable_norm_coeff_mul_pow_of_bound coeff_pentagonalSeries_norm_le hq
  have hp2_summ : Summable fun n : ℕ ↦
      ‖coeff n (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ)) * q ^ n‖ :=
    summable_norm_coeff_mul_pow_of_bound (coeff_expand_pentagonalSeries_norm_le (by decide)) hq
  have h1 := tsum_coeff_mul_pow_mul_eq hp1_summ hp2_summ
  have hprod_summ : Summable fun n : ℕ ↦
      ‖coeff n (pentagonalSeries ℂ * expand 2 (NeZero.ne 2) (pentagonalSeries ℂ)) * q ^ n‖ := by
    have hanti : Summable fun n : ℕ ↦
        ∑ p ∈ Finset.antidiagonal n, ‖q‖ ^ p.1 * ‖q‖ ^ p.2 :=
      summable_sum_mul_antidiagonal_of_summable_mul
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
          (summable_geometric_of_lt_one (norm_nonneg q) hq)
          (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hanti
    rw [coeff_mul, Finset.sum_mul]
    refine (norm_sum_le (Finset.antidiagonal n) _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    rw [Finset.mem_antidiagonal] at hp
    rw [norm_mul, norm_mul, norm_pow, ← hp, pow_add]
    calc ‖coeff p.1 (pentagonalSeries ℂ)‖ *
          ‖coeff p.2 (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ))‖ * (‖q‖ ^ p.1 * ‖q‖ ^ p.2)
        ≤ 1 * 1 * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by
          gcongr
          · exact coeff_pentagonalSeries_norm_le p.1
          · exact coeff_expand_pentagonalSeries_norm_le (by decide) p.2
      _ = ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by ring
  have hcub_summ : Summable fun n : ℕ ↦ ‖coeff n (cubicSeries ℂ) * q ^ n‖ := by
    set P : ℕ → ℝ := fun k ↦ (Fintype.card (Nat.Partition k) : ℝ)
    have hP_summ : Summable fun p : ℕ × ℕ ↦ (P p.1 * ‖q‖ ^ p.1) * (P p.2 * ‖q‖ ^ p.2) :=
      summable_prod_card_partition_mul_pow hq
    have hanti : Summable fun n : ℕ ↦
        ∑ p ∈ Finset.antidiagonal n, (P p.1 * ‖q‖ ^ p.1) * (P p.2 * ‖q‖ ^ p.2) :=
      summable_sum_mul_antidiagonal_of_summable_mul
        (f := fun k ↦ P k * ‖q‖ ^ k) (g := fun k ↦ P k * ‖q‖ ^ k) hP_summ
    refine hanti.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [coeff_cubicSeries, norm_mul, norm_pow, Complex.norm_natCast]
    have hnat : cubicPartitionCount n ≤
        ∑ p ∈ Finset.antidiagonal n,
          Fintype.card (Nat.Partition p.1) * Fintype.card (Nat.Partition p.2) := by
      rw [cubicPartitionCount_def]
      have hle2 : ∀ m, cubicWeight m ≤ (1 : ℕ) + (1 : ℕ) := fun m ↦ by
        simp only [cubicWeight_def]; split_ifs <;> decide
      refine (Combinatorics.weightedPartitionCount_mono fun m _ _ ↦ hle2 m).trans ?_
      rw [Combinatorics.weightedPartitionCount_add (fun _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ))]
      simp [Combinatorics.weightedPartitionCount_const_one]
    have hreal : (cubicPartitionCount n : ℝ) ≤
        ∑ p ∈ Finset.antidiagonal n, P p.1 * P p.2 := by
      dsimp only [P]
      exact_mod_cast hnat
    calc (cubicPartitionCount n : ℝ) * ‖q‖ ^ n
        ≤ (∑ p ∈ Finset.antidiagonal n, P p.1 * P p.2) * ‖q‖ ^ n :=
          mul_le_mul_of_nonneg_right hreal (pow_nonneg (norm_nonneg q) n)
      _ = ∑ p ∈ Finset.antidiagonal n, (P p.1 * ‖q‖ ^ p.1) * (P p.2 * ‖q‖ ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_antidiagonal] at hp
          rw [← hp, pow_add]; ring
  have h2 :
      (∑' n : ℕ, coeff n (pentagonalSeries ℂ *
        expand 2 (NeZero.ne 2) (pentagonalSeries ℂ)) * q ^ n) *
      (∑' n : ℕ, (cubicPartitionCount n : ℂ) * q ^ n) =
      ∑' n : ℕ, coeff n (pentagonalSeries ℂ * expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) *
        cubicSeries ℂ) * q ^ n := by
    simpa only [coeff_cubicSeries] using tsum_coeff_mul_pow_mul_eq hprod_summ hcub_summ
  have hgoal : (∑' n : ℕ, (cubicPartitionCount n : ℂ) * q ^ n) *
      ((∑' n : ℕ, coeff n (pentagonalSeries ℂ) * q ^ n) *
        ∑' n : ℕ, coeff n (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ)) * q ^ n) = 1 := by
    rw [h1, mul_comm, h2, pentagonalSeries_mul_expand_two_mul_cubicSeries ℂ, tsum_eq_single 0]
    · simp
    · intro n hn; rw [coeff_one, ite_eq_right hn, zero_mul]
  rw [mul_comm]
  exact hgoal

/-! ### Unit-Disc Double-Series Evaluations (`\eqref{s2e1}` and `\eqref{s2e2}`) -/

private lemma norm_coeff_evenDistinctPoly_le (n m : ℕ) :
    ‖coeff m (evenDistinctPoly ℂ n)‖ ≤ (2 : ℝ) ^ n := by
  induction n generalizing m with
  | zero =>
    rw [evenDistinctPoly_def, Finset.range_zero, Finset.prod_empty, coeff_one]
    split_ifs <;> norm_num
  | succ r ihr =>
    have hsucc : evenDistinctPoly ℂ (r + 1) =
        evenDistinctPoly ℂ r * (1 + (X : ℂ⟦X⟧) ^ (2 * r + 2)) := by
      simp [evenDistinctPoly_def, Finset.prod_range_succ]
    rw [hsucc, coeff_mul]
    calc ‖∑ p ∈ Finset.antidiagonal m,
          coeff p.1 (evenDistinctPoly ℂ r) * coeff p.2 (1 + (X : ℂ⟦X⟧) ^ (2 * r + 2))‖
        ≤ ∑ p ∈ Finset.antidiagonal m,
            ‖coeff p.1 (evenDistinctPoly ℂ r)‖ *
              ‖coeff p.2 (1 + (X : ℂ⟦X⟧) ^ (2 * r + 2))‖ := by
          simpa only [norm_mul] using norm_sum_le (Finset.antidiagonal m)
            (fun p ↦ coeff p.1 (evenDistinctPoly ℂ r) *
              coeff p.2 (1 + (X : ℂ⟦X⟧) ^ (2 * r + 2)))
      _ ≤ ∑ p ∈ Finset.antidiagonal m,
            (2 : ℝ) ^ r * ((if p.2 = 0 then 1 else 0) + (if p.2 = 2 * r + 2 then 1 else 0)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hfac : ‖coeff p.2 (1 + (X : ℂ⟦X⟧) ^ (2 * r + 2))‖ ≤
              (if p.2 = 0 then (1 : ℝ) else 0) + (if p.2 = 2 * r + 2 then 1 else 0) := by
            rw [map_add, coeff_one, coeff_X_pow]
            split_ifs <;> norm_num
          exact mul_le_mul (ihr p.1) hfac (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ r *
            ((∑ p ∈ Finset.antidiagonal m, if p.2 = 0 then (1 : ℝ) else 0) +
              ∑ p ∈ Finset.antidiagonal m, if p.2 = 2 * r + 2 then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (2 : ℝ) ^ r * (1 + 1) := by
          gcongr
          · calc (∑ p ∈ Finset.antidiagonal m, if p.2 = 0 then (1 : ℝ) else 0)
                ≤ ∑ p ∈ Finset.antidiagonal m, if p = (m, 0) then (1 : ℝ) else 0 :=
                  Finset.sum_le_sum fun p hp ↦ by
                    rw [Finset.mem_antidiagonal] at hp
                    split_ifs with h1 h2 <;> norm_num
                    exact absurd (Prod.ext (by omega) h1) h2
              _ ≤ 1 := by simp
          · by_cases hm : 2 * r + 2 ≤ m
            · calc (∑ p ∈ Finset.antidiagonal m, if p.2 = 2 * r + 2 then (1 : ℝ) else 0)
                  ≤ ∑ p ∈ Finset.antidiagonal m,
                      if p = (m - (2 * r + 2), 2 * r + 2) then (1 : ℝ) else 0 :=
                    Finset.sum_le_sum fun p hp ↦ by
                      rw [Finset.mem_antidiagonal] at hp
                      split_ifs with h1 h2 <;> norm_num
                      exact absurd (Prod.ext (by omega) h1) h2
                _ ≤ 1 := by simp; split_ifs <;> norm_num
            · have h0 : (∑ p ∈ Finset.antidiagonal m,
                  if p.2 = 2 * r + 2 then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun p hp ↦ by
                  rw [Finset.mem_antidiagonal] at hp
                  rw [ite_eq_right (by omega)]
              linarith
      _ = (2 : ℝ) ^ (r + 1) := by ring

private lemma tsum_evenDistinctPoly_mul_pow (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, coeff m (evenDistinctPoly ℂ n) * q ^ m) =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n := by
  induction n with
  | zero =>
    rw [evenDistinctPoly_def, Finset.range_zero, Finset.prod_empty, TauCeti.qPochhammer_zero,
      tsum_eq_single 0]
    · simp
    · intro m hm; rw [coeff_one, ite_eq_right hm, zero_mul]
  | succ n ih =>
    have hsucc : evenDistinctPoly ℂ (n + 1) =
        evenDistinctPoly ℂ n * (1 + (X : ℂ⟦X⟧) ^ (2 * n + 2)) := by
      simp [evenDistinctPoly_def, Finset.prod_range_succ]
    rw [hsucc, TauCeti.qPochhammer_succ]
    have hb2 : ∀ m : ℕ, ‖coeff m (1 + (X : ℂ⟦X⟧) ^ (2 * n + 2))‖ ≤ 2 := by
      intro m; rw [map_add, coeff_one, coeff_X_pow]; split_ifs <;> norm_num
    rw [← tsum_coeff_mul_pow_mul_eq
      (summable_norm_coeff_mul_pow_of_bound (norm_coeff_evenDistinctPoly_le n) hq)
      (summable_norm_coeff_mul_pow_of_bound hb2 hq), ih]
    have hfac : (∑' m : ℕ, coeff m (1 + (X : ℂ⟦X⟧) ^ (2 * n + 2)) * q ^ m) =
        1 - -(q ^ 2) * (q ^ 2) ^ n := by
      rw [(summable_coeff_mul_pow_of_bound hb2 hq).tsum_eq_add_tsum_ite 0]
      have hrest : (∑' m : ℕ, if m = 0 then (0 : ℂ) else
          coeff m (1 + (X : ℂ⟦X⟧) ^ (2 * n + 2)) * q ^ m) = q ^ (2 * n + 2) := by
        rw [tsum_eq_single (2 * n + 2)]
        · simp
        · intro m hm
          split_ifs with hm0
          · rfl
          · rw [map_add, coeff_one, coeff_X_pow, ite_eq_right hm0, ite_eq_right hm,
              add_zero, zero_mul]
      rw [hrest, map_add, coeff_one, coeff_X_pow, ite_eq_left rfl,
        ite_eq_right (by omega), add_zero, pow_zero, mul_one, ← pow_mul,
        show 2 * n + 2 = 2 + 2 * n by omega, pow_add]
      ring
    rw [hfac]

private lemma tsum_oddLeSeries_mul_pow (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, coeff m (oddLeSeries ℂ r) * q ^ m) =
      1 / TauCeti.qPochhammer q (q ^ 2) r := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq (by decide)
  have hodd_summ : ∀ s : ℕ, Summable fun m : ℕ ↦ ‖coeff m (oddLeSeries ℂ s) * q ^ m‖ := by
    intro s
    simpa only [coeff_oddLeSeries] using
      summable_norm_of_le_card_partition (fun _ ↦ Finset.card_le_univ _) hq
  induction r with
  | zero =>
    rw [oddLeSeries_def, Finset.range_zero, Finset.prod_empty, TauCeti.qPochhammer_zero, div_one,
      tsum_eq_single 0]
    · simp
    · intro m hm; rw [coeff_one, ite_eq_right hm, zero_mul]
  | succ r ihr =>
    have hsucc : oddLeSeries ℂ (r + 1) =
        oddLeSeries ℂ r *
          (((oneSubXPowUnit ℂ (2 * r + 1) (by omega))⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) := by
      simp [oddLeSeries_def, Finset.prod_range_succ]
    have hmul1 : (1 - (X : ℂ⟦X⟧) ^ (2 * r + 1)) *
        (((oneSubXPowUnit ℂ (2 * r + 1) (by omega))⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = 1 := by
      have hv : ((oneSubXPowUnit ℂ (2 * r + 1) (by omega) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
          1 - (X : ℂ⟦X⟧) ^ (2 * r + 1) := rfl
      rw [← hv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hb_inv : ∀ m : ℕ,
        ‖coeff m (((oneSubXPowUnit ℂ (2 * r + 1) (by omega))⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)‖ ≤ 1 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind d ihd =>
        have hc := congrArg (coeff d) hmul1
        rw [sub_mul, one_mul, map_sub, mul_comm ((X : ℂ⟦X⟧) ^ (2 * r + 1)),
          coeff_mul_X_pow', coeff_one] at hc
        by_cases hle : 2 * r + 1 ≤ d
        · rw [ite_eq_left hle, ite_eq_right (by omega)] at hc
          rw [sub_eq_zero.mp hc]
          exact ihd _ (by omega)
        · rw [ite_eq_right hle, sub_zero] at hc
          rcases d with _ | d
          · simp
          · rw [ite_eq_right (Nat.succ_ne_zero d)] at hc; rw [hc, norm_zero]; exact zero_le_one
    have hb_poly : ∀ m : ℕ, ‖coeff m (1 - (X : ℂ⟦X⟧) ^ (2 * r + 1))‖ ≤ 2 := by
      intro m; rw [map_sub, coeff_one, coeff_X_pow]; split_ifs <;> norm_num
    have hne_fac : 1 - q * (q ^ 2) ^ r ≠ 0 := by
      intro h0
      have hlt : ‖q * (q ^ 2) ^ r‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg q)
          (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt hq
      rw [← sub_eq_zero.mp h0, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have heval_inv :
        (∑' m : ℕ,
          coeff m (((oneSubXPowUnit ℂ (2 * r + 1) (by omega))⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) * q ^ m) =
          (1 - q * (q ^ 2) ^ r)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_comm]
      have heval_poly : (∑' m : ℕ, coeff m (1 - (X : ℂ⟦X⟧) ^ (2 * r + 1)) * q ^ m) =
          1 - q * (q ^ 2) ^ r := by
        rw [(summable_coeff_mul_pow_of_bound hb_poly hq).tsum_eq_add_tsum_ite 0]
        have hrest : (∑' m : ℕ, if m = 0 then (0 : ℂ) else
            coeff m (1 - (X : ℂ⟦X⟧) ^ (2 * r + 1)) * q ^ m) = -(q ^ (2 * r + 1)) := by
          rw [tsum_eq_single (2 * r + 1)]
          · simp
          · intro m hm
            split_ifs with hm0
            · rfl
            · rw [map_sub, coeff_one, coeff_X_pow, ite_eq_right hm0, ite_eq_right hm,
                sub_zero, zero_mul]
        rw [hrest, map_sub, coeff_one, coeff_X_pow, ite_eq_left rfl,
          ite_eq_right (by omega), sub_zero, pow_zero, mul_one, ← pow_mul,
          show 2 * r + 1 = 1 + 2 * r by omega, pow_add]
        ring
      rw [← heval_poly, tsum_coeff_mul_pow_mul_eq
        (summable_norm_coeff_mul_pow_of_bound hb_poly hq)
        (summable_norm_coeff_mul_pow_of_bound hb_inv hq), hmul1, tsum_eq_single 0]
      · simp
      · intro m hm; rw [coeff_one, ite_eq_right hm, zero_mul]
    rw [hsucc, ← tsum_coeff_mul_pow_mul_eq (hodd_summ r)
      (summable_norm_coeff_mul_pow_of_bound hb_inv hq), ihr, heval_inv,
      TauCeti.qPochhammer_succ, one_div, one_div, mul_inv]

private lemma coeff_tsum_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → R⟦X⟧} (hf : ∀ n m : ℕ, n < m → (X : R⟦X⟧) ^ (n + 1) ∣ f m) (d : ℕ) :
    coeff d (∑' n : ℕ, f n) = ∑ n ∈ Finset.range (d + 1), coeff d (f n) := by
  have hsum : HasSum f (PowerSeries.mk fun m ↦ ∑ n ∈ Finset.range (m + 1), coeff m (f n)) := by
    rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro m
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (m + 1)) fun s hs ↦ ?_
    rw [coeff_mk, map_sum, ← Finset.sum_subset hs]
    intro n _ hn
    have hlt : m < n := by rw [Finset.mem_range] at hn; omega
    exact (X_pow_dvd_iff.mp (hf m n hlt)) m (Nat.lt_succ_self m)
  rw [hsum.tsum_eq, coeff_mk]

/-- **Equation `\eqref{s2e1}`** on the unit disc `‖q‖ < 1`: for `k ≥ 1`,
`∑_{m ≥ 0} DE_{\ge k}(m) q^m = ∑_{n ≥ 0} (-q^2; q^2)_n q^{(2n + 1)k} / (q; q^2)_{n + 1}`. -/
theorem tsum_deGeCount_mul_pow {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (deGeCount k m : ℂ) * q ^ m) =
      ∑' n : ℕ,
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * q ^ ((2 * n + 1) * k) /
          TauCeti.qPochhammer q (q ^ 2) (n + 1) := by
  have hterm : ∀ n : ℕ,
      (∑' m : ℕ, (coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ (n + 1)) : ℂ) *
        q ^ (m + (2 * n + 1) * k)) =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * q ^ ((2 * n + 1) * k) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1) := by
    intro n
    have hodd_summ : Summable fun m : ℕ ↦
        ‖coeff m (oddLeSeries ℂ (n + 1)) * q ^ m‖ := by
      simpa only [coeff_oddLeSeries] using
        summable_norm_of_le_card_partition (fun _ ↦ Finset.card_le_univ _) hq
    have hprod_eval :
        (∑' m : ℕ, coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ (n + 1)) * q ^ m) =
          TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n / TauCeti.qPochhammer q (q ^ 2) (n + 1) := by
      rw [← tsum_coeff_mul_pow_mul_eq
        (summable_norm_coeff_mul_pow_of_bound (norm_coeff_evenDistinctPoly_le n) hq) hodd_summ,
        tsum_evenDistinctPoly_mul_pow n hq, tsum_oddLeSeries_mul_pow (n + 1) hq,
        one_div, ← div_eq_mul_inv]
    simp_rw [pow_add, ← mul_assoc]
    rw [tsum_mul_right, hprod_eval]
    ring
  simp_rw [← hterm]
  have hshift : ∀ n : ℕ,
      (∑' m : ℕ, (coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ (n + 1)) : ℂ) *
        q ^ (m + (2 * n + 1) * k)) =
      ∑' m : ℕ, coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ (n + 1) *
        (X : ℂ⟦X⟧) ^ ((2 * n + 1) * k)) * q ^ m := by
    intro n
    have hinj := Function.Injective.tsum_eq (add_left_injective ((2 * n + 1) * k))
      (f := fun m ↦ coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ (n + 1) *
        (X : ℂ⟦X⟧) ^ ((2 * n + 1) * k)) * q ^ m) fun r hr ↦ by
      rw [Function.mem_support, coeff_mul_X_pow'] at hr
      by_cases hle : (2 * n + 1) * k ≤ r
      · exact ⟨r - (2 * n + 1) * k, Nat.sub_add_cancel hle⟩
      · rw [ite_eq_right hle, zero_mul] at hr
        exact absurd rfl hr
    rw [← hinj]
    refine tsum_congr fun m ↦ ?_
    rw [coeff_mul_X_pow', ite_eq_left (by omega), Nat.add_sub_cancel]
  simp_rw [hshift]
  have hsumm0 : Summable fun p : ℕ × ℕ ↦
      coeff p.1 (evenDistinctPoly ℂ p.2 * oddLeSeries ℂ (p.2 + 1)) *
        q ^ (p.1 + (2 * p.2 + 1) * k) := by
    refine Summable.of_norm ?_
    have hmaj : Summable fun p : ℕ × ℕ ↦
        (Fintype.card (Nat.Partition p.1) : ℝ) * ‖q‖ ^ p.1 * ‖q‖ ^ p.2 :=
      (summable_card_partition_mul_pow (norm_nonneg q) hq).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨m, n⟩ ↦ ?_) hmaj
    rw [norm_mul, norm_pow, pow_add]
    have hc : ‖coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ (n + 1))‖ ≤
        Fintype.card (Nat.Partition m) := by
      rw [coeff_evenDistinctPoly_mul_oddLeSeries_succ, Complex.norm_natCast]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    have hp : ‖q‖ ^ ((2 * n + 1) * k) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ (n + 1))‖ *
          (‖q‖ ^ m * ‖q‖ ^ ((2 * n + 1) * k))
        ≤ (Fintype.card (Nat.Partition m) : ℝ) * (‖q‖ ^ m * ‖q‖ ^ n) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_left hp (pow_nonneg (norm_nonneg q) m))
            (by positivity) (by positivity)
      _ = (Fintype.card (Nat.Partition m) : ℝ) * ‖q‖ ^ m * ‖q‖ ^ n := by ring
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + (2 * p.2 + 1) * k, p.2)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨r₁, n₁⟩ ⟨r₂, n₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨hr, rfl⟩
    exact Prod.ext (by omega) rfl
  have hsumm : Summable fun p : ℕ × ℕ ↦
      coeff p.1 (evenDistinctPoly ℂ p.2 * oddLeSeries ℂ (p.2 + 1) *
        (X : ℂ⟦X⟧) ^ ((2 * p.2 + 1) * k)) * q ^ p.1 := by
    refine (Function.Injective.summable_iff hφ_inj ?_).mp ?_
    · rintro ⟨m, n⟩ hnot
      simp only [φ] at hnot ⊢
      rw [coeff_mul_X_pow',
        ite_eq_right (fun hle ↦ hnot ⟨(m - (2 * n + 1) * k, n),
          Prod.ext (Nat.sub_add_cancel hle) rfl⟩), zero_mul]
    · convert hsumm0 using 1
      ext ⟨r, n⟩
      simp only [Function.comp_apply, φ, coeff_mul_X_pow', Nat.add_sub_cancel]
      rw [ite_eq_left (by omega)]
  have hcomm := hsumm.tsum_comm'
    (fun b ↦ hsumm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)
    (fun c ↦ hsumm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)
  dsimp only [Function.comp_apply] at hcomm
  rw [hcomm]
  refine tsum_congr fun m ↦ ?_
  have hcoeff := congrArg (coeff m) (deGeSeries_eq_tsum ℂ hk)
  rw [coeff_deGeSeries, coeff_tsum_of_X_pow_dvd (fun d n hdn ↦ dvd_mul_of_dvd_right
    (pow_dvd_pow (X : ℂ⟦X⟧) (by nlinarith)) _) m] at hcoeff
  rw [tsum_mul_right, tsum_eq_sum (s := Finset.range (m + 1)), hcoeff]
  intro n hn
  rw [Finset.mem_range] at hn
  rw [coeff_mul_X_pow', ite_eq_right (by nlinarith)]

/-- **Equation `\eqref{s2e2}`** on the unit disc `‖q‖ < 1`: for `k ≥ 1`,
`∑_{m ≥ 0} DE_k(m) q^m = ∑_{n ≥ 0} (-q^2; q^2)_n q^{(2n + 1)k} / (q; q^2)_n`. -/
theorem tsum_deEqCount_mul_pow {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (deEqCount k m : ℂ) * q ^ m) =
      ∑' n : ℕ,
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * q ^ ((2 * n + 1) * k) /
          TauCeti.qPochhammer q (q ^ 2) n := by
  have hterm : ∀ n : ℕ,
      (∑' m : ℕ, (coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ n) : ℂ) *
        q ^ (m + (2 * n + 1) * k)) =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * q ^ ((2 * n + 1) * k) /
        TauCeti.qPochhammer q (q ^ 2) n := by
    intro n
    have hodd_summ : Summable fun m : ℕ ↦ ‖coeff m (oddLeSeries ℂ n) * q ^ m‖ := by
      simpa only [coeff_oddLeSeries] using
        summable_norm_of_le_card_partition (fun _ ↦ Finset.card_le_univ _) hq
    have hprod_eval :
        (∑' m : ℕ, coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ n) * q ^ m) =
          TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n / TauCeti.qPochhammer q (q ^ 2) n := by
      rw [← tsum_coeff_mul_pow_mul_eq
        (summable_norm_coeff_mul_pow_of_bound (norm_coeff_evenDistinctPoly_le n) hq) hodd_summ,
        tsum_evenDistinctPoly_mul_pow n hq, tsum_oddLeSeries_mul_pow n hq,
        one_div, ← div_eq_mul_inv]
    simp_rw [pow_add, ← mul_assoc]
    rw [tsum_mul_right, hprod_eval]
    ring
  simp_rw [← hterm]
  have hshift : ∀ n : ℕ,
      (∑' m : ℕ, (coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ n) : ℂ) *
        q ^ (m + (2 * n + 1) * k)) =
      ∑' m : ℕ, coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ n *
        (X : ℂ⟦X⟧) ^ ((2 * n + 1) * k)) * q ^ m := by
    intro n
    have hinj := Function.Injective.tsum_eq (add_left_injective ((2 * n + 1) * k))
      (f := fun m ↦ coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ n *
        (X : ℂ⟦X⟧) ^ ((2 * n + 1) * k)) * q ^ m) fun r hr ↦ by
      rw [Function.mem_support, coeff_mul_X_pow'] at hr
      by_cases hle : (2 * n + 1) * k ≤ r
      · exact ⟨r - (2 * n + 1) * k, Nat.sub_add_cancel hle⟩
      · rw [ite_eq_right hle, zero_mul] at hr
        exact absurd rfl hr
    rw [← hinj]
    refine tsum_congr fun m ↦ ?_
    rw [coeff_mul_X_pow', ite_eq_left (by omega), Nat.add_sub_cancel]
  simp_rw [hshift]
  have hsumm0 : Summable fun p : ℕ × ℕ ↦
      coeff p.1 (evenDistinctPoly ℂ p.2 * oddLeSeries ℂ p.2) *
        q ^ (p.1 + (2 * p.2 + 1) * k) := by
    refine Summable.of_norm ?_
    have hmaj : Summable fun p : ℕ × ℕ ↦
        (Fintype.card (Nat.Partition p.1) : ℝ) * ‖q‖ ^ p.1 * ‖q‖ ^ p.2 :=
      (summable_card_partition_mul_pow (norm_nonneg q) hq).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨m, n⟩ ↦ ?_) hmaj
    rw [norm_mul, norm_pow, pow_add]
    have hc : ‖coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ n)‖ ≤
        Fintype.card (Nat.Partition m) := by
      rw [coeff_evenDistinctPoly_mul_oddLeSeries, Complex.norm_natCast]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    have hp : ‖q‖ ^ ((2 * n + 1) * k) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖coeff m (evenDistinctPoly ℂ n * oddLeSeries ℂ n)‖ *
          (‖q‖ ^ m * ‖q‖ ^ ((2 * n + 1) * k))
        ≤ (Fintype.card (Nat.Partition m) : ℝ) * (‖q‖ ^ m * ‖q‖ ^ n) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_left hp (pow_nonneg (norm_nonneg q) m))
            (by positivity) (by positivity)
      _ = (Fintype.card (Nat.Partition m) : ℝ) * ‖q‖ ^ m * ‖q‖ ^ n := by ring
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + (2 * p.2 + 1) * k, p.2)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨r₁, n₁⟩ ⟨r₂, n₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨hr, rfl⟩
    exact Prod.ext (by omega) rfl
  have hsumm : Summable fun p : ℕ × ℕ ↦
      coeff p.1 (evenDistinctPoly ℂ p.2 * oddLeSeries ℂ p.2 *
        (X : ℂ⟦X⟧) ^ ((2 * p.2 + 1) * k)) * q ^ p.1 := by
    refine (Function.Injective.summable_iff hφ_inj ?_).mp ?_
    · rintro ⟨m, n⟩ hnot
      simp only [φ] at hnot ⊢
      rw [coeff_mul_X_pow',
        ite_eq_right (fun hle ↦ hnot ⟨(m - (2 * n + 1) * k, n),
          Prod.ext (Nat.sub_add_cancel hle) rfl⟩), zero_mul]
    · convert hsumm0 using 1
      ext ⟨r, n⟩
      simp only [Function.comp_apply, φ, coeff_mul_X_pow', Nat.add_sub_cancel]
      rw [ite_eq_left (by omega)]
  have hcomm := hsumm.tsum_comm'
    (fun b ↦ hsumm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)
    (fun c ↦ hsumm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)
  dsimp only [Function.comp_apply] at hcomm
  rw [hcomm]
  refine tsum_congr fun m ↦ ?_
  have hcoeff := congrArg (coeff m) (deEqSeries_eq_tsum ℂ hk)
  rw [coeff_deEqSeries, coeff_tsum_of_X_pow_dvd (fun d n hdn ↦ dvd_mul_of_dvd_right
    (pow_dvd_pow (X : ℂ⟦X⟧) (by nlinarith)) _) m] at hcoeff
  rw [tsum_mul_right, tsum_eq_sum (s := Finset.range (m + 1)), hcoeff]
  intro n hn
  rw [Finset.mem_range] at hn
  rw [coeff_mul_X_pow', ite_eq_right (by nlinarith)]

end Papers.arxiv_2602_15454
